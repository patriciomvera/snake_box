import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s35093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 140753327554616) (lf 57349)) (node (lf 990878240020267148) (lf 5756068777307456864272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197695665) (lf 864786791604420654) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321741) (lf 107761669537806) (lf 6510321741) (lf 6510321741))) (node (node (lf 40133315338247) (lf 3514795) (lf 40133315338247) (lf 40133315338247)) (node (lf 15772016811) (lf 8265042144118633463824) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 96767426232328) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 7969930271034297679894) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 900803493190197272) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740181) (lf 963853888913047576) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449698319) (lf 1071984265065775208) (lf 7449698319) (lf 7449698319)) (node (lf 24696963152) (lf 135253889826896) (lf 24696963152) (lf 24696963152))) (node (node (lf 84023517438318590189256710) (lf 819750800632234030) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953443865) (lf 7527055295275178770462) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311441748167) (lf 7674728314962298044424) (lf 119311441748167) (lf 119311441748167)) (node (lf 135255903944894) (lf 9003056034351061729318) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1597587) (lf 3178821) (lf 1099008064604766276) (lf 1597587)) (node (lf 8191210140077751713934) (lf 7084252365015470014480) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 7379562419573154644020) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338079) (lf 129754184400910) (lf 6510338079) (lf 6510338079))) (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318524510375) (lf 8264843990133075312664) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668906121) (lf 1044920335634071572) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274567) (lf 101166210285606) (lf 7047274567) (lf 7047274567))) (node (node (lf 79724190736521) (lf 89620666974236) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 918820090991149084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223377) (lf 7231799291609604079624) (lf 6510223377) (lf 6510223377)) (node (lf 7852433461) (lf 135256305746036) (lf 7852433461) (lf 7852433461))) (node (node (lf 6715326495144419672198) (lf 107214463991860) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516123) (lf 7527136360068471586846) (lf 516123) (lf 516123)) (node (lf 9076798002144061472918) (lf 8560262102494514708488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293449) (lf 1044942877501489220) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 140753327669318) (lf 13221568645)) (node (lf 125355399856260) (lf 810727101253877776) (lf 125355399856260) (lf 125355399856260)) (node (lf 118210990497927) (lf 864791189650931766) (lf 118210990497927) (lf 118210990497927)) (node (lf 1585320401323098192) (lf 15838904340) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1155085) (lf 89619861667856) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 83568521183256) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249052440094493458500) (lf 1933467) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1908841) (lf 16376004724) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 85767544659996) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 810733700471226396) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159329702032) (lf 17180983304) (lf 123159329702032) (lf 123159329702032)) (node (lf 7986913385) (lf 8560118002699601379364) (lf 7986913385) (lf 7986913385))) (node (node (lf 48932092846089) (lf 900825489529700416) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559221) (lf 1008901980485435432) (lf 12953559221) (lf 12953559221)) (node (lf 6510288921) (lf 118756651761676) (lf 6510288921) (lf 6510288921)) (node (lf 3440925) (lf 1099005864239333480) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3473751) (lf 9076843038133824847960) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 810727103401459728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 8265060184905422045248) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 108861718052886) (lf 1925349) (lf 1925349))) (node (node (lf 918820095555379338) (lf 1008885487811190800) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16308920467) (lf 8264952076524132401176) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323533) (lf 1044926383417786406) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 15839297604) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190675) (lf 900827138461597726) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558581) (lf 918820091528314908) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632900) (lf 828759097586679816) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 25502318684) (lf 972874287676063782) (lf 25502318684) (lf 25502318684))) (node (node (lf 972878684850667668) (lf 963880284506996808) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819292319) (lf 1008918473160097832) (lf 12819292319) (lf 12819292319)) (node (lf 761883) (lf 1153022669072302092) (lf 761883) (lf 761883)) (node (lf 3211559) (lf 9002902921859335503928) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 8560181070686570725444) (lf 1138821)) (node (lf 1302559) (lf 6641512492847125954576) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151792) (lf 900815588623450158) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 761941) (lf 127552879132686) (lf 761941) (lf 761941))) (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 164929563033612) (lf 963849490866536464) (lf 164929563033612) (lf 164929563033612)) (node (lf 128107668906183) (lf 1044920334828765192) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 11812503588) (lf 15906709733) (lf 15906709733))) (node (node (lf 783713206245908618) (lf 918841536568459288) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103916265447573) (lf 6420178592157042720796) (lf 103916265447573) (lf 103916265447573)) (node (lf 12322920481182422974478) (lf 792710509358055432) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16443662547) (lf 134154915053656) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879251) (lf 963865988708352046) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719541) (lf 6715425577628246376478) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 9076680864566774104072) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 891813893100847160) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1062963874556936262) (lf 1409359877)) (node (lf 352291) (lf 7895909104260166680592) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 8265006135112823734324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321431) (lf 7674737325460087685134) (lf 15101321431) (lf 15101321431))) (node (node (lf 900803497552822404) (lf 3441021) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318524477583) (lf 6715326495137909162008) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262138234951729288) (lf 11007123492) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986798631) (lf 127554489745446) (lf 7986798631) (lf 7986798631))) (node (node (lf 114908697059465) (lf 810737553593761820) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772698647) (lf 6641611578635998052380) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750395921) (lf 90169080578056) (lf 53331750395921) (lf 53331750395921)) (node (lf 134706416615604) (lf 6789149506826970382372) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7896026205551489900678) (lf 1008913530995081268) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1414164371210584090) (lf 7527172388865490616350) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 48934106603593) (lf 8781695088973470040072) (lf 48934106603593) (lf 48934106603593)) (node (lf 3457297) (lf 972891880533196880) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3408207) (lf 9076770976141740277840) (lf 11074183301)) (node (lf 30239724216359) (lf 918813493921382416) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 900819986669961270) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961617) (lf 7305739396888977145876) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5167521805) (lf 819744752043212816) (lf 5167521805) (lf 5167521805)) (node (lf 11879694480) (lf 7084333434206809341976) (lf 11879694480) (lf 11879694480)) (node (lf 12249052438445024641036) (lf 2097307) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7047028777) (lf 108863999754296) (lf 7047028777) (lf 7047028777))) (node (node (lf 14161207443) (lf 1008895937198424092) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 7379517370382741323804) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430134419) (lf 7969732104954111623176) (lf 14430134419) (lf 14430134419)) (node (lf 7986815033) (lf 1062957275205369892) (lf 7986815033) (lf 7986815033))) (node (node (lf 84122774184073) (lf 918841539252813888) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 1008905279020367912) (lf 1564735) (lf 1564735)) (node (lf 123709622509721) (lf 17181016076) (lf 123709622509721) (lf 123709622509721)) (node (lf 3359007) (lf 134156257722484) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 9076897081329353392216) (lf 11208302727)) (node (lf 31338833174537) (lf 7379517363785671557136) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745221) (lf 918844280784126024) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925351) (lf 15838920726) (lf 1925351) (lf 1925351))) (node (node (lf 25840603766799) (lf 734173610880778264) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864371) (lf 8264961083723387158552) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707854109071898132676) (lf 936849887965347896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906717924) (lf 114362497499206) (lf 15906717924) (lf 15906717924))) (node (node (lf 99516071190661) (lf 107212987596830) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558569) (lf 8265105201110486532124) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400518164) (lf 972874285662797832) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 25502318684) (lf 1098975077242667046) (lf 25502318684) (lf 25502318684))) (node (node (lf 253979) (lf 112155823800387) (lf 253979) (lf 253979)) (node (lf 1564831) (lf 7084360467899201519662) (lf 1564831) (lf 1564831)) (node (lf 1810643) (lf 1153040261258608652) (lf 1810643) (lf 1810643)) (node (lf 3457321) (lf 9002947957855609290808) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 7969930296323065118788) (lf 1138823)) (node (lf 10551960982613777399822) (lf 7526956208386795044880) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 7896125293534955274286) (lf 581699) (lf 581699)) (node (lf 761885) (lf 17181032462) (lf 761885) (lf 761885))) (node (node (lf 79791760605869320014209030) (lf 3482023) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 20132954124) (lf 702645107438092312) (lf 20132954124) (lf 20132954124)) (node (lf 128107132035269) (lf 1044920335097200652) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 118758262374436) (lf 16443613413) (lf 16443613413))) (node (node (lf 9346855575561) (lf 963853888912908312) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025301) (lf 7379409283991684235292) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 792711608869699592) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 134155988795496) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834823) (lf 819754099167117364) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845495992472) (lf 810734799982854174) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 118211661586583) (lf 8560181037701221892104) (lf 118211661586583) (lf 118211661586583)) (node (lf 3416479) (lf 129754721550392) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 9002983994349209714758) (lf 2483134469)) (node (lf 1400995) (lf 6715326490739862650896) (lf 1400995) (lf 1400995)) (node (lf 1026932878649893058) (lf 918833285667848244) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14967038111) (lf 8781695092272004923406) (lf 14967038111) (lf 14967038111))) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 711652309645639704) (lf 96218744414351) (lf 96218744414351)) (node (lf 630859) (lf 13153894427) (lf 630859) (lf 630859)) (node (lf 15638257863) (lf 12349472824) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844559501) (lf 864776894858919964) (lf 114910844559501) (lf 114910844559501)) (node (lf 93694038668630720082395158) (lf 7527055294175667142684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510223377) (lf 107761266884616) (lf 6510223377) (lf 6510223377)) (node (lf 16577880279) (lf 9002758795676143108132) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301653) (lf 900819991971561526) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548443) (lf 918821191039942686) (lf 1548443) (lf 1548443)) (node (lf 6510288983) (lf 140753327161352) (lf 6510288983) (lf 6510288983)) (node (lf 3162391) (lf 1107999869354557520) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3375445) (lf 9076843033735778336848) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 7084333429808762830864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 1008906378532257846) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445746397716005191888) (lf 1153049057888632852) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 112710479093899) (lf 900799095143686160) (lf 112710479093899) (lf 112710479093899)) (node (lf 1466419) (lf 7895990173451506008088) (lf 1466419) (lf 1466419)) (node (lf 114912724082829) (lf 891802896575283236) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108541542600) (lf 15839199288) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46731190542357) (lf 810737553727979550) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 7527136358968959959068) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972369429) (lf 1153011673687425032) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852466233) (lf 9003056033251550101540) (lf 7852466233) (lf 7852466233))) (node (node (lf 119307280507017) (lf 963877535526600768) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309039) (lf 900825483422728232) (lf 4228309039) (lf 4228309039)) (node (lf 1008925627905540248) (lf 828759097855115276) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3490079) (lf 7305793459875714990136) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 140753327947880) (lf 13355835527)) (node (lf 57728185999397) (lf 8264961079325340647440) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852041) (lf 8265105225299742343240) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990891) (lf 8560027923010472411158) (lf 1990891) (lf 1990891))) (node (node (lf 3154239495) (lf 783709902542848024) (lf 3154239495) (lf 3154239495)) (node (lf 64325255864357) (lf 7896071238244798824472) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854107422429315212) (lf 972885282054144068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 134153707094086) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 1008893184392585246) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655849) (lf 900806791724859422) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254295) (lf 140749300629512) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248936159) (lf 8560118003799113007142) (lf 17248936159) (lf 17248936159))) (node (node (lf 1269899) (lf 1008918473160097859) (lf 1269899) (lf 1269899)) (node (lf 175926223028280) (lf 7084369475098456277038) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827019) (lf 1099008060846669836) (lf 1827019) (lf 1827019)) (node (lf 3506477) (lf 9002983986652628320312) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 1062968272469295172) (lf 1204363)) (node (lf 855771350710796430) (lf 5829873768000938803216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630403) (lf 8265105211006091182126) (lf 1630403) (lf 1630403)) (node (lf 123160135041180) (lf 792724803412082702) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 110511187370119) (lf 3424633) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142328850567594852390) (lf 7379400274593406222360) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128106595131529) (lf 10403086356) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 134151425392676) (lf 16443547813) (lf 16443547813))) (node (node (lf 1224988445433233416) (lf 1008913529116033048) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 6936804533563976614036) (lf 8264852999531353325596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448785) (lf 792714907404632072) (lf 5436448785) (lf 5436448785)) (node (lf 958565) (lf 16510713974) (lf 958565) (lf 958565))) (node (node (lf 118208171532435) (lf 900818892459933748) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532897432) (lf 7527091324072197799966) (lf 105565532897432) (lf 105565532897432)) (node (lf 9076798002144061571270) (lf 7969930263337716285448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3547567) (lf 140749837828152) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 8781695123058330501190) (lf 4630814725)) (node (lf 3557072901) (lf 711647911599128592) (lf 3557072901) (lf 3557072901)) (node (lf 1026932878448541828) (lf 1008905279020630068) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12986944728738600517712) (lf 11812372500) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476787339) (lf 734172510832263184) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 810731499300388888) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1053954476615417994) (lf 13959913552) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911015) (lf 14496956504) (lf 16040911015) (lf 16040911015))) (node (node (lf 936845489248256140) (lf 918820090991370268) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 135802102669491) (lf 6715425576528734748700) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085524113) (lf 127552476479496) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781943) (lf 1044931881579905060) (lf 16577781943) (lf 16577781943))) (node (node (lf 48932092846103) (lf 963870381587324982) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466539) (lf 1008893184392724510) (lf 1466539) (lf 1466539)) (node (lf 6510288981) (lf 1062931984826941452) (lf 6510288981) (lf 6510288981)) (node (lf 3424537) (lf 1098997068146311256) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3539285) (lf 1153055658985029712) (lf 4764803079)) (node (lf 819750800901554310) (lf 8264925050528321617936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874311) (lf 7896107289032050409536) (lf 57729796874311) (lf 57729796874311)) (node (lf 1153045214564909264) (lf 90170020102166) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 112710479093893) (lf 79170474893328) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 7379508360984463310872) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301381) (lf 828753601303609382) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 108864805060676) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371656237074) (lf 878301993499017246) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9076626847213796245654) (lf 7527172387765978988572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972254741) (lf 8560036922513145774088) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693418338862694456) (lf 140753327390756) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 119309428007061) (lf 918844288233209928) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575599) (lf 1008911876090232872) (lf 12953575599) (lf 12953575599)) (node (lf 123159866572952) (lf 7969822179145682452492) (lf 123159866572952) (lf 123159866572952)) (node (lf 3260709) (lf 7674737348549831868472) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 140753462198382) (lf 7305658333200028598407)) (node (lf 10920940896786378424328) (lf 7896071233846752313360) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 99135164195684672269221896) (lf 1008923970718318676) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990819) (lf 1107982275423682582) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365063) (lf 819738699561877528) (lf 87420906365063) (lf 87420906365063)) (node (lf 11363716797751741530148) (lf 8265042148516679974936) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 7449747527) (lf 1044949473161969744) (lf 7449747527) (lf 7449747527)) (node (lf 16040911023) (lf 127557308317776) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650343447) (lf 13086916648) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543157) (lf 1008893184392364062) (lf 4362543157) (lf 4362543157)) (node (lf 103366625961301253300994070) (lf 8560117987306438590472) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753999085790) (lf 7969885243834116915238) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 1279072873654468620) (lf 123151745450051) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 141300197744817) (lf 7896026214343152943150) (lf 141300197744817) (lf 141300197744817)) (node (lf 1663131) (lf 90169483231246) (lf 1663131) (lf 1663131)) (node (lf 3506479) (lf 9076843020541638803512) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 9076897063737167347768) (lf 155653)) (node (lf 990895282651873428) (lf 5829855753602429288464) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 869299194305118384) (lf 7896071250339426730030) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 794717) (lf 108861181181966) (lf 794717) (lf 794717))) (node (node (lf 22541666230281) (lf 3539297) (lf 22541666230281) (lf 22541666230281)) (node (lf 15771984011) (lf 918813494458548240) (lf 15771984011) (lf 15771984011)) (node (lf 119311039013063) (lf 828747552714588168) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852564549) (lf 8560226081394077073430) (lf 7852564549) (lf 7852564549))) (node (node (lf 6420178585566483398790) (lf 900827138058944536) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 99517816152213) (lf 1008889885857841176) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449665551) (lf 1099005862830047336) (lf 7449665551) (lf 7449665551)) (node (lf 202317522337872) (lf 17181573200) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 84023517546404981246148614) (lf 864786790463569966) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543145) (lf 783713202218582046) (lf 4362543145) (lf 4362543145)) (node (lf 135804250415315) (lf 7969876220142187741192) (lf 135804250415315) (lf 135804250415315)) (node (lf 17248821441) (lf 9076843010646034153510) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 140753327652932) (lf 7158066364012550996100)) (node (lf 1335331) (lf 7379400270195359711248) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904130) (lf 7527136372163099492404) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 778327) (lf 1098975075632054286) (lf 778327) (lf 778327))) (node (node (lf 684626317392527492) (lf 3375485) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318524510351) (lf 711652306692849688) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262142083443769540) (lf 10403102742) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 108862791794726) (lf 7047274535) (lf 7047274535))) (node (node (lf 97316511015053) (lf 85766403588124) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857885867424645268) (lf 85767544438812) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 663569) (lf 7674521149379438624776) (lf 663569) (lf 663569)) (node (lf 16443654372) (lf 17181868148) (lf 16443654372) (lf 16443654372))) (node (node (lf 7895918115861830975622) (lf 963869287243235380) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417835) (lf 864777995511398430) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 1062968268442763272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326217) (lf 936857585956028486) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 8560262142076933308496) (lf 10000375941)) (node (lf 1026919682161262724) (lf 819734300642836496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035945575462789314) (lf 7896071254737473241142) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123710025179345) (lf 134150351650836) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1946263563) (lf 783715955024183312) (lf 1946263563) (lf 1946263563)) (node (lf 8781505959233624260750) (lf 963853888912687128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 16375832692) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 860263) (lf 16510222454) (lf 860263) (lf 860263))) (node (node (lf 12013707411) (lf 107212853379100) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 7896017197248293535772) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728595) (lf 6125057697579801018376) (lf 1728595) (lf 1728595)) (node (lf 7986913369) (lf 1062950678135504932) (lf 7986913369) (lf 7986913369))) (node (node (lf 10330428896601853558792) (lf 900825483422752832) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559197) (lf 864790088797028392) (lf 12953559197) (lf 12953559197)) (node (lf 5973286937) (lf 127552744914956) (lf 5973286937) (lf 5973286937)) (node (lf 3473693) (lf 1108013063494090856) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 1153049062452035672) (lf 4765048839)) (node (lf 31338833174565) (lf 7896017190651223769104) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852101) (lf 963875879145603136) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990885) (lf 114359276273686) (lf 1990885) (lf 1990885))) (node (node (lf 918820095354028164) (lf 1008913528579162128) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8929043885775664726162) (lf 7084369463003828371480) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306960629957) (lf 101166882185272) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 134153572876356) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516339626131) (lf 918823944785068062) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813353) (lf 7896125283639350624284) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762089264516544363790356) (lf 882802293115224072) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3113076) (lf 1044931881714122790) (lf 3113076) (lf 3113076))) (node (node (lf 972878684850667656) (lf 1008916274136809507) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564855) (lf 117653516222504) (lf 1564855) (lf 1564855)) (node (lf 680011) (lf 8560262104693537964044) (lf 680011) (lf 680011)) (node (lf 3260711) (lf 7969930289725995352120) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1062958376864497732) (lf 1204357)) (node (lf 10551816850382935736334) (lf 6715299469142098378768) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1153027620231119024) (lf 7896107279136445759534) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241820701) (lf 130851414065166) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760533807327459983364) (lf 3375473) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 20133003300) (lf 1008885487811330064) (lf 20133003300) (lf 20133003300)) (node (lf 119310502125705) (lf 1071941932593037320) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 101166076067876) (lf 16443580645) (lf 16443580645))) (node (node (lf 783713206245908614) (lf 89620398899224) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702859493557) (lf 6641539521041959993372) (lf 134702859493557) (lf 134702859493557)) (node (lf 12322920488879407054862) (lf 1062926487000285192) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443662515) (lf 135254426697816) (lf 16443662515) (lf 16443662515))) (node (node (lf 87421443301511) (lf 963865983540813870) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974297) (lf 7084360459103108497438) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441649815) (lf 1153029265873731592) (lf 119311441649815) (lf 119311441649815)) (node (lf 3219847) (lf 936849889374634040) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 1153035867104346182) (lf 2483101701)) (node (lf 417827) (lf 8264843985735028801552) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 900818887158333492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 7969885230639977381902) (lf 1843423) (lf 1843423))) (node (node (lf 900803498022609030) (lf 3473789) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131403519221927) (lf 7084261376612771282968) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262142083443769480) (lf 11141341222) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6912794663) (lf 15839051814) (lf 6912794663) (lf 6912794663))) (node (node (lf 114910844559503) (lf 810733699330375708) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424767508503) (lf 6715398554930970476572) (lf 65424767508503) (lf 65424767508503)) (node (lf 5436448785) (lf 91268592222216) (lf 5436448785) (lf 5436448785)) (node (lf 16443539636) (lf 7969741127546529169444) (lf 16443539636) (lf 16443539636))) (node (node (lf 7896026205551422750854) (lf 864791194952532022) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 900806792530427934) (lf 1564861) (lf 1564861)) (node (lf 5973401685) (lf 9003056017858387312648) (lf 5973401685) (lf 5973401685)) (node (lf 3522833) (lf 1044949474571255888) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3440975) (lf 1153040265822011472) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 79170474672144) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 8265042165009354391606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141302345474265) (lf 7969885233938512265236) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 5167620109) (lf 864780748316999696) (lf 5167620109) (lf 5167620109)) (node (lf 105564995960976) (lf 7379481339386699038744) (lf 105564995960976) (lf 105564995960976)) (node (lf 12249052440094493409292) (lf 747687708499165220) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7047028777) (lf 114361557975096) (lf 7047028777) (lf 7047028777))) (node (node (lf 7748434236364146507923) (lf 1008892084880957468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 7896026204447548293148) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309182611) (lf 8560027915313891016712) (lf 16309182611) (lf 16309182611)) (node (lf 7986683961) (lf 7969885242734605287460) (lf 7986683961) (lf 7986683961))) (node (node (lf 101715094462613) (lf 105558753960000) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592311) (lf 864791188308672552) (lf 4362592311) (lf 4362592311)) (node (lf 119311441666201) (lf 792723703766220812) (lf 119311441666201) (lf 119311441666201)) (node (lf 3408159) (lf 17181802672) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 1153055659521900632) (lf 13355786375)) (node (lf 57728185999399) (lf 7527091316375616405520) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166948361) (lf 7896125307828606435400) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990887) (lf 134150485868566) (lf 1990887) (lf 1990887))) (node (node (lf 2080514063) (lf 711652308504789016) (lf 2080514063) (lf 2080514063)) (node (lf 29140480991253) (lf 7379562404179991855128) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117504253868195217548) (lf 972878684984377400) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307833233612) (lf 118760544075846) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 99516339626117) (lf 963857187447791646) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558553) (lf 783713199668396062) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761367) (lf 1044931879700856840) (lf 1761367) (lf 1761367)) (node (lf 17249001711) (lf 1107982276497424422) (lf 17249001711) (lf 17249001711))) (node (node (lf 1286299) (lf 112163272949836) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 7379508373079091216430) (lf 1581121) (lf 1581121)) (node (lf 1810635) (lf 1062977064804352012) (lf 1810635) (lf 1810635)) (node (lf 3375405) (lf 9076734934150581715000) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 8560226106682844512324) (lf 1204359)) (node (lf 86441664369572064459407374) (lf 684626313834856464) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 614467) (lf 8265060175009817395246) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 792723703900438542) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605869320014209028) (lf 3506545) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1433647) (lf 6420169582758764707864) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 738675560569667598) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 127554355527716) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898509) (lf 963877532842246168) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915996881045) (lf 7526983236581629083676) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448841) (lf 6789041405042750504968) (lf 5436448841) (lf 5436448841)) (node (lf 1108019665060905138) (lf 135255500439656) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118207768879239) (lf 864790095440904244) (lf 118207768879239) (lf 118207768879239)) (node (lf 105565532897460) (lf 7896017198347805163550) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116164759) (lf 1062958372837965832) (lf 135804116164759) (lf 135804116164759)) (node (lf 3449251) (lf 1071957878195994680) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 9076770970644182138950) (lf 4630618117)) (node (lf 1466531) (lf 7084261372214724771856) (lf 1466531) (lf 1466531)) (node (lf 918844288368394372) (lf 7896125296833490157620) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1826975) (lf 140753327210510) (lf 1826975) (lf 1826975))) (node (node (lf 9597722763) (lf 89620667195420) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 7895918115857467949080) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772262603) (lf 13154607172) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 13154779204) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844559497) (lf 878307490923020316) (lf 114910844559497) (lf 114910844559497)) (node (lf 93696104730989123407855638) (lf 783712102706954268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556937) (lf 108860778528776) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880247) (lf 1153012775078117412) (lf 16577880247) (lf 16577880247))) (node (node (lf 48929945346069) (lf 900827140072210486) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564851) (lf 7896125284738862252062) (lf 1564851) (lf 1564851)) (node (lf 5973401673) (lf 78074720927756) (lf 5973401673) (lf 5973401673)) (node (lf 3211543) (lf 140751448440912) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 1153049061915164752) (lf 1006706695)) (node (lf 88859811120685952352403462) (lf 7379481334988652527632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 8265105215404137693238) (lf 57729259987013) (lf 57729259987013)) (node (lf 1013431976714764496) (lf 140753327259668) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 86321394720901) (lf 900827137522073616) (lf 86321394720901) (lf 86321394720901)) (node (lf 3691421747) (lf 8264925054926368129048) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871749) (lf 972867689868099620) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108541542600) (lf 134152767569976) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46732801155093) (lf 810734798842003486) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 864776895999770652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135158341) (lf 792724803009429512) (lf 64327135158341) (lf 64327135158341)) (node (lf 7047159865) (lf 9076843009546522525732) (lf 7047159865) (lf 7047159865))) (node (node (lf 119309428007063) (lf 1008911876090257472) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228309023) (lf 918839882200645672) (lf 4228309023) (lf 4228309023)) (node (lf 123159866687640) (lf 1044931879969292300) (lf 123159866687640) (lf 123159866687640)) (node (lf 3522847) (lf 7674728341350577111096) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 9076897090125446414440) (lf 11208417415)) (node (lf 57727112224777) (lf 7379562399781945344016) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 963882476215369804) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 8560036930209727168534) (lf 1925315) (lf 1925315))) (node (node (lf 3154370575) (lf 810737553325326360) (lf 3154370575) (lf 3154370575)) (node (lf 64325255864341) (lf 8265006119719660945432) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898083468) (lf 1044942876092203076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909419) (lf 135253218738246) (lf 909419) (lf 909419))) (node (node (lf 810733704834072708) (lf 95668450738216) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655833) (lf 918821190502776862) (lf 3825655833) (lf 3825655833)) (node (lf 47834326425623) (lf 7231952413996934955016) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248936127) (lf 1062950678269722662) (lf 17248936127) (lf 17248936127))) (node (node (lf 1286173) (lf 1008918479804039244) (lf 1286173) (lf 1286173)) (node (lf 21475369022) (lf 7379517380278345973806) (lf 21475369022) (lf 21475369022)) (node (lf 1826971) (lf 140753327194124) (lf 1826971) (lf 1826971)) (node (lf 3359023) (lf 9076770962947600744504) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 9002983993249698086980) (lf 1335435)) (node (lf 999886538786652302) (lf 702640709391581200) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1663171) (lf 7084369478396991160372) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 828759097989333006) (lf 1826911) (lf 1826911))) (node (node (lf 84122371432581) (lf 3449251) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142328842320922066958) (lf 7526974227183351070744) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107668971721) (lf 738675560972320788) (lf 128107668971721) (lf 128107668971721)) (node (lf 15369543845) (lf 135250937036836) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225023080250851340) (lf 734173611149213724) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002857885867424759972) (lf 810733698323644444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 663625) (lf 8559955857719852957704) (lf 663625) (lf 663625)) (node (lf 958549) (lf 2097388) (lf 958549) (lf 958549))) (node (node (lf 100615985488007) (lf 918833285130903604) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532881048) (lf 819741999237611550) (lf 105565532881048) (lf 105565532881048)) (node (lf 8191327264458147414166) (lf 8560226073697495678984) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3383707) (lf 891820490170613828) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 9003056051943247773766) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 7895918111459421437968) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 8265105214304626065460) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348696) (lf 101165002326036) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624270987) (lf 702640711203520528) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 819738698689347608) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 14496235547) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 15570698344) (lf 16577781959) (lf 16577781959))) (node (node (lf 936845489248256136) (lf 918841536836894748) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015777091751) (lf 7084360458003596869660) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159329734856) (lf 15838806024) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577650871) (lf 129754184581156) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 1008906383028650038) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466523) (lf 8265105202209998159902) (lf 1466523) (lf 1466523)) (node (lf 5973385289) (lf 90169349013516) (lf 5973385289) (lf 5973385289)) (node (lf 3490073) (lf 1108004267401068632) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543626759) (lf 3359063) (lf 1062977069904625752) (lf 1543626759)) (node (lf 1035927981531652258) (lf 7084360451406527102992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453641) (lf 8265042170506912530496) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153045214430691536) (lf 91269531746326) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 702640716170477700) (lf 107212048072720) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16308936883) (lf 7527082313574408159256) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323589) (lf 882796796832153638) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 114362363281476) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840614172431630340) (lf 864777994370547742) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 900805693018800156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327403610133) (lf 1062940780651659272) (lf 64327403610133) (lf 64327403610133)) (node (lf 13872483031964266987576) (lf 828759099599945766) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 119309428007049) (lf 109956800512067) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575583) (lf 109956800512040) (lf 12953575583) (lf 12953575583)) (node (lf 778333) (lf 8560117989505461846028) (lf 778333) (lf 778333)) (node (lf 3309861) (lf 7969885253729721565240) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3440993) (lf 140753864851572) (lf 1122313)) (node (lf 1400875) (lf 8265006115321614434320) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 10402988040) (lf 114912455614661) (lf 114912455614661)) (node (lf 8929278100447367282850) (lf 1062950677195980822) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96216999387271) (lf 864780748853870616) (lf 96216999387271) (lf 96216999387271)) (node (lf 11363716797751741530132) (lf 918817892505059352) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5436399631) (lf 129756331376667) (lf 5436399631) (lf 5436399631)) (node (lf 131407344877742) (lf 15839395920) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836387863) (lf 123156241842216) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638497305) (lf 6641611579735509680158) (lf 31339638497305) (lf 31339638497305)) (node (lf 103367511432038939215151126) (lf 1062950676256456712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753999085758) (lf 8560226090190170095654) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 103914386137229) (lf 123158389325908) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557171377) (lf 8264961095818015064110) (lf 106115557171377) (lf 106115557171377)) (node (lf 999920077649821850) (lf 91268994875406) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3391797) (lf 1153049060304551992) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 7674737355146901635140) (lf 77978150488493595035746308)) (node (lf 990895282651873420) (lf 684626310882066448) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9445602264933595545776) (lf 8265006131814288850990) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6510321693) (lf 114358739402766) (lf 6510321693) (lf 6510321693))) (node (node (lf 40133852274697) (lf 3309923) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053937981793255562) (lf 7896125277042280857616) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 128107132035271) (lf 936833943771676680) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 1062977065475440662) (lf 7852564517) (lf 7852564517))) (node (node (lf 711647915559436422) (lf 918823944382414872) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322573461) (lf 8265105198911463276568) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879407054918) (lf 1108013062084804712) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 24696914000) (lf 127557845188696) (lf 24696914000) (lf 24696914000))) (node (node (lf 87421443301523) (lf 918829986596020270) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543129) (lf 7895990176750040891422) (lf 4362543129) (lf 4362543129)) (node (lf 119311441748119) (lf 8560172030501967134728) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248813248) (lf 1153049059096592422) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1089541) (lf 3260741) (lf 7969930297422576746566) (lf 1089541)) (node (lf 303139) (lf 7526974222785304559632) (lf 303139) (lf 303139)) (node (lf 97926090784102505085681668) (lf 864790090139303988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376054815) (lf 140749300678670) (lf 6376054815) (lf 6376054815))) (node (node (lf 7379382255801213173892) (lf 3391869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131403519221931) (lf 6420178589958019465240) (lf 131403519221931) (lf 131403519221931)) (node (lf 7969930299079227113608) (lf 738675561106538518) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 114360350015526) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697059469) (lf 107212853018652) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 963856087935942684) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 7969669054559328321544) (lf 5436448841) (lf 5436448841)) (node (lf 134706416615604) (lf 17181884534) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7896026205551489900690) (lf 963869282075697204) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 417819) (lf 7896071241543333707806) (lf 417819) (lf 417819)) (node (lf 1777753) (lf 1153040260990173192) (lf 1777753) (lf 1777753)) (node (lf 3375377) (lf 972886382975057990) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074117765) (lf 3539277) (lf 1062968273274601552) (lf 11074117765)) (node (lf 1026919682161262724) (lf 864770297587630096) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 963880284776317062) (lf 8265006136212335362102) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 141302345490649) (lf 135249863294996) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1946296333) (lf 810737552788455440) (lf 1946296333) (lf 1946296333)) (node (lf 106114751783057) (lf 1008889885857480728) (lf 106114751783057) (lf 106114751783057)) (node (lf 12248998395249496195084) (lf 16509747227) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 860233) (lf 2097328) (lf 860233) (lf 860233))) (node (node (lf 14161191059) (lf 963859940924637212) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 8264952078723155656732) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839167571) (lf 792723703497785352) (lf 5839167571) (lf 5839167571)) (node (lf 7986913337) (lf 9002839860469435924516) (lf 7986913337) (lf 7986913337))) (node (node (lf 10330573028832560988180) (lf 900827140743299136) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12685058205) (lf 98961684070440) (lf 12685058205) (lf 12685058205)) (node (lf 103971162662587912732344344) (lf 15838838796) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3490077) (lf 140753059053672) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3211609) (lf 1099008065946943576) (lf 9597689991)) (node (lf 22542605918217) (lf 8264952072126085890064) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 1008911876090396736) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876163) (lf 118757322850326) (lf 1876163) (lf 1876163))) (node (node (lf 918820095555379332) (lf 734172511369134104) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1482805) (lf 7379517368183718068248) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 127555161251944) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071986469458493610) (lf 135253084520516) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 86321931657349) (lf 918821190502998046) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813337) (lf 963856087936303132) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726248130400632852) (lf 891809492369981448) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 25502318684) (lf 129754184597542) (lf 25502318684) (lf 25502318684))) (node (node (lf 972878684850651272) (lf 1008916274136809539) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819226783) (lf 123151745450024) (lf 12819226783) (lf 12819226783)) (node (lf 12765570287955020955674) (lf 1062968268711198732) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3309863) (lf 8560226100085774745656) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 9002902928456405270596) (lf 1335429)) (node (lf 10551960965571011592206) (lf 7084234350616960499728) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620096901296) (lf 8265042160611307880494) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 761933) (lf 134149948997646) (lf 761933) (lf 761933))) (node (node (lf 79791760605864921497911300) (lf 3408241) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 20133003276) (lf 8265105194513416765456) (lf 20133003276) (lf 20133003276)) (node (lf 128106595147913) (lf 1098963530357309448) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 108862657576996) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206178758790) (lf 83568521404440) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 6715326497336932417564) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920488879407022094) (lf 78074452492296) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16577880275) (lf 17181638744) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985504407) (lf 1008901984982138926) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719513) (lf 7379508364282998194206) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804250415255) (lf 7674737322161552801800) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260675) (lf 972878686393663544) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 8560262136579375169606) (lf 4630585349)) (node (lf 1351843) (lf 6420178585559972954128) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 7896107282434980642868) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321375) (lf 7969930266636251168782) (lf 15101321375) (lf 15101321375))) (node (node (lf 900803498022609028) (lf 3506557) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 105015240155279) (lf 7379409281792660979736) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262142083443753096) (lf 1441947) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 134151559610406) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316510998665) (lf 819744752848519196) (lf 97316510998665) (lf 97316510998665)) (node (lf 30239992635415) (lf 7084333436405832597532) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510223433) (lf 11812274184) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 8560036937906308562980) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 864791188510081078) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 7896107270340352737310) (lf 1548467) (lf 1548467)) (node (lf 48934106603545) (lf 9076842994153359736840) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195157) (lf 129756332163152) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 1062977069367754832) (lf 13221798021)) (node (lf 88859811120685952419553314) (lf 1008885487810969616) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1646665) (lf 7896125297933001785398) (lf 1646665) (lf 1646665)) (node (lf 141302345474257) (lf 9002983966861419020308) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 86321394720907) (lf 864770297789153296) (lf 86321394720907) (lf 86321394720907)) (node (lf 105564995960976) (lf 7527055291976643887128) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912724082885) (lf 828752501791981604) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108541542600) (lf 118759604551736) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1220629) (lf 1008913529384468508) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 8264961085922410414108) (lf 105015642742935) (lf 105015642742935)) (node (lf 1089988771729391762) (lf 1062939681140015112) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852597337) (lf 8560262117887677497380) (lf 7852597337) (lf 7852597337))) (node (node (lf 119307280507029) (lf 107215269298240) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592303) (lf 900819985864507432) (lf 4362592303) (lf 4362592303)) (node (lf 123709622395033) (lf 1062939681408450572) (lf 123709622395033) (lf 123709622395033)) (node (lf 3440927) (lf 1108019660563857524) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3440987) (lf 1153056759033544792) (lf 10134610055)) (node (lf 57727112241161) (lf 819734302656217104) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 8265060189303468556360) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892547) (lf 135249997512726) (lf 1892547) (lf 1892547))) (node (node (lf 3154255887) (lf 878288798956634136) (lf 3154255887) (lf 3154255887)) (node (lf 64324987412517) (lf 7527136356769936703512) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707800064226900869260) (lf 1044936279022436408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906717900) (lf 127556637229126) (lf 15906717900) (lf 15906717900))) (node (node (lf 702645114753925252) (lf 963877533244899358) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362543159) (lf 810734797835272222) (lf 4362543159) (lf 4362543159)) (node (lf 65426915254343) (lf 129754184351752) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249001695) (lf 140749300875302) (lf 17249001695) (lf 17249001695))) (node (node (lf 1302683) (lf 963882476215304259) (lf 1302683) (lf 1302683)) (node (lf 175926223028280) (lf 7527082325669036064814) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810587) (lf 9003056020057410568204) (lf 1810587) (lf 1810587)) (node (lf 3391789) (lf 8560262128882793775160) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 9002947964452679057476) (lf 1335431)) (node (lf 105014031999119) (lf 7895891089861657165840) (lf 105014031999119) (lf 105014031999119)) (node (lf 680003) (lf 963865983540953134) (lf 680003) (lf 680003)) (node (lf 15101304989) (lf 6789140487533087719438) (lf 15101304989) (lf 15101304989))) (node (node (lf 84122371432583) (lf 3539313) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026049777679) (lf 6715317487938654404632) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906181) (lf 828747553117241358) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 15839035428) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361898505) (lf 1008895936929988632) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460757) (lf 711654508668895260) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223437) (lf 8559928836122088685576) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 17181769832) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 864790088998453300) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992472) (lf 8264952079822667284510) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804653068487) (lf 8781541966586139164680) (lf 135804653068487) (lf 135804653068487)) (node (lf 3482023) (lf 1098979475960266808) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3375433) (lf 1153040265150922822) (lf 2483200005)) (node (lf 1351717) (lf 7379409277394614468624) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 8265060178308352278580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 1153055654555844622) (lf 1843297) (lf 1843297))) (node (node (lf 11476770955) (lf 734170311808974864) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 8264852997332330070040) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980235) (lf 13288128539) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 13288996934) (lf 16577847527) (lf 16577847527))) (node (node (lf 792713258540826760) (lf 900805692213452828) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 101717107957927) (lf 7895990175650529263644) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912724066449) (lf 114358336749576) (lf 114912724066449) (lf 114912724066449)) (node (lf 135805995245751) (lf 828759099465728036) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 31337759301641) (lf 918834384642531382) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564843) (lf 8265060166213724373022) (lf 1564843) (lf 1564843)) (node (lf 5973401625) (lf 792711609138135052) (lf 5973401625) (lf 5973401625)) (node (lf 3277079) (lf 1044953872617767000) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 1099008065410072656) (lf 1543577607)) (node (lf 100617059360903) (lf 783705505637187600) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 7527172407557188288576) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153045214564942040) (lf 1153055654958497812) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112709673787525) (lf 918813493921603600) (lf 112709673787525) (lf 112709673787525)) (node (lf 3557187603) (lf 6715425574329711493144) (lf 3557187603) (lf 3557187603)) (node (lf 112713566560397) (lf 1044925283906158628) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638249672) (lf 135252279214136) (lf 15638249672) (lf 15638249672))) (node (node (lf 46732801187861) (lf 819744752982736926) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 7896071240443822080028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 46734814781461) (lf 6789149491433807593480) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693418338862825560) (lf 1153049058962374692) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 101715094446217) (lf 1008913531800387648) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228243487) (lf 105558753935400) (lf 4228243487) (lf 4228243487)) (node (lf 119311374549144) (lf 129754184384524) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178789) (lf 8560172056890246201400) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 1153055660595642472) (lf 13355901063)) (node (lf 57728185999369) (lf 7527136352371890192400) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745161) (lf 1008918473160163404) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925283) (lf 972874286602321942) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365067) (lf 810731500307120152) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987297813) (lf 900803493995544600) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747531) (lf 1044943975603830854) (lf 7449747531) (lf 7449747531)) (node (lf 909359) (lf 17181491270) (lf 909359) (lf 909359))) (node (node (lf 810733705035423876) (lf 105564055535656) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 35737953542185) (lf 86867056066590) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426780905495) (lf 7305739390291907379208) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577847519) (lf 9076626837863919976486) (lf 16577847519) (lf 16577847519))) (node (node (lf 10478164980977407000588) (lf 117653516222531) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 21475369016) (lf 7527091332868290822190) (lf 21475369016) (lf 21475369016)) (node (lf 1728715) (lf 81373390077966) (lf 1728715) (lf 1728715)) (node (lf 3408175) (lf 1062977067757142072) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 1062977068562448452) (lf 1597579)) (node (lf 999903581552459926) (lf 6641530507245635469328) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1728707) (lf 7527091336166825705524) (lf 1728707) (lf 1728707)) (node (lf 6510338135) (lf 936845489046421518) (lf 6510338135) (lf 6510338135))) (node (node (lf 110510650499205) (lf 3539321) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142328850567594852366) (lf 702645110390882328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311039013001) (lf 747682760227078164) (lf 119311039013001) (lf 119311039013001)) (node (lf 9003074085041038983332) (lf 17181212708) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1225023080250851336) (lf 711654507528044572) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9002857885867424759956) (lf 864776894657396764) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436416017) (lf 9002677715489687502856) (lf 5436416017) (lf 5436416017)) (node (lf 958517) (lf 135255903092846) (lf 958517) (lf 958517))) (node (node (lf 118208171532423) (lf 98966985932852) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 8264961087021922041886) (lf 516147) (lf 516147)) (node (lf 9076798002144061571222) (lf 1062963870396186632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178761) (lf 936856486444400708) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 1153049061244076102) (lf 10000343173)) (node (lf 98967120789636) (lf 8264852992934283558928) (lf 98967120789636) (lf 98967120789636)) (node (lf 5839069255) (lf 7379562420672666271798) (lf 5839069255) (lf 5839069255)) (node (lf 1585320401457348688) (lf 118757188632596) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624500363) (lf 734173610343907344) (lf 13624500363) (lf 13624500363)) (node (lf 8781442908838841073806) (lf 864774695634141208) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388921925) (lf 14496784472) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781927) (lf 1933488) (lf 16577781927) (lf 16577781927))) (node (node (lf 936845489248239752) (lf 85767544397852) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015777091735) (lf 7379508363183486566428) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912656949392) (lf 134149546344456) (lf 114912656949392) (lf 114912656949392)) (node (lf 135805189939383) (lf 1098975077108449316) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 48929945329673) (lf 1008906378532118582) (lf 48929945329673) (lf 48929945329673)) (node (lf 1400987) (lf 864786790262095912) (lf 1400987) (lf 1400987)) (node (lf 48933972287513) (lf 11812306956) (lf 48933972287513) (lf 48933972287513)) (node (lf 3375389) (lf 129757942775912) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3408215) (lf 8781695132953935151192) (lf 2617368583)) (node (lf 1035923583015338118) (lf 7379508356586416799760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 918839882737614912) (lf 57730333745223) (lf 57730333745223)) (node (lf 106994141370981130044981282) (lf 11812388886) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7526974222789667537028) (lf 963849490866397200) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 810731501447970840) (lf 12282388627) (lf 12282388627)) (node (lf 114912724033677) (lf 891803996086911014) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 118760409858116) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840616371656237060) (lf 878307491057238046) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653868811560468630) (lf 7896107269240841109532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327672045637) (lf 9002758780282980319240) (lf 64327672045637) (lf 64327672045637)) (node (lf 1693418338057388088) (lf 882802295128490022) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 828746454143238280) (lf 109964249694280) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581247) (lf 963880277192015912) (lf 1581247) (lf 1581247)) (node (lf 761939) (lf 1062950676524892172) (lf 761939) (lf 761939)) (node (lf 3326245) (lf 8560181064089500958776) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271623) (lf 3473761) (lf 1153056760912593012) (lf 13745036271623)) (node (lf 385067) (lf 900799095949033488) (lf 385067) (lf 385067)) (node (lf 119310502125765) (lf 738675560167014408) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876069) (lf 7674728322658879438870) (lf 1876069) (lf 1876069))) (node (node (lf 96217938927759) (lf 864774695835664408) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363716797751741415444) (lf 7896125281440327368728) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 7449747471) (lf 1044953867785797659) (lf 7449747471) (lf 7449747471)) (node (lf 7449944145) (lf 130855843250256) (lf 7449944145) (lf 7449944145))) (node (node (lf 47832447000599) (lf 123151745310760) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639465) (lf 7084333437505344225310) (lf 3825639465) (lf 3825639465)) (node (lf 103367511405016791359471638) (lf 1153022668803866632) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140753998954686) (lf 8560262118987189125158) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 121506572181645) (lf 1008923975214694486) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197728441) (lf 7379562416274619760686) (lf 141300197728441) (lf 141300197728441)) (node (lf 1810525) (lf 11812323342) (lf 1810525) (lf 1810525)) (node (lf 3424565) (lf 1071986466035187768) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 1106053) (lf 3359035) (lf 7969885260326791331908) (lf 1106053)) (node (lf 8117414155484147122316) (lf 6420151563962208682000) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 7527172397661583638574) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6241820749) (lf 118756785979406) (lf 6241820749) (lf 6241820749))) (node (node (lf 40134926016521) (lf 3342691) (lf 40134926016521) (lf 40134926016521)) (node (lf 2885984269) (lf 8265060158517142978576) (lf 2885984269) (lf 2885984269)) (node (lf 114912455614601) (lf 972862740790706184) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 91270471270436) (lf 6778560549) (lf 6778560549))) (node (node (lf 783705509597364358) (lf 918817891968114712) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447589) (lf 711654505716105244) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322848423588385046542) (lf 76974940848136) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16577896691) (lf 15839461464) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834835) (lf 95663149309998) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825541145) (lf 8264925058224903012382) (lf 3825541145) (lf 3825541145)) (node (lf 122610110881943) (lf 1062957273326321672) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162371) (lf 140753327407142) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3293509) (lf 8560226107782356140102) (lf 872488965)) (node (lf 319523) (lf 702640712344371216) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 7896071253637961613364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778271) (lf 8560117990604973473806) (lf 778271) (lf 778271))) (node (node (lf 900799099506311300) (lf 3416479) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015240155303) (lf 6641539518842936737816) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560226109437932765320) (lf 1044920335768289302) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798663) (lf 118758396592166) (lf 7986798663) (lf 7986798663))) (node (node (lf 97316511015049) (lf 783715955829489692) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638441930791) (lf 1008892084880736284) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510223437) (lf 8559964864919107715080) (lf 6510223437) (lf 6510223437)) (node (lf 16443654324) (lf 792724804888477732) (lf 16443654324) (lf 16443654324))) (node (node (lf 7896026202252887867526) (lf 1008905279020490804) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 352283) (lf 8265006123018195828766) (lf 352283) (lf 352283)) (node (lf 53332287348821) (lf 1062977064535916552) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408145) (lf 1044943977013116998) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 9002983999846767853648) (lf 13221601413)) (node (lf 1368103) (lf 900799095143464976) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 7527172402059630149686) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141302345490641) (lf 17181081620) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 42333143965709) (lf 810727102260609040) (lf 42333143965709) (lf 42333143965709)) (node (lf 12886352046) (lf 6715398552731947221016) (lf 12886352046) (lf 12886352046)) (node (lf 12249052440094493458444) (lf 16510050422) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 860201) (lf 107764488110136) (lf 860201) (lf 860201))) (node (node (lf 12013723795) (lf 963856087936163868) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 7084369465202851627036) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309215443) (lf 6789140484234552836104) (lf 16309215443) (lf 16309215443)) (node (lf 7986815065) (lf 1153022670682914852) (lf 7986815065) (lf 7986815065))) (node (node (lf 10330573028832560971784) (lf 918839882200670272) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105565801316508) (lf 963869282075574312) (lf 105565801316508) (lf 105565801316508)) (node (lf 123709622509769) (lf 135249326424076) (lf 123709622509769) (lf 123709622509769)) (node (lf 3522845) (lf 130857722839150) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 140753327816792) (lf 10134560903)) (node (lf 57727112241189) (lf 7084369458605781860368) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 8265105220901695832128) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876131) (lf 127553416003606) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 702645109250031640) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 7527091320773662916632) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886822541) (lf 882806692436803640) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833233612) (lf 17181474884) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 99516339658901) (lf 86867056287774) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655861) (lf 1008892084881096732) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726246480931749908) (lf 936845488643768328) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3113052) (lf 1071953479478394918) (lf 3113052) (lf 3113052))) (node (node (lf 237595) (lf 1008916280780783688) (lf 237595) (lf 237595)) (node (lf 1564847) (lf 1008923970718318632) (lf 1564847) (lf 1564847)) (node (lf 1827037) (lf 9002983962463372509196) (lf 1827037) (lf 1827037)) (node (lf 3326247) (lf 1062963873617412152) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1153030369411907652) (lf 1597573)) (node (lf 10551960982613777399830) (lf 7379382255796850196496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 918829987132964910) (lf 565315) (lf 565315)) (node (lf 6241755165) (lf 135249460641806) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605869319544422404) (lf 3457393) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 164929563033612) (lf 5829873772398985314328) (lf 164929563033612) (lf 164929563033612)) (node (lf 119311039013061) (lf 828747552983023628) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241445) (lf 114360215797796) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187857) (lf 107212584943640) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 7084261378811794538524) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920488879004368910) (lf 6051171642093026263048) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577880243) (lf 15839592552) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171548823) (lf 1008901980485607470) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703129) (lf 7527082316872943042590) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116164807) (lf 7969885227341442498568) (lf 135804116164807) (lf 135804116164807)) (node (lf 3350935) (lf 1044936280431722552) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 1062968272603512902) (lf 1409392645)) (node (lf 1368227) (lf 6641539514444890226704) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 8265042163909842763828) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827031) (lf 8781587005880947834894) (lf 1827031) (lf 1827031))) (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 131403519221903) (lf 7526983234382605828120) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663051) (lf 12349300792) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 135251071254566) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697043081) (lf 819740898585133084) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633159703) (lf 7379481341585722294300) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436416017) (lf 101164197019656) (lf 5436416017) (lf 5436416017)) (node (lf 7986667575) (lf 1062940782530707492) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 878307492667850806) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548459) (lf 8265042151815214858270) (lf 1548459) (lf 1548459)) (node (lf 53332287348809) (lf 1153049057083326472) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277077) (lf 1098992670099800144) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7231862348606289805445) (lf 3490127) (lf 9003056057440805912656) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 6641611572038928285712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 8265060179407863906358) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345441489) (lf 1062977065341222932) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 112709673787531) (lf 878307490117713936) (lf 112709673787531) (lf 112709673787531)) (node (lf 12886352016) (lf 783709903683698712) (lf 12886352016) (lf 12886352016)) (node (lf 130306155323595) (lf 882795697320525860) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638249700) (lf 127555697705016) (lf 15638249700) (lf 15638249700))) (node (node (lf 29139004497941) (lf 89620801191966) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322663) (lf 7379562406379015110684) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327403610195) (lf 9002749773083725561864) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852597305) (lf 1062977066414964772) (lf 7852597305) (lf 7852597305))) (node (node (lf 101715094462601) (lf 963875879145463872) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592287) (lf 1008906378532012072) (lf 4362592287) (lf 4362592287)) (node (lf 123159866687688) (lf 792724803277864972) (lf 123159866687688) (lf 123159866687688)) (node (lf 3473695) (lf 140753864360052) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 1099008067020685416) (lf 11208351879)) (node (lf 31338833158153) (lf 7896026197850478526480) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333810761) (lf 1008916274136907848) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892515) (lf 17181098006) (lf 1892515) (lf 1892515))) (node (node (lf 3154239499) (lf 783715955561054232) (lf 3154239499) (lf 3154239499)) (node (lf 31339638464533) (lf 864774696976515096) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132620) (lf 1071957876786708536) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906668748) (lf 15839313990) (lf 15906668748) (lf 15906668748))) (node (node (lf 810733705035423890) (lf 1008895937332641822) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 31339772715033) (lf 864777994169024542) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106488855) (lf 1098975075229401096) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249001663) (lf 7674674288259443916838) (lf 17249001663) (lf 17249001663))) (node (node (lf 1269907) (lf 1008918477656555596) (lf 1269907) (lf 1269907)) (node (lf 175926223028280) (lf 8264952088618760306734) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827027) (lf 1153049057351761932) (lf 1827027) (lf 1827027)) (node (lf 3457325) (lf 1062968271663988792) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 8560262135479863541828) (lf 1597575)) (node (lf 122606218043535) (lf 8264825971336519286800) (lf 122606218043535) (lf 122606218043535)) (node (lf 1614019) (lf 1008901980485746734) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 8560027918612425900046) (lf 14832738461) (lf 14832738461))) (node (node (lf 110510650499207) (lf 3408249) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142112669538808283150) (lf 7084252369413516525592) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119310502109321) (lf 1044920335231418382) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 130852890460196) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361882121) (lf 1008889885857701912) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322458773) (lf 7895918118056491204636) (lf 134702322458773) (lf 134702322458773)) (node (lf 663629) (lf 81372987424776) (lf 663629) (lf 663629)) (node (lf 958579) (lf 16376496244) (lf 958579) (lf 958579))) (node (node (lf 100615985488019) (lf 878307492533633076) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717040857240) (lf 7084369466302363254814) (lf 101717040857240) (lf 101717040857240)) (node (lf 135804116066455) (lf 1153030365385375752) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 1107986675215024184) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3408201) (lf 1062977068696666182) (lf 4630683653)) (node (lf 3557105701) (lf 7526983229984559317008) (lf 3557105701) (lf 3557105701)) (node (lf 1026930679425286276) (lf 963869282075836468) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 12986944728738600517712) (lf 82473304375316) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624254603) (lf 684626312694005776) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 783709901133512728) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772246155) (lf 13288824902) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 13960085584) (lf 16040911047) (lf 16040911047))) (node (node (lf 936828446616682632) (lf 900827138327379996) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107957911) (lf 8264925057125391384604) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556881) (lf 118756383326216) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781975) (lf 972874287541846052) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945346057) (lf 100061195821110) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564827) (lf 963857187447930910) (lf 1564827) (lf 1564827)) (node (lf 53332287332425) (lf 81373255860236) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293463) (lf 129756869034072) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2617319431) (lf 3473749) (lf 140753327751248) (lf 2617319431)) (node (lf 127005875364007) (lf 7895990169053459496976) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 900825484228100160) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153045214564942032) (lf 1153056754470141972) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112710479126669) (lf 89619862028304) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282405043) (lf 7084360455804573614104) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871693) (lf 1071946881670430756) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638233288) (lf 17181376568) (lf 15638233288) (lf 15638233288))) (node (node (lf 83417800140907063963435012) (lf 819741998096760862) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925142) (lf 8265006121918684200988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327403610181) (lf 7969741112153366380552) (lf 64327403610181) (lf 64327403610181)) (node (lf 1693418338862825528) (lf 1099008062457282596) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119307280490633) (lf 918844280247222339) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575607) (lf 963875879145439272) (lf 12953575607) (lf 12953575607)) (node (lf 1008925627905540248) (lf 1098975075497836556) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195173) (lf 1062957276547547192) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 1153056760107286632) (lf 13356032135)) (node (lf 10920940896786378440712) (lf 864770298930003984) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 99135754527527676485877828) (lf 8265105227498765598796) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990851) (lf 129754184466454) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387275) (lf 819744752580083736) (lf 96216999387275) (lf 96216999387275)) (node (lf 11363446580124630417428) (lf 7896107267041817853976) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 5436432399) (lf 1098987168514752539) (lf 5436432399) (lf 5436432399)) (node (lf 16040943791) (lf 118761215164496) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 109955995164712) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 963857187447570462) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215151174) (lf 7674674271766769500168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577847487) (lf 1153022670817132582) (lf 16577847487) (lf 16577847487))) (node (node (lf 1279072873654468628) (lf 117660831105108) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115691389105) (lf 819750795330633774) (lf 106115691389105) (lf 106115691389105)) (node (lf 1728667) (lf 82472901722126) (lf 1728667) (lf 1728667)) (node (lf 3457327) (lf 9003056044246666379320) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1153049061109858372) (lf 1335443)) (node (lf 999903581552459918) (lf 6715317483540607893520) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 8264961099116549947444) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 1044931880103510030) (lf 794719) (lf 794719))) (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142328850567594819598) (lf 7895909108658213191704) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107132035209) (lf 828747553519894548) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944167) (lf 11812519974) (lf 7449944167) (lf 7449944167))) (node (node (lf 1225023080250834952) (lf 878288799225069596) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9002839869819446395028) (lf 900805692213231644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794705) (lf 82472499068936) (lf 794705) (lf 794705)) (node (lf 7852433461) (lf 17181818990) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782210711) (lf 98961684193332) (lf 118209782210711) (lf 118209782210711)) (node (lf 516139) (lf 7379562407478526738462) (lf 516139) (lf 516139)) (node (lf 9076770979996205891734) (lf 1153035862943596552) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211529) (lf 972885283463430212) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3440973) (lf 1099008064738984006) (lf 11074084997)) (node (lf 125356406513826) (lf 783705503087001616) (lf 125356406513826) (lf 125356406513826)) (node (lf 98531217821732469624815622) (lf 7527136373262611120182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457315920) (lf 127553281785876) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7453250302387237781643) (lf 711647910458277904) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 900803493189976088) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388872717) (lf 15570526312) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 15973351534) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 89620667334684) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 7527082315773431414812) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159329734800) (lf 135249057988616) (lf 123159329734800) (lf 123159329734800)) (node (lf 1112522164304265398) (lf 140749300858916) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48932092846101) (lf 1008913531129298998) (lf 48932092846101) (lf 48932092846101)) (node (lf 855787295240175770) (lf 963865983540641832) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 5973385241) (lf 114358605185036) (lf 5973385241) (lf 5973385241)) (node (lf 3391773) (lf 1071984266475061352) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 9003056061838852423768) (lf 2617434119)) (node (lf 1035927981061849222) (lf 7527082309176361648144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 7896125303430559924288) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892581) (lf 101165136543766) (lf 1892581) (lf 1892581))) (node (node (lf 918813498284261508) (lf 963877532305375248) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16308953267) (lf 7896017195049270280216) (lf 16308953267) (lf 16308953267)) (node (lf 130306960662733) (lf 972868789379727398) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 127556503011396) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321931657363) (lf 900806791725080606) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 8265042150715703230492) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 1153012773199069192) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693417238545760312) (lf 936845490657034278) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 972861642219094152) (lf 963880277192015939) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819292335) (lf 1008916274136809512) (lf 12819292335) (lf 12819292335)) (node (lf 761931) (lf 9002839847275296391180) (lf 761931) (lf 761931)) (node (lf 3162407) (lf 1062958376059191352) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541129293831) (lf 3490145) (lf 22541129293831) (lf 22541129293831)) (node (lf 11745452171) (lf 7896107262643771342864) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 747682759421771784) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 8560172038198548529174) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 900809545872900120) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740197) (lf 8265060162915189489688) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449698375) (lf 1044953871208480856) (lf 7449698375) (lf 7449698375)) (node (lf 24696963176) (lf 134154378182736) (lf 24696963176) (lf 24696963176))) (node (node (lf 47832447049751) (lf 123158389325864) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639449) (lf 7379481342685233922078) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038389123694614) (lf 7305793433487435923464) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753462083774) (lf 1062977066549182502) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 846763051944411276) (lf 1008923970718318659) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197728433) (lf 7527136368864564609070) (lf 141300197728433) (lf 141300197728433)) (node (lf 6510321749) (lf 101164599672846) (lf 6510321749) (lf 6510321749)) (node (lf 3522869) (lf 1099008063799459896) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p35093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44160418d2ca207436485388aa911f1e544475101871e423285fc35d1c170ee4161499981b2081247fc23104660efa3cdc4b50bf513fe70585370a66193c32386130a221e0c27f88ff0f3642fc4cc50ff8d8e1c0a87ec7430e823c1287dc2671d3543e603280a70012041287bc06d020943d61e590caa1df0de41fa881521d31e4445290d78c22434e38e8764a19f1e543d4811aa19b20543dfc8a70f7d42fe3cb8a69215f18441e58b1f86da43823e2d0c507dd1e5e0f386110ece22b43cb87c5215d26663cd88ff13322d241b683cb07de20643ca888f102e1e4c44c8511163e1b1c85f871b16b542fe3ab870313831cb44d8c6f10f0126664cc81eb0a2226c44e0821d043e039c85f817703d6433a85fca69217e29724d8c1eb0a220f141028203018213844d84ae58202087a4d8c38507ea205440c87910f2a1fb4452888f051a1d8c382827b0e9a0efc1808fee9333266457283cb06da0fbc40a8791114a1d9c3048af4933307ac84489b10402080c26880d9078a17ec4e089992187052410e49b183d6057c0b3816513311fee45387fa9333270410e821f031603fc01189b1133242fe1e590c8a113106c20e85fa9383434c1bc90c921d20f2c534479b91fe29cc4e0879a95ef16ac2a285649383039c075909f173d1e6e61e89c5138214443cd8b9f03da087410f806d01fe2bdc0a0802321122d3c0b581651842315c575839506ce16fc7664af795ee1d8c45287910f4e046c06080c504022d3a53fc5450af51e6e0f4862707a608443e4879b114629fc8738c2094ff1e9453f8cbd023603040628b4f078a081257bc71b18ad29fe451888b219923fe28888ff14e629fc5cf80eb15ee423c37887810e7631642d58c5695ef0b3c75c4a7f8a2207b410e821f2172067c0738aeb18b216d48478f070de213843c08dc10e6603148618b4e91ff144447f8a7f15ee42fc87a90d71e0e138410283c521a60de486490e921dd43d630887671e0e229427087911b82205406283f321df0f3c51a50d3a1a6297285fca7f0a2223fc87787510ea60de485f90d70c2243ce3b290e3a1361c1285fc1f3217e0f3c87183f2a1e31e544478704a1df144487183f4a1db09ec14650e390321e5444788150f222294866c7630e9a1c12857c0c503f12bde0f585f7197a43b48578caf219a0e2c5568a0f21c62bda857c74b0ea61d446638cbf215e330a871c62521a929fe28888ff21c617dc65e85b514fe43b48548baca1db1cec2cc87810b3a10648764a7f91a629fc39d85990f021674876c6b700ea111a871c38521c643a451a8a5d21d70f3c86450e987ea20543c888a521a6439e38e8762a1c70e1487182d7078a08141df80c104f60fd440a90e58f221fb414650e3a1ba435a870c3f121bf43143b350dd87ea205486dc791114a43663088766a1af288c8548b10a19b43341fa88150f222294869871d0eca176c3088b1121ab03ac84a50d3a1522e32866ca23146a297430883cf0e3a432e1f890c50ec923fe47f90cd03da087c07390b921962a64844c6112111432e0f6821f01ce08740cf838507ea205440c87910f2a1efc3d4811d219606f42da8b5d21a3079c30881f6a19707b410f90cb043923fe0f6821f01fe039c10e8197033e01b485c88ff2199432e75c8ecd055e432a47fc177219e240c47f8af70046423c06c86f1040a1e041e2834521822bd42d58ecca19f0e141fa8815102e20643c887930f2a22943dc87a9111e1d8c08d870501821d34100814d038943360f6821f01ce08740cf90b9141e29fc84783850b6a1bc476690cb868a1e02864c3790e3a0fbc863c763218b426440a50b7a16e1c12861c1eb138a270410e821f217201b40cb834501fe2bac01185b501b208141e287271842315c1bf871f1fe1423e380888b111a1e6c3c88847114a1d9c2ed908ea1830e141bc8ad8a17f2c445568b8d217b0f140b38202a177081410083c502e142c61248e9ea1470b4c19945438c221d9227fd0b121461bc437a878117fa1cb485681ed043a087c0bb806d020e02ec05c85fb0a86164c605862321762fcc1e5836d07e6204c3cd880110b621a4199857f05a20e9416984ff077e2fac2f283c50c222cba85dc1ed043a0d1485c8acb070a16d476650ada1522dfa851d0a317fa42b41f983f5079e0f2c1c28b7f17e62b2c85cc1ed031a0872857c7392169428e85880ed215e428c1e883d5187a2e7c0f6821d031a067c5758c590b6a0b3475c50b78d8e2f4285ac68b0d9942be1e690aea1671a5c21b47df913e1f7a858ca7314a60f3437a90af87e642b640c90a78f2a223c3804e0b8a6e14cc85383e907ce1dcc51a810914a603cc70550a7a14e0fa41f38773021242a45bf80ed1c171bd470550ab81d20b346fe50a981d6189c84a50a78f060fa41f38773173e2ff407586f51c1604260848011021520763cc881ca14b06440f147f791221fda851c6f504fa1c0414e888b0fe722c43f950a18282008a84fc1ed043d427638087672137223484cc8a71149425e0328104a12b07a41e783f30422424e409909191621f223e8c8810fa1423e2ef850aa11b0f04201508b8f2e1f12844c1e7018a07e408d90878f7e229c3d350858a3e187c31e50838ce219a40f6821d031e063439f420383d6080a840c1e90c420f3c107507f8dea1c0a320c4b309d118fe32085db0c7d) (ReplayFast.packedGroup 6 0xd6e35d806b08910d661ac83b306b547e601d8121239545f6112917ca3ef0f7488051f58b161122444c00b000e0682221c41908851ed644487b4864701c4223431f86460eb418f51f38c52194a42dc07710b547c60c786310b3947be2c48442a3db12448f5c68d0d9947a61f1877c9c7700ec051801101bd06a60d48e3b037a3b320d4c1bb038238f20d2c1a9002606928f3c22d008a08f2395c38707062b5a393c72b0cc61c9a377c01901a242ea376c6ef0cc21bb28f2c655093a195a8f1c5330c2613ca8f0c60d01921d9c8efc28d23bb22ac3f7c8910fdd476e13e829c848b1a6c12251d98a46423a8ebc29d114b229445387f4a3ab02cc06d51d38e0e1a5c392421f87620eac316821ea3a344cc6f1433f867e0ce619c83be84c30f841f28260a39f18546f1c62b0ca5377e1ef83529bb705040d14dd99bc637646ef8dda9bdb148c6f64fe9907a229c4244ded81da1bd47174de78d26444a6f1cded1bce1d3c6f14ded8ea61d446f64ddf8e9a377a7f1cfe3209e410c3a88fe49fc73fa4823874f1fc53fa63a9874d1fd147360a08170a39702cc06f51c991fe0efc38782e2a18707b486185faa38f1af413051c58f061962899c4170c2610e232dc3dd08110876899821c8cb3196c2f38658901f0ea440f880ea387105c34b8438840b07ac10251c18c5a194a8dfc0b301b93ebe05981049c073ebc7d54445888a380a834c3d90805400e35c86fa9fe7400c3a7874d1fe5400e801875320d146f62088063087d46ee16b83bea3731d143a18feca36f012c0b651b5845e1ae433d51b38fbe1e728d8c1490b0a15328d7c6b900d209728d6c71d0e3629823ebc7d7114322843cf482b9056227c3ce51ab8026006408251a98e3638328d3c561234b22a442ac89b10a93ec63a08ec29f5f3ebc3a08fb0a347105c24b8041086d46863a08ec0a33f1a44374519d892a1b328cdc6ad0d9d1c2e3858722a3330dcc1c28c3c8f0f00143ea889f0f0d465e1e683f0a32b22a444cc7590f271e4c44c51938c061d828c8c75f231f225c3c8c791114a1d828c6c40f084d462e44f882aa3133a2475d82671d3d461e03380a4940b28141c28a44a30b1ab43665183998e32f43a38cbea303103c33f8465084d45fe34887228e131c242fd517d85de1a0401a823aa2f705040b640e58c660fa43bf40e181c2002407250b987c242e28bcc62f0e761df28bbc1e907a605e4107517583d20f540798210a2cf0f341f951658c7a0fcc8a9c87f1102206a7e1c1ed0439132e3158fc2898b13142ef84caa13b183484e4fc38f060f743bf4f978c4a07a40bd820d081b15ec0bad1190f9905be0b7800b02e9102e116803f0d320c3c12140ad881a0eac20540ab815a001c0554f8d80ce02aa3c5c04b08651e26002878b0f113a8e36f84b89cb702dc26880de889701d422547b991361ee2225c4190b2e1aec2254e039f6a3e3c3a58fc2888b11147c687491f7511163a987471f2d042e1f3878081031a34218407f8d1e1b4203ec05500ae0164029805100fa380c7308eb51d460aa411791711dda01fc35e8ef30e923b241a0825880ff45c4776822f22da098476483510e923bca03ec10f00aa015c0298051083201f46518df71cb6397415486bf0216112c894863107c2087203ec11700ae014c028807d1d6e381475282a90d7e45c4894916d1df20d4476587491e0101f603f807d0102043c02b805300a2459422286bf22a645b48b3917722e245d470451678d7e45b48a982a922ce45d670387531bfd45b61179174a2a710648a9516588323a7c35f9164a2cf08bc35f82a91c1212148b3916ca2ef44a435f84190216067c22551758682097a8b3d16704bd45ce1f1877aa2e308bc359825ca2df1a2c367516d883212143588448a0a30b5c1aa5049809605c27f5d0491fc63f943a38feaa0934124821874b20a141263a98749209145ae00c81a2a2d305040d35167832a2afa222c051088a459c7534445883211128b3c05122ae3aa420c916908961aec8b3516980a2455c754859722cf1d1c7575165a2ae452c2258ebb0906165c75c87471d85458e23f9154a2c31a4c2718438a2bf136c29e47ad91421eb28aec69b009a10d2413c875104d456e45087d6a2b31c1c39f44458b16120c2225157890a4556358914aa2a7162c2418448a2a3050c1df47dd80920c5c0b8478f8f1e1f7205fc1f1017d0a9e15382a1077d219e4448866a29f02ec082514d883211128a5c419088d452635b86bf0575450620c9140a26f00640d547c9a26e1f228a3c507228b1e543e7514384c21ae435e8780a2831afc223513f8d7a097a89ec22f04c144ee0a081a0a27314cc3295137916221da89ac6710e4944ce0a383bea2631aec897c419089544b688e863ca257106435f844aa22f07ac88b5129845e1afc130512787861022892c6130a6613aa88ac1eb2229211e4588846a247056c41287af91121eba890c7070e451ffe30984ea8f331e643ff511f9142208a42dc6bf04bd2136458885a8f2b1e5442647ed914e1fb288ed09910f1446e42d88b1114544663c9885ea22f185c88ac3c30409219641188a110c9444e36c86e8a2231ff444d88a8a21f1abc366510da21a1d343a78ecca21b3b3c3a88f048daf3b3c782874b1e251b5636a865f0dad442e7698f090ea63c42884c37d046e3a2a883d08b1159)) (q (ReplayFast.packedGroup 6 0x3a3c27d92b31d2e12347464e979d2e13ec7474e97a5663a5c2458e8c9d2f3a447478e930e8e3a6c74e876b0dfa3a5a212c55908494bce1f183bea5e30ebc10252ef866e069a976c6b7225d4bae1f492e98c66427a973c61309d14b9619281a6a55700cc95552e38d0610a2970c3ab06b94b7e020868d08694b7603480a8a5b70f0c10152d987b6086296bc2d902954b5616e814aa217442c79a52d38c2e0802968c0330d424aac908d211087d4b3e319821aa59b17c432952cb80d242ea959cdf9258e4aca964c62d04354ace9598e8e9cb33a34748856f1cb14b1e035914ca58b12d405f50bf87be42fa961c4bf231936ee6fc81131b754b0640983f0a57f424410752b389f63a32955c4bf23014a963498434a5170334011526187c246e6316909ea28718541e28204a21b1854100510b9e7209ac79350bb85562b9635c825c800b1ebc00249998d7e1122458d0892515229e0f590ba884f103c213489b8db2467a448c22f2285221e886910a910b00ec959488180ca4aaa43fc06324c121d63a091b883ef079c0fb420b83d2082a108c1e9042121ce30b89988477089411d41f983ce07e20fac1e703e9108e2078422884b103c212442b881e10aa109c1e90425083e0f4820e841b07a41064253844e094a125c227049510fe208843e849f089c127424d844e0932438c3e515c9207e23492a4900b207c40247d3903e1f4a3e3c81f0f8d1eae40f87aa90172204405484f910221fa421c881109d204644088428f7722043dd47a390221e8a418c87510611ede43a87b6908322444204839912220e23f4c8910fd11ea644887a88ffb226c3fe4809914e20223c6c8a70f1920f6453883c90d322c443448019162200232ec8870cb921be442865c8bcb21cc2f2486d90da1792435c86f0bc921a643485e4901721c42f2480990d617921d4c80b07511e3640483a8800b1e3400252078d22481a95ec6710dd14aee35b8442a57318548e0521f80c6487a90cc45f24310c8e20c832284c308bc1304245845a09128d7c22f235d46c620e91b09d47106c75151758c4e45d28bec27122f91e2e20b878aa2c3105c8b04081882e02020a5c1ef02950a16118828484bb08bc12e425b845e096a25cc41b097107fe0f581fe840307ac100420783d6081a121c22d048508fe116823e848308b41204259845e0962219c417086510e620b84388893106422442e384660b8a2a6c41d0a9908f6116823c843707b410d422183da088210cc1ed043110d620b84348863105c218513f80e644fa93cc6bb24f145b6039916ca47708c491d524580de49128bcc3e322f144a603b9128a2bb105c8ae52b787720ed41aa4f8d824e3e3295ac18500454ace09680a2a56303d401152af860a0efa956c48122954aae09380a2a55301ac897480d8bca0ea44068870a40711a490152a7824e485a952c03724054a8e03592a18d6e452a1adc48b083216241ad523f8d2648fa406c88110194a7e1728170a53b01a491847e790221f9a94dc40107354a662f48598866b0cd41df44278066032421352978082125c8fd529581464a4e0048106a27f08bc1a8913ea5231e24416528f86860e62946c22f06861af412d425f845e097c12e8335054d1bbe30b86eea46308bc91851ef8d7647ba429c8a710a5480e207867f24050fb686683eca4fb104493e528b8e1217ec0a4854ca51301dc8955287828a17ea214c40f085109461138250a4771b7491d528586820e62941c1110119471e039822f06a2471a940c6912241216e117885aa4ff00a40de808ea4fb15bc21f485f8bca217c44d886c90b70d0442d527b80e244ba918c6bd246149c6411808e830704fc0d98182a47b075493845958b2a48f28fac07523e949e620c80750b2e112293bc6b1088f10640358446a4eb0064086527383ae49c601e80a8a4df18ac32b526d889a1b52403c8b1100e0ea28cec68d233949ae20082cca4671abc919526989421b52933c0990da949963448090a4c719c437d52618652487a92fc1d7007a029292ec4190d621234223525b845e216a92cc1c90151495e01e80a2a4ab1a2c8cd4437882e10da929c6cf24a3198437d524f87720ae2919d2330e7d493614982c8a4971abc8b7489f875e0ae23d8c89f0f6148fe20b8047247d492615183be86130c2418083bea48f04fc0c151f58d62106424491f4a48b0aa48b852438cda19bc01152418526041a906d20d106148fe273843489cb139426a85faa47b163c2fd523b854602e4142521980b248621a7c349069e0efa8f5c6b108fe47aa91cc823011548de24a86d4a46b02cc0918106a467198c36740938d121b3a048c6d90dd500060488001012548c61a1825ea45f103c0168428a45b1b6437d5169839645a2915c6af0d9d481690286e6a4531a2491052278f7e1f2a450c281077d208e4508822a44b00b42d05223844e1aa41978250a4431acc367521f844e1aac128516d8d6645b290ec22f04bd486e1f486330ef9486620886a70ada10fa90bc1db015548561f492138c663f0a859c007002e42ca908d11f1059483e39f86b50995483643a87e4a41717c4274520989ce037a2c3c5870b0a17ea903c6e9240b19c439145a1881e1a0c2ab84288b3f167c2f785a0a28301dc8a052038ab210a2900c697234547fe20b90b2a3fb023c3d0c8750f4147ee0e880670151) (q (ReplayFast.packedGroup 6 0x1ff43f7947b17a150aea158766a9031ceca4054a98e4e3f3aa53d2b7057552960c981e2a94720742f25447a776511aa50d09927a5527e30a90bca93b4f5c62b42f98e3a1d8c45488ab0ffa1fbc17c549b81820534886549981ae0802a4bc6290b92194aa4ac3dd0f06522aa49c6bd04b5524613e91e0a91f1c8417d548d8fe61faaa0bc6150786080c1ee87830c56505c203548b87820e3c203548980de0962a43c27d01960a32a42c27d01e60a72a41d27913320d52a20d441115152060ca8356a8ff18ac32a547d8d8e3f12a3dc37d05f143c636390f0a8f30f641628402a8ef059c0ff54758d2a09029fec14d27f9513e1ec944ea71309f49c45473828a51c6386854ca78318549e0926ea8df1b1c7de546d868201cc89d546b8e1e050aa34c3c1080d46568ca8542a4df1e0c9375467900e1fac14554658fa20a72a31c07304b1518634a823e8fa31f443fc545f84920a5aa2ed40f28b7441c0fa42f9846e0a2c1d182f8a8b30b4c1b382f8a8af09f445188ab0fe61fbc44782990516515613386fea8a717fc2dc8636a8a3035c88b544f858a4402a26c27d0519512e3068766a8930fbc1ce82fa898f12c426354478b561c6c3ac54458a8a16ac2bd54438c561e02a20c8550ac950fe3978332a87b09546ef543b813604f2982c3d7260950e645793d2a82b1c74a0a543780ce029aa1ac5370c26194aa19c37507dd50c616b831c8a171e54285542f90aa12bc2b0841f09d512f625e8560a85b1a4c21b542b901622b23ccc79910b150a616994278e425012a12c6092847463c3ac54218bea13baa0fc4b1283b1d9ca0dd3b70981506625884c0a82f076432a541585a65012a09c6b904b5504630a8202a81f18343b2540d84ca3d8aa05c7c710b1502640e889ca80f189c0798212a80b0bec3fe88a90ec9500e3638704a80314ac87953ff911e1c0a9fec71506394fee31485c90ca94fe6258850aa7ef4b3427753f58d8e1d5a9d4c66327514fce29e8658a7e314ac84e53ef8e361c7461553ed80ca04329f5c8ad109e18da9f4c60921a54f9e1888726a7cb451428553e38c5a42e29f0d1dd05154f0e1f293c2a7bf1aec22153dd829e07da9edd11105f54f661ee878308114f5e30493d58e361d929e9c71b0a85498e90786b524c54f461ee8406a79f21542b053cd858a0f6420453cb87b20afa9e4c61525b54f1e1698806a78b181c065815503e94f0e07e91b8a7831e0c1ee8615078608140988408a77f03f415f53bd8d66096a9ddc79311514ee635d8446a76f204445653b58d3208fa9d9c8a90f261d7a9d8c71b20c94ebe25c85faa75b22ac42084c6a7571a4439293a98ce21b9a846c3d7071242329d3c04904794e9629c86d4a7471a3c11f53a18c2a44529cfc23f047a197c003825ca73b1854102539b80ea45329ccc3d7071a101a9cbc7a90f9d4e5602b845f0d56023c415843ea72707246ed4a07940e03cc5015391807e09020fec04302e607ac0fe85faa14301b485052758d56093a0a1c14305c544f6037913c875301b493a81aa80fb1a04015879f0f3a456c3ef823b25ca09f41d44001811e01f400043a98d46015c972825105a60f4414e87f707514e3e315877ca71b01c495052718d5a01fa2d0d2710b41480e014927f1046480a971c55f25c54e2e3ca886aa61301bc9845389900e1fac14653878cd6498a994c02908d64ca29c2c04504814d7e242935ea6d31a6c9b4536380924d8a94fc687253d4e0e318909ea7031a3c8cd537f8d360134120537d90ba15da9bdc04708654de623e8436a6ef1a6c0268438a6eb0f5c88053738dc20a129b8c02d011d4dbe0a2854ca6db0fec1df535585524d52941c02700a64a0a99cc049062e4ce29b5c30f04854da602684368fb31f6411d5367855248d29b2c04b23fd4d8e3479361861a090a9adc2f126b54d7e03a9154a6bb1a1c8c653498d624d228d9c6a5004e04448d9535b8d0a08ea961c68725854d6634786cea6af0b5c1ab535582560b223ecc7d902b54d4e352824ea6a30d641948bcca69f1a9402b811523670a5404691b3049d4d3609882cea697126c36a5349890a0c8a99ac6b109121b4a12fd343266a097a9a3c6bf04b94d163479220a6870c1c11e518783a2461a9a0c03f014d4cfe01b82ef04754cf602f832904a14cee3278540a6731a6412153378bce167299ac65f04814cce0c4814aa663019c0e780a8a65f17bc329532d80721a1c99482ef265720a43c7823aa653156421453278d1e0902992c0410926029a991c067039e028a948c411252249f2990c03f04794c7e02080a6a63b456c1b3823aa63701a4051531980d61234053525d80d6497298bc4bb0a791f663d787d8a62b010424c80a6a6271004167531180ca028a987c167078a185c101530d855e041a985c2af24694a7e01c929f04754b96351826d049d200e3cf879d22b61f7c11d824f04a20bac13e83d10f1a200c19944f380ae09b493f44ed89da17ac27952418fbe490490f801925c9109601b8424a4831aac03187df2482093a89ec2b70d7244f2958c1412562376a984c2b715c94c1e2a5870f029549f6030927ca60b0e3420153038c764c064048878a5ff0b5c18c52fd8d7a097297dc2810cf54be637092f7816a0a1297ac3db08114ace356922c9d1b1a248cd4df99d1a37e274ec6890d9e3a5e33486ea9d1b) (ReplayFast.packedGroup 6 0xf741f48b9f07ce2ff408490ab14e533b6025942c99d7185c1024ce9818e07e2271c4d309c617ea673c02d0cfe1a84673808f0f3e1e7488f918b085216aca714ce78d4200b433f85bf0b6a4844214426184c23f0a17ac6230a8a52fc2bc415b8ab60bd40ad4ce580ae4b92671d15b253d336e025843899b3126493b4cd780721a1c2144cd580ce05040e481a699a749f4906933c999b384c70c82651a21332e2e185c10b6a31c265fc691240932be17a823a99571a4ca734ca9800e452a653c06d021932966598cbd08a232da64fc6870072327a650c6932345327e97182f52655325e01c935d0976481264acc93037647f43ed4c938d0e4cfa648cc911412054450e4c9182aa054c5004c8f8cfe4632646c73b0b4532268968766804b00946564c8799ca09d4671478f808a51d2012ccc10f1e0092642c04928e91e3e344922b0be60edca8d4025998232bc3c78025190a1a54a688c8f19223224643874d1919324665f826d1955323e6608c85004a51d400394f0990b1e3c63d878f19c23214647807719ea01bc6498503194e335a647ccaf004a1e3c6708c8f194a321466a802b19fe06dc02a85f30bee48c4682859d192232543ce808b089a117c4cc8cf4992b462c90c912b19e932463c78ce1190a07ac0878cd31926044408a8c9119f213840704c8f83de17cc2fb81ed00e644fc1a0885b0b3206aa642c273195100963c7802518ff31fc8c1951898ff320ca7c8c88804b1e3c63f8caf28ea01240228025009a32149aa8c7b192a014c6478cff19da32446798ca108d60704088808b0f4620a421284bb0dd9323e0298cf104ea327c6478ce719d606f440f81112471321663f8007217653fc6424c7f99b2322463f826b190532166428ccb192e33a413a8cf8999733bc13a8d00992f13f464acc9704ea325263ecccb18fa31fc1318c82995f32bc3c785f3076e336ca8a8cccaa373a343c04cdb8bf217b4a3a8045009a336aa8ac6891d1a322e9158780990b321464486fd191553c685d94f0a9c3012ca704ce199c2545464455178e760d72666d51b18f532bea8e9517199a1a549a58cbf04da09d46558caf246253446638741198533366669516aa3b545c00394751999324e64b82731925329e35c82ab2459329665382731949545e3c78c7aaa271ae49164cd9aa26545a666d34b2a35332e666826f04d2332a666ccd904ca3332a8dcca904e632faa8ccced04e633328c1c27523053386a8c8ce104ca3352a8cc26d04e6332aa8bcced04da3362a8acc7f04ce31f2a89c27504d23382a7cc27104ea31f28c1cc8904de335266fc19503c1334e0f881ed0552040a64dc1c901451e3e64d878f245232aa3c7c78f195e098c66f4c9d993a09c41358cca993b33341338cd899371e3c6578cbf04e2337a3c7cc9b03b632743c792312452460a3c7cc9d1936334c36a809f0f1e024a64ecc9b013201a464e8cd399a6337e66e8ca8993b1a24746910f076e17cc3c04c9b99ba326c0f781ed1946019c0d181a1068a0d046548c9d19a5337601f9474993b1b542f985f7091a12842cc4c9b993617e402085ed007600f46568c9d19b713ac3764c9d826602ac24e84870be617dc0bb859b196e327465e4c9b82ee17e42f68c9b28ea32b44408cdd0152221466f8cdb09d61baca7ac1ef03e253e266dc5f30bee126424b94f50902166c1178cda99bf07bc0f886730cea008a66eccdf195a22040349475077a0edc66e8e8d05860b2266fc06928ea025c36a8cdd99a632a266dcdf919a732ac1338cbe99a31ad437d4ccf89321b5264dcc9b026632b264ecc992a2632ca64dd4dd0156028c24e849f090e01a4a708c9d28ea17dc2f981770b36326c6678cd12a26334c1338cfe99a333d41338cd0999f333c1338cf2993732841338c9a993b17dc2f981770b36337c66e8cdb193a544e2b7855903662c0293fc82324fd4dae34c936aaa23208414995108fb31a1417a87d8aa231f7c127550f826614f2a86c7d722f9542e0658a5eaa1300ec0535507855e0422a7fc2a929fd5416132808caa0717342e48442aa03001c08654ff83e207b4037810ca9fb424c1f84cf188da11d4678534780ee4d1aa7dc28b0fde206266bccd704e63402002c00502b54e560db856f272953e6332866700455376349804109265372a7bc49f0da952c60a994b0a9eb07bc0f884170082008aa79ca1b01962922a78c5f3076e48c43c054ef8d5e1e0289ad1350dd153b686d8878a9d71b64a74c6950dd1539634994e4a9cf123c26d8430a9cb136c04854e380b210fa8dac6d9236953860f781eb02d9537e3f08250a9bb136c21a524384d20704047478f83de07c4921465d8f1e1972a6dc64f0a7553668c688230119535e2b58325248f01540d79246a9ab0f3c1f854d382f60832a68c30f047d533e06581f8a99b1b7c2fd54cb8332067401154c987c218c40cf8fc2a98f19ac32f8728a98b12b425286b1225d530e1f0818d04315306318818f043552fe28394bd8f2a2182a5dc631031e3f0aa5cc3e103360862a5bc5f50be216723e4c7c90c7552d606281f8a967404c6cd8455204d52c630487210ed2469488854af8db612e2888c5450b5a1592385c70b06310bf66a68f4f04da3cba160d11105f90af616083b5057951de1e29476a95b18049f5d3eb0ecd52ae2a28868a8f71c743b188a91156)))) (q (q (ReplayFast.packedGroup 6 0x53ba79cc72f081b1514312840c9e4f580c01d95de9a8b351479c940d1ad535166a2826d04e63c9a017c3d3005d5606ac0956d17b1584e1338ea0ac230644a1e5579aaf22f641c38af29ae335c47b682651e7d35166a282671aa558360a89110ac0b0f6c203556d86e20e1c5744c8781d655b2640cc87190156fe2298d8caa3f0b5c1a94891848e0e3c1c4951d04b2522403988912c22547c6fe95bf01d2020c55a552380ce548aad7c6112b5d5766b0295d92c1a01946fe95bf01d242c45ce560580ce01b4b0255d997f62b4caec8b86ac232f045fd8ad3170e020c0bc8d1eac1b58345628bcf2bb22de2b02d6052c1a56fc6fe560f8c66582ab06d0b1220a2ba2b05cfc300da427ab04c0a32c0600f40ff56079d3e37f414a8ebeac0b2f048828ad2ac0700ec05155dd8e460c6a68ac0670341322e8cd8c8a9a2757746af4d0f9a1e344c1388d14ac031b3c8cd86af0ef550e686887c7287157fe2a685faa10f07e48438118abfb57f413782691d0d57f669582631a5157eeafd826b04d234e2afdcea904ea34aaaf0c2492bc157e618183beabef0b641df529580ca4a52afacf771abe09bc79955f384e23a1aaf8c6f10efd57be03381a6abdb1ea408e55eb823a1c0c44ac7ab112957a6a0994930ef5579e00581a6abcb01a497e55e380d24872af0c3711d41577e00880dc94ff16b453f5129a92644a412c80730b3d57766a882671b5d576e1e5836b07e157660bc8e5c86630a5c1d18330abaf1e1476255d585560d52ae9c7851dad574639d87808df31be408555cf8a4653e407590ceab9b1b143af52e987c60e2c16b818d19e20d5c35e92e8a44f489ca7c55cb846a0c6aae4c3e70df20aec35e94d29f67043c7d955c78d8e3aeaae2c3e9112318cc448411b8a46046aae1c0e921295706378872d29a556fe5e080e916f156f60e98fc2ab770f3ca7c55b98f2e2c62adbc52f2b6b1b1438255b38f2e2d32262c27f077d05760c984410b3d056621084c4800705740018158ab630e0c1fa55af8ece56b688381f8841707a484887f30416201a95ac18b2569550eaa183f2ab57019405355a9821e546aad3c27d0515569686690d0a19f433c3e755a3a5de2cdaa1bc1e5286e0782ad0c2d1100d567e84c8766ab3b4c3c63055678c2256540fb41018202559aacdc7852435520638d85bf28494edea2593b72901566611a8318a5d333c40c692e904b9565e1248ea0ab2b441c2a155938fde1f0aac8d2ef1699563e84f80b32a595636039825cab1718cc85c55898e460c72ac3c16302d6008aac2cbb918a22c0cac1c62722ed3ec67d88ec0a8db2104a365581870a0db4574557f87060db45e750cda19a0fcaabec3cf070a53f4679557ba1260842abcc383070a2b12a40c60d290155de1e683cf170d55d6a658fc2a6f31e149bc5573896a54b2974c06f259d2246448806f25d1494632f9250aae30db45ce556f87720ebc1de92faaadb148c08e556b960a05fc55a556987720ebc18d556781fe008aab2c6670cca0ee41d7827f063a0c6c024956382c2008aab0cfc32186069a629cae918a605ec5ce555f86360c7402482408f771eec40d555d85b2008aaadc0eb16f155669ff8818a8cb0f9c974432da2ea0f54a32420b852e0cb41055557a1220842a67c739299d555630b83c510e6080c43886ef2aa7058c0114fb19f623aeaaa8c2bb2a820afaaa5c3c503d60b5caa5554f896612d4142458f821617ec35d870d0b1e1cfaaa6c27f0585552e1f387390e664beaaa4c04709594bee47f92fb077d551e1e783cb173955160229326aa63039c9749530aa770f34a9d5543902a42649eb554180de4872a9fc2050406010c8e5553da19a0fd2a9dc3cb17f554e608b8dbcaa6f0b6c1df55358cc6197c39f5533821237f4a98c0ed01d62e1aa97d4fd22ed54b67e1909f00da041aa95c0a3094d54a60238438aa4f00640d355258c2e3c0c2708204aa47019496755218c2e08142708eb6aa3f34b4a8e8e9ea55312b495484a2aa3b01a412c4fb38a7e148c7d9551b8f0a54661678ec4a9ff02e414254f981d6189c10854f1a436334407254e785fe0efaa69c63307d21e02a68c6f90cf5533e399867aa97f0e0c5e45481819251b628c84c6a7fb20741f85393879e08429bcc2cd1d894d9e37880e4a6bb512c8f088af073e4d5640e83f2a67f0f841df532b82fe1894107530d8a56438ca2552ef8c2252d2972c38107e94b8e064828c8fe320443f8420782ce0f1410352d1878a080a673c45319cd056e01a815a99a71aac669524380ae490a901c469240546ce02e91b2995f116496846ef80121bba342c685195d4b7e1f19480a5871894a6942f986fa0be2000c027000113ce23a84f2a53f04ac986527780624b0a93ac14725dd48260239208a47301bc9b3523180724d72912c06324e948662359224a42300dc9715205839651b28fec067272547be0259378a3d301149a15183883247ba7f9c3db23713fc67f987410e921d1c7f8487383d621ca438c1ed10e1336e34b8cdaa25b126496f499980ee2662122c04d048944ae1ed94baa157183ca674e198c221efc84c81f727fa150a682c60902a207da680c62b23d133a63078ce899f31e140724cf5870a0fd2206c40d041d00be108939702390016058802f000933ce312817b041d33c60c683e106a507e630881f899df) (ReplayFast.packedGroup 6 0xbc614382f105ce203ab3ec2371d1159ee35186a50dfd59e606c8200acef35a46b5845d1ac959d63938f22ace715142108560aae717c4ab9478d87864bd2176d0990ec61fb43c682ed051559c682b93ab20b11d6639785ab0eb14f1e1e893c68e231c442a482e2acbb59c4b2e8c28ace30de41b38c44acdf0b7c1aa454b8a961c4ab36c01900160372b35c01901b95016390860902a65012b34c15316cd599eb1c910727d159961bb83ed27b9598e16e8356ab731844adc5661acbe3b12961c0eb2585597e07282af25d557461f195d0acbb0db460f422187c20882aa9d5530f8143a687488152cb70de41f85659855e0b2ab1bc3bf056b0ad4b1b51359f2a44d47c856579da644d4768489991520dfc44c56558bc615dab29c0e5243659468418cd0901f203c4578762ac9f3af476091358d2244d214fc695053d59361a382b8ac971a3c121564984e63e3a14fc03f04850a6e14f839f0535591e08c8797168958fe34586cf0cd61c9270bc26f1c2d56e6adc90d6ac7b1efc84c90d105e6150aa47c155291d55063599540ac73182c0aa81f6a84f18440aa9426ac6b0f2c1f8562999d2584e883944aa6570f4c99550878e3a421aafdc71b210d579e0a382e28f8703143e192eeab7322b484593dcab67002c00980a2aacb1844a025557890e166aaa5d6131d9d534637b94d091432284af380deaa43001c0b651a9863a012418d48a18022001c06f4895803a003c06d411982322284975889519f20abcaeb48959142046497580e723520f041c788952a424de697583e526f2102244ad5fb2c2e020c2919403112a04729bcc2af01c946a68d495a8a4930f14aab51a9823222841f281ed0782100c8d482d724924baa95bd0cf007e0c62450c8a12b5147862269230914304649bc83df05ae0f041c4908d080e4adcab281eb11420a9c1df963d2a3e0d5413d873b0eda174c8f0962b2a963b447558f070f5647f469d81c104d22b12ab2d37907124adcb0b95fb070e591a95bc3c126f20e2408c83df211a0b5caab963f2c2e1b1c3cb894d004a22841df82a72c7a4adca8f8f0f299e06443459564aaaf059cb149476a6f34de4ad455258d8e58e49eb537987824de4aab95252a43100475e86ed0a465482a92d55707823c6c37685232a49555ead993792b720e3c3cb96352aad4de6ad491a9a6f246a4b248ed10dda445c27085231d9559268d49646a6f34de4ad98bcf261e1b1c9868c4ea6f3592498786ed26f20dc47685649ac2e0dc43638ecf1bee3b42b23c79716ce3b4438d92071da5591634587232c8719ac36756418dda3c6ab1fc7971291357e1358d5eac7b467c3fb56398b7e58ce38d93b2ac3b09fc06892c4ac2f1e5c59355fb8f2e2a82aecc68f0d160c7aac8c4e10dd95616364852f0e09555e31380eb0a4600baa99c17d02f22eeaa98c6710cd21cfaa91c8051139546e35e873ea72f01cc15e5379a76e2f82913c28d23bb47743b151d58c5e1e028d4d56d179e0dcc56250cf86321eac1204e3b81d6148c86788849bef1a243678d558cd21ba2448c19b032e008a442c3d329f101160218045063d0cb635c921c8233587408781190712546a08cc10f26f2046408782c9065a445cb12432d87ba043cb0e82c9023236f41c788912b660cb497580e7110a42c4ac8432daa620cb2695cd391a56099c6944885966e585c6aa432d821e489c08495571bf60f4412495fa8233043c08c82cb021e54cc31983e92b1d0c06003810682330304b0e810f071e0f7418084012a6238ec97588851a1a585c13e811901062f3c5f28b790b7e0cb40bc8e070de237dc2e9858d0ef52216b0e838f07ba0c0420091d5021e54c41e080c100f64e5c4424e3b816658ec0844885910a548c71d80652b0a185c1018311235147560879531018258cc8ea92eb1a1a489c08c955701060f44afd51d5a3aa48d2180c3dd2c3a0e3c1e0810f195a23fcb1c962510e6185c068820302c60c041df82850ce619a4011825b2bb258ee319952cac7358741c7810f2c6634b43cb9634ac2f585c569563781724dcab1acaa101062c9ab19d6030076004406d56318b7e31e2b17d523014958b63e695538f7207124f9c3c503d6185c98788730dde554c96849ef93de27cc011562b83d6422430b89f2ac531eac9c28318ab971c54ae5562791464f5aa99c10f2a651eae18c86990639047e3d5811eac4b1bb475e562387c20d52b0cc28d23ba1da299fc2d7267d5676971959caabf0c6c1df823504f60a2a3fbc31b0d2a557a3f5c0c1222d0a762de8421051315842f184c082332ad4562827d07aa0a748ba87a50fd61f3c08c82890fee58629cbd3970231588601e816cab27564c146561dac3a56a2b0fc06d0341587608783dd07820b24201561ba18a0fca8eac00723a915a630581510b7e15a2b0cc265052d585e0418bc0ac2b0f6c84f55f182a250e2971d40f23ba4b8a110c631033e088214ec3d521221fcc108829d0c3657c22bdc72f0a8a16ac0bf857aab2b0b5c96f5087ab2a4bba709c3db220135661388f629aab03148434d119a22386c1378e129a8735546a182711ab157ee5938b7904fa57ec97755a3aa3e4bf41ab522797f62e1cad183d3244d56460628b26aaaf56445ce87bd07aa189caab47c38f861fbc14855fb84161ef2aefd5fb1a5e3a841368ecea9df0e1448c540d8d5a)) (q (ReplayFast.packedGroup 6 0x2c8a58dcbc51636054455c572180d248f2b8fc053022a11cc046571d80aa00ac0da826f011d5c6e0e795eeae3318b432a57178c061d9ab8ac04123fd5c36b868f051dee11647755713ae2639842b88ef2ae2715bc2b68e6cae23156c2ac8ee28f0f04fc3c3570f8e9240cab86d70d1df21174774570d88de115c776570b9d7609c475857098d8e1b145ef5707807210a227fc4ff0ca95c163e290d8ae07076c0544c9b80ce326ab80c29319c95bfe24381331b655bf6192856b19a95bee02c80290376023a9b0c04926c15be609980aaadef01540da9370adeb19fc236922eade7048c8e556f1828207340d356ef80ea162c23e914caddb009c08b808ca6e311b49b856eb8b164e6a9a0c06926815ba675185faadcf1f1c674426186820982b72c16d291605cab71c52719115b861e181feadbf34ac139826d1d0d59361dc964caaa70544aa98d04a2cb0f3c3109164adbb0db4b1a55f58c5a0f6c7e14cd384c6334a92cc067007a49623ebc7d726b50ede1dd83b706a53546afa826904c63542a82c02b2a0915fe42f857ea8d315ac75051bd87b251a2750c6ab23793a2e7458ea104ca34bab6dcd6308a23592a84d6c52a115b66b6c8d4d1af6098c6ad56d9adb209bc1348f2eadb33d0c1328f729e7709bc79d56d780d20972a90c0132a415b562e0863eaaeb0f6caba511d8c2218dc88e8542ada71b1c1b8875eada31c6c306861d28a61e4443c56cf87ca18cc9758fc3030a040286fd0df07e55b361f891530c7d5b2e36a8ef8a88318742d8863a9c2b4fa439094409a1f343c70a5617847a08fc003865f243915ee312857a99cf016467346ef83d61bba342c3d32c2d152e01a868485c30b842a54803806a200a03ec26d00f949060369240992f1a4464b529180c24a42958c06d256132263018c88a90701d4a4156c98b1611226c1cd8308ca36822d7c5af13c2169c4ee45b78022001c07145af8b5e16dc4fb533382c24ccab63c71b128533ce1e78cf2889301d422456c58022001c06d4f4189ce3d02b61d13f0b311b9614186e49aeb35cc2298d74ad833f5422a8fdcad635abc6c196b11b415afe1d983ab06355af631f96bba2a60fd2b5cc0190016037a834c3c120d15ade05c83bead6b34b475d826d1d3d40462369010a67f07b499f56b3ab0e080ab57d6af202e115481656b188a6363ab57c46108da401a999c549266545768ae84310f161a5c18f56ad8d161a3c18d56ab8d1a10da300c6010bfe27aa7b0d5370e453cde79b8f6104ca35a2867c16d219d5aa616c82db2bfd5a9e30b84e881ab0354011557b85ae558e1f18352a6670b64999554b879e0fcaa94d54b1d15539ea6983e924f23f0a979c0432ac53df6812904308c236627b8c3e30f013d3634984309e831a4ca944dbf807a0c82686c3ab0631341e6868d071e8236fa794c5c11e513d060888d349a0f044c08a8d069b6701ac9a04d0d9c0a36cc08b8d0c8f9318843e4820e9e5b03240628b129e570f3cabd4f298b6216e45804d57860e539a6a5c2d725e5351ea9a912095772aec1b68abc9a87352c6ab8d4704ce09cc6a14d579a9609d41358d429a8f351c1368f289a97352c6ab826304de350a6abcf7104ca35e26a5cf411e5a09a46a54d499e9a352413382731aad35266a4826d1e553d367a68da104ca3df2b52c6970e4554e675b95391a595a8eb518f5b1ec609d46a956a3ad4635ac1358d60ad4709b41348f8ead431124335854cad3f0b640b0814aad3b0f140f5955d91fe55741df569ba18a0fd2b4cc66b0cbe1c8aaeec22d04665772675c0d719d5577633c86672bb95a5e3e293d6ad2b4264a255693863a1c1cac4c7ab2b115a461b68a0aad0f18742bb568586e6299aa93c0112a4d58ae33b866d0e7d587e009800702e5585e312817f042556d629295b4a19b433485555658cee1994394555ba6fe51848f384ecaab3032c14855198e3a55928e4d55907e93f3e0c8825506b13ece393880f1f9d0ce619c95189f330e0c7cc433982320f74b0b83c30812585c7d983dd078654cc19c962b2ab61b1c11b8e932c021a2c4078e988673585c1e1810f03d63ecc1ee833923923842a99d1e7274e07fa8e4c1092a0e0a8c8d591c90ef50ce6b0b83c307ba1024087961703d63ecc1e183dd2c3e54cc19c8fb31c2258ac17c955a8673541c151833922e554ce1ee96170786102408782c886930d24153546ba8d60efa629d53318a5196e1e1865aac5703ac5ca480f8e3a203a64ac02d1929587eb0b83c327a1560603681a2aad70d2c1df41038206587aa99d5332ad53eceb0b921b01ca18cc1f486b52d0a1e349758fb3217252ec39f870f2b020f14b2e83931f313eceb0b96850f1a0fa43198fc324363eccabc83451f3156060f596369f675a14b0b878d0c660394378962b07d2582c0f595811f320e541e288ff13e63ecab15d3f12c550d2e1a59686ad0b043cb42568f9b7a34b40888dfc86030024180568d8012001c082568bab6657ba713c03f0145040e00c80130205385e1318e8e9a1f343c13a8e169c2b385471382731a1d5a2617183bead0f051cb235519821e5462b23c70f05c5585eb0b9646ad0b597c164561785f2585ab41c2592a3a01cc0ee568183ce07a458c56798c2e0594b3c567f8182489aabac6312ae959a636a8f14ab2f053cb34436386c6565a407c71b1871) (q (ReplayFast.packedGroup 6 0x131a4dfc6650cee1c8c78b871b13f526a64ea8033129a19dcba789a9078a5d44457881d2dba0fd44df835f29de0b5c0b39588aea34f5c4fd574f93aa0de4ba6c3f5102a4264873574b87d61e12a04d4090ebd58ceb1993d6ae770f04b9d57498df6534aba3c66d0cee1cfcba2c3e92975526631985fa9aeb074c2d1497f8c2e5262471cd7508c211b47e8472991c60b94332800f0cee25fc12189fb0e521c7c11b8e98ae871c6c865573d8832105cb9e46a98d52094aba0c7c527d15cfe05081e4ae7b1b3c25449a18e362682b9dc2d707120c72b9cc2d707120f5c1a957358a2a52b24d0c71d13415cae19081d906355ca601989369d1757f474557278ce6199420d84172e071ba427456e5a1324fa2b63c10725d517ce2f98654ad5f0f74b7249ef83d627bab1ec0c91b89584e4218892ab7f1e0ca3f5549ae26399273ace751f4953b6314859aa70718bc2cd491987b64e0a369c6d32a921174a76841712323b7aaa4d4ed0832105c76c54ed8da61144234841912323bb2a0dc6150ca9461e4e4842113991b4e20c8eeb089a19b433286d3082e3c142298edca2473e7c22a8fa49dc75abc22f847508d640226e1c62f0bf5330e228845d1b0927ae2348d9092f33b7477584551a6d149e65c80a5006619cc3328cc313f6250c30b86e713d6149c77d849b1e1e1b1c4bc4cc38cee19943918673194a185c373871b1e2d32e6332866d0832105c65c86cf094532e63398665194a185c3738511014a199433b8417202a27ec7708f070aae1c8c78b4ca5806602944a686198a3e4052215c3e5213d029601986730cca029421586130c2a1b9c49d85171df510ae019842b2e51029630c80a5006610ac4f789368c3300cc21585330ce61994373861893df1854b94461993de3c6a215c1eb0cca19dcb6387231985029620c8417014900ce20c84170c3200cc052c0a50856329465b844f121110ae215841b083a27bc65c86450c9617ea65cc41912325c324f7c41b083a191c4eec64d0bf510ae05284191dea27bc22889091e1902967718419082e3b9c76c8cb308ae5cd476e40338c32113420c8417197224640198ed91dbe118422e8d311dba029431f88792132150c21581db0e9e3b1a215c017001e02a2052c033082e106476c86191972246476f84611a623b6ca7688e302663aca019c6191972246422680172836115422884531df23c1469c95491d9e00cc060812f03f2497c3df87c71c7e21e4457863f0a860bcc47140338c32506c2298cb9123211342288f0508aa34e4aa48ecf002e003c6e180332b7e584c92f9187014a38fc73381ad027e10ac43c863f2e4d10ae4ee963d224610aab09c61919722464a0d845308aa34e477c81331d7510ae84c89dd0a861a0c21555bf8ce6199425d86e71e1d552600b800f2e05506e30c8919089a106400b800f1dda11b42348d331dd6506cb818ec8a837199433b87230c32106448c8eed0e9e3bc265cc61919723bfe20c84171dfe3b6422c8ede9dff113c2328eec9973246430c49ef8832105c773844f1de92466226866d0cca1b32481c46d2b7d236e88390d0912f584c855461b8c22506c86c4619aa92236c4fd8919112e1864a1c89fb0cca19dc2af87231dfd1866aa488db13f6599c4718919120618440f981e70ce619940108017001e007429a89ef0c321b9c258944b114622b4660908b2112434430d855510d1236e44b88db12135cac65c97351e05236e48188db0832105c29c84a3112e19b40498efa91b75ce4481890911b627aab9cc6770cca1c8c48c97250e363c2246dd62911b55cde162908c9233225c77189192a93225c80ac61f19113b8e7719549082e191c3268cb32111246644b89032e4e405448c5733a1160534868572791c653b6b3389faa02b18440108017001e007429a941f13dd3b8e20b8eda9233199433b841713f61c8c38d9014921314ccb9348979206225cb998ee312122462771d4ed1dc627eab9ac64b0c8a4222b99c4bb0ce6199420b86e71dc13b8e33286770e46105c38d8ee2a9db5cbc30894ecadc70f04204489792065cbc30896e3112e24644fd94eda9da1694b9849198a225c9c4f54897adc6240c4ee8879112e199433b8723121250e40a6871b2cce5cbc2d285110c22106400784172e6224644d484a70d821d7c1af9327063d5cc630f863a92135cbc28885cd2e4e57c44844919acce57c447180a112315cb620b84192e595c9e309972691c7238c08c89a8ae5f106428884172e5b128cb88c66d0cca1b3a4fbc5b113ed276628a89d8adc712fcad75107a20e43624eec7bf213243442af85429207277438d890313ba199433b84170a8622b484590d10e465c4478449e78e2a0534ab349038b4a44744ec89030ce6199437396e31982279cb94864b1e355ca631590889207188c4f097290b92240caf889dcae57193c664972ea23b4474b95862712c207b4b979728ae575c9c30997298c3e279a88ed72b0a225ca4b96972f223a279ab97c6430c924222b96c511223a279c3278cc8a23b184431d911d10f21efc868855f13b95ca6b94972b8c225c9c30989e729da18eab94d72913ce193caa457298a22447438d89dcae4f106c20b84eb018256bab92c5570ab2559aaa4c4171dcd3eee01d95489ceb3eec2ba8e74866b0cec19a46dd8db21b7415f4e978cbe3a5ab91c153029e) (ReplayFast.packedGroup 6 0x18f609692168c031afcb6445d9828a430c1d582028b470f748ea452d81965172293c3b9075e0c6206ac00f019e035220ec00f01a64a2a20dc41b157a0de455c441b86fe0e145e14419ae462c6a20bcc710b5631ba206c7072cdd02960f2833703bd00868228de5097e406200bc37507e9003e0108017001e247a00bc0a50e52103428f80170c7d003e293800f0bce42f4052956508361e144d08f22801f105c052841b001e1e1449b4417881a0294394862f0b46105c310863b002f220c40e954b002d105e29384170b96323420680a50e52008400b896112b214b41b696bc882f18bc2938c8d081a02943948021002e106420e86d30b3605dc2d1841712c22564b9683cb06da1444b664417881a02943948417002d168e05287290c0258dc4a14417879e1f22206c0a50e52008420685b912d1103605287290cda029439486210b4a149c00b8419083a3234317859b02ee4204848881310ee1034b9685110c0618f2206c5a50da6005cb6e89b2806715d477540218cca149a00bc41b014a1ca400b80330c5e18cc4e885b1004210344d74021814a106c00780210f0a45ca010c0330eda0082019c41b0bb1005e20d85a3014a1ca400b85270a3e1cb444a89d1001e534c4ae862103d2028420c8417139a00cc2a2945310ee5c442538535139212c443448958b46149c20c841d0c5e172c2cc463581fa530a2d1c41b0b4618bc2ecc8952c71168e20d89c50da627442e7841b138a1b4c2d2801713de24cc4e6860b0a8a4f4c38d88a910aa15842ec85370b45007642a883e802f18d420d88cf0a4e005c00e89cd0cca257444a85e7217a04144cb956501d61c7c7064895814a106cb1b87851249149e293894c8c6b106cb1c4527921e106c31a8895119e14c429346358c6a234c28f863f1106207467a911d11d9325643c89f78a6218fa4f0c37707e127661f293be92db18ac3bc40338c02250c29a8032929b029439448d3801e234a44ac0a5112924ee1378c94926f1dfc3bc83e32c5524261f1877e912b225400784191e3e3bd427c8f030a0638440958ec491a7039444ac41b0f0921f62ba8eb48ef70e2482842959d5e3c7414a8e0e8da35c5c456884f2da919de7c88f3b1ad919ce689826504e63e1232dd10b0cb6098c6ac466d8b7227da332c00f29a618ccb6045af914656841df453b87ba1dea20dc41b0a2221f480a87288a4f187c30193ea883714ec2d784170832106c0509711094d106e33b86730cca106c20b8527112914ee43e87290a3e16bc48486770a76003c20c8ee91dfa140c70281231d6d16be33b866d0da224dc44a963710fa1ca44698ef70c5e16ba49bd4512e511b4633b86730cca106c20b97030cda19dc30b89368cdb19b433286d11dfd14ee20b853b09d9244e1e193048cef5c4433986650dd6244c33b893b209a25343919054929b1d3c7f384011f5924ee33986650dd6415a489c9d910fb003c265485f88b211cc6bf47718c1215140a98e148d9b217c53f465b9eb6099c7c745d9a30e2712215c0fd085500ce20d84171225003e01987290a3e003a019c00f0a2227bc2d180330a2e24ea2d1c6132e4d003e00780218a763c6a007c53b001e1b343b880210c961e1229dc6730cca1ba2007c00f10f900866609088801f19cc332841b082e008400785278dd25a9a007c9ef07860f743668419001e107400e85270bb2173c317853b01be07fc0e681d90b461dac203453b878619cc33686fb0c5e1b3420c841d279a51e43b58d748a4f149c29d86730cda0b1437d453b804219b433283dd0d9e19dc39191270ed6380a293c0210d9a003c00e80df078619b43328419082e1b3c48484a703ae07fa010c9ef03d60084b1b90890a4e14ea010c6730cda1bec4f783c303d60f7436680210cee18bc3b8865b058a0a9429f83bf0ba64c3c9cc82e28cb71dc432d49258ce619943738f1a921319b43328419002e003c20b894c90fb00cc36689090d9a169437886030c3e18dc43e888f21fe2492484c9090e512536367952a912b19cc3328417112a1ba427649138c2e253246fc3c308051b3636989130d9a237cb1b972891bf029439486d30c5e1dc44f085b11e191b3648986cd0a6a19cc33686fb19720abc97580a50e52329431787711e1a38442d888df01d625b265cc913194a1dc47624ca5ac6e3292366c6cd014a276628f87289227029439486d312265cbc4ec49138d9a244c65e80a50a763c343b88cb92111244e052866d0d9a14ec332973d014a14fc39484190042005c20e97530252244c975862f0b32166c39d81a08d9b19b43328ef72e5a1b3477c8f030e8e1dac78057538a7e028429d575181fa4baab44ccf32126535277fceff0832105c76d8ee908a63be28b2c2852d1144763019164881b25744e889cd07a605fc20649378b4a447449b49438c0a17fc4a148d38a6214b4469530188c23602714c0eb1c5118e69808638ae9f210443e574786f21c743969422a2a7454c1f84c8d8c5e106420e819519195b0685c9746921f17042dc890e923f00cc48f5639806624cab1bc1eb0c2e4222a77c3e30c663f0c90d834501594eb61c4840695ef0f741df49138b8216c448949fb8a2e12c49d649d58c161c7c57b49bfac72502c2b248e391c65b046bc49a985c658da4a6c0d709d51ca6019894d0ce6199439489a928a21b9c4df44c78a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x25ba485c54d275d23de0e9839891cb03cc37a85171c5d22d630781f691671b1c37f4223871e5772018c90b116a00c447288b321ba088c1c2836d11ed088e117823304460eac49348b3921622cc01849278e760d52472c8e5006122d645a890b921600c248dc73f2435242e86e861106da0e0c4858973079a437a485c6111216184486f8797079e22f49f188c892174f0c95a894e916b00c4308890b1236437c3cb83cd116a4f0c477492184fa1bd48eb90d8923700c4485838507d6246c1fa88150f7e07e4167866f0cce08bc0068015045a1b3c0518d45299e230248dc3e90cde19e49e18cf124261cfc1a282c71d61242e00f801503460fac485891b06be53444c8491b8c22246c45787651cea54ac1e796892cca268a48dc81d0f8e535486888e9029e2542485d10721a2053448587150a8622bc40e83f5003e00540d18611045e0d7cabd895521bd242e116831f11cb0d7c86e48b98c22437a459cdfb1216559a2f9c5ed0be519760998658844708cc116831b13ce0c620c6c613238100c60188945031a559449f418d831a23941c2891b079e554a018c18d11ca00c4abe891a806300c40c688e5070a554a018c18d11ca24841c2839f079a249c9e188b907ea205484c803121ce24a2018c523031a23941c283f51032223c40a90990fda22cc11182e5051a1d8c38287010516500c01887170e321b0c379865d047524860c688e5070a25243018921128a5aeca204921831a25244728385045e08ccac3892d2aca0f8c39d891b06ba0f3c0bb8920ab0f063447289490b82180caed881b109e5cc249fc93f1259547e304871b0b56508a678c6750cde4f0cba4493f86da0f2caa949218c4250f20c6d51f031a24b41b683cb2e8624fa0c6c18d128a0654490891b079e33c449483790e3a432ca8fc609127d33c6117838b2a3e0eacaee4921831a53244a2418d845e08cc490891b19e24f8c0c683e1071625241ae89290c0616c4ba34921ab0e0e2c494871d12420d7c31283cf045e08cca1e94d502ee205c1f1879306ba1cb49fa55878c4a53440bb83cf287a0e0c49054058b8e19624f0c9e1073a5012abac2d3280926760f6899c9e7305fc79c556587c208bc119819f2a2d25561e783cb12a95576301863a9cf31cbc73c5553ad2e24fa893c5b5224d26ae2df9552933b0fa447f490b933a561c485499daaca55d44ce4287850e201a4c8d55d132226ac1bb88f6abfb1c744c84e758e3a25426e7d7131ce9372e6e78d0904ca372a6fdc71d1bf535be79e8f6904ca35ba7adcf351ac209947ad55a18e3a2312ac3c8f302aa2392abac14f127d55be1178015003e08cc0d19623034d25e645588af0fde2074146839f07dd24ce499897892c7512c4b153f78c264fda695d6df1a563aa41328e92a18b5d4437d80e4823703ac08d49e1a7d243144f0556582a2054c49451278c4a05ec89355638a661942aaed55d06ca0d8447d555d91e60dac4c955558a66196295fc8130bb64afaa95c71d11e5541638e82cf1d8153f61e690c89e573cac1fa41b9837234daa6cc72d2889534611782332ac53a1e1d583529bf71c6c4ce4dbb821e003400a822d045e57f405380c1003636ec087800d002a08b411795fd014e006c13182711d52127c7528113020a37ea6ddce8704d63a4c24f8e8f020a36eaa67c0c512414fe628b93f8a997040497554c38d6249ea7f7d4c31fde1d0c7ff54c38e8a1d2c83254b5857e25a415c547f8a2e186aa2ec1191501514e08c8a4c9aff330c6bf40dd8022001c06e50a382fe0d9c39783d321453ce62d58f38a87b53f410753eb85ae50f2956c011000e4ab29e6c2d707160c729dfc60910114ca676a8ecd0e8e3b3a98ec62d1ae94bf61f291b8a5f710f428652f387ca03f410c52b5879e437a14ec60705394ac68499174a55b18b44e680f904354a2e30384bd10d149de1e18615273a49dc101527f8e6e1cc433d5277abea42047f952178b7e0e14aa947bb8c561e0c1ee877c838f071c3dd83f0a3ab5d3c26051b58c5e1de28c3c62d2372003c7e15127879e58b4107511da12245d21f6c3ed1a09442e30a947e937f182c0aa89bea1870d04a8e50a1813e02640115089805a119c02b94d8a10302cc021800ea02b427c79dc3ab04093c7ea9e94b49e071a1c2ac97069dff06bc4694efd80e2453270acf011c1e045469f45ff8bfe18ea002d0d1000a07e2706c3e92185380e2a2861d0af135d630985370cad35660c3819101a9049609291ca99731b6c05b84b8801f003c8504ca5801e5b3a646c00f2ae931be00796b29637003caae49f3801e5a724f7c00f25e5274600795869123003c44849cd801e4ad24e4c00f29a1271600789f29367003caaa4101801e04024d7c00f25f52686007956e932f003ca674969801e46d24b0c00f2995257600792b08cf7003c33d4023801e008a044c055036a02224acc6a300ae09bc015895904a225741b9808e92bb1a0498e879e92b3015c340826f00561f843f2915b0f4208ec1bf808e929b015c03e866c928701ac9564937a4fe4ca2499c9331a661144698493388d6117c76c4925a85a13bc219491f8c123852487c041086523b697e835704b1234e0158055011d233e0a081c9007a338a44ad3b90b35208e34486e88e531accaf146d3a4ee208cb76466d80ae5412332c05719ca5414149810f0595) (ReplayFast.packedGroup 6 0x3c2c3a98ed504be3a6c31e8e6d036e49f441588d28c7b08bc014804b028248141a082590202152e2818e0e89e7336c91f4225844a01e2061c07908f63c0406182278dfa3c720abd0bb1d85030e03c847d1e1648fc35f80290096331c34b8cdb1e3225a48b084d30e1218bc897407d8e9a3c2a03cc029009650b478c404d8d364d82014c0791e26013476a80c3005209c466c4029809a3b5403c8f132b0e030c03e8ef3009a3b5401480791e2639149008d3f26d21184b7d950d1d35030e03e8ef3009a3b5401480791e26123c780874f09f23c8478e889b1e3101f6014847d00fa3362057d6eb1cd901f6014804d1daa01e4789807d2bb634fa03ec04d1daa01e4789807d1d5e02bc4ac407d805211f48a0404d9d8601e4789804d0d42060c779404d809a4dfc74d404d805201f47578ec3018634fc03c8f1302ae42ec78e804d044b123c205404d80fa3abc01480c31a7e01e47898273009a458c6e3415780f23c4c1398e45005201bc03b80731c1e3bcc736846109f63bfc780879f091e456c85992088187010424b805183b64b72026c04d02ae3c82026cec300fa3abc01480791e2639142a587d50f620144026844d08c23bcc42d925b1332535c73640519c8a152c3ed87a1044a01f47578ec300a234fc77f80011e4a39b40d68401250901f603c8f131c8a089c9bf8e9b04ce030c0288d3f00ae01f40048007008e371c0ab8f210a961f543ed87df0f42093c33692830526043c0838e0e82af481c78c407d844e4dfc74d80791e26099c06180511a7e015c0148cc502ae371c2798f210d2e10dc23e848f1de63c0427c84fb00fa5bb2279c05700f23c4c1338e450052152c3ed87a10cda5bb40878f01091e4cec7924157844e4dfc74d80791e26099c06180511a7e015c7618e4502ae3c842a587d50fb61f7c3d0824f0cda0a4c087926a82af01e478980290d2e10e421b84dd08fa3c0477980b1822e58aa028ce45006a00a47618041092e480495381db252e02a431e89771e42383c73680511b8e152c0588786818700a476180791e2602bc026cd3f00820132057c0791e2611cc7808cab0051013622681db01525be40358f0108b23bca014c0791e263c2c0ab8ed5009a01e47898ec301863bcc0ab8ed503063c2c0578d3f1c8a00a4662868104e620bc757805709e6200c3cf879d02ee456c3ef81df047609441728325072a1004792482f80f23c4c0578d3f04e63b0c0618ef302ae3b547228f0b037a11d442d807703be42ec55f8f1d08f6102e37e8f0083071a8c34f8eaf1e3a01dc85d415780f2554c78940c39e1601e478994d100f23c4c7228f0b015e34fc76180c3009b3a6c026936b247d030e1af80590d4210ec0de8475005233143408273011e1e7c3ce8f2522b6462c200823b29c649f4172971310063abc1a08392815f3c2c76180791e263914020840b1d3657744a18ef30d421d4c76a8f252c6e1004416882f10661eb43da87e72c9a02bc73681cf250a0e64757832504ce487a057c035044a04fc03081b30ade060c9488325015e0e641c980a105ca055c06181f301b6371ab26cf0b00f23c4c3a697151e4158e60208436ac6f01e478986a100823b0c93e8e6d26624c8c24981272c5b3c04b15c4fb1c1d544e8a08eae92873b0c02084812a263c0403580a71286049c35b8e0f09fa3c72aeec0411d8601e4789844d08ba11bc7798f012a2701ac09980a6881701e42058f12842b041c10a96b688173c2ca68840b247f1d34790515f856e544a66cd3691d3501e691b915f1c1e1a3403c8d3f19b212648c295dc8223383c66c8ef30d1a12640885163a47e3c6203cd15f00f2383c3469163092246148f595dd9e3a140c77951639c1e3c0427d916280f3457c70780791cda01d477995dd0d1a1244088d1850a063c7203cce451e1606f48af807b02ee077c03d8f0b02223a6cb158eaf00f20994358847f157e47b42388f00ac57383c359807723da588e77995dd89f63c02088c07b1e16383caa28dc70222577403c859f2e261acc50a91ed026d577623f9368a2bf559476193151e023c64248812b22bd4c5676184f91e3a0abc98a5163a2c63bca98fcf1d262b4acc78c52098a963c824a6c065024e4c5208bcec3022e371c059812324123c6208bc0e7198a4c7c69f8473022e1bf44a6531f9d86019409386fd1e3a0abc98f84971e163b0c3a98ed524d749ac79255dba402561e3a78f20aacb47ac7794cab99563c62ab0c4dd26f5233e3558063119e1f8441682512dfa3a82aa9c7531e15539e09393138ea63c949898ed4a9a31d4c76a54418da624ec6e38ea3a1023912268c007229902de05b84d11d453cee10d82190bce3cea2d0c02d08d61682a1fc00b000e069a95fd69b0ecd4a8e1e783f3257e437a701d3e91629169e2d38e029c1b18cc7064f3987a63ce2296c60f0a5927560aa89d49987117c66151d784ea5bda481c4651205454e1d9964c993700f464d477b87ae1dea4d0c3b5134132e626b8cb8a20f121c951420b87a2082a87dd60b2ac101f602b807c93674c3c4d948a1aa4e2282637c3c518dd43161dd96a8a11318cca734e2f8c5e49fc3be42df85be1c4a678c78522f1268e8a9863a93230b740c38dde92ab0d9ca1f494f846208cc57b494982fe39ba4a2c687211124fe33a866f218924b666488fe925343ec7574927a2ea)) (q (ReplayFast.packedGroup 6 0x13474d8cdd1e31013678c80031e26099c761804d1de601ac03f805d1e161d4c76a8f2508022f4486383f480bb000c78982671d860134779806b00fa01fc79087e1048e49cc72280891daa4a9c707805d1136089a044c0031e2600a4772917d0fb6209c64b407f80523b940018f130e9a327c78592731c8901f60148ee50072000c78982670cfe447c8ad8c8f19ae08ec25d82e50e3e3c649d58f20809b3b0c0148ee500063c4c133807b198a01347808133148e01fc75080890fc201f2044c623007219fc88f8c8f19ae12c43038545084e047c2f2407f84ce20cc3f3807da49a4892026cec300063c4c1338523148e049cb154003800634fc761807d1c8a00f402681d51102383c03f923d2df201acb11407f9d86000c69f807d1c8a00f402681d51102383c24f848d2c45013603e8e4500fe3a6c93680031a7e013475780291dca3b54131808b1e1602242468ef319a6233c736408980fe3a6c0268eaf1daa098c03e8e4524da000c69f92590111022e03f8e9b009a3abc76a8263000634fc03e8e45007a49b425091fb01134d44736407d809a3abc03f8e9b24da000c69f80291dca022476a8263265a327c7858f2109421a2c03e918529ee3bcc78e84f91e0102260268eaf00fe3a6c761926d000634fc0148ee501223c2c781882123161b5424f848d1e023bcc27d8ea11c1e15acb8984f900ca049c0e78f1d264656ccb4581a3055e002419e82172a5901fe0018d3f00fe53dc780407fa6b21ab478e80031a7e4974081407d80523b9401c804d1d5e098c0018d3f00d61ac48fa9273216a39b47228f21036204fc2af87d8800700a4772800308d6119c03f8f0a8007022478c811700fa3b540268eaf00ae00a4772802d042a099474d93630f1e4e8c7228dc705ca0c3c2ac81bd1e42484441288290f5e1e8c00180c50115085608b807d1daa0134757805700523b9410a8e9b26c6391449b86831e420c3c9d14215809a3abc78e86a5022e01f476a805700523b940168cc70d0e3b0c49b8e45042a3c041128dc72366383c9a4923b02563bcc9ca8e6d039601b416482cf05260ab41fd824f077e1f9493a883128d10896021934d02621384164812507b2553406f4215822e0134757805700523b9434389371c8a3b0c352802d0da64d3c6e38e0f02460894a8882c8822f3c2c048d34b1e02022478e8091266a040e27c8ef281231a2478c40899d1a3c6203fd34b1e0101f60268eaf00ae00a4772802d198a09a40448e9b00fe01f43f087e5223e1e844189243011e3c2c0d681bb036a3914736814123ea1f747798f211d421a0c311918d245e12c430385530d9901fe0448e9b00523b9422684551de61ac403f407d809a3abc134805700523b94016807d104220a48c587a32486023c0468f0b035a06d408781171cda47d47798ea10ad6490203ec0891d3600a4772807d1de6024473691f500ea3c2c8ab92191e023c849d183171c8a1094aa284bf1b8d02460268eaf04d2015c194933d04961a94149931e80fb022474d804d1d5e09a402b80291dca00b4663887f244a487c7368293064a024441987a3248601f4047808d1e1639140d6810f009205040b883030626040c08bc0891d360134757826900ae01ec70a8227093649c2081c06d042a040a048c04d1d5e09a490f8325244a0a4c43f8e6d1d4215ac78c92b3052a534c1d44089809a3abc134805700523b940168cc50d0e022449d8e45022e1e7c3ce911f22b61f7c8c5923119ae08ec9ad860705ce0894780809126923bcc912921f1d4209f419385450c4612c440640919e421a2c0148ee5246212ec3ef804d044e024478c42279d5e3c7414a9352844b00a47729231097601347578ec300ae00b43698dc71e32010c93296f31e3a4d3c7074117809a3abc02b80291dca022449d8e4504d20d7c016807b24865c74047808d1e1639b40d6810f028247d477981171e023854a20800d2ade338c2b5882d1d41045e0148ee50d0e126c08b823b26b60b9479094c72169045e3ed8827262e48c2044c04d1d5e09a40148ee5005a113422a846b08ce3bcc7858f010d6247d473690b51e424d6c3ed87a11e4a0224088c64f0187043c2a0407d88aa5bea03cd71d04de1f5a026d2291e3100a60148f13009a34fc761894d022100a60618ef3009a34fc03c84931e0258ac0148e9b009a34fc03c84931e023b0c08b8eaf2596089a014c0290c7a01e40268d3f092e01f2061c04d128634fa026c04d1e265594014804d1e261a3402580c31e02124421b40c3809a3c4c27d93151c1d02c63468438809b00a403c804d19b63c84058848f00f902c61128f00809b013475780c31de613740588f00844b013475780c31de602c627d8e0f00de0892026c0b1009a137626d8f18809b01e4058842d0d0200a402693611d35013678080b1009a1e743ef8ce505261a0403d81171d863c9478c840109ce04dc16540b180f200a466d8f210e9a3c2c23e848f26ee3bcc78080b11d35013602b826d00f2113403d8029009a3a6c015866d011e06b434d848f1e1606dc73684f30282012c26e84d9114e45ea34dcf01022e3852026c681009a00a2340c079089a00a476a89591d361d3c31ed3391e41030e03b80c2844b3b0c014804b198e089413a82731daa097c74d4225844a42ec78e422581863bcc3508079089a00a40258cc7044a) (q (ReplayFast.packedGroup 6 0xc4479952b06f2439c10bc08d293625e210acd511eee3d1c1328d7c830708bc1168f871eb209946d8415784c63e1208fcffb1eee099c7a34117a7c2512a088c6731a263ccc1368f548207199c33c87250222040c47489511cea0ddc7ff411191f6264c1bf871d1ffd040e1178233079e4a8caa590df02ee204c40a85db1bbe424484c87632a5639d48bb95fc818714c464440af87065d0a048d1b10bf5023e45488af0ffa2074a24408d86f243243b1839d27b501f61678015003601f4b63807d011a0ffcb2f407d811a003400d83c301b60ffc1fd807d1dae37246dd94ce811b199c33a86e907ba022a03ec07d011a232c1fb83fb080224b2046c07d06be02341e583cd079e232446188bd25d6485431982af068a042a046c3ef102a42643b3860911ad02263c28f1a80fb0b3c3378667045e19e4116807d07fe0224460894f0d9e1c94ad08c9d1a05022e66088fe81130ffc460822f001a0054116894f0446028c63e407d80fa01fe1e093d080fb2304462866f0cce1b3c363837d1ff501761be8f4480b30de486540558c06437a029c5ed077d013692d96c2805b171c8f94029869a0d1c1df40038e8600060148ee500063c4c000844d08a611942368ef31e0234fc0168ec322825bfc494402d80063c4c0148ee5000211b469f84651e02114c779802d1d365bfc761402d805a3b54000844d00523b940018f1308ca3c042298ef300fa11b469f806b08d23c2c761914102663abc92f8e4522fa1f543ef933d015d00b60018f1300523b94000846d1a7e119478084691e1611340ed96f91d8500060148ee500063c4c0618d3f005a00043cf911f191e12ec3768f188003000c01480c3009a000425684a71e023b9469f802d01163c4cb8f8e0f00e2014c02b8eaf0d7e0152029c003009a00a40618001094e12b469f80531daa3b9478991d71cda162c016808b1e025c7c707808f2dda06b40dd8dc72ade3a8a029c0c31a7e000c02680290002129c76180891e023c4c37e8f1d1e4a1004029879d0fbe01fc16340538006013401480c30002129c7808ec31dca34fc016808b011a5bb470a8dc700e24c2a000c0c31a7e00047798059011600a4772802d00a6023c0d680031e261a8404888212316538c2b5804d0952017429985d28123000c78980c31a7e00a4772802d191e12ec02ec0c31a7e00047798059011600a4772802d00a602340878003009a12a402e853e80a7000c78980011de61a8401480c3009a12a42888ec31dca34fc0168cc50f3e1e7488f918b2dea323ca7184bb0c0e12c42a2862310d63c94447864f0a7e04ac70785030e01000602684831e1600a477280c31a7e00b404580031e2600043f087e5223e1e84b7a87530b7e3b54044808e800301342418f0b00063c4c04580c31a7e1d347908ec300a6383c09580710122040c6e38001035a07040db81bd1daa39b4722831110b605047578ce50526041c004817082073b0c0618d3f00063c4c91c92352e023aba048c0291dca030c69f802d00063c4c3cf911f0121014e02684831e16000c78980291dca030c69f802d0e9a3c840298091991e12ec0484053818634fc04580031e2600a47728053240639143a68f211d8620a43d1928326e2371c0e081b700863b547368f2526d6216c2008e9b0cca3aba02ac055225e162c73640c39d863c6402680031e26030c780849d02664c4c78540c399ba3a6c0618f1d25963abc0018f1300523b94045804d11363c843a68c9f1e1639142458ef309f6233c7078127242a541a061c0031e26013437e8f01093a121c7858ef329ce152a045c0030d8e3c4a03ec0031e261a8ca89404d80063c4c0148ee5009a34fc016807d223e323c25d96f522b619fc363808b1e021bf478e8f190db2226c3758f210d2a1c7c11d8e9a8117013469f807d00063c4c0148ee5005a447c64784bb01163c2c3a68f21012332fc78c408b809a34fc03e80031e2600a4772802d223e323c25d94db1e4901f60268d3f00063c4c66387e11d8601f413a826d04e63b547578e9b22823bcc0458f1d02ae01fc008800728264d0c9b983348117331c28184f91c1e3c04154812b00de4a4c12f407d9d861f843cf804d1a7e00a477280031e2619fc03e8f0b19ce1d343a98ef31e423b547928183080202249b88937035a06dc7228e6d0622216c1ca8eaf064a0942044c05700aa3abc42d8e6c80fb1e7c0148ee5009a34fc0168f2500fa06b4047805700aa01647578e6d0c023bca03fc0031e260a4c1558ce51d5d01f63cf80291dca013469f802d00063c4c361807d1de601fc78e86fd1e02193c2eb858b1cda0154061808c80ff00a4772804d1a7e00b40018f13271a383c029971f011a0444780407d905a1e7c0148ee5009a34fc016805929c602342b585230bae193c780405d8c9e3c92026cec300063c4c0268eaf2596017478587531daa3c9420087850c561e04085833b2a3901760148ee5009a3abc03f8f1900fa3a6c03492731c8a327c790805d01123b5202ec05d1de6076c95396f92c5901fe0268eaf00063c4c03f8e9b04e23b0c76a92cb1e3a022c78581db2df2102a045c04d1d5e000c789807f1d3609c476a97211c8a3b0c9658f1d00ba3bcc35080291dca207c410918b24fa140c7368e0f039e3e3203fc04d1d5e3b0c03ed34100063c4c965813308163c7202ed513009b) (ReplayFast.packedGroup 6 0x27d42be862310fd20b629c848f105a16948e2482d8e361304305840f082a158442a88a927a51c9626081e7091e120c3c388bf0a721e0c32c940512ce16944b586230e4913063c3848f0906103c20984c1117e247430a911528a203044b2860d0f47512c455877190821322260c48f081e105419e88450c1213042b3448f89061e1c2078415119a256c29c89cb091e24c495c85a50f45159e38d87a0891f120c466878712b6272c305840f082a20b447e85cd01421c6c9e988a910aa159c0a6856103be16ac4364483890621644608771126218ac3ea848f138d1ec6308840f082a1ec2460c48310b21dc4498840f082a16942e689cb11fa182c3d847718f0e120c42c895b0c2a4ae401685a50b9a4bac90a89cf139623f43b88995078a4b44213939c90b31e1c207841508221e0c3dd872d10b249bc32c85fd0c2a25042d285c7123a251cafa81770afa213438d88bd90a2158242cc7bb0e5a1e0c3c3926f0cb2184c2d285c7118205dc90a896712ca22f4b7388589183105420888c1117a27a44fa857d10ba1efc67448c1882a10444288859109a1f1c2be8ce913d922f6308840f082a1c6c2b0489190a6158a3d8c71b0f623412440c611081e10549e9871b234d21fe341885c908b0cf44a044c18b5616fc4a3912b11cd123e20784130a56186a241c5330a221e1c42284cb0de214cc28887870822104c2418965067a3fcc49c80e703ce184428488490f7e1a0c31189ed2256241c68289e88907144420784130906183c06384c3108222ac3b3448389961bc43c185110f0e130448e910b081e10442478483201d1306207841108263fcc073860d0a123fa426048458c56103c2088413138e256c30683e9098220ec4228841108e1f1c4558ce912621854b0592eb01ce142437a898301fe434c188899490db063c4e7486b8822104c313914704211b3631281e9082a104c2d693bf0d99216e31380eb1e5520c62998615005920be1c294d4905b57c44e546cd90ba1b32415c3cf042242441c292c09053184cab1480d922216ac48648038c26378a3c3c6270f0d1f76b0d944a8f0f1e1c0f4862b0faa1f663ec8415082627a4306942a8fb3105420986090faf21a4b1347d58c2644e23e9c1e9082a104c4348813114653543a887648f831cec2cf47b1a79e1f023d7c40f082a1e8e38d86090f43469c9eb43f1879e1d943a283f08f0f07a42d285c70b9a1e1c488890d0f3f1894392c6090e491e1e2e3878710a61e7c2d286250d9a218c3e98cf30f4217f43d789cb0c1a1e8c4f447af83d2105420993be8f4714cc93747a18c4a07a4341479f8b4a103c20a89f50f3b1c6c30485608f0f171c2d2885d0f0e176c366860913e91e1e2e3862710ba16940f486cd13ea1c96207841508261c6c369d3cf10d91b3620a841102f615e2361c3c123751a963b582c28d473fec6d782691f091a6e1bc89e08d0f380c585468388261054404468186da0dcc1b38ad68cf70ca497880be8cf3057c1944675808659ac0b646738c5a19be1568fc28cdb0b94333c71d2cad17660f585d90bf51996132826f1ee918f6a1f93308c0351746174503a2e6140a2f2c27f017d0126024964a8aa70ecc705454ba7fe22aa281d4d3236a0692279c4f30a062a640aa8af48a07053c0a98b5a89e72cf456c8151185513760909602893b1a4436d822e801b00347174427801a4202212c00d2559107600690a0881700346ac43a9801a49fa1a6c00d230d0d1e00694ca867b003493b4329801a107206ac00d01a9003e006800e864f00346524317801a3232188c00d18dd0c3e00689ee860700344e842ad801a224214ac00d1399097e00689c884a300344e2424b801a26ca080c00d0201091e0068996846700344b04231801a2572117c00d0cf5008e0068022845b017c91142279e7a3da41338fc0844b07fc10083ab0447179c7e141838f0a3f2a081c615292d022e3978000801b003433a86670dd23af203ec12725d5015602a8f7f04ca369a02ac27304ce356a018c2651d4d007e1e28cea801b19d4333801f006200343748182801b007c33a866f00fa003416286fb0cce25cc37a86e920f100c600f86750cde01f400682c50df6199c09981270dd2415c83c84fd1c65007e33a800d0cce0ffc1fc86e90115006e9589166802b1b1c7bf8da704ca3d3a006c00d12ea19d433386e90cde199c117822d1d563a5413386cf1e1d0036123801f001a23a41e7805504462452006c01f048e19d4333822700621ba411283cf07e6204c8488cf3001a08c400a801b0c4e45d48bb820f02ee08cc1f389f30736040a119c22f046626044c483e32a2d089e12583cf0c32089c4c683f32126249a125c61912dd089e31383cf045e08cc1f3897b07025a24a1e89fd02ee05e4a8b89ba803f007cba8807c803f19d433786fb01ca091c3c2807d001a007c01892eb0c2a089a123c24b048e092c33a8667045e08c4116861912de189c1e783f310262064848888f124e08444c680e707ce0b0c4bd86e90de23aaca2a8e94849f147c644424b8cea199c33c8031293e1c943748dfb1e2d091e03e8785127d089e09188a6844b01f40188385044a030406b897912c5089630a800d003e229a111c07d0cea19bc0068231002a007c00d803103d6185411183c51636229c4ce8ceb07ce04c409188e9120a1bec47288ee8447)))) (q (q (ReplayFast.packedGroup 6 0x103c20a84130c2a4e8496d80c1029a1c9446c8607098600742b14725a7821e1a28ec40f082220c223cc4d90b4a0634207841108f2215c41c851d0e4a20c44eb47258f0e031c26c85a5031a103c20894511062234228ec47910ae20e426c85a5031a103c2088831126911e626c85a508f21e744a04479818e1e1c23c89e928a2236223cc7870c2a4b6c0a684d90b4a103c20a86090ac5031e26c85c90b4a20b428e8725018e27a44358906818f1c9428e878709b217242d2840f08261ec44868479106e20f406389412742030430684c2818f103c20980c70c1e130a3d8c4d90b4a181c3d888570f391ec6392851d0f0e13642e485a5081e104c41c884108f2130c06080c72742239a392c51d105a1e1c26c85c90b4a0634207841313ae24044ed86070f621e7449a88570e4a4e8228ec18d105a147428c89d6905b13640c6882d0b92276c362890d010a043c05586d51a7120b626c85a5110220b426c85c90b4a06344738935106a21ae23c8837108b214c3cec40f082a1e7241ac18d105a147449a482d8f0e184c96d814d09b2169420784150c12158c42a88a927ad1e1e3c38477031a146c4e1478788ee1e1c4ad84d9031a270c1f488f3242a163490d86c511dd1e1e23b84d90b4a172447e818d138618a431384110826234c41a9091108e45dc28289ad0de2574226cc4d908ee06344e186c50f0e16ec4e544d98c5213643c1941a89b3103c0c684d9097620b43c18f0d1dce02042198f15008211d46a0482d905a13640c687d9126920b628b84d98f0618a40c6840f1e1a3b9c32a865909b210c43c589e90d2e391c2ad8f228f0f103c20888448e4b210406084c289831054208882c88ef11dc3c3872507ea205484c93d713d111de23b87870e4a0e141bc8907293e266a23bc7870e4a11dcaa596dd07ea25944da838527c6241a23bc7870e4a130446a88930a5e1b142078411103220e423b85bb13d113063c388930e4a13044b292eb2786039c4c2841108261b1428d86f520fe584c28444c18f0e1c9449c861109811e1e31588930c2622742d285b30ca614dc47288c110d6237445d97450c221e1c45f486b913a224c2dd886b113a230444985b30b7623c2460c8c1112523963158613113a169432985111126170c2dd86c511ca23a447a90e321cd23a63158613113a16943298537112616cc2dd88e911e30fa4a5d89f491d32364435c86b12cd227647888d70f5e227447448f191261b14315818d07d223cc47848ef8c56103c208864f200a23bc81348f3a5d64e3484448f1881e10447758ed91dda23bea06919c91d31ebc4a089670c221e1a44ec89d070a0de44cf88e5a61e243244ec3cf11261b14315840f082222743ae872d29aa206441c888f08ee14bc37f86f10f020eac675886c913b4ff444e48d78f5e259a449c18d11ae169444948d7831a1c944eb862b09ff184c27f865291a7103c20886c50a3611da460c5bb118105d60bf932b02ea15e2467c04723fd21ae28e886a919b110c8a6865f000e10d2435c3cf10d5232e2cd88c98d760c8a461c40f082a4fa439091a69183170c486486b81d621aa341c68326f911e62078411010a11e2449c7af13b521b63d788d8908b3b7478291eb1dd51c9628b840f08261c92418c6c508ed206e1f4834c9023204444947d9881e104c30d4787879e07a420a84130c4e202c40d83f2898307a420a84130c4e50aa241c517118906360c6853909061e1c26089670f5e16ac2df896b108a21b2260c18d0c5610ac1f492eb242a582c07380f5118613042d285cd09061f6430a83110f5e261ca7e899e8fb3105420988310f5e079c308898713ea24341e68623070a528c1f744c1831a10ac29c848325721f5446080a1052a5314025973f06be20c40f384c11316188c3ec44c1a32e205484c93d30981231637a909c91874bac073818d0c5610ac29c85c72e8a4ae43ea88c18822104c26087af27ae16fc45188f1120e211c37a85170a1113062078413128251fc4f4418d831a14cc288840f0826130446a87258c1a5072260c18d0a6613043928797127121fe1bc969a8e4b1c940c6853309820fa43168511081e104430a92eb242a039c376953f211e0f14378899b0f021c74225903f23a6402a42cc42704051c960c685330f0e22fc4b284c18c1a1302247c71f137d0636247818d0b4a171c2e688590f5e120c3c384150822259c4a0890d13ea18ac1f48385242a582c0bb83f51026205442690990af2512c2ed872521a609444cf48598b9a169424186110f5e2162260c40f082614aca0e418d831a21fc26092b907d252ec47389410b7e1eba260c4830f0e21b41c283f5102a4264a2584c090ff120c247818d0f0e21fc42248b7856e0d7243fc61107d252ecafd8859921a0e1478f484592ce4f5cb3395f1115e254c475881d2dba255c406c2d707164b7a0c6c787108a2164241818d13ea4f5c3d795f1115e203440e93e32dba26e20c6c483091e06349ae87258e4a27a2436c91d020623aa42cc78710624ae4422c96b0e4a259a418c94712821c962d587ae8afb0db4b4b44c18f0e24744188964891f1e1c45f88d90f5e16fc2d588b72e8a2372241c48f0e4a120c2be84c111b222042d585bf11ba44ac45b482d8d0621742bc457d905a130429c86110e4a123cafa817703ce105420887830f761964a02872d0b4a) (ReplayFast.packedGroup 6 0x17842b189648bc34b6c2f38411082613641ed909f02ee039c17a45138c3a144cb7045778c3a030420784150822104c46c89e90a52130c41d884d10d215e40f481770aed169e0b3801d0b4e0594284840f082a1044209861d260632ec65886371969169e36689f88ac707a431c45138a52103c20980c10a25142600e86030c1a27c2264c18703220ca2112c477043217fc11285fd0bb6178430190bd0a110896112815f02ca053420784150992158c428884d0f0e059c00e85a70d9b1b344d345a782ce057c0b2814d0822169c0bb86d30f3f1dc479d44c992ce1dc49754225803a105420884c913f2259c4f4861d0f0e08940bb85792236512a264c01d0f3e27c44b884c9003a103c20a9477134e1c842b091a5281d132600e840f0826030406980cd052a4bcc4c784c90fe251323cfc61d082a10443c394770f3e21742bc8177044a1b344a9479f881e105442990990ac21c84a25899a8f0f030406980cd0a1e103c20987a312c91c9641f88550f3917fe10c85ff08ed18de23e84328bff18940f4801d081e105420985ff217a51dc2fe80c110d220ec28284c913e117fe31281e90d06142600e89f90c6e269a10cc477003a185c2ff80d7217a25fcb3c815f031608644b8862313f2269c0f486368433053439286d2831708141d58771043240540c5850905291dc607c80f500451b4e20a8967123e254a2ffc5ff08ed1a0e0f486d28bff17fc46c930f0d9a231a2ffc6830c3a1dc430b878712ce59e43cf89cb0bfe44523c3c6830ee2180c30e8617081e10542088413261e59e43cf86cd132a254c96d9115029a03443c3479f8c061054209955d2606220c1d093548f0f158c14a852110a24b6442380e70a0d1dc6392868282eb105420881748e4b07a430e86d38826105430193028d070074311868312e207a44fc8637261e269a341c623003a4c3c34189a68d9b18244614683803a1054208921502ee15e442e96e513f118de20784150826182439086d28bff0344287c295242911de23b801d122e180c00e891708221054287872d2d0e446443d861d0a3e18da287c56b0d9a23e42ff8177034a0fa428745ff803a245c30e841508221a0c2bc817f0bfd1b3600e89170c3a0f8c287818d0a0a23aa341c4150826217440481e90bff4854475450f803a245c30e84150822104c2bc84c110c207a43ca88eb0c66534c84f86f101ce143a2e8c0f92971141620a841303d24c0a23bc4770c3a15ac20a84130c0614149814589882a104c4d183a1260515de26c89668a2718ecba784c288ef11dc00e89f88a1317c433d4505803a103c2088cbb196a142465844d987b6088c96d44778d9a007420a841109b2252c23b891c89b3007428284d912e1142623e85d08a0b18242b5801d082a104c46185d30a0a32ec30e93028a0b00744d383c5003a1044209811911c2485467592eb02ee27c4073851705e9136630e85ff108a21e223bc61d0bfe21dc4268579031b05dc90a401d88ee00740c6850509b2251c2c4850889b31364289857708ed1626a0b85d489b314142c484d9031a169428485a9221624d2284c5050b12007488589468a0b136400e818d0d06277c2dd86830a121364305840f082a2244282450988ee136400e815102aa2444a4a89a48a0b1414341801d08ee132c37885131092104420985090c4e039c975896a8a0b11dc26586f103ce144c26c84150822104c9df88490a091a0e39287710c4a136430581e70d0611da3b8c5ab09b11c9626c818d0ee2257c2d587248ee3136428984770b5215da392c4771fe6039c26c84110a26104cafa817705e915de26587bb0de21cb42bb45898f0611da289c4770a22144c2fe926e8a2711dc3c1801d031a144c4ef85110cb2169423b87bb24de1cb430a893503ce188c29645138a2211dc93786150c26162428886590b4a11dc28986230d071eec396852c8a27007428989ec8b13079c289893888ef11dc2c488fd09b20634208868303ce07a4498895b293e23cc4ca87210e4e33da341c4d90c1211dc00e89cf031a270c2d4868312b648540bb862309811a0e26c801d08ee273c0c689c30b521e7a2c4c477003a273c2c4893103ce13643058151081e06344e185a9082a158c42884130c4621a22c4c68309b2007423b89cf031a270c2d4840f082a10442c4895b242a05dc304856310a2213431185788d07185426c8477029a054c96889948b13136400e84770d9a273a26cc4d908ee272a2bbc4150822104c3118505297a15da296c41508221a0a26cc7bb0e5a13644a0861107ba079c2969495133e06344ed801d13ea105420887270b661c742c489670c4a1a0a2c4c01d13ea06344ed85b30c56104447993e3206226dcade83671fc114b626c89410f0618ac0c6801d0baa195432c86130a221f644f444d9803a06343c194170baa442a063c5372381007626c8787018e007223cc71b0a59007600e896709b21724486878708221eec3c191790b1a16244db81791cc1007600e84d90b4a2202063d5f50b1a1eea00ec18d003a031c28d8934818f1e1c9e08479003a1444063878711aa1476309926e88f300743c384d90b4a063423c861527424b6c060814d0a3a14944ed451d881e105420986070ac61dc442b4479803a06342898934803b13642d2818d08f200744a089350f3a215c41c851c803b031c3c384d90b4a)) (q (ReplayFast.packedGroup 6 0x1b4c2948b1701d6148c26586f1211d14a629485308c6f14bc31b45299fe6039c29446d396c603fc37680e12c791b461888b552be2318a31bc0850d8a57aa188c531016e0c4230fc1b71cdd0c4607f85310c3e2e9431b862b0a4603ac3138c630c121c6c3b088a3115642443d4820d211e321c37881b50622042a366c60d0d9a1d8438d8c628d9b14ac455888f28062f5a341d057197e4162339c5bf0e3618fe8228cbf208d18ee9bd878b221918e63278edc8c6f03fc6018ba522ea148c37a90a70f9d187e298861f01fe0cf429192fd01ce423c37894d30e5a18dca408c628c6f0cf41b9837f1886309c310c3c50a59187e298833d0c3b300c302c0ff0c071bd407691d88bff18449ee4531818614c428f80fe8bc32b7c1ba8ac286ef0e041bb8bc68b731e5c54f45318a62030c07f879716d20f0c9759215276e16e463b45c18e4e3c222dcd1170c2e2162061c0ff0c3e030a2d8c36b2a5d14c607f85310b4f046461d82f917cd14c607f85a701fe2acc29886d08b4f188406145898b7e1c6c9d993d28aff1c6c87940598e3a016212cd48904b201cc96c457786f25d022b4d61d004502de9e493a10c2a07ac31584cb0f7649bc05b8563a8e617ea10bd0e70e3a085a296c615273a080c02183308a0b0f149ce861525a205ac198953f11424b22198c3e10ce602cc8dc43118e5a5202127c6270dea03cc8ba914527f103fe2828a3b049e29e41988a1501fe176c2b4425180161532127c5051476093c7f9833d01ce14b4514424f81fe187c54640ff8a0a28ec1278a8d0c5a158c514833d0c2a29e41f4833125d6582c50a825101fe0c4453183772e9909462828a3b067a29e431683e92c16295c16591671d7a2054376909904a2439c53145638ac629e4308850514760cc450a8569870a4afa2b1c24f151a141451d8ff301ce14b644b8a850a53184c265926f0de214448474521828e01cc0d345058a0a29e41e790df0c122a22282c5050a262a34310824e8a2718549d0878324de564478d45059452141453c85098c224ad2282ca290a0a298cb338a888a0b28a486c88ad211614145469495142a34145444505a1b222b442786112109104e0848e10866318cc85c8a6f25d648541e5836d06625a5c544421990021fcc1e58218866305dc07e96dd102a0db4409909901ce4f5c40087f3079630545f1821984920cc20bac42f2989007600e81750a1200740ba841307d2086220ac6bb0a09104e0ba85210a2600720bac175003a18140f384150826187c9814521803a18840ba860503ce1054209880b115a43640ba4219a9760862282d12f0896130e03892ce89831dc484f447782fe1894a1e440f87c61ccc3c043f183da17ea0c6c2d306ce509a00ec175003a0fc41f4818d13fe52ec48b95f113f106360c683f1803a25c431381750c22104c20a81e710d2228c409801d081e274c3e994d507e2130c29689fe88231bd41ea9484831b188c0c681750c22104c20a81e710d2228c20884c10e861d92208c1750c22079c20a8411082615fa207c01d13f205d400e840f0e3611dc48b8d05281615a223bc71b02ea184400e840f082a559cb3393d7029a269c454838f0232215447085610b4a16ecb9f89e482eb186400e89f90c121c6c0ba85ab13fe16fc48b894b0b4a11dc4d38505261e23844f8897d0d8e500223bc01d0c3227e430481750b5627fc2df89172e8a25c40f48415082611da28fc78506710e961ed8631074a246228ac0d101b2008a10cc5c10431144e2dc89668a1316c4284418b92fe035c30b967902be062a284c5b913e90d861b090f48a0b059c99994770652064c04a81de843316e4486419da22e109c96d4175843205d40ce44c3803a0d7c1b68379070a26f44d39595122d0e962138fc2833b00740ce89ff0a0a27d20cec513074a144c26188d710da5d1490a819f033a066497583290ee2180c28496e103fe0f141ca87af121a267c1bf866c8a13103c208814d009605ac39385090e36406c2c5900c8a1324344db899f06fe5052261c5130986259c282c79d10aa22a4b8b44c38c06130c86988ad109e27da261d74507d218bc301840f0826130cb058531121a267c12889e923aa5b52261c79d10a6325223bd0d31146189c43442258a9206640b192d68433089400e894b043224743108504874b188434142198432007428f894a843300744a5863f10ee211c97580e70822104c30f850682eb007420a841108ee08644a5861d02ea24743199215217205dc49785790a12218c1d083a5100a1cbc1998371124505d610c817512620f740f484c3003a252c30e8477082a104c284817702fe24bc1c6852d10d21cb4451935721a624aa284c219098600744a5861d098105d610c801d1296187428a8175125e130c1f183cf082a10443e4863b0b1205dc43b835f109a5a1c39685088a2b086448e801d0432252c30e84150822104c90a92eb02ee039c2bc88610f2a147c2834509a6ae0de449544c38432089600e86031295086623b8219044a130c289861d0a125cd446a45098c3a142428a89c70a5252b228ac61d082a1044aae858910ee21e442690992d0e1d148c94513803a1ebc4fc44c38b4e142400e840f08265b84060851311c227c428a85190985145600e872513f1144e2d396e10a1215dc28988d50a2a5b42289c5090a26148430e84150826) (q (ReplayFast.packedGroup 6 0x370a006c3dd001923667af82671f55235e0e781cb009e1b3246ac71b17211f060ca87c091a7179c90548d18bd2179c2cd48cb8c5e5742463c4ab094a1a348cd48c39d4a385c76548c18d1a48aa45fc3db225653241cb84028e6b09d46b341a18a8e068216fd14127720d620d0c73505bd037644480dd2cd6068245dcf6d1f8a099c79f489d83ca336c2544765aa521d9413595f28ecb3a4c1318ea882af01048e1411f823e055c13582711e651a8e35187651afa09b47bb48939d1e224c13882631ef5224e7f282671edd055e0ab8f54835306a468b8d2f037e34da448c1ef22a11c4638883be910711d42348d8090f321e478a432b8eaa0cac3af488181d603b45be487f89460104255486f90de486a43dc73b06b121e62298ef490ef16742cc81932541063e975818f0c62232c8f8487187363b5a437c58d2429218e0b788631c8d21b6020804b03bd21ae025817290c732445138a13029e298242cc4ab01621292429c3cf2cb5213e32f8438908b5a44506483f870a5a1241dc6df106f02ec25c468190761a0441b483b8d020e141bc8ad490734c24402483795c60dfc60d48358e3a1c6c612483186e62f2a416c5e9266d201616b835c8ecb1d94351449b892a126c27647f789d633b427745658e3615923f8d4b312064c0480247d38bd602fa366c1930d991c360c9859b00d6077a385c63107ca427c7e18199020105762e5815c8dd7504ca4985a28d9b0624011461d8312057c0f045e18b96008c20e94a48a630d94aba41718026001c0b844cf899e14fa290cf292c622c12274c385069f54f4682431d870a178216cc6c528110b3629082b883870b0c14086ea81871bd48ed40b78e1a05242a64059869e1c3ca8d40458a62016416680b701861b3402287d30e4e1e0c79140db8cc64af2022c3d903860f041c7948b05b2030402287152b5a150a022c61303e6011406d801903e209fc25a95370a9a187438584e926fe0c723c4c14d11b51c2e30986470bf518763c7831da1b20c7cb9988ac85b30c7438a92070a8622b484590d1029a0b6432784ed26fe1a5c38542d983ca4adc16b82d90f110c7630e90d9115a422c868814d28620c7c18e937f05b21e2432784ec8f1307840f280670355187630987f721b222b4845861d21a2053418f937f29d21b6c275461d8c26191c30e460580820792298c1c300b2030c16685310c2618b41ec87832cbe5c64ade80ac8a630b3405b81f30186070c02c80ff0f065254b2f87d30e4e03842988dd6859b016406182cd038603fc3c1949502121e243e986048fb317343ea46cd816e016406181c301fe132ca4a86f127e230ccb338c72859b016406182cd038502de06181c300b203fc05b86cd0fb2505c58b8613099649bc378851101d6423a3ecc0ff0fb24edc5b147d981860164a0b81c28d9b1e0ca4a965f0fa652a205bc0c30386016416681c301fe1e0c05b9495168604243c4871d0c0b1c9c71a42cd87b618b426596510f75085e362930c80b3030c0e182cd01fe01643028797100a527c36683cf17260de410b46cd87e6204c864909129f22e4a302c6050f2e2d52302c62b293e309c3668c5f21ce22ac44785230e0a1b1462c85cd09fd01663ec8797064e4f8c02c967916960f2c1b6860507dd01669f193b716c63134a4f83cb00b11f66193862b0a4620b45aa87f12c52317c27f8c630d8a1c6c9e985bb0fb120b6b3c93b718bd20168548b1680b3201402c48098756563a402c6090c1a31ca30ec4cf21890b36166861d01fe1e5c59a91670c0b205484c86048fe316942e68c6318b24f4c38d852f0d8a1f6645488ab0f26223c3aa95c10e050b3606181c3293e1c9c3e982cd1d811f4e38e871b186d016602c8c328f9310bc27647b1acf20c9a3d7d1df21b11ea636390f28b4f145488b40c381fe030c2d347a3a8e217ea3cec6c706fa1d7a3c4c0eb01da2e123b2c2751abd141674585052bbd1b4e217804e8a6303240628b628a531b1c2bf45058d1e322a188c66b0ce25d22125c0ab1a85070e0e18531062203fc282824b21522aca125c62b26ba2bf40f68797153e092c56f887f0a51141607f8ad101da459c40c888f0f52204c3f986f50a460a6c381811d04da2b0a128c3cf0fb9070e18880ff038633d440a90990ece182412880eb176d09463b393d70bb642545db41c38a621414128831101fe070c67a88150f7e426497786058eca1d9a0e1c0ff0c5a184c438921502ee18140cb8515221a05341c283f5102e1ee40e281c30b4a021427f4605a42a21c40f6824b07ca0fac87d81a7070a0e540a092d319723b42282c3110a6203fc30280ff0f1214143cb86d28f1316e4a2590e718651e1e0d388a1028244323b2c60916c91b4629190fe8c6f052c01146058c6e0f3c3028bb28c6f0fcc409881521224264a2594f917651816a2585b9870a5a6a128c6d1062203fc29886050b7209445c2954b21be204c2ed909101d60842128c3eb059603fc08482510a6603b42918e1c8c0b1b4407f85310c0a1e5c59a83e90c5a1bbca96425180361bd431b401d84a210da002c01d00091d1600e886e8e4b00743c446d3a6ba2d8a368c31107d61bb41658ebc8b730f3c1e68b848a534f5c5804311862203fc2988af1016e16e2188c3110da21b4c294451d8a661472369c79701fd18de5c28bad01da18da294c53101fe) (ReplayFast.packedGroup 6 0x2e541e790e10c1230e2174c0f30185005e29d801685cf09f417482e705e24e2200bd0c9073e0f3c5bc898529f6005a337c3e10cdd0ba6a3382e904d9271e30487d684db4774145405580aa353c7a8826d1e6126d644189b493870eb4970468b8016001c0d5402b8d1600ac03e92152ea21bb497589c713864e8c92296d8938f2f842418bc0938b145c84e49c393760bf4ac6865f047d1a2e015868b0111257609592ea8d1748541f481ed08020fec975921b01ca0ad4ab5453b8c6610ac163405580aa099c1398d5c80ab3e041328daa8057022416286ed00aa270c0159321025a049c099868b047a44b429d86ed1b9a3a3c7a484bf05f230d2345d32125965474465853b1bf108f611e868b04e2098c7bf468b9e9e09ac797423d9fea3d0c1338f728057022411e93a300aa1bb416296d90d66563436a9221089a1a2c015423d80aa022437682c512ba0bf411f823d0cbe001c12e89bb9376271413582751ab527167bf82691b4d25763768bc917c22de45e0944b03d209f41ea871d1146045c40382e70e4e3ffa17ec2fd12ba09bc1388da692bb35ec1398ff485fb3d0c7a782751a99015604486ed058a14ec02a93a31d29015604482c5080214ec4e183fb0dda01549908127026637e48bc82fc8a77270c11b8c3512ba2e5217ec39701425c24787405599820f7402a82fd002a08fc11e865f0cc2002437d8285067e14ea17ed28d066a14ec370900280ab3304af4805505fa08fc11e86630cc20024005916493872f845bc824f1781220e4e188831281270e231846f08e236124dfcf071a7606f472049bd80da45ac65349bb9fea35ec1368f72937338f471b81b71a2d26de6cd8f7d08ba36324dacd831b3100ae7688d3b1cd23c5c0158e9493670024a8049ad813a025c01149ab828246da4d3c8ed06a526960008e3d0e8e38fa4c4c1ad1311268e1338f66861f01cc0f1421b852a17a42f38fc304360ecc07c8771061e052a48ed5b1070624724cfd2b703b926761d68e86933703cc5e049978e7a0d724cad1e7264204d24c9cbc905a62f3a4c7c38905ae5ab436792210d5e1dea4c6cf8f27463cd24c5c17906e626aa4c4c5b50a41261e0098007219d16c61e585b0930b08dc5bc44f1848a51842784983814214d409b49818a364bea3ccc9d50f32523a4bed387081d25ee1bc94be92ef0e1489342b3877e0acc1ae49758d8a146c3824973a49e0d724b8c3b307720b6ca5a496f846e2f3a4b1c38b12c52046363940309fa1bfa0acd5b5102205624b5c78512bd259e30690e092cb0254011496385ae4922044c6ed01112586060947692bf18cc1f4965292bb093c5f748fb87c641449ab88fb0f010566292815892b70de48cb416182c205a401149598daa3aea247c0cb16ad11de1b68476845715142d5848e845308a4115880692af0f044a9c3970159254607680eb1549253e4ea940b278915962a285648faf15143eb494d89621dfc451494b8c464f5c88d9444929320eca69477f8c4652aa25ec1e90c4a16ac2a284bc8efb1fcc97580e723b51b963bf877d270e1ad4668873f0b065332318c6310dc9251e1e292d102c60ca41024945848e1e024a1c00121fa3c243a38f109283404c821846b1b3524feb588ee31afd247636394088e5712b435884a48837106c1be872a8a3f147c48e8aff2c821bb444b8aa1289622ac3f7888f07863af44a08a170a5624fa4a0c4011da20b145698ac52b4e0be4363956d04c62b8478782d71d565ab4910493fa8062b1248ec51f122f1bb43c18f1a8a5b06944a4451f922e14b457f944b115e20748b38ad30a3e285caa59751156914b648b852d123a250455793c3127d001609f8004923b245c2968251123a512c457881d22ce56c455b491da786512c457881d2b622a8a296c91d0a5a24fe566893f22cd14b648e894307c6284431586ed0f2e2a6c4a08aaf0a5a4bf47e18ebd078a596456d810b06f20d147684941879e25024a1c91d15ce0f2c4a0c3f3127f205484c93d715f52476128891d289622b4845860d26ba280c85592bf14020de429683c514112476a2588af103a4d7448e491795da512c455888f0a2e245a49dc71b15dd24ae14292f9125524e60be817b173124de90a85d125d6065c194816b0ee124d666886fb0d721dea405c38925fd12f625e880a92631984890492f82fa05ec518492d8f0a41aa495d53129a524a63b892ce924f0ab490a491584fe245217bc23705160e8c17b4923846e0a2a48ed6dd141523f6866839f11f924662109018922f500c55e491587be46ea488c0cb1431243607b80fb0045241e01d80a886f7106c1bd872a920b0b14b124901a766434a47fc3d1124123f685580cb2b251b8e37184b891f71ae4ac648f99a5a38e40d78e5c8dc71b8c1df48f5881204ac48c47d38a2e1f4a10cc369043111de1e984768c7b073c31e48e584ca2512361c8e522510c4e18995f880f30f5c361402b805601e226ec06509b923c61e7943c883306b420c48ef879a0f3c5c048eb817e008a3e9c6f50e011e7e6828c5c8dcb08cc7e142258c62089437280d3019a1dc4119821a8dcb18c4112816b0f3e08cc3b886e482d70f140b581fe853b0a745fe46e5a13e0ed43e99014896f12dc37247118e22370a474cff120bd239e1eb93ac91cb4d1c94683410b3d236646c8e8e91c3010421c48dd8b26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20241e18c3902ce01e49e6947704f61c54b3f48098c321d7c0ce88090232231630c8a8a90131864614861914ca32345ca475f833a1d7c0ce879d191220223f5c61914ca203c13e9491244e1fac61a48098c3229ec614827d0e3656723cec3cd2a851d7e3af8619023228f479c8a708ebf186460f8f3917290e9e1d5953e85b31854316910d1012080a0cec56b05b20c4430c819d14b20b6460b86190e42182455f8c1325c6503c1d3894c833b06741e68bbc833b0b6417281eb2b1648541f481850ebe56a40ce83c30f3a275c37683bf2c8e1cbc78c479d8c325244627475f8c32562c53d8a710e5e06741b38c8f288e2a2a188d215030a0fa497586150c5a07aca9680bb0bf651c4188854c87431e4c2d995cc85b323143af8c9d0c561e7416c87d907422e0ca488bb0874318242bb93d70742253447742d986f21c745168b831756256c2d982d8945b0de438e857727ae16ac1e688a917022dfa462d0eb0f391d7e3af879d145a0f342bb8a388ebf1e741e78c9d0c5618543af85cd0fb2378c288857714aa2314541475f879e1c741bc857714fa16cc362875f0f26295440b895a993b18643ce9577177b18641f58785067229461bc9741151525be30c896e8f3b1e742898a5105f22ef2528c60314a1325e13e961894a31e7464b851314a1325e3ce85130f3a29dc30490d3123e22ac0a687ef221a0304a264c9584e24c323cec6190f3a30145c381e90c4a305c2a293e90c12247c4518869029a4b6c30b84b118251e76301879c923f15142d5891e992316ac2b24c8f8c32434c9f4860d18e91e7630c871d15164fa42d5879d1151323631295c28f3b1e4c3ce8a4c99130b244894c7d8c320ce453d4c7387563f0a1b1c5d31c79096612c836298df2e8458796291465317e257877e988728640768b0898670ebc96245738ae6141a60dc3e70e760acc465419da5d6185c0ce921492a3435c9e388a288272544209405980b2154a5f7c06703452f2e8f393a704012f1e345886c8a1b52f42864bb7830e4b525d6ce0d0a992e66060851102792e161c981e48b3b1dac2ce4005800a205243bc76b10ed2e063c995cc96fb0e2c48a4b7387be529a4c0c6231301263e1e0898e8acb18242b24b638c1250a247ac3db11e919ee008867a811b1c7404649f187a227c25a5c60b2c19220e2d28882874b0f0c1d24b1b8c6a4ba21dcc61917dd01661dc80588cf7006433d4b01883a42940114aff9fde3c6257ed679222e03442f04afb912205ca576d3a726420792573c68b03b927d64fa81e48c6f1c7c1b3863686eb1c7cb3942f786ea0bda56dc4ad0e561b3a56ac6d51e092b361f1835c958705cc0f79286957f48540c283e90c66582cba281ed0316185c3d895730a2a17ec88a94712b351d6638f8758956f0df49fa475986ce1d624d4d4d3270e26a23ccc2d306ce1e62559c68b0b6e44dc0714aaf82d2027c0f24a4781ee291a4fbc0f713ee03ec06a943b00452a7e3638b0684530e0c86e40058f7e42440f482110452001202dc38b00b52a6ead88b72951b1c6c5a94a31a4b628c490e491585ae584448a8160951301b49cb491583e22452542c0e1017d29e618a92ae94df09fc0b047358e6a3eaa531c3df04aa201252bc257100903de13f80f7096a033c05f4a478a6a26b409d813d01f6035251dd25b2bc628c635e859e945346acac049eb9f12359413a8fa68ad30aa412a85688937126c36a493fad6224fc7718cc313d528568a4927a9423116c8164a0b8bd2508201fc03f1b7d28261dc83af2351281e039921c940b1cb48ca4a018c665852166c3b9059927fe03a841493fb0c0c0ff495192a2281a473c3c111cd1d5637f89c10ea927e63f7948693ef04ec09c809501a9259604d89648dd71bacaf049f5884e078a4f9c71b15610a3e45188ab100e1fbc1689599051d27c613e945e93df04f409c8065015127b609c93ed027927a63c282c71d8907de25588c10949016e16b83c502ce51dc264899e800b016c00281f691db23b4b9c49e58c660fa497585350f931f242179515094d278638d8b4093bf196c99096a293b70f6c46f4215842a4e8c3514415882a4bb4a6949d7a5d618cc1f494ff056a420ca6949d3859244024e8c63307d248cca69940d24a50e9630b92db074a08124e7cc3113970db44e548e38daa238a41cd387107657fa3e4c53501f21dc406a87c884430fa411088cb0e76067c41c49cda17a51dc06980cd0435272e397951e93930c048e5499b8706281219bc3db03da0cdc1a283fd077e0ad4a6942e787aa0b9a4c6c3d5280d18de85195230eb113c604d81d50c6d0ba64c68f350d824c849cf96a28583479c278402ba7d21c840aa82c0802f005c162802b28a20ba45a28bef1792436445188ab0fe61fbc44795a713362e5497580e70dea515414d499b85d2005c1628bef005651445a28985a1b20bee88e88a285d3005c162802b28a20ba497580e705f22c9c5e0892121b20e741e888a9179e1ff4ac58ac50e3a053c1bf82fa85d3261400b82c50056514417489c916f2266c1ea89209393005c0159451130a0ba413e90d9046e4f824c2c017058a0be45e048a5a45a197c88942e996322c9c13e823707aa0a2ca4682e8802f005c61482f917b10bc60c39662802f0bc4ba8801705e22fbc1e692eb1872039c30480c3114a1d9a178c97b002e) (ReplayFast.packedGroup 6 0x26a20acc15921de05641bc862b06ea1f648758b110d0e19941d0437582b21c445898b150c0e16ac3d885cd16220dd4ada888f10ad1c4687581598c561c440ac86130a6e1f6432985a50a122e445c6866527ae1b144e588a911561d545c441598a122e3c5c880cb0b561ec42e6815917191ec637687270cca4192388c62b168216ac38887d9167a1b1438d93d7139622a44558b390eab1e4c44783e30ea91d7e4e086fe8e232d0459f86070e22173459e95b508421494446883d28311c465a086ed0e4e4ec2301c07125d900ceb898033000106763c28619002e06722f0c5cd13a212aa28ad69716b50e861d088a8896f5d444b543a987c626c21d3d40d23d900161e7861129aa23c4002881285d314e46f1421780b20114a6083a72975057602c80452e8a016402282170b921854a4b815d07520ba41c986d50e4e221a1d4c8cb220e1f02174c15d042e016402285c90c52185432a9497013e127c3ec848709264c8437687270d3a1f041c9861d0bc20cd40e5c76b096e0ea20aec059008a085c0ae80e70b9218a430a9497039613fc08483e705d220d428a86028ccb1c7446a46038e4e221c1af83f5102a426438e8603079e3cac2ed90de85d3085c02c80450b9218a430a815d039604241f384ff0e4e525c1748515a69250348f6893285d3016402285c905d1072e02c8045042e072c3d841fb8dda3c5a0e5c21702ba5a3402c80450c521f648e5910d0c2a04241f3872703d607ec3f58193032a072c8a78dc30b261e04a83913d1d8214142ae41fb842e0574b468059008a18a43ec91cb221a172430a872703d607ec0c981cb229e237419a41fb842e057402c80450c521f6430a953f075a172408481e303f60e4a1b0ceb90e9a3aea0fdc3e711961cec45b415d80b2011410b815d0c521f6436a8059008a085c2e4815d2cf20d8428a819303c607ec1c942e99a7a3c4423a8f0883f7016402282170b920574b3c83610a2a064c0f186290fb21c9c30a83e30e76167c16787dd228225ca0aec21700b2011430a94970a7a0164022815d0fd606541c98059008a05743f58195042e17243148615292e19540f281650d9a07ec167880883f71c9c0f581fb1cb602d43af871107ce0b2c75c946310ea15743a8874305d219946b048759f2a1d2c7e647eb842e185402c8045292e12142e481e30b3e1cec1c947dd97961b0c7608d450ab91ec630a87b0866b1f743f5415d8e4e016402282170b9205740ca8393110d057610b8059008a172430a8361292e077c0f18165066a4e741d7815d07252026b47880882bb1cec0ae94b711d50cd602c8045042e17240f181df02ca07ec06f80b5066a0e4a404c7270dda46b47e4433583d6016402282170b9218a430a865503be1d7c39381e3066a2f2c1678d450aba3c447e687471f711fae4748ff11fee1d2c83947dd8e2a21d47f890610ea23fe23d8c53d292d145630b8515004630cc102476d832a21ea3afc76f0e7651aa31bc9b5110618dc4a08467202d18de23990108b3b18644bd8c2906fa2f622bbc62f0b39157638d871d17890d860af818903bd0ce66048beb16c62fca0aec73b02ba14f210bc2172b521864532871d00b201146788a7114f61d7c543860d06c1085ead4861914ca296453d8a8b079a15da0cec6191f65046630c833880b3186402c949f12c642f42fe81190c3229c45458a4d0e5e16ac38d83712845016602c8513042e06742ae45698b9a55520cec059033a1ec4188862b0fb215a48548b8d12ea223484c8603a7ae2e422b4c31114ba25d4446909927ae29822aec059042e06741888a5b0f622e2c312862b0fb23084075852323b216cc4ba843d0de2222c0858847109a1cb4b2a8506842f15a41888059033a1bb410b86030c761c9c2ae876d27c60c9c0b2910d018218dc4e78c1c8c6f18343b3946d115515761e786371dc23c5c2ae90de8c6f0f3c3ee8c308c07297c52e944b213656d210bca5b1846085c610456980b2173418886370ad201642e6819d27c60c9c0b2809f170915a618886030ad11db69db8b8e8c071c9c3768f071e2e16ac3a88603186118de52d93b7184515a65178a5f14c212c402e43118622144c02c43118e4e541202ec62503d2271a02cc61900b2299430c8bc90d8e186461c880f0c12148c87940598c320c44393880f033a0f0ca9980590c6e1ec430b856925b60ce40a687eb046e3cf4200805c8c6f186440787270dda202483d84011f9115a630c8a71151618dc51e4059833a0c4430c83c32732244ca99838d07b215ac0f5880f0e4e202430b967925b605340af85a70ad258447e7876b0eda016403285050fd718643f548098c321bb47ff8f57046e0bbc3f5c91f17c9180e064897928950c46188819d0e3a180c3afc6190f0a0ce43d88a3d079e2942301c6190f0a0ce4543853f0a2e59c2188c78518f906763af8513033a1d7c301856b293e2fa4527831121522dea301c75f0a261d7c2b583110c0515962d5856527ad180e301875f293e067451782cb0e4e46b408480f31c4515968d285648ebf18640ce875f077223bc52c475f833a1d7c1f4880913a61faa404c75f25d6202498789c928ed202630c875f033a562c60f965d0e5e547c61c475f8c3206743af880918722ee45458c51261e03a463a86850a561f3c447940317c923be30c8118901318643af819d03d6)) (q (ReplayFast.packedGroup 6 0x58ca3a800712d60094b46811682c70f641e08c850f1e07fc66e8695046a0b140f680db053253aca7489a1135e01e4168816312d6270453890d9114622ac40087ef05160e7c90a94d302ee1cb41b8833282c71f0c90a863329a61cfc841858d0352297208bc3d901b60a644d082c300f2487203fd39f28c24e8c99089ba80fb28bc164801700fe2e1c0b1811712664364455888f02d601f490a92eb29a6112c8e386c728061bfc27c826d171e0dc47ef8df71fb909b61e0933f131e48ec4dd407f822e24cc51790d91156223c03f816b8de222ca03fc2c9022e24cc03f90d91156223c3f788a90f26228c84883f902c628bc012801707821b1ca0186ff02d62e3c16b8d4b2abe09ec38a826d046a1e24293416b8d8e0dc40b5872d0eae1c6c5b1416b8b46247c27e868480ff058c164807f002d058e08b89330592005c5178401071e0e245698b8f0d8e4364455888f0dfe1bc49b38b8702f23c6c78a8e6f0d1248ac28141178592005c517801f0dda2d8c1a38ad3022e0d7ca924117945e0b2400b801f0dda0d1c56980f1170e0f0426c81ff02d6058c08b8b8f06de05e473d8d1528c60cf208bc2c9002e0f0426c81ff02c60534517801f0dda0d1c56989410c1a2d8c012807904f6512c08b88a9046a2154ab4871506ea444445b891f05fa26b4141893511950bf64c782fc89b30b2400b801f1282183406083a593f6512a1a3d477071e059c4b1812d01a65a0c19ed6d9264e26ea181d0e321b10b5695482998cbe355211ccc9918f606bc651419b94ca0be44b540f181e20e9419e86ed0336089400b880f04471c9c7e4419b83360cf407883a5118a5324538912b0a3e25ac1b79524840b08c42008ebc833703c419e83a50dda043c29f85231df503f601e803b2dc103c61ed800f008a016407e80f1242a549cb1d40f1833603f4007804500b24bac90a806d054603c40d3419b81fa0f6c1e189db0336081210ec5ab1605081610282230bce582a0cdc21d0086066c0b183468337066c10ec0fd001e011402c92db09b2185c450419b801e011402c8043239a485207ed21525d6003c0228059032e066c2d3851f067a03f4b7091f9043908c67688d3b0376390210ec5d303520e2410e40fd8336003c0228059032e169c28f833d078608745f28302801f0f6c1e1800f047208c410285e72c2a3f0c09589db066e1e32007d2eb001e03f406980cd0ee224ac078400f87b60f0c0ff82050bce58547e180f5001e0594a1f423187b60cf41e185d1047207fc10285e7217258547e180f504620c0c01e8017027908e606980cd124d088e0ff820522d2088a10ec5d31312203c2e040f187b60f0c0f5821d07b60f0c2f3889125b503be37a82d50746569c06182f9047203bc07882990e4a59eca6f497b95a603cc55a459d8b3a25ec2ce88ef070625aa2cec59d180b23bc53d4bfb974e2dec1b88a1697cf0b5c02c8167078a011497f9693032a337c1ac81dd0b964d025f2c0b9267d2f863768fac97bf2e04a2c88d486eb14941ba4bd9a8962ce2278c1cf09e1083e313820e84bb025412e4865893e543a24cc4992c71207e234881f10ca17125e7cf050ade3bb252bc3df0e7a295a5e4c72d0f75186630c959692f718644bd49938c32264a00bc619002d2f1630c95708a3f186428f448f8c32123a300c6190c012f0630c9452882f186420b4bbd8c325c225ddc61918a5203e30c880e97731864b404bb58c3255e25d7c6192a8d2e9e30c957e973b1864a9d4ab58c322ad2538c61914e1296630c8a58970f18645c34ad38c322b4a53dc61914f52a1e30c8a868b8b18642e24b958c3231e25c7c61917f52d3630c8b4c9713186460f4b858c32313a5c0c61918952dee30c8c4496f3186463a4b698c322ee2581c61916052d9e30c8c6496c7186460b4b5f8c3231c25abc61916d12d1630c8c76968718646334b418c322eba58cc61916312ce630c8bb4966f18645ce4b278c322e52590c619174d28f630c8a3c95e718645794b058c32318257cc61918b52ba630c8c3494cb18645324ae18c322b82562c61918712afe30c8c3a954318646144a8b8c322c12540c61915d1297630c8aa094ab186457c4a518c322b12527c61917cd293630c8bc8945f18645e04a2d8c322de2515c619179d285e30c8bd893c718645ab49d38c322d7a4e7c6191689272630c8b669383186451549b58c322f924d8c619164d26a630c8be092d71864526495b8c322f7a4a6c619142d250630c8c129267186459b491f8c323062478c619180923ae30c89e291d3186463648dd8c322a0246ac619185d22de30c8c0c910721b4219487b80ea019c2534875894e193c25448579a8206bc723461f9a82187c786483d8baa1962404c615217a05723f5d02527363a0239bc72720351be639b86f88fbb171c31487d48f9303d44ff83e9032e0ab44d687c88f63268415f4755a78653c2134cf651ada09a47c84711818a032459046c987ce4e3a2bcc6230a8a16a421e85788d0f12c49c593f88743185496843758d9243ca063c613018d0b9e0f482e682b318640ac837518762da41bc90d7115e2074a6a919717765d4460c437582b20dd41d090ef0a122e4a1d0cb4321d62c5a0acc159096e0e84877861921d62c621d0c619172a14245a2415982b20dd69f193c3242a275c0c283c725d60fa40f683bf2c8e) (q (ReplayFast.packedGroup 6 0x485c59a871b0c2a251c31d873684030a0c048829d05024f0ca648201158e2b2c2dd836d27ae1c6c36293b2840353241418091053a48540bb82812786485c1008b2f165616f4362836b2c65080631693c307d2532497580f50c6248540cc88f32c16185411283290d020e54100814d009600f44718338853b0a049e18539053a00b42e386130c2a147caf88b310a2e19ca14ec28127862b441c29525177d024690a817701221bc417a409185060a7490a817725d6039c31683e92c16188c2b5828127860fe41d380910c26031c3e490fb2de212bc4bf82fd13962caa17ec609061d024607386230a3e02449fc82fd29624f5c38d8bed1152188442a8b4b166102460bb86231092212c3df90992232341453f872d29a64e1c41d809128962cc2048c62d03da185404892b8874f4bac073828127860d241d343f98af252f44c043a7868e301a1a4c5d5018d0a7690a817725d6039c311829d05ea1bc41a3d3f92d2a212217ad4d30e5a252a14ec2810a6e147c2d685390a2248540bb92eb01ce15ac9e1862d03da301c1a4857905ea217443084af0f7e1e54682898116621bc430a85d90f46534a141d3c3050653246018623053a17f4309861517fe2cb4258830f83ce1f5a14ec2830c5a0f847e1819729924f0c601897d0a9a46e407a828103da17ec1878bff097220ec36d80e5053a193c1a3430f87c246e43168fc3299214dc06387c90ba90a0e90a93c305064c745ff82811592039490d94f10cc21b6418786590a722ff421885bd12310c3e2c6953085070a0c9e18bf105022b2431683e92c160dcc2df871b053a192c4a38b2d232a162439786c51806171c5fe429da7861c6c1408ac90b7e18240638bff0a2e1d8431f88a9115614e442a884105390a0e9e18bf117d20a049e1853115910a069f193c32e8a4bac90a89ff01ea06144b2830f27860a0c1408c08861f14e42f04281a786257c3c1828105065d149f1862d06ea14e43ec830f05f90dd65fe89cb17e50c3e25d830f068f18242a2834711464f521a3c6230a2e12c467d886885030a0c90a818525d603d44b29745084a4f0c3168c0b0a721f642e694c51822305420f851705010a0eba293e327860a0c1a383490c2614dc937833d087a300c5fc836f879615f21a4d3c3087a30421a3c283242a05dc97580e72e8a4f0c1a3931d01ca304460786f10a36188c2868578868f0a0c90a974513fe1e0c28d93e327860d1c6018c1117f214dc063836d03a63f621a3d3e327860bf429b8ee885fb2fd45ff89cb181d0a0e1418525097648540c292eb01ea25949e1974513fe0fa49f1862d12be0c3c17e833d887a305217ed0290c9e0bf2187c3e91d2e48b4a6990832a6a1b9a17ed0291b2640bc23a846b206e0e9c80542838a4a1084140c607283d085638d942483ff2454a184163824227d20a1ced32c7e3b3a08fd5e3061e4872006c4cb054a0aac3c1862b07b24e3c00681630c2615a432a86d5023e0e340a181db2a6a08fc670411f8c561e0c30986550ad21b541ec938f080e0eb408f835303a208520b1c10f001a132c15282af05561e0c28983d9271e03840b185cd0a7a1b5493785ed0286101c1d6811f06a60744683411faa6a08fc08f4163801a132c15282ab0f0618ac1ec938f238a19542f6816302870fec1c683bf0e1e483a006c4cb0dee0a94155862b07b21e0c9c7810f22f2172400687310e4e471432a85e90bda184c376853d02860efc1fd8aed0a0a026443293250d39050e0a1834b2aae077a0b1caed042a219408f402980fa07fc14082fd02c600a416288ef068e2b843cb89cf00b20a0c02288ab111e561430085cb0c3a2bf43768ae9067a3254768434782c600a4884433d8dda3a52199c76721b20c4e30489c885fb058c01482c505e6020c0d683870d8e34bc76780fd263653dc29188c285e723bc3cb82a185f2273a141d3d715890a0603e81ff02c60a0452888ef149a0dfc333428180fa07fc0b182c504f601644da8a4f27ae22ac44795b712b6172c30e8afd276e26a213dc797136109b60f7899106920bc20ffc07d04da0b144b58163005209ec1ff828105f20e1c53281ff12990a064b5837114e109ee162826d12d6058c16291bd06fa2992136c2c512d609b417c8a6484db0b14014816304da0c7c38a896b07824bfc5388763115222ac3c9888f0d8e1d5c37f872d0e5e1bc413d426d858a09b44a6802902c60f040a6816702d22df44e088c514e2079c305828106360b4486c88a3115a422c0fa8327147a1c6c1e982871e890a06162826d129a00a40b1896b004a0f6453c827f05420a040b0919f2db2499c11e427b8b4603fa136c2c5040b045c4b541ff96fa4bfa0b1c2c5080204644b583d90d8e3c54b0086891e3500a61628029080204644b5835f03360e3c4a68117aa4a2312014c1630232045ca3083ff274e4c84102953326424e8ca308235005226ec3e189b080535184660953326424e9cb0b82a100521e5c0ee8a5c82c7045c1628a6512d64ed499093a7274651844dd96170542058c8008e5305e641ea0b1ccc107fe081401481dd1299045e11a82c507b2045c4778cc102c6270446286090ece22ac3f782910516030413d83132dc1058e16288ef12d6045c9bf823521b222ac3f7888f052255640608a8709da1444a01410183da0a8cafb8100822f23bc34a82c529d6) (ReplayFast.packedGroup 6 0x1f40b580ef13c6007c1e28937160a27f4a1f8517024604945f040ef81ce01f4ba880c311e2436445188ab0fe61fbc44781f5142d030e0c183cd117203bc0c183cd25d6039c06187f521320cca077c16b003e03bc304860d16f103be0b589cd050a060c13480ef09062e12142c34714b909a60c183cd00fa33e437882690ece1df4451426982d624dc189418382d65d440c18933139a007c56989410c1a03bc49b8b8e830722e4ba8816b00fa2e7458d8bb521b905ae03e975119f2229400b818280fb09a40b586f500fa0a144e289a8850b5d44928816b04d21bd407889b125d603d48cd82850522003c5de851b0a964362148c3db0c66582c90a8535013a10bc14884ad0b161052142d215055a08cc2878a2b149e2944397837305090a46005829080fb05ac13486f501e226c497580f5242a534c22590d911561fbc447807d290e1bfc0cb82ad13522ef4148c09d13c90a16a4089b484d34bac90a863307b609a489f93090f0109a614d8291050a005c97580f5242a277c36a807d032e26b4134429b85364854975833700f90a6e142801729de0c3c4a94291aea20a4445280e485230a1400b92152ea218cc1ed80db05322294a30958d29a60a44a8a865a85234bac90a83fd066e22fc39f428580fa0f0497580f5242a5d4431982ad267e0e241428a09126223ea0b5d751145e00a4ba8807d05f242341dc407daea203c40b5807d1265066617c8a2e82d74bac07380f100fa26c45a689f10d8e1bd43f985a680fb5d4497580e707b60664319960b242a184486c88a311561fcc3f7888f03ea00a40b586c72806534c37f84f900fa112c9198fa683eb1bd414d94552b4d066651788ff145501f697580f501ce485418b94c90332178403e90d9115a422c455888f0fde25d445b809d0c3a0e940fa82911282053411a80d50da5187606080cb027a14d44a045e1a1b222ac44787ef11461fcc37a89212b4e1bfc14d83d104ce28aa2ecc60d289622ac4208517283212c4456908b03ce22d42aa942a8ba7028429c813c8b9f1b3c39586d48b973ff47f386fd1fe9170636f84ee8b7b115c22c8da088af168c2d6846f08ae36422d6c47308e22842123c24706a9169e44586fe8b4726dc7be847508be409a2bec64f1e29006e00d8ba88af3122c963453f8bd24cba298c3851061143619082d70731141e01684368a0b0f8c4a245038a6e200a23cc4790fe2240c42f44d9963a57c45ea44bfad2a205225ccfd71fce12fc6ee41c1927205e45d941bd879e56920d9c1c11cc906be4dc81b3035e06f473241b39a6e06cc68f40af8c1202ba00dc01b180d11e63f8847908ce113c6c844799b0a116c8044417a3064aec4b64407977a59a21ffc0f327ca26321cac6d507290fe60ac8834874f17ac966439d905a525a1cac785177a3c521b4c77f11790d26a4f8347803e147a19ec78322f10ce61e2939d07424bac2139214861f5d444af42fd85fa5b6c6b442fda24611ac22f8f9a85eb59dc17a8fa508ea3e9a17ac45f08c23ed215ad215030a4bac1f481ed056a20e4a6942b583da420ca3893ae801f003c06382b505ea5d1462c862301224f8c61e83d10dea4bac07391db0fea1fe484c884327f231540c590d9169d0bd600782f506920ad400780c715d653248cc8c572a4a2f4217ac00f018e0ad404886f5138a315214ec29d232d0ad60078091079a4bac07386f507e6204c3f991da853b204c3f980c28433205484c93d716b5003e0079751116d03be1e5836b21c1003e007829d15f2003c5c080ef06d2256a077caf9001e2e041f4863307a20fbc4098fc3213e256c0bb80e70431003e19288eb056a235400789d321ae228c45587f30fde223cac58a5506fe053ca8c839d01dd003e46a871d2992003c2e78727082e24b215acb1b14aa0ad41c3895a856b2c6c52a82b52992175c6658bbd0daa3fb215ac29307122ef436a8785058e3f1214ed2eb01ce03c44e988ff17010806212862d0c2a19e40b287712029031e063820085031b143638bdc84635b8c4a942019fe657d49e187830f7608044af858d29924714095895711e9031e0788ff32bea4f0c0f685390f06132c3dd94f1263a50144af80c7114a0ad4a98851f024e01e41a2816f046108063c193c3018e257c4ae883c818f4f0ca7782828123024407893c3018e4c741008b33112e303a100c2010122031c98e86ed27860a0428f80f12bea0bf414e82f518210bf659a82f58f7616fc2c69066853b054423c4201a786031c98e80910502147ca588ff301ce03c431185450ad6182410084cb05061bc4473868703ce2ca2141c4cb24c61eea100cbed09961eec4739262818f1e0c048c091278608040638c00840302441408200818f024414193c3182a16d41c280c7181e12c428b862325d603d4073921513fe1834a25829d068e228c45488ab17ee1bc442387931082065ca69850728321cb419e841f0eba30243608539135a129a063c09105064f0c90a92eb0c5a0fa4b0582810a6e031c1a487c9070a5bc45fb897f07965c14599428381220a049e1862d03da532410083e9242a0a0c5fb829d181e184c29b80c7005a161c2c68c090966534c28d86c50df6503477c429d87960dac4b34283a78602446004201a7862b3a048c09105060a0414e82012786302c1a48c1108422b442de921502ee18b41f4960b0baa)))) (q (q (ReplayFast.packedGroup 6 0x132c9ec883d11ce549c94f468182020a8c99f943e8ce708645a789d30cce2cf4a4a8a988ccf14545ae8667153252c45ad466793a614b4588851516ba4f8c2f78b5b27ae4eec3ac452d8a2a2d744e986730bde4cac3e5862b213214b433384ff28962d62296c219169e274c104851516ba19cc2f787830a5919ce10c8b4f13a61e0c3398b3d0e3a59d2339c219169e274c31fc78311cd18f62b78ef08a2b08645a789d30a2a0cf42f7451593a614545ad85c9153208645a78bc90b1b0dcca40451593a618a410c8b4f0f0614542a7d4352c8114564e9862909fe145410c8b4f13a6132c3788b59144614ac3068783162207a429e862701d6412c34186870a9e2d6a28ac9d30c5208645a795f50f76163427f91c50a7a031c4e94219843218fc1e583cf0bde5324588421996ba145454c838504320fd228ac9d30a2a18f458893e30bde272c5ad461d8bde003c30e451593a619cc2f7851527c62c441e7863e8a2b19cc2f78a99070a1a04a648b11079e1452340ca9916ba55f40078b108ce70f2c31f46678b922d6c79c8b5c8c3b1874330c3cf0a1218fe86f860916b518f631290d51445187630e863d12c62c441148b708c7b2e345d5860906f24afa31ac10f10121e5c588461d8c3a18c65568631102a18ce84c87670c122eaa318d2e516e10bde17b8b110b7316e486c42f799ea20543f687fb2132512c5d4897f003e05345c682f716e11876284861d0c6220bc1e78813102a424484c8cf328962d74635801f219230b2318c3cf15320d248648ad88c3b0114312957d21aa283a2f7c61d0bde30f230ec61d188e2e042898897169118765c0861d0c43184c29b926e8c3b17bc61e8b810c3a144c5a4461d8f2e29a22ffc3db0c5a07b4309878326f21b922f7cbcd2b62205484c93d7189117865a795f118ad16be314853f0099169e2df8a7689e707cc27990d08b47168c317834100e61b0c37c921c8b474a248b685a70956168c2d745bda6562d022d7c34100e60cb489f9463000216b45af872f170116b61f394428b4f0d040e7971b21860694ba895b28b4745b41a0844d0c7a0c4a2c4c545114622a4a17877e8a9723bc07b450f8dea1b42278c2d707ae23b225bd427136911de0b981de81ef03dc0a184b7147a270453d859d09e203fc1e78ed72d1211dc4a68a71071643a453244f1828645e453889c114f612dc51e83cf0b3a43a4b4b86270b6200120a1c78501ef270407b8a7109e2050c53244f189e200a407b908d14e1050e17295b90e3a25341c6896b06fa1b1c0a144f1896e28f44e084f114ca0bec86b44f181ee29c416b8389078212dc51e89c1031b38643e5917481ef27040c689c1096e28f407b8293064a23144c58f39129a03fc1c786eb12d50636532818d118903de4b586c7005203da25bc483096e1674ae944b7890612dc1cc8a710b3a13c4409974501fe1cbc90a8177109a188ca2288c489e329ecb1a8a70896f120c90a83452b35123e1e0880a890727042418117929a25ac1c38116890718cc85c8a71225603fc1ed848314ca0f04709802907a20a4c0f681e713ae09f42d790d889071cbc86b871d11521e4c55b896a88af29640149068888b06b46ff8e071c0238240ea80ef1be9030e29c80c2881717240ef4409891e2c121fed21500da4baa1d2c96f17110d56add8a2c817b02f41df4347a1321fb43b495cb05150cde848881310a50cce1c58be6862f025427843138b46115c2d685bd1b1d0bc63c181f5858a02b41ec8409075a07d41789624861f2db40aa8b0685e314dc6ba89f70cb217bc0e981d90295084e8a4914a8383070449c8c4c83eb0f64162823102c70b1401587831d89030e2e685d30142058c09d402bae6e0b14015838d03ea084a015c2c500565cdc39380c280570f64162835f11be5cdc18789cf0c220bc431a8b27149a2ee4015873b157e4364363862511560c0c44786ff09ea1f5c562430f858a0f641af88df00560df44d890d71152215439d8a4f13aa26d2178d737055b0ab41bf837d14a10ab6526838715c10a462d2919083eb07cc14881f485370be457042918d8e03de75d8df71d7900aeb9b80f705220e341af87bb053629445708b03046e00aa14dd73701ee0d7c14887bb101e150c456908b053616242ff8ac4853707ccab386c708310a463dd9737042704d416294510dda084c5268ae9050b1b1c111d44b0a2e438a109c71d044503deb9b82c507be237c05680f70f0604d615089b081ef0b140568783058a5cdc07b947907be0eb41ab83af13b24f2c09a817701ce0a1431388df21b2225c45188ab21221fbc4478213073e248c0fa89a905e2291c4ba895a850b02b43c1826985f228b209ac2c5015a1e0c16280f728f20ebc9e580e707be0eb44ec9737164e189c1ab817721b2228c848820c81ef0b1405682c507be237cb9b9479075a0d541ab82b7132a09a407b8783026a07d475e8e891d1a5c2a09ac40b05e2259409a42698f060f7c16288df044a0b14b9b83df28f20eb41aa82b7132a1bb433b835704d2495436a84a115fd09a64ca86771f220e1c22281d10a3d08964d88897135107d652889b12b7229320c1c3df12e505ae94c8654824b1c7446a40f982a22b12077c559103d030e4078f9480fb01f425b92eb01ce03bc03e9751018623c40b582252992278c47f8b7a81df485407c80f50186) (ReplayFast.packedGroup 6 0x108400740f782ce066c08b833301ed059e462816714f629c41e5859d2d2d059e5388167129a0dcc102416794e203dc0788a3d07a607a40cd83c5071e059c462818d28ee4f5c13e80c1051d063622b819a828744540ae412596d204945c3802907b2237c8808a2d06be549455a4125824a2cdc5168b690c120dc438d9525192e258455a4125a11a0b5c1c4827d05262da41e182c928a22ce43048347111a1f4a062c8ef031a2c9c0a189cf018a04920a1cac50286098c304818f12260dc41d2418f805209f41ea80e9052e1fd44078790831b0df40a1c18d11de050a0c6c10f01e2063451583670a9629320c6c18d2b160ab20c6c0f1021e152a0a1ca4d02860d9c1d24143945a2934156827b05ce00a44894125824a184452682ef28b6435a092c1f305e5006e2e1800f801e006c0c7818d001e006c0928a730286316457c862b031e08642e49435112e3152092c00f0036050c62c818f043204942f78c570bc2599c575880d18410496007801b028631640878cef046e0494a5d8b9f110a1f2c84c949c824b063c10c800f003604945754237801e006c0878cef028631640c787bd212222145cf94bb031b178457541438036003c31181430962063c10c861103ce1f5c62b4143831e08640c6814303f1063600d800f18aa2be431584ff0036003c62a800f0036315c38d85a501822be4309818f043218440f393d70b1214dc0628a72824b341462b402b9d6e1bf475f400f805606343168143024a063c10c82871a0a08dc2ea84ff18d233a40078a7c846f050c0c78219050e341411b90ab18d108de0c6802b299208dc1e0862d0bfe13fa143c237078200ac0c6862d024a147c27f85d5299217fa0c6c18d046f063c10c8143024a13ca0c6c02b0f06063401588e7046e07d41414237805606343148d752c8106360c6818f0432050c868814d078200ac11b85ef05ae0e24b4987ba846f063c10c8125046e2bd4507888529421f2a11bc18f0432050c68292ef14f906360a18125031e08645568d051755050e3e388af031e436410c402b824a29540a188dd001e2d0401585ef031a1f2cac1418d831e436c10c402b8286063c10c88dd001e2d0401588b7024a2954adc88d507820e2416b818c8287049452a818f0432043cadc8600824b050ca4a81250e4e4fbc7914143880e04960928783031e086489582370bde003c5af90d90286228c45580c510021fbca26828d00520e7c1d18e13242a23540bb8954824b08dc2f7818f04321e0c5a083d321b21e5cad788a31152237484887fd0b7a2d7c092838f289e22dc375895a824b17bc0c7821903ce23540928bdf05a60a1a11bc783031e08640f390d90f2e562c45188ab11ba236c5a087ef02c6053445b83d504fa569c403823505d6123c46a418f85b2144c11b82d9031e514417b85ef12260fce926802885ef0b640c78617222a0304a2880f111ba38ec5a04237831e0b64a2888dd12b6295404180ab11de180430b8bcb046e34a216cc01b05b2063c00f947b18410b6600d8af910122bac3158cef05ee1e0439682d918b2232c8cc948118ad0b6600d8af90c5633bc17b87810e5a0b64539880915d616d41ba8c2106722e7c9618f970f961774acf4375a1ce1c7444c42f785b2006c53986f123b10b6600d8a7301ce03ac9758b9e85970e1ca92418f831e23a400d8af901e22d0416c818f00362be416582e5120a180216cc24f116d0b2e0c788d50596237400b8bbd12b10b2e0c788e921ce22ac447852b2806256a0c7c9170036315400d944b1156223c28b90b680370b2c007818f0036512c457881d22ce09445bf401b85b20b2c007818f00350b6616c821905ee0f3445c42f78596003c0c78b7f0cc20b66165800f031e007c16c8b7f21d62faa16cc2cb001e0f341f98813102a42448ba863285970b2c1e683f31032223caa18a7d0a1e2f6a165c18f14a642b40c783eb0b620b2c56583e927c652ec1ba42cb831e16c431583eb05ee2dfc67a88152132512c60385b904320b6416584ff0c9e3b1217bc18f0a290b66315861307d20b64ab9958f0fed063e17b90a9031d0bde17b818f079e437c3048a7c85ef063c1e782f70da2437a17bc18f079e550c0c783cf0a12432410c801f1855063e36986310b6218d410c88fd11722ea41e585370c3a063c17b8aac8c6b16c431a88af103a0fd41bc838506922e3231ad44b21ce2ea400f8b8c8c6316c436983eb146a18d431846d38b624f0c36982190b620ce41f5815d21820fd440a909927ae439c61546d38b624f0c3cb85b1117243741e583850bde4f8c50746d18c121834634442b902650ca0c7d4970b9217a4309818f17510ad697580f50c5a10acba2861503160ad22d8c3eb0da2003c5a083cf0b621b4c10c83f321be20542fe9099217a04943b146d3801e14245a045b194aa003c5a086d30b625d2c8bc45b194aa17bc0078b410c4e16c2369d57d16bd1b46ad488dc8d871b4483a86c320f91b4636887410e9a41b2368d0770e86418a361c74720d51a1e72a8e570e8239421bacc0906ea302a064ca1d01922cfa342c0c52a151a0e7968911146d19ce06480c516c1199e8a680110026242a30cc1af0a3d14b62f8865481f303e452e8ae102aa2c0a07cc61901f2273a28ad0a914a5086628a8219169e274c2968b112bea3fcc0368667167a0f0433981ad0f06)) (q (ReplayFast.packedGroup 6 0x140e781db03aa04bc01792c901fa089cad5402f825e0c5c01781cf03b607541af81ad068e38fc7828e67027e0d1c03d84ad17462dd4ad88819102e3aec3f48793058e09e413b829300be056c2d9818082b7017c09f87b30f6e1eb43f2815b0eae0cbc35444ad8ab6156478897151dbd111641693fa825f073c90a80a1005e04bc00281db0c561f5422241ef83e207bc20e444581c212b218bc02f000a073c0ed86d50142123424f853f29da0114019923324960e2c9f1866501db3c2431e8e6a805f03b4017800503b60c5c48786130ca618ac0024317888a00bc0768317121d111607694dd088903b6076802f0da903b6076802f03b64b1c12840ed805e00140e781db06aa03b448794dd062e11161678ebc81db076c0e78005005e0d5436a8251088e03b418b813308573a5c75e40ed805e076c36a8251088e450403592a10ad608241af90f91b66111425e80ec84a309447768f0508a23b7a076c2c72c0e46240768a3e84a3094422e84691db1094677584531db900be0508251008a04bc00281db0c561f54017842b0a121f540f48a752896228c307811d89621dfc53b402f800a076c31587d5014209440228625025e0d7c03d84b70a3258a40758523005e047461f87a70716426486b8c228a330d7c0ed8005025e028412880450a1212de03d885b0c561f545a8860d0a5618940f480eb0962321c3d29091108e21a42b9820c84a304bc002835f0fba094425b885b163a2d445a985190c0e14a225bc7dd00f6216cb148c5d27a603ac29195ed1155094600280a10fba12dc1288a491496189c2ec4251896e028400287dd06be14b41e782510b8b5a5c541452d94ea29dc30784b10a2e186c363871b2e4a464225bc0a1000a1f74097842b944a0ece1288a20872b14aca0143558c5214fc44a839c866f17ac2964317800a076c281412f800a20240ea861504060eb488681db025e033429f8316844f07540ed81cf000a03f43168fc307ca0c04964414b8dda375207ec62d1f860ecc964809b02521dc429f814a800b073c90a835f000a0e2c1c680df014203dc07e8aa110b62c9a07ec00507160e3406f80a102ba03f44f18227008a08ac5b34311979e399a113c38b071a02840ae89e303b607543e0873b16ce49740aa89a481fb00141c5838d01be02840ae80f7039e089c8778b1901fa0f3c848842a844f03dc5268a17242a28b419b835481bf00141c68394800b076c06f80f701420c441c78017000a1c9c4078fb90b7616cc5ca400581be03dc188838f002e4c8404a80a1000a073c0ed8a310daa1c9c40782268623037c07b80a10729037e188810f01be12dc1888392896f043c6024311871e0c441e1c7270653203c76043118802046207ed5bb1631037e1f580f711de0e4a002c1cf01be0e4c5e08095000a42f4a3b83290bd25a7a002c1cf01be0e4c1af8a1714560f2c90a8a2d05ca06b44d896970c4e001206fc38f149a12dc06f89b1210e03da06fc38f149a073c0ed81d503d60f0cb7080fd06224b6c0228617105a5ae406f9647016a2bda25bc38f149a076c050809b0e3a12dc4d89451086626a439389b5022e16ec80d44b7871e29344c9835f096d113622685c4884711342114429889a10a2235c44d231910fe226843e801f11ac007446d88da003a234c469001d021e043800e8a37146c00745bb8b76003a297c52f001d119e233800e88cb1194007447188e2003a2d9c5b3001d16a62d4800e88c31184007445f88be003a22ec45d001d116e22d800e88b31164007445588aa003a229c453001d1146228800e889f113c007447588ea003a239c473001d11be237800e8b871b2c00742ad855a3e3a146d14905190496078812489e30e24278439d8b920e72123c3e3048d0ffe31383fe859b03c4ad4420787660b320a1c207028516f630684c686f706b41bd41ff871607fa100c15f040105661f581588b7307344d5431185ca0c422d8c10f10111676087815c816f164c05b40c7818e01f2048c09100f912f631786f885fb181c25e42b387be0aca0bac00702e90b368a982cc85eb003c17e808105e9118e231800e8aff2ebc3e285248773182430889c8833306641dc45318fa22632292d44b27ae2de208acd391df2045470445158d8e1d7c3ab426996321e5c07b90d904d22c9c1e088ab0fde058c1c482d7170e569c11a848f13ce0c6a019c0332a91143e29a853301ed141e37185fa81db03ac0768b6a82d718a40b544ff8dda1c446e24085810a003a279c6090afd12b637686831b89129e2538fbc895744cc28344a79f5a1bf47e340778d7e01dc314912e81931a140644499870a29d223cc00f0d8a3c520d1c0672bde49840d1445783ca06a428f443d801e1664887893e8843003c36a893e880f077c30c435d8bee17d42ca859106b90e9605086d507475c34007437d8016004c05443478d8a003a015c02b1d750cce05d81388627173c17742f78d7e1acc0c742f38032004c08642ef8c6e12b400742eb801e1b5431b42d98a4a003a156c2ad1f150ae636383871ff50ab637e8f92852f003c43c8ee6851f06945dd8e76851b4a2493d82b8850f10f4007427b893210e406b813c838f0f3c0e34237846e0e1c1c1837115c508de2988aba843320fc422420589560c4c007419b80ea4bb20c7c4a708f2003a0c6c93f001d059e47780f6822f) (q (ReplayFast.packedGroup 6 0x1b1c52841cf81ee148c0bb8ab5039e2b4c4c686f507fe1f2c2ef909921a6059c57041cf839e28a41498029040e03dc55a80eb034a0f5c28f91d91c421bc426784df0dba0afc54482bd0dd20ebc1608ddb06821eaa0e7ca2901ee2ad407585231c0904660bb807d034a2ad40b1824f15a5031e27a851f018e06940e7811901ee08d40b189bd12f638920e7c4f50a3a147a063c0c70906184c31681ce890703c424144f58b660a1c0bb84f50a0213dc3c185d689ef031c28d84f68a0313d4143939b034a14040b189bd0f0625ec2eb8e2a8a0313d4143939b0a3628a43c18ab50a8238a407b44f78fd61e0c2a044f5850e4e6c77a44838232120a278c56f1ded104e28f86130c56195c29984130a3e184c31586550d92460c32b8ef5199213c4143804489e3160c6e184cd096f02ac1e844ad891612246a144a984fa1eba226c3ab113d0b065288ae10a3e0b04b3e44499d7215b475a440d91de1672204cec91d96116c69743ef88d234c21e8c6d505a10d4e36a825086375a6419a431980024ca43a587491e09016602c8044862f3be42368eda85a30b446988d3908a634ca17ec2510096181217dc347050e3bb2168c2d11dbe115477642d188c211b476c42c5904a219c226429181663ebc385810685170424083806d2be909e6003843684d34b1c77e813a84b70d1c28d907e846b005c3c182352c81093e2988410849336ac827845b207508d63108016845305442b242278b6e04da0dbcd2f1d9a06dc72f4225aa9e4bdc2774211a6fe4b9c3c787fe83ff185402c93fb0089073e2998656811f017451c8b75011e2e8c5b481cf156216c41148b1483eb001475841cf811e2e8c5ba805d14724b9440c852321e1023e5b4878316ea1b1c02e8a39011e2ac40418b69039e2c546a08f152c5202ac25095551761073e2898b68811f2dd4363805d14722da417c8b91293e2c54291830280bb2da402e8b91011e1bc42658ba306f2439c87781f50119023e02e8b9116d2073c3c186651746439c8778379011e07d64bc949b1629073e5b4862b1aea27145d8405d96ea01745d1838316d2073c5d8944b12f2030406591431629073e02e8ba316ea0e0c00f90dd162901765ba8b6909961eec3c186210d6a07d447386ed04b62e0c5cd82491f0d016e1629751003e016c55e8a971556436436388ab0606223c37f86f109ea232c578805d15dd016e00b9751003e016c5478a91079e04960578a9c80b718ac1ef97510a122a8c1c190d9115222ac3c9888f13e6145200bc0170422073c1c5805b024a0fac01286ed0f0a08941c19000839f04940e780250a4a22bc40e807d0a3e0fac5da94d5059628b2092c0250dda330403e801704220b5c0e786090ece22a445588ad10aa1fbc092805b071607fcad3944d046a10241e083d7044e123caaf814d0e2a20341278c911689093e304948713622d5c17e87a883ff005c108812500b600940e786090ece22ac4208029160a10242de4125804a073c3768125005209a2092c025039e18243b388ab0fde01f400b821105ae0a4cad3944d046a049420483c10712089c2478225130e0f54a2b84f10de2232c6ed412580fa005c0ff812516410846108824f04f201f45904279849e09e403e8bc484f3073c304807d175e438213bc6b70891093e01286ed0422073c1278269942e1e1438d86c720f65914838424f804a08245d3857e8423009400b802900fa0844113c12517b22ce458c89f91155084601481ff839e182417d8766804b089c0ff802500fa08441e883d5166e09a45904211804a073c30482270ece09f4456908b11461fcc0ff807d1772005c40382d10422093c13c827728ad09e64d88d0514a109de37a8024849f0f04304876711561fbca2680c12b4e08d44478293071e0c6418d81690782043c1ee920719820efc12784ed0a22143c5de8704849f47fc34b89830e46090e33894fe842301f42088b2083ff00943ce81ce804b089c0e786090052009403e818116420e0c95f4025839e182495a802483bb07740ef835f052100960e782270052278c86c88ad2116090c455888f0fde22a43c988a3212201f447881811772182400b88db029a189c127802501420eb41d58277071633c45a1877f03fe0844106839f02ee0a2c1a982350552095c18f916f1a1d07fe28084f7220500964f188db029a4364455888f11521e4c4519091004a0f9c13b82d703fe0e2c153840d2b1109de5bd932b168618bc5fd871b0a29093e28d85c30e09090e4f18d0515e5089e00f801683ab0b641a38704839f01f45b481cf005207541278b7883ab073c014807d16d20f544da94511392436437a9456839f26d4363807d16d22d9c1c183cf07de438440c85db111e1c1437f84fd1e55060650b8a2d0a1226c20adc4a904a103b65a981170b4a2d4c304854516a62a343d04005800a00bc09f81ef0132027c1c7838d039e076c0ea80ed07ba132c3dd8783025e0cb4907953524664c1c38793870486107413f83bf07f622ea076c005005e04fc050838f071a073c0ed84cb0f76471409786b5220e01148ac855d01d904fe0178005039e076c07e812f89964714adf91070bd253b207ec02f000a076c07e86132b7d03f6002802f01fa04bc1c6920f09961e0c0fa9386825f00143dd802e81fb00bc002878303b64fcc002405f8dda1c9c2ae9064805f) (ReplayFast.packedGroup 6 0x9fe1c5801703c6064422b816102d2061c11a8659058e0f7c486827f0d4a4142152c51f00be0e2c00b85cd0b92457416b82350daa0b1c16881dd87be2664a418dde82170734264910c81fb41342338da681db11942368d9c80bf042c28f805f01fa07640ed80170b92074c2e685a5046a0a9420981dd16aa03b45a841dd882608d430881dd097a12d42418bd4897b30fc62e857b0e361e4442e44b5846a18442e18483188205fc37686d51d09120e2a281170acd0776308823517ae318c38d85c303b9104e1af83cf2e0a0f3c155896716c10aae1e79696854b07640ed80170b92074c2e685a506be0fbc04782a505562c5c4e58b0c8557182c38d834703b90a961f78235174a2c3c5b78b970c22170c397871b231e1d6a085c05f0216005a07ec05f002e03f4085c349021507de95d93df0f01042e11a839281fb017c00b851f046a03f431482ab0a720284a4b85ed054a0b1c1c983e7021607dc1dec4410896077c5378308854b005c29c94970dda50142fe85ed0a7e02841af82350de21dcc2bb85a3058e0a9415783931aae04dc06083bd0ece22ac44786ff0d820054209889717a50ef64bc8766855703f402f851f05561bb400b8629046a14fc01782c70daa0bac22884bd0f161c348a542ab846a005c0958131026603f402f86d507260b1c314851f2c8219341f383bd0556120c02643bd87ce1b5428f83bd0bea17dc2a385e509060a943b583091aae077c46b96a51285120e2fb85f50f02163c2c9888304a10ef643b855305860ebc1de827f0a0d0136314925b009a53b207ec05f0a3e120c07e81330dda12d446684c38daa114225ac0fd0dda04cc36a83a488a30d1c6d3905b08be40da113d14d1dfa089a07ec23507de03f4228843305d5120e02f80170a3e14e405084830cbe12d421a84a4896b120c32f80170a72028434684350409120e11a83ef002e14e4050845115b644cc6f1801688a30024003868b03be05841c9443d8cbe10d6897927b044d0fe66d8904108aa408a1d2c3a51b46361c2348da6874b0e9480c847520390e96236800f20b5064e3c58192817b02f42fd41938326364c6d184511b0d064e0c9901908be402a0c9c00f08aa40ba0afc15f2219017e28f819300be028409986d5074a243c1e8c57902690e960508095026645341d241fd868e07f2160cb1d17ae2f4c5ea894f178507f611a86ed07f21c9c837405f80be147c0c982c1002e173436a83ef03fa063c32783470dda41c2160c0170a3e017c2e681930582190c32484430cd619a474b8cc10ccd0b0600b851f00be17340c984d10a3e005c0c9805f0b9a0b044cc86d5002e453477e8443002204dc32f80e304820d246a194c70aba3c8a160c51f0326017c00b85cd0c8a192c8a68efd0886004409b866b0cd2038c0f5866683fb10cc3c58ae680bf147c00b81e303260fbc22b8141035601cc03a806d0d16017c55981fd026e54d429c843507a1017e00b861506922f2c20a86d50c76350c37687270aba017c1609020882b005c174c61505d107f600b81e307de115c0a081ab00ea01b455981370a721b541e8848308ad064e00b851f046a172416384c303fa14e409981e30b92115c0c9878b0daa2bb431484bd0dda1c9c8a5869d087a164c25a41fd846a0b1c00b85c90c52040c29f83a707ce133c0f18457082a06240fe86d519161a3409b84a5055e165c08544cf802e17241d38127025a028404d85e50d9a0d52261c2350a3e0b1c00b85c92666130c093812d026625941d385e489874ccc11a82c7002e172431481e308ae064c0b48161121a09fc2618539026217942fa8337009a21dc1f382c2898708d416380170b92115c0f1819302c209fc0f8933302d2243432c85af07ce0b0c53c876b096b1bb457f448399b60cd220ac1e308ae0bbc0a0886a8827005458e43ff846a0b1a1f7c2350a750c5e18b8d34877305440a98b0a851f34dc22e8d3284b334e41f78d368417295c0864179a6f6243c09e4135851e04d476f844f1dd904d623284591db103a65da80e90f0a21c2074c167002e575a03fc38b05ae267c1d589a6805304d44e7807f169a00a44f1816701d224cc678975116ae2c640bc957d14b905e609a89cf00fe2d340b389b10716005c01489e30f0a3e62074c07d16324474105407f8052278c1b6802913c60f2c1dc90e0805301fc5a6802901ee03a44999751163204d44e7944f14ba05e412c820b9146082a12cc3d32122083a105d3d7139104d6172813481d30a4c03f8b4d005203dc00b89b10d8e3aec9de90b0805303a4149802911de273c38e964e81d303a458c893311de273c087807f169a120c105840104b226c2105c93301d22c6403f8b4d2b8a42c44d840e9926603a447789cf00fe2d34873827d0416228a03fc9b107fe01fa150c4b513d901fe52e89b100fe152c150407f871a005c0b1937500fe59f44e743ff85962722160c46908a240da15fc72701f205bc4078e42853727fc2618414851f3ba476d84531df1093e03e80f6840f280c29182070d8e2a8a103c7050233223484c93d7011d031e012851f0c42009406387832bea104a012c0250232031c90a8bbb15022a2c14780db05321cfc73c4119804a423414d8a50804b147c01283f2818f0464063851f0c4201120e7c537137a04ea063c0c70f06046608c80f70a46073c0788a5d0606))))) (q (q (q (ReplayFast.packedGroup 6 0xbe45eb4017863a02441e6829c8023014c0578235002e318c00882cb17ad005e1f7801700ba0fbc02980af00220b2c5bb4017802e02940959143026203041e2807f0c2a4b4400f801103d6017c05783ef046a016c163814d0b4a535440a88170fda1ee40e28177025a4fac53190ed067d04b60d683990382145c765412b825602bc029801106ee06f2095c0af00a60f3c8648c36814b04ac05280af00a600441f7812d00ba2ddc1c0834e825b02941e788b90257029402980af16ca004459283810379029602980af046a2d5402980af046a318caf8801080bf004402980af00be006c1408ad480bf02bc0298011035a005c02f812d014a04ac099813716ca450c94d866d186d04de02980af046a0fbc0e1805c826708d41f7801100a602bc20a813280bf017c057805307de08d409b805d02be2d940e1c50918c5057e0af8016826f005c02f813702bf18540af4137815e014c00883ef046a04ce09982cb002104ce5928b7702662f5a02fc0170a72017c177937f040a02bc9448d2a80bf005c29c8017239e017c0578053002208d45eb8b25069e2f8a057c017026e02bc309864d0dda005c30a86130bfa004411a8efb03861d9c456908b0a2e1e7c5a841c3802e185430985fd00220fbc0e1805d0ece22b48458d050a2e2c4a0e1c5fd256902be00b8629015e194c00b85390022006c1a3815f1e0906f630492be82b314341cd4137815e005c314854e826705440de412b80220e1c02f41279a62119469c4125824e049423384651af1049e7e98d7708da3f92091cd2f02463b2a092cd7308e63f52091c4671d8d042e2338ede81f73a0c2338e7e81e7146c77c40af802e171c36a83470afa005c2e38347002e171c36a8ef9002e171c28d40a58cba005a03fc615128d017e008838506be014c0d68235058e08dc1bd8bd707be0b5c39d95d51195016e1c2801080a7014c00883ef046a016c02f8b0f0452017202fc05b00a600441f7805f00ba0b2c583405f80b600441f784e900b9016e008957d00a608d4008805b16a60b2c58e405b80a608d4008817b0c4a436445188ab2122223c106881109b1014e029801100b655f411a82f929622f52029c0530022016cabe823500be25fc0a685651849017e029801100b655f411a862503d2005c2da8c230dda512c45188a91156215444781d50a7220d43938c2520aa1514945405b80a60fbc008805b16da0b2c02e405b80220fbca58805c80a70fbc00b8053011e0e840a6856480a7005c8a180c10742053400f801112ee159411a8c5d289622ac42085bc8023014c00b805b0b9a146c0088537068e5b2a02dc07f046a017c55e86c700a61694008801705f22b5c1a4805b152e08dc308893b232101fe11a83ef00be2aac0f4801715920f5413e80f3082224843fa8a9705da0d2456b405f80be14241e7801700fe0d240928a9080ff017c1e790c9157202bc56e405f80220fbc02f83cb079a2aa45528aa300b60be4553405f80be1cb41f780170c5643245538349151e4364b8288ab06da1d244478aa907521bfa02fc3ef15460fbc02985a5070608545584053802e140c008c235002e147c02f807f0216004402980a50a7204cc09582c701f6048c09b9141024d04de0c692a508a1049e9ef92bb273642fa091c3df000e45340c6886d0096115c1a084510d2653940e140fb832a077c07d8007009606348a0914b25421cf485f40fb832a077c1ef878b031a45040b9961f05ba265c8a540b1997a32cc0078258814b014c00880a5025a0bbc02380e3003202c40ca8476816302940088053025a0bbc02380e3016a08142db812307fe0f7c97692890585029611a82c7002e0e9c0088235016204dc00283c7014902c60298011024e0aa415782ef040a02c44368439119610f2058c05305de09141028011046a06540ac843505823a5c00a40a587be04dc2f2826d12c9014e00881d900a616dc0968123046a005c32c82c707be1b5405294c5032a232c3b5839c814b1b5423f868d008e231c910954d01c5014e11a81d9058e1b540508137055e03ec46594c5016208d40ec82c700221b54050813701f60a8c1ef94c50096029411a83c700a6057a0ecd3a5002d004600b86150022057e00b93a51bc500460af801705d200420c9ce711a4e09947394011802e18540f582350c760bbc0c68131025645049ce82c7075a0eac1d782c325424aec008862906ba5ba20afc017024e04b4099809b012a4e740af83a700460ebc05f410b80fe017c00b851f046a17342e4810b026604c432782c7032607f49ce910d0dda0eb40ec81dd07f107f628f807f03f9064e00b85cd0daa0a92085c51f00fe017c0c98017021607f600b85cd0daa07f20c9c51f00be01fc0c980170b9a089c36a818f054b18ec0fec0170b9217340fe4227802e089c30a85cd0b92266415281d904064f7c4e142a5802e17342e4899927be0d62113c0170b9a17241138193802e17242e68191921e1b541e8407f80be005c28f82d70716064409980a1012a064c2e481d103ae243c03f81dd04ff1b5409a4193812a04cc0968127002e14fc1d3819312ca05845db419387160b5c05f85e5076a0ebc95b81c92b45064628f805f07160a940f18457032a064413f82d1251205a41028e9d032602c4a6242d185a2005a13fc38b002e078c0ca827f05a314e48ae939b0841) (ReplayFast.packedGroup 6 0x960e18089018a03dc0b1805d00524364451909101be009408a862722ee28aa08ac19f01be28b202ec0c501ee070ca28805c8113022406f8a2e8113022406fc1f3018a03dc00895c6811302240cf8a2d130a00a2044c0c513d203dca2886ed03e600447de80890d8e28ba044c9e9018a03dca2886ed03e6031407b80111f7a1bd44e286c71351009601280df15e6067c55a83cf176a43843048b02804b0094044930f01be0672044c08901bf009406280f728a2147c00891f7018a009407b94510e4e203c0fd402581be060415f83dd0782037c01280c5005203dc008840314a218bc1af90d9115222ac3c9888f022a145206fc0c501ee00440c091f7030206641ec80c501ee058c01481f3002207145c490d91156223c52686c706e2500c37f8fbd1f1e1444378829928c2037c09d9551056235120e2c1810332031407b8163038a0be451541c585a60d9c014942705f226d20ccc02903ba03140cc80f703e6004413e95c7149a071451541dd818a060401480f700220e340f586c7149a077438e913483d703140cc80f703e600447c781dd03d6277c7de829904b906063c281f3033e031407b801128fa06020cec0c5033a03da100c3c1064107f6906843e83e737dc062805b01ed070e3c281c283d7031407b801109522e6418141dd818a03dc008819f145a0f7420183c1149a0d9c1738a2b02c628ba0ecce891eb6098c1378d5283af004429a954502790756008813a838f196c14f96a2838b079c4a841c3818a03dc0dcc0111d8906de008826883673d741328d6283170044020818a833f0314127418d88ea3e9a062c0c52b51059e68f81b9036d053e28980c5821e059c062414380f606dc0da81b2818b03141e1412980220b2208ac71b160503a605d80b32249036634988e0812b1524a76407d812a45e403e81150f0a15040089305075a4b7a04ad17900fa065431485c90c9a036404a800505be337ca76803d101a17d456181432ac20d4a04ac0d922f201f432685c9032a078c1c5838d0daa057404a85c903be18a4a76818d0bea21b456140958b9206540ef81e307160e3406c815d2c3e025206cc5c90c5250d40ca80e903be1e2c06c40e9a2f201f432685c90c520654002880d0252026c16f8cdf29da17d42a48ac30cf6259206cc6d50b9218a4a1a86ed0749025695088ca80fb45e40ca814f0b92045406c878507ae01f4008809502c603a4982407d829e172408a80d90f0a031403e4115871a1e12089c347022903660a785c90daa044c3b69141101a2ef44078248818b00441f9407d87ae001446f807d01ee43e4a84816701b24c840628e88829f053c3e04177a35a03ac332414f832a450439d8359071a0e743c24113901a1c9a065c0d103e603dc07086ed01961e0c6f940d1829e28dc0bb8a5f033e29d40688a2501ee525428f811314d6262c541419f94920e0c0a78a37079e17120bbca8302ee29d41bc814f055628da0bbca8301ee05dc2898a2482ef03dc0bb8a6b27ae22a442a89d5067a03fa0bbc0f705a60d9c28994271449053e0a78a6b299203fc0e28a5f0386147c07b819f14ea03c4512837f0e3a16d40bb414f838a297c0e1851f06ca0b4c0cf8a7501e228940a79518838b070c28f80f7033e29d40898a6b06e61eec39694811505067e07b81c514d64f8c28f819f14be0ce40e38a24833f03dc0e28a6b27c6147c90a819f008a52c454141c587d2075428f94bb038a01120eac3cb03aa0dac1f68a8283ab28941e583eb064a03dc40482190b89071e1f5849921b907164e58a82838703dc1f494bb00b228949f18a6b008a070c53a949514be1e6454141c381ee0fa4a5d8059144a4f8c8578a6a8317011c09e4177940a1eea0afce891b6a372c13995411ba504c62a285a906d103e607c846308d23eaa07ccf9d08de3e82074c3ad134d01f6ac580e92b1601f40b380f102de03e4a64813106c5034e143902c80a7004409e80d30276077c33c807100a5037e05080de826f01c40c74131931208742904117822e0a22091c78327a1044e31f80f6817b02f428340d18a2603da066c0cd00fa034206ccdd11f16044c70d40d1826e033606680f102be0344987815c81a3033430b80d9040621cc9ce80d110350366066815f01e20f1409180d9066205dc1c8812d846e3ac2091c0cd02be05dc37780cd0c5a057c1d58fc3078a4b4c0a09049024614ccb0583af043e041c316960b042612da091c3c5019a4b4c1d5862d1f860504824821f075e057c096861701e204c4a6487dd072208dc091415f802214dc06b8ceb031625fc09e83ab0dde00f41a640cd82be070c3168615042e0804886820301a6033414a8c728387057c078840d01ee00444e68ebd00224eac194415f82be070c03e816683870ce40af417781e20b3a0afc51f01e21bb41cd837b1da104de16680f682670e6c092413189da13ac25988232ae6063c1678a14825b04b40338c9b2c064432096c62d25923f0c03283ab2c1104ae223865f272102be008813c814b2204b4b80eb011d02462ca93de811b1c74480407f826a193c128405f8b9a530c2524053894a0814346827a802f005c289862b0022017429b80d712fe007ca1a813d029a16940eb807b00a60c7402f81c7011a2b7a02fc08d1725005e15a801680bb1bb402dc0111d79005e97580e70672144c00b8053984e)) (q (ReplayFast.packedGroup 6 0x10cc32f8ca904090ba6357834884d70a7c1b2816083d744ac14f828903d60424091c29f05120d3c002809f03d60fcc097812300ba17ac36683af1509072e144849f06ed058636a828902c2008421d825082c304fc144804123fe333c443415783e60a241f940ef8c121d8201cc27b015900de0f9853c8043055c077803703960ba41a382fd05121b04251867f053e08d42f6842504c600147f58fe30b2e1c9c89081e105ca058434c83151d1e09ac01c889304761f6c413846b004202d43b78a7885fb0a2414f839d084a0f340f5843485d3072c077803702ae10940028fd7051210943a99018804300843a984b884d70a2400281e114762df4af241cb85120a7c0778037074e00140e5826b091a16649258eeb1d921d4477842c5800a221a135c4251e1d072e14480ef006e0e740ab8425079a0a7c0f5835324ba031477c40ef82ae0a24035809906a500de1448005006e00f40f0809f01de165c92e83470dad03be04f86d5000a027c14482fc806f0a7c14481eb014e121c24f82e91dda06b42b58289000a055c0e480ef006e1d4c8034037835a15ac144800502ae072407786cd053e07ac05387531c960ef47bc826b006e324c7a582890e921d3c819903520621a640e54037806e19fc3ed88270852157c3a49031058a40ca1dec289039206b42b5800502ae03bc3a9913f2e1d03be7e88fdb1fba03bc72442e9853e0a240f580a7090e00141de82e91d910c5618a872685d30a2424382e8877b0a2414f81eb014e121c24f8eec83974a040e542e98b3e1d4c3a79031058b4a04817415782ae0a7c14481eb044e00147644157999e0a7c14481eb044e3bb43a98ccf053e0a240f58227008240b40ab8e4b03924e0c1d3849323fe0b120abc29f051207ac1138ccf205a0104002814d286e0d3c0ab82c58e9e40c2113c04100d612040534169853e17aca5b876b044d015e6f48de10ea637ba018c7111ba9000e0b486b126b2203436a816908821ac490e828905d217b436a8169091a11fc35880570d9e45bc33e82c5058e3a2c1f383bd00063a6469e82651d59000e0018d3700623a42162c2890ad606b479b8d6f1d1206cc01c8557058a10a202bc2890daa05a4246847f0d62105c0d6916f1d6634b474f8eb91d82015c2d043ab9eca09946b6416985120a7c1d3859911820a240b483ab2bb20014175c4a505d50eae14f8289074e16641319333084a072c36a841d094905a6144829f02d20e9c2cd81c90756129436a43ab8d1a0eaa0f8c1f303e21e6a21ac5170a460342215c6730e3e0322212c2e903e61bb2210c391016604ea1d4c3a907061214468441780220b3a20ac1c503ed104e0e28780882340e422f8da8863707140f540f98d760c6a074c0f91f6900960748024812b0254012412382460092206c9dd0049102e3c38024802f005c0124403a28600921ffc40b00490136026802480bf017c012407f80fe00920ffc1ff00490fe6222802484230844012412f825e00920e7c1cf00490fceadf802485170a2c01243ef8a06009203bc07700490fb6404802487ab1f7401241a3834600921aac35500490f463ff8024879b4b9c0124337866e00921e3c5f300490f0e414802482d705ac01243b58c420092081c10300490bc617880248187030c01243ad882e0092006c00d00490cf619e8024875712ac01243a9a80a00921d3c53f00490e868e88024873b0e9c01243918ba600921c1d3fb00490a0e141802486730ce401243818ad200921bdc3a100490de643a802486ef471401243718eaa00921b5d43500490da6364802486cf16c401243658fb200921b1c63900490d764b68024869f1f54012402d805a00921a6c42500490d263dd8024867f55540124331a63a0092194d3c900490c76afa80248607340401242f9aa060092176d49f00490ba6a4b802485cf525401242dfa4de009216ed3a100490b666f1802485a74f6401242d1a21a0092166d20f00490b0e8998024843f087c01242c1a3c6009215fd1c100490ad68f280248557132c01242a5a24a009214fc62900490a763228024852b190c01242898b920092143c5c700490a062e6802484fb18b4012427b8f060092139c537004909b6299802484c71964012425d8cae0092127c655004908d63298024844f1944012421d8c9e009210bc64d0049085632580248427192401242038c8e00920fdc615004907ce309802483d700940f594350142243c1a941eb804a50d405080110856111a0efc1e1000a077a087c10f1f3e11b46b4410f88ea11a46b1402980223b1402d80250022147c29b810f00561dac000889b2342043c01441dd802215e4301813a83af106c1cd82ac838b18ac01241c38b5a00920a1c0250d72184c4b485c1045d043e012851f0a061b54012810f0a3e14dc0088ebf03863ada087c0250a3e14dc356919d0daa1284008813b004a147c0a1853709760adc0eb8011021e3a2475b8eb31a5a239474f4143804a050c0e286ad0a3e14dc8ce8162838b1b54012851f0a6e004475b8ebf0a06070e0088489033f13e475a419d804a14dc0b1862b092a50d20ccc6fd134506066b28d5302cf018c355825282c7009430986ad2566190437d4143804a140c28f4115804a13b4b7793f681ef504401240df9d9a397c2b78ec8818b14bc16c80d08113050c0b3405d8a260092014c0111d75) (q (ReplayFast.packedGroup 6 0xa241b0405587f20e3c02a8245071a0a2420083830bd201340a78d2b0ab9053e1fc838f080259d202ac05508b611641ff83f90512056c1c68157071e4f9c177827324b60d7c068860d029e05349d38d6f14825054521414f88b611641ff83f902ae4f9c20086ed20f5015622d845907fe0fe4144815b071a055c1c793e705de09cc92d814f01c24e9c02a84fe88b70fe41c7845b0ab9119638e89e088b711641ff83f9071a0a240ad925b071e4e9c6954459851211621fcc28903c60fe422cc15b0b2e0d221fcc28903c607940a0804b04f60174b57416b84c605ac9af83f8880f101c222c00503c1052e17e814a887b12fc1fa44379d721d4c75d428f851e119a219c1c5049d030e00880c301d1005e00b8044886301941484409838a0d3a1f8c4a1069d0ef6984813a84ef09cc0fd80d7005a09da1ddc28725110d36184816e843700441c88281063610841a6821b0763062ca6241139a92044c23a8192872f03a40f28041286d074e0e98000862f07cc27742fd8e2253ca16ec0e100860044071c42101c509de427927a84930e140de410382060162093c4f11dd1042e18b810b024d08e60098007086e10cc33184cd2bfd074e43e8e5c839b05445854197824a06d40938d3482630f840cb8fc2822b153427241139a4a34842348d26820b16ac0658a2680e70a7410a8091050e0a04a9082392bfd01be03781048017002c0e283e300e6162c93c82770f0101ce21e9297008f0d1c77c8eed08b634e2005c43d252e002c2c582fd001616142c58289053e011c227843d252e04c421991ff03e208cc0e68073022a43dc0894115889e10f494b936905ba04542dc831e839b085416f88f6826308540058289087a4a5c44481ed0b0e00542698f4c822b1c9c8d6824880e708dc204400b808e113c21e929726d2107c039800b095e17e408a90b326ca47fc34b82d10baa1a2c0e987270a4e04c4a9c82cf07b60f047b041318e2a01140e6832d1a86292c50d81e70c1604c20e6d12129a504562ea8047087a4a5c9b481d3039a0c7c1cb8433285a10dc08a865f07620eea1cbc43d26d207340e9831f00e6002c94b80070d160e5c26982f90776350ca31832d28ca0aa425343bb8aba09221cbc4312a6a0c864a492ea80e710f40f98215086610c434586630cbe246a005c047087a01cc005943f124901ce8ff868b03da09f4458400b83a610f49b481cd063e01cc02392970016198c34991b109de10cc0e283f10d15002e2ae84370016001c34581ed04fa17ecb508249868e0922039d29726d231fc6a18073243a19ac32f91b1086e17ec13e868a808f113c21e83bd008e4dec46784d5086e198c8d88321072e11121d8ca071a850e5e21b929726d207b41dd83b129ea0694b95807303a6350c22c4321886e4da4144858707760ec4a7094f5064201cc1cb824b08b31574235444f887a4a5c0578047086e198c8d8937b002204ec03694f5088b0714272443dadd604d207dc43d01f611b42398e7c88530d1c6d7410b862e11cc08542fd888a0bf4214845b1b5d1116829902b08c2367a214c45905f906de1398011036e10a2220c273002204ec09c806b120d06de222844f08ca3e9a0bcc273002227ba04dc2810daa0a04220809b02f20a041448273036e04d2220c27305020a240088441050209cc0c5942d00290e960088038865f0a0411dc273031605e6a16805a82e30044140827302f204ec36a818f271a0aaa07ec2810da903b620d8eb081230a040144027829a26fa00ac015004e34ec22d8efa802b00547774027802a009c36a8eef08c23c3a013c015098608746d84015802a107c36a83a5004e08746d8846d08dd009e36a801501da03f200ac493068e12148a08499094a009c9b48014804f45047bf8cc101220be4b7591831d0a3c64197822d0fc21f8c8ad87b504f215ac14f8581248e13949b48e4f1bd63d3c8f780270cfa197c11d914b05ca05c2048d1411efe07cc66080e920b611c482684cd01223c64254939b008a15c474244a9998215ac14f85fb0b223a14197822d0fc61ed492387431c9e4d9483744a58932455400396aa89330d1c36a901c8927124c770449584e614f2249c433000e452c32f8430890b0d1c6c391eb1b4d02460f984cd012109e68a6827908850be614482f9229a09e632f82788907125c48741b784e606da214c273002210a47d542fda07a11cc6cb40e981d20fbc13982fc88ef07cc16c445f873620141cc43bd83e64dea074c6d501d209cc1de82ee81d309cc00880e91f510ef618d845e81d309cc00880e908ca3e7a0c6c18d077911be10e907084e70044139962488bf006c014418d88de117c0c6446f9aca11746b54453997a117465b4353843a114a12cc25906a611b423a8edc88ab3c542378d4086bb0d741b4938688a73bd422a845308c2362a237c46d1dcd11ae1a38d0288cf34e4782845f1dd911566d78455203d04ce20d813288c73c3c77d84591ddd115e0e885fb0b0e0524228c1a30ee22fba223d1fd19aa00f40cbc3e1032e1302222cf9d1f4211647cd444184d2063a21ecd231a42119469344299f46114c7ce4333802232e419994ae877b3ed46b484611f490d4e1a98258821f17d49d48bac801f043c7d08fb5001e35aa1b1c25906a611d4236836286a73c140078ede851f0a3c23a84611dd50bf60408431121e) (ReplayFast.packedGroup 6 0x4b0c7cb87cf0bc6142a04acd6f012a44148d64095ad6a37dc02d408782de01b62ae84191c85014e029804b086e07d202fd4d325d6039405b80bb042e5262029c6d5093e3adc0018037086900be2248000804707240174003809609cc16c81f3009603a40088391063609cc09d8003040a0bbc7dd827701c5000e025800303be09cc18d80e900a600441c883ef05b9000e025827301860034011819500060e4a011c04b0186008c1c582ed01d200441c8827305b207cc10d8ab28047012c18d8273002204ec03680c301d210840068393030e008c0c5805e809703f40258281010e087404a845505020be204ac087043a012c140803380663502043c28100960a2402382790215012e0e8804a80af35240c985711b5a3e0c1328f5280673c542308ef4805f00cc0178037838a0d92017c095006e012c019809f00ae021c00288870632351c01780370066012c002809f00ae021c44381e103de0c6466d8095038a1c1c9b780450e72028410b84870bf6037c188849d0ea63c1a04ac00d006e012c019809f00ae021c00281e1110e336c04c831907da07bc017802108760c5404a841d02e60c1400683ed0ede0efc16780b502950266019804b000a07844439339063202643b286bd243a1cec0258033000a0c640f0888726721d9435e8037008a028424380df062209c472c40a18066012c9544087893e4c641d38e632706049c0224057806e10d2024c3b3143100ce019843b00424b1a019c02f009600dc0248203042e14f41358045010e0c44019807f08a6015c2224087a9ee012202bc4cd0ac5012602583550daa0122025c02f05120a0410e92c704fe0a24140802f043a32849638ccf08c500de18d80a10daa0cbc1448273002200bc134807e805f015c01b804b005e121c1408105008900be025803700ae021c0f9802f017e076c14a811f234654d49928069076e08e208fc0570daa4b1c14b41059e1a3bd42b78e6e817f021c04dc1f3086500be1b4802e810f012c01b853c8097015c13182810086120c04386d50095021e2bc82628097098c1408134805f00bc01bc09b063500be025800d005e015c02281ff010e098c0f0803d006e46bc88380330d6a33449c387770dc21cfc4ce957b15f500de02b804b010e098c2f38045006e121c0198263001a00bca7b89091a8e221a043c1f30502084c0c8404b80ae071412782b504ba53dc025877912120d6ca9a91a3010d012e883804a810f0a0414b4057851200841c1843b11a1012e14b92512345010e0f98031838a0972006c0430062003413d82c90159010e006838d00860a0a018c03105020e9409f83b502e10036018804b043a0f64a45872700ae02fc04381db015a3c8c8d6800d0ab9021e018821d0502010c1d68727043a021c7888ef108c23502043d1ad0aba021c6a0404b809603e60f982de817f03f40184057876a012e1788031050203143768efb00620a0429e403180620dda024d2c7074500e60f982348063012401c804300620c6c02c800504f60aac1f982e7259653dc0f9831b01c21bb4990823d0e22015a024c04300620c6c07f805907e60b9c0f98727235a1bb408f40398062001401c40318086012402580bf01f20b9c02e82ab06920fcc1bb8de72a6a07cc139824501c20b0c0228007065a04146a28030820b04147db40f9871a012c01c40bf84f6010c024815b009602b41c683dd05a60a0c1d7828c809703e4008804b080202fc13140f98096012402181e32736004410280bf8a7a01d60f983f2809709ec0248075040a09b40ad804b071e522c9bb889d2d7d012e1e380110096562c18e8a0107b6061405c80bf2cbe0c0205fc04900ea0814136815b0086004402c843902e6198c0f295e726d9012e19b804900ea0814136815b0086004402c80f9071a4e6444e81e503c6038412283af0096061c58080bf02120aa46a182fd1bb103e6024807502b6010c1a4953507e62f1c16140758086004402c8123070203e403a840706920e3c021961f226101d61c78043009201d4225912f298e1b0a05cc01101720a8c14540f9808601240f1807501f244ba091c0432512004402c840103ca078c0a080750896048c0f9826d057e05d40d5877b02e5048e021840103c601d489786690cd6112c0f281412512012409182ef0406085c0a781ab03da280441b95fe829f01243bd94c70669048e20081e3002210d4225804908f63faa02ac6632c8501261a4805506ee09cc36a826d0091047e082906480930e340f1835103ca010c02c898f2c8a3a7402480e1029d0156919804380aa1b54144804304e60dda021c0550512010c1c781652c96017408f840107f60fdc1e383a902d6055c1a584c50591047e02a81cb00860e3c1c6817702ca0f5474e963f053e047c2ae812305560f741698c8b089a4942091d1bf0245047e02a81cb00860e3c1c6817702ca592cb1f83d52256047c6b780e7237e46b4215815f1a1105de359916d243a587c1ff416580aa010c1c78009274609ec0abc3d5051207fc13183a901c2124446b411fac7e33340bb8d6e80870154174805d0086015414481cb03c607940c482e702e5010e02a86cf0d1e0a240e581e3032a047c1ea8e9d2c8a079455781650086053eb6c855d02470bf46f8405580aa001401c8055029e0aac09182af03d5053e0b0805587f20e3c02a964f00aa)))) (q (q (ReplayFast.packedGroup 6 0x76200cc417000a04b2004c1f3000a01dc0128019015656cc0049295005a068c9674019804a09f4004800500ee003c0f982bf00720a1c04e803b003219bca8e921500860b7c1cc404380ee07cc15f8287013a00ec0a3827d088e125c25080110cb6010c26e821f256e277a021d475058100ee228892880730df436a800b1252010409a4025800a01dc23b800500ee07cc018800500760024012876b04f60b1c01c40258012010c012403980ee00aa012c039004a011400295b317de003c0e9404384f60b1a012c0050072009424b803b001201dc00880572bca010c3b5805109ba129c3c78df900d2236202bc0570087001403b804280af0ed402b40698332387c27e8fbe80af001403b80090072009424b8051002200ec75e8005004a025c06a829d002232b400481f322fe1e3c26b82992dae17ec054865a80a3004415083d0804b030c012403b8daa12840514039800a01dc0f9829f046a49a401c82870012001403b800f0156004409a8ca1234649442534039853e001403b8038804b03a40554009800a002403b80f88013105c012803b00120104007800500ae01bc053805100d24dfc32d405180820df407480a702f2014448690b301ae1134b10936902b1028e002807708ed01be00280770012125c23b403b876a00960048041000a02ac98d9311085a097c15e4009800a01dc0f982df017602c4007800500ee015c0f9800911a613b401d84dd2c064c6c15e887b004a060c3b582b4804b0e6411b8f90801302ec058800f000a015c149800900de028c03280251c4e0f9432d8399064a042c1d7830b057612ec74480f723c220843ef80fd04ce3da445d876b0e823daa07ec0fd1f4d042e007800500ae002405d80a300ca389c32d925722fe0562051c005001e015c004806f01761134085839905ae0444051917f007d044600280770162003c02b800902160e6415e806f03e621ec531876b0eea0ad2085c009057a003c00280570cb61a5412f406f8736071a004c0b1001e001403b805709460a1c05d8045001201bc00280b1001e01dc02b84a3017601a41cd82871c4e5c2c6fc406f80d2495c713806f063e149c34894b512e23432037d29d07320d040e94009800a01dc05d80692c060f442f8931b0012495c713800f00ae01bc98482b1021604441cc825704c1044618f95c90939042e00281d6817702c404e80bb28ea3af205dc005001e015c05d918881fb059c7b140f781ee3e8205dc00f000a01dc05d84dd1d6e3ad4071c4fb1bf902ee007800500ee015c05d81c3056e04e205dc029253a02ec3b582b881770e1c15640b1800a02ac00781b700af01dc667805680ef09cc13680aa80af015c12f8077057a1ca435983df0f6101de26e83d10be20fc436a40578d12234c27684dd00ae01a415e86d500ce1a241e688d309420f0c04b81690ed6373c02240578076028c05384a106d5008e0e28c8a800b00140118052804b009484b4023801a105a002c00f00ae0014011804b05d61a3421783a080af1b540024023800a09b436a40058096003c002826d094621fc136842d00960e82002c00f00ae008c002804b072e094202bc00d00960814136841700960632007c00f04da015c23e847680af003c03b82a50be202c402b826d03e603f4071848b095a039405d8d4481fb0f5494440f784ce3d72071c26d073a0a92058c6b108fe024c16040a9873205240a289c302b101de05880a900ae003c20b80e300ee0a1c9448d4480ef003c0548057016201da072c4171a89038e2458077882e0d3c03b9188816302a4007826d001a02c403584810916580c1b583d505aa234a058c00f0152015c058827b050e4a2408840b18152015c007833f069e01dc6a184011a8902a600786b10d9e122423f826d0d12234c1a7405780ae003c23e840880af003c02b865f016209b405494e881bf14141cc40b1a70a0b0202bc00f03e609b40588057015208bc34a82c111a608d4143927b225e122c8f4955b061a075407b96c4815307cc05440b184da07cc358847f0d1e08bc054c4b30c821e3c1e84057801e09b402b839d0421015e02b800f09160a1c94484172d45015e007802184da03e2007c00f03e603941f9400f804204ac36a80a92282003c0088273000603a422780c3053e16040f896a302660e64a64810a801f008436a80a9228236cc00780570096460cb758359046e049410e86a280af02a436a80211b660962007c0211b661b54054805727be4aec06181c3001d015e0108db30daa02a402b804b04b1015e0108db30daa02a402b96eb04b1015e010839b060e0bfc1cc8db30daa02a402b80b11836003a02bc39b05fe0e648a091831599008636a80a9228210ec02b80e30096460cb7580fd02260084125839901be0b1c6a241138b025bac025829f2282004432d8399073653240f8810b888204161918071041503f607180e5a3060d22071c0a90daa015c21d80e901c6008601080aa81c702a436a805705de0a7c0f98363049d037e03e83df08bd003e163800e80af450496393df2736030c07480570089030e02585d480af044c6a480570ae211a423a8d88817f058405540a9a3d602a205dc40104b902d6200824e81534da48a08d2b00d602d2053c0a90006029a05ac2270902010400180a881430284744826f04e235aa050ce892c92358204cc62501d6) (q (ReplayFast.packedGroup 6 0xc0818a210c22299c0f4842514ee1c6c9e99439114622a44568793211607e40608317095e189c43485512da62912040c15b043a063a02dc56b00b5017e02f921480f709ec9bc403b801a00ea03bc04b057d01d600182ed001a0572039c1f30b1101be1f2868080d70034118406987ca0402032c8471116018e1ca8b1c80c356e40308b610a560b94232940f1156223ca018b2280c31c840a982e50e4e00340b7827b1ca9016e0018e6f038205f4497817b2c522c3201dc00301a20d9c3cb8b50806b1244040400f801e0732015ca912bf62b02014c0032b662fba011c41108ba11d46ca401183f6229a005c109000701cc01d800b04e60044696809700061234976802a8007002c008805b1d6a000c72e806100463aec344922b000201a4419809324421f9c01440238022008c005803b1a5a0274139805b0d820194251402980ea08b474f402380223ad40018e5d00c200ec69682731d6e016c0058091194212847598ebb005205f465780228053004475a8029001600ec69684a11d761a840018e5d00c209cc75b806b0526094c74f80e30022002c01d8d2d094209cc03582b7005500a6008800b007634b42508ebb00b6328475982731d6e1f8488f92ab004713ec037400380223ad4005803b1a5a02740dc82731d6e01ac149807300b632b4011800323fa069471c832528ea3a2401a8029053a085465084a108ae3acc75d833319721a8425d8139230200ac410915f0fbe3a7c8c4824c8053008c0398003034a0c940088eb500d60a4c0058eb900523ac41a083451d3e00bc03186ab03fa094a014c011004601cc001803b1a5a47f471c81bf005101ae02d800b002201dc452807b091a3afc0358011033d01ee139801100b6229401540778076004469640758cd6001474b407380b601cc005403b80b637dc008827300f604f402d803b1e820bba01dc01104e601ec09d8023027a02cc02d8f41007604340058287031e077489881c280e70f54376406f9b7a04846fe40238046002c1ea829b00d60cc4ba880111d6a13e475f938724a21dac0ce87231f61008e1398011004609ec1a4837710de0dc4a779530804701bc01182150371008e90a802300065d44005827325d603d4039809d046e0e64119829b13a2128c21c80d924a2172a039d2eb04e6004409e84270dda000c4df851e8047002c13985d10046532404e83b080df016c139800b005a0ccc0f6810f293101ae13980111d6d01a62ba86a7087d019634983a080171b5411d82730022002c09d818f271a0aac032400b81d209cc0059215000601a4220806b06b64e3405381c3136501a6139823b02690196139823b01d2002c07d80030052065c061818f002204f409d80b302660e64a64810480af1b5423c404790ae39ba021c00d018d01060e289088077019409b4039808258ba019c0cb143d009614f8287078500763848697003a17ea00cc0c304a1004e38382cc801f054c0aa8a8e800f001c004c04b08ed001e00280550cc6001c004937f031e0eec1894009882e001c002805501420e6c1cc834105b60d0c0048255195a036c02882b30616068438982e12512282c06a81d3008900260048004800f105c00280552d460e640038009a70e07142074007800e0a1c00280552d460e641ef800908be0714207835d03360de49bf80e480131ccc0024007800a198c189805526fe3512002c0090026003c012826d040a0bac3468019000a071446386cf000e19a406f40258032105c0048013001e007e36a818c803301d4009c009001e004c00c818f04da0d4a00cc01904da002410e8013001e00ca00cc0f90026002420b96b50032105c002800707320a1c00f8045001e0d0494781d2804709f4098401f802600249bf8011015e04ec00884e71a8a4c242534019802600240078046802700e40048005246e1b5413682870076001c20b839b073232b40118029003e010c00c80250d1248ac02b880507c2004c13681f3027a04ec12e80cf09ae0434179807280af46c402b827d039d015e0f985fb197202ba028c1c51ee1010e00286d50076001c0118399082e09b491b800906860bdc19d809311a60ef43c0402380861b5401d8417000a001c1cc803900120f8c011868900a20eac744405186860002021c6d5050e00ec0228005000e0e641369237082e003c39681c507c61e040b1801922da074a01dc0210da900e634786cf2a8a0a6424d402584da07cc32088d3001e00240c78417195a00640b18005000e0e6c1cc822507c61e04184834511f100661368417001200140038399001e063c00c84ed2a8a0a4c19284bb1d1206cc8f088210fbe06041328e9e80330014003839907be0024136800f031e1a240114013853a35c2003c417007200641368009001e001c012801304ae00ec021402584da00240078043004a4c249a28e891a2209bc7c584fb1f11010e0c7937f014100ee9a280930ced004e1ef96a303b22dcc15d868f0d5e2682003c01904da0024002800f0076001cb5181d90d1e1b3c334801305ae091a009c41b00ad001e00c8005008648848b88013000e014407640579f123e2c27c8f9280a30b5caec96ad078a05b2021c03b00720024007826d13d60ab413a873509f23efa01dc009001e09b4463802524a207141438ae52336050c009818f1902045201cc009082e34b2012d6a32702) (ReplayFast.packedGroup 6 0xb600d80238daa03ca00ac4950205000e05d80028023012c04d400d801a010c28f827b004a025a001c0ff00820d1c04e80110006005403186f50e06223484c805704f64f5c5a9401581fe004400180710046147c01d802d0029008e07f80410022000c0118097152d008e038804107ce03fc1a38003015e0034025809b004601f4074854700e501f605380448047012c36a81c31c62417446485b3004609ac022407180821b5407f83470022000c37882ab03862a5c025807100e701cc58e40198daa105400c407381fe0a14002803a80e319ac39880a30089010607f801100060104006807100760a1458e40718006004401b804080c72a4c0068b2c8083147c54b83d500850046008802d85561bc405780d48023026400880030c4e02a404983d516a2005437888cb168e45dc3e7888f00c5004602281ad0b6a05ec008809d00e100460bd80af035a082473780f51c21000e03a8003002e00442da817b005a02740208071815e082403e80f5011100b60018017002205ec2da807504120694737809d00f9004600b805d00ea02bc3138073005a08343e6801100e24464a6c4073802e0f8c03980c3014d01ce03a851f00ba03fc13680110e3618242d5851f03d2024403980c101890226703821d1c0901f6732821d1cc501c607f808b15c500b60bd817f01fe2b8a008c0ff15dd000e04e805d00ea02bc31380030a3e0f541a3909509e62bba001c1fb000600b403e82d88007026402e80af0006384410e8e07003616fc13680bf18b9000e02e80d300ea082406380e1002203f400180710152109c02e80750112167c39d839881a702bc31382d106f604143939095106a3c5a062c0d3018a1e9c1cf90e4813302bc313882a802b02bc313801527f101068bc83030082005c39686f10b6a0262079c3471e2a0d1c782821d01e5041637684e107aa040e36a80f3868e03ca080ceb91d6e0874762403184da00c2032c0bb152d0056032801480c7018c00a406180c2005207fd0a9002900ae01580148007000c21840998132005200ec1c5003900e60018038816b071405a40a5814a005207ec003052103ee001820681f30e5400a40f7800631ba07ac003145103b63888014817b071405e4085810a0052075d35d0029032600180c881d3071443b40e78006310a072cf2d0029038e001929481c3000cb4640df80063c9a06ec00301b9036e001966c81b3000c18040458006011206bc0030ce903568ec801481a7046c00a40d180065962067c0032b65032e0018e26818f000c8d540c5ab9e005205fd3b7002902ee3cb80148167071427140b19bda0052057c0eb0029028600180e08107020c00a409f8006041a04ec523002902469eb8aee80f7027c0298059864e0b1a02ac1c5009621fc05b840c80a3071497583e90642420c41b4049838a012c1b288f301610056024805d04f6003400a88e70141005600a80488067000c13d83dd07825b8c03d82c8802b000c1a4872d00ba0054006851f0066032c2c68a268093000c024801500aa03fc02c851f013a211c0488051144208a453b4051800603fc00a851f0b6a188c02480d1242a0ce497583fd14b6039c205837527f21cb43788050813b000c00a80d11146512a048c003009228cc0f4801500aa03fc068860d02390166001804900aa03fc311801501a212c402c8a2103ce271c53b40558006005406880490c1a12c421a80551442512c30d88a311b6000c0f3801501a212c40248a7702a2155450688692e8a189c51940558006005406880490c1a0fb428f8a770b4e1c6c3b088a9115621544208055098e0a1c06086ed20ca100c393405580060054068860d018a045a024c003002a012428f8385087a0342024c003009201541e483cb2976024202ac00300920154ba2809181fe000c024958b14da1c6c2d5891d148501561b6970500060124ac583eb07da287c1e580548093000c1f583ed0122000c1f5801500920342048c003002a23f4068405580060054068860d163d00560e28091013a015436a80af02b6081426d8014815f02bc04e8015285a0a6465440af813a0154057409d800602fc04e40ab800602aa058c6d5051d02be36a8258813b1b5400180ff00aa0d1c2d98f0481230d3c02ac00300aa012c04883eb013a284c4cd81bc813b000c1c283f5102a426486e81bd21ce289c19c8a6081230154025809d012102a6143807c813b000c313954b102642449c98819111e0f3caa18811149502460018a030492023a03ec3470daa146c0578f1480ab024404e80550152146c001807d141a006c36a834722f23c14057c21d1df102a61ea8054814f07141a386d50b6607dc06940558006024404e8a4500aa012c50682cb14ed015600181c501220274522800500aa19ac36380ff03e6028c13692a9083e29dc2d585450e36182467f8cfd20be15843848c5f10a1028e2d9844301a502860018862813b0cf40f983f305be09b40614091812207140f9827b012e09b412e409784f6015a048c003012e03fc533872f012228342c68a76812f0f540018091141a0864001801b068e58cc53b409380360d1c56a4091838a000c0f9809114660fa403b9745213e09b407f8efd0daa0bea048c00314ce0f4c048826d07da0d1c5108a770e3616ec2a188a3115242443c9832b041d02460018a67012203fc79c8a768123))) (q (ReplayFast.packedGroup 6 0x486ca98966129e1003e004958b0005002e0258009800a003c28f40058012001c001800504da0fa4ba2801903e6133400e86d500960b1402440098006001413688f300ae1b5403f821d00720a3a002c003002207cc03b800900161ccc002800f0055002e00181f300ee002c008c0cd0005002e006800f00ca002c1b780bb1529002e00780bb153900260f982d9001a000c04e85a507d2104c97580d10201001e0f68003801a003c001800700122aac0258037068e1b5400b8f048013003c0068003000e2aac03a80f6800f003c001800700ea03ea003c0030026001c54f8222800f000c0098b13002204640078003000e0f9c009809d151e012c004826d068e01f438186f103862c1c39880048013003c001801300122a3a003c00f0006004c04e8a8f0096002c58480e70036096c1368e2d01621dac003401b80060462008c00f00062a3c0088b128027000c04793d3115e207400188971536004c01b80030daa03cc00bc5bb011d004e001800f01f5001e00180070b56023c007856b0206005c006810300f64baca698603118d001e02280072e8a003c0094007800201143a580070de2070c20983c9001a002c0528e04800f003c001800d0e961d1c08191c9155601d407b826b000e2dba006c00f0019005e204851e802711dc28f400f8026003c00d802d050e005c01183db0042009410a83492a6a5802009c01700460c7401081ad07b6583c00d802d050e069c0a3814903da004c194821304da018406d80bd078200ea007c0170046006c01682871402003c013818f0c060aaa013c01700460c7401081ad003600b4143943f004a0b0ca9a8348804b0b7c00b40238036008c143802c80470084009800f002e06b40d2827b008d006e0018021002e004c194800f035a06bc012801b01ba023c2df80e51b81006e0f984090046006c75c4025801e0094204801b010a34da012c01700260ca403080250782028401d4025802e0f6c50081ed001e004c0d78021005202e41df8147004a4ea401982e2804b003c00981a9004200a401185e9035e005c1ed960f035a00940f68a0101720efc93a804d06520184050803b1aae04a4034804f006a34ac07680271b6d00a61698016804b0ddc00b40238026003c00b80b5035100860118021005200f2010c025002e0084011872729920f5cb07831d00260ca400781ad06820d140188727002e004c194800f048a08fca3093a30cbe00fc343946f083100fe8978080806302540434029870e00a2012c02100461c9c009800f004a00f40188d3d0376390a018c01700260ca4018403d8e4e005c00983291da600c605d846480531c9c00b8013065201b2012c01707ae583ca64831d140207b40d683fb24ea0efc15181288047005c01094c9063a28040f68013035a0f041c482d7211a01e403782432b11008600b8021211a000c010808f00460094001801700260ca40078b0701063462010c003011e005c0098329001e0084011802516162c1c363871f01063474b1f8d1a804b000c01185bf0026003c71e8d17010a020c1438b6d04562dda011c003002e004c19483b88043008c00b83d70026003c1e0973b07120b5cb4c969306ae1dec010958d0106320c1534023870e008600180170026023c19495f1160d004e00b827b002606b40b7805d002d004e00b805d0026009402280170712008c0d6952122d20c7402d8021002d009600980230062004c0d680d7002e0f04b0295211bb6000c00780e50dda36e468581b51bb9008e06180228027004c042800f0daa10a2011c0850036003c6d24013802e0f040d695210026008cb0288e72275008e0d69521002e0f041c4913b03da28041ed92f501720d32009c2870c3e003e00b83490006005c0118013011e0094194803d035a00a40079269007e199413d80031caa41d4363830e807f009401e8013002e0f04b9d82cd2a6a1c3c01f82410401003e0098045002e0ca40118041001e5cec13d833f00b5003e00180170652008c04785bf002606b4007403d8006005c01283290046023c2df8013008206b4143803d001f19940078e4c807b01041438023002e004c01281ad019e5cec68a812e804b06b40678025002d004e00b81ad019e004c012c03d00ba05b2009c003004606b40098041050e023c2df8043002e0ca4940827b004a037c0728de48027005c021801307ae1c9c1e080632e720e2413d82ab25961012031c01700861c9c0098023035a019c8fe80cb091d010e1a48016808306b4055403b802e03c437680c91b89008e00b834904f60f6c18e8a01035a038cb2f80ad068a01aa00bc0030076023c1248003002e00ec0478ba10e3603bc455888f01f22dba00bc0030076023c05d8023002e2c2c34d8b0e802f000c01d808f0492000c01d80230cca1c9c04785bf17161824a58837f011a005c1a3826d050e02748234023800600ec04780bb00460924587402386f60534001803b011e16fc0208023002d0106001803b0aca023a01dc0cd017600b401d838507ea205440c9099111e02740de80eb0ec61c04382893d16c21c5c38c86f10d3e09b41f494d30de61d14413842303da484c77d8edb016e02ca01dc0bb16a602749eb88ab111e1c04ae080bb0e3616fc304942306e62d1c1ba8b3b27ae22a442a88a3109a08840228c910362188ca22402387aa008a018c1f30061) (q (ReplayFast.packedGroup 2 0x60008005002a003ca9a922b000600340038009000a485400980110536014402a805880270024002800b0006014c00988f305e9004e00480110026014c3b5800b000a001c00183fd25d60a6c06c809f00be2162009c00f00060024003800b000a014ca9a9215064e0a6c028801f24560152008c00f0006) (ReplayFast.packedGroup 1 0x100065d1400440018006002c006804507d24bac1fe80010e5a104c97680d1005d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35093 : (runProg 6 (evenMask 217) (s35093,get4 s35093 0) p35093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h22 h24 h39 h56 h60 h62 h64 h80 h84 h86 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u22 Z1509 22) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u22 Z2749 22) 56) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s35093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R (R Z7726 u54 54) u64 64),(R u1 Z3 1)⟩,⟨(R Z719 u80 80),Z4733,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1650,(R Z5535 u106 106),Z1650,Z1650⟩,⟨(R u45 Z2331 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z148,Z3763,Z148,Z148⟩,⟨(R u93 Z1083 93),Z4863,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,(R Z5982 u24 24),Z1848,Z1848⟩,⟨(R u49 Z2526 49),Z7370,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,Z4083,Z343,Z343⟩,⟨Z1336,(R Z5036 u106 106),Z1336,Z1336⟩,⟨(R u39 Z1993 39),Z6658,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R u56 (R (R Z2864 u24 24) u54 54) 56) u64 64),(R (R Z7466 u16 16) u80 80),(R (R u56 (R (R Z2864 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z534,Z4374,Z534,Z534⟩,⟨Z1430,Z5226,Z1430,Z1430⟩,⟨Z2217,Z6840,Z2217,Z2217⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7620,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7760 u54 54),(R u65 Z32 65)⟩,⟨Z776,Z4757,Z776,Z776⟩,⟨Z1723,Z5598,Z1723,Z1723⟩,⟨(R u45 Z2386 45),(R (R Z7113 u24 24) u54 54),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z185,Z3868,Z185,Z185⟩,⟨Z1175,Z4916,Z1175,Z1175⟩,⟨Z1864,Z6210,Z1864,Z1864⟩,⟨(R u49 Z2578 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z380,(R Z4126 u84 84),Z380,Z380⟩,⟨Z1358,(R Z5079 u84 84),Z1358,Z1358⟩,⟨(R u39 Z2039 39),Z6769,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u62 Z2965 62),(R (R Z7486 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z559,(R Z4444 u106 106),Z559,Z559⟩,⟨(R u29 Z1475 29),Z5259,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2240,Z6863,Z2240,Z2240⟩,⟨Z3357,(R Z7646 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R (R Z7790 u54 54) u64 64),(R u65 Z65 65)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z4786 u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1800,(R Z5656 u106 106),Z1800,Z1800⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z7197 u16 16) u54 54) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z247,(R Z3986 u84 84),Z247,Z247⟩,⟨Z1199,(R (R Z4945 u84 84) u106 106),Z1199,Z1199⟩,⟨(R Z1945 u54 54),(R (R (R Z6330 u16 16) u54 54) u80 80),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2628,(R (R (R Z7431 u16 16) u24 24) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),(R Z4163 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R Z5120 u106 106),Z1394,Z1394⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u60 Z3054 60),Z7516,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z585,Z4514,Z585,Z585⟩,⟨(R u93 Z1527 93),(R Z5335 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2261 60),(R (R Z6939 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3454,(R Z7675 u24 24),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3721,Z7821,(R u1 Z103 1)⟩,⟨Z988,(R Z4831 u106 106),Z988,Z988⟩,⟨Z1828,Z5720,Z1828,Z1828⟩,⟨(R u113 Z2507 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z297 u86 86),Z4031,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u93 Z1299 93),Z4986,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1966,Z6426,Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R (R (R Z7448 u16 16) u54 54) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z488,Z4216,Z488,Z488⟩,⟨Z1414,(R Z5158 u106 106),Z1414,Z1414⟩,⟨Z2157,(R Z6818 u24 24),Z2157,Z2157⟩,⟨(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R Z7571 u24 24),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4568,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5385 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2301 45),(R Z6991 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3500,Z7702,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7735,(R u65 Z20 65)⟩,⟨Z724,Z4738,Z724,Z724⟩,⟨(R Z1656 u80 80),(R Z5544 u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7076 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z162,Z3823,Z162,Z162⟩,⟨(R (R (R u22 Z1116 22) u24 24) u30 30),(R Z4883 u106 106),(R (R (R u22 Z1116 22) u24 24) u30 30),(R (R (R u22 Z1116 22) u24 24) u30 30)⟩,⟨Z1852,Z6006,Z1852,Z1852⟩,⟨(R u113 Z2549 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4088,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1345,Z5059,Z1345,Z1345⟩,⟨(R u39 Z2000 39),(R Z6719 u24 24),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u113 Z2927 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z542,Z4398,Z542,Z542⟩,⟨Z1440,Z5235,Z1440,Z1440⟩,⟨Z2223,Z6846,Z2223,Z2223⟩,⟨Z3319,(R Z7634 u24 24),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R Z7771 u54 54),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4762,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1736,Z5603,Z1736,Z1736⟩,⟨(R u109 Z2409 109),Z7137,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3876,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1180,Z4925,Z1180,Z1180⟩,⟨Z1868,(R (R Z6294 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u49 Z2590 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z386,Z4138,Z386,Z386⟩,⟨Z1368,Z5102,Z1368,Z1368⟩,⟨Z2045,(R (R Z6779 u16 16) u80 80),Z2045,Z2045⟩,⟨(R (R Z2996 u106 106) u124 124),Z7490,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z563,Z4452,Z563,Z563⟩,⟨(R (R (R u29 Z1483 29) u30 30) u61 61),Z5268,(R (R (R u29 Z1483 29) u30 30) u61 61),(R (R (R u29 Z1483 29) u30 30) u61 61)⟩,⟨Z2244,Z6870,Z2244,Z2244⟩,⟨Z3395,(R Z7660 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,Z7801,(R u65 Z69 65)⟩,⟨Z941,(R Z4790 u84 84),Z941,Z941⟩,⟨Z1815,(R Z5665 u106 106),Z1815,Z1815⟩,⟨Z2472,Z7239,Z2472,Z2472⟩⟩,⟨⟨(R u22 Z263 22),Z4002,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R (R (R Z1250 u84 84) u86 86) u120 120),Z4968,(R (R (R Z1250 u84 84) u86 86) u120 120),(R (R (R Z1250 u84 84) u86 86) u120 120)⟩,⟨(R Z1949 u54 54),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u56 Z2647 56),(R (R Z7435 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4170,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,Z5128,Z1401,Z1401⟩,⟨(R u109 Z2122 109),Z6799,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3061 60),(R Z7526 u54 54),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z593,Z4520,Z593,Z593⟩,⟨Z1553,(R Z5347 u84 84),Z1553,Z1553⟩,⟨Z2275,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2275,Z2275⟩,⟨Z3460,(R (R Z7679 u24 24) u54 54),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7830,(R u65 Z117 65)⟩,⟨Z997,Z4839,Z997,Z997⟩,⟨Z1832,(R Z5754 u106 106),Z1832,Z1832⟩,⟨(R u113 Z2511 113),(R (R (R Z7302 u16 16) u54 54) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z308,Z4054,Z308,Z308⟩,⟨Z1311,Z4997,Z1311,Z1311⟩,⟨Z1971,Z6502,Z1971,Z1971⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R Z7453 u16 16) u80 80),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z499,(R Z4228 u106 106),Z499,Z499⟩,⟨Z1418,Z5178,Z1418,Z1418⟩,⟨Z2162,(R Z6822 u24 24),Z2162,Z2162⟩,⟨(R u62 (R (R (R Z3183 u30 30) u54 54) u61 61) 62),(R Z7575 u24 24),(R u62 (R (R (R Z3183 u30 30) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u54 54) u61 61) 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4595 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5510,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2314 109),(R Z7021 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3512,Z7709,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7741,(R u65 Z24 65)⟩,⟨(R Z748 u16 16),Z4742,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5553,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z166,Z3830,Z166,Z166⟩,⟨(R (R (R (R u22 Z1121 22) u24 24) u30 30) u54 54),(R Z4905 u84 84),(R (R (R (R u22 Z1121 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1121 22) u24 24) u30 30) u54 54)⟩,⟨Z1856,Z6078,Z1856,Z1856⟩,⟨(R u113 Z2553 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z354,Z4099,Z354,Z354⟩,⟨Z1349,Z5063,Z1349,Z1349⟩,⟨Z2030,(R Z6736 u24 24),Z2030,Z2030⟩,⟨(R u113 Z2939 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z546,Z4422,Z546,Z546⟩,⟨(R Z1460 u84 84),(R Z5240 u106 106),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2230,Z6850,Z2230,Z2230⟩,⟨Z3331,(R (R Z7638 u24 24) u54 54),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,Z7779,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4772,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u106 106),(R Z5618 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u109 Z2421 109),Z7159,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,(R Z4930 u106 106),Z1186,Z1186⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6309 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2604 113),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z395,Z4147,Z395,Z395⟩,⟨Z1381,Z5106,Z1381,Z1381⟩,⟨(R u56 Z2050 56),(R (R Z6783 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u127 Z3037 127),Z7498,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z568,Z4474,Z568,Z568⟩,⟨(R u93 Z1487 93),(R Z5278 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2248 60),(R (R Z6877 u54 54) u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3422,(R Z7665 u24 24),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3707,Z7806,Z88⟩,⟨Z960,Z4815,Z960,Z960⟩,⟨Z1820,(R Z5688 u106 106),Z1820,Z1820⟩,⟨Z2482,(R Z7282 u64 64),Z2482,Z2482⟩⟩,⟨⟨Z282,Z4011,Z282,Z282⟩,⟨Z1254,Z4973,Z1254,Z1254⟩,⟨Z1954,Z6366,Z1954,Z1954⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (R Z7439 u16 16) u54 54) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z472,Z4202,Z472,Z472⟩,⟨Z1406,Z5139,Z1406,Z1406⟩,⟨Z2140,(R Z6805 u64 64),Z2140,Z2140⟩,⟨(R u60 Z3068 60),Z7554,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z600,Z4532,Z600,Z600⟩,⟨(R u29 Z1564 29),(R Z5363 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2290 u106 106),(R Z6971 u24 24),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3465,Z7688,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R (R Z7836 u54 54) u64 64),(R u65 Z127 65)⟩,⟨Z1004,Z4844,Z1004,Z1004⟩,⟨Z1836,Z5774,Z1836,Z1836⟩,⟨(R u113 Z2515 113),Z7314,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u39 Z319 39),Z4067,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1322,Z5006,Z1322,Z1322⟩,⟨Z1975,Z6542,Z1975,Z1975⟩,⟨Z2787,(R (R Z7458 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z509 u106 106),Z4235,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 Z1422 60),(R Z5198 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2199,(R (R Z6828 u24 24) u64 64),Z2199,Z2199⟩,⟨(R u127 Z3245 127),Z7582,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4603,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z5521,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2319 109),(R Z7028 u54 54),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3533,Z7715,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R Z7749 u54 54),(R u65 Z28 65)⟩,⟨(R Z771 u80 80),Z4751,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z7095 u24 24),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z176,Z3860,Z176,Z176⟩,⟨(R Z1170 u24 24),Z4911,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1860,(R (R Z6174 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2557 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4104,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1354,Z5068,Z1354,Z1354⟩,⟨(R u39 Z2034 39),(R Z6752 u24 24),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R (R Z7481 u16 16) u54 54) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z551,Z4430,Z551,Z551⟩,⟨(R (R Z1464 u84 84) u124 124),Z5249,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2236,Z6856,Z2236,Z2236⟩,⟨Z3339,(R (R Z7642 u24 24) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,Z7783,(R u1 Z45 1)⟩,⟨(R u22 Z900 22),(R Z4777 u106 106),(R u22 Z900 22),(R u22 Z900 22)⟩,⟨(R Z1763 u106 106),(R Z5633 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2457 u16 16),(R (R (R Z7190 u16 16) u24 24) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3978,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1195,(R Z4939 u84 84),Z1195,Z1195⟩,⟨(R Z1920 u103 103),(R (R Z6318 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2614 113),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4155,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1390,Z5115,Z1390,Z1390⟩,⟨Z2074,(R (R Z6787 u16 16) u80 80),Z2074,Z2074⟩,⟨(R u127 Z3043 127),(R Z7506 u24 24),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z575,Z4491,Z575,Z575⟩,⟨(R u93 Z1493 93),(R Z5293 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2254 60),(R Z6927 u54 54),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3434,(R Z7670 u24 24),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,(R Z7816 u64 64),(R u1 Z92 1)⟩,⟨(R Z983 u84 84),Z4821,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1824,Z5711,Z1824,Z1824⟩,⟨(R Z2486 u80 80),(R (R Z7293 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z291,(R Z4023 u106 106),Z291,Z291⟩,⟨(R u93 Z1286 93),Z4981,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1961,Z6406,Z1961,Z1961⟩,⟨(R u113 Z2708 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z482,Z4208,Z482,Z482⟩,⟨Z1410,Z5148,Z1410,Z1410⟩,⟨Z2151,Z6812,Z2151,Z2151⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7560 u54 54) u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z607,Z4556,Z607,Z607⟩,⟨(R u93 Z1581 93),(R Z5368 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6985,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3493,Z7697,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3759,(R (R Z7845 u54 54) u64 64),Z139⟩,⟨(R Z1015 u24 24),Z4853,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1840,(R Z5838 u106 106),Z1840,Z1840⟩,⟨(R u113 Z2519 113),(R Z7341 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z331,Z4075,Z331,Z331⟩,⟨(R Z1329 u30 30),Z5016,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u39 Z1983 39),Z6606,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u127 Z2831 127),(R (R Z7462 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z518,(R (R Z4288 u84 84) u106 106),Z518,Z518⟩,⟨(R u60 Z1426 60),(R Z5203 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2211,Z6833,Z2211,Z2211⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7598,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4655 u106 106),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1641,Z5526,Z1641,Z1641⟩,⟨(R u109 Z2326 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3542,Z7721,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,Z7730,(R u1 Z5 1)⟩,⟨(R Z720 u80 80),Z4734,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1653 u80 80),Z5536,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7073 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z158,Z3764,Z158,Z158⟩,⟨(R u93 Z1088 93),(R Z4869 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1849,Z5986,Z1849,Z1849⟩,⟨(R u49 Z2530 49),Z7371,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z347,Z4084,Z347,Z347⟩,⟨Z1341,(R Z5037 u106 106),Z1341,Z1341⟩,⟨(R u39 Z1996 39),Z6662,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z536,Z4379,Z536,Z536⟩,⟨(R u60 Z1431 60),(R Z5228 u106 106),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2218,Z6841,Z2218,Z2218⟩,⟨(R u127 Z3300 127),Z7621,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R (R Z7762 u54 54) u64 64),(R u65 Z34 65)⟩,⟨Z830,Z4758,Z830,Z830⟩,⟨Z1733,Z5599,Z1733,Z1733⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7115 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3873,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1177,(R Z4921 u84 84),Z1177,Z1177⟩,⟨Z1865,(R (R Z6234 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u49 Z2579 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z382,(R Z4127 u84 84),Z382,Z382⟩,⟨Z1359,(R (R Z5081 u84 84) u106 106),Z1359,Z1359⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6771,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z560,Z4446,Z560,Z560⟩,⟨(R u29 Z1477 29),(R Z5261 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,(R Z6864 u54 54),Z2241,Z2241⟩,⟨Z3359,(R Z7652 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,Z7797,(R u65 Z66 65)⟩,⟨(R Z933 u84 84),(R Z4787 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1812 u103 103),Z5657,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2466,(R (R Z7199 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u22 Z255 22),Z3994,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1200,(R Z4946 u84 84),Z1200,Z1200⟩,⟨Z1946,(R (R Z6338 u16 16) u80 80),Z1946,Z1946⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4164 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,Z5121,Z1395,Z1395⟩,⟨Z2083,Z6793,Z2083,Z2083⟩,⟨(R u60 Z3055 60),(R Z7517 u54 54),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4515,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5341 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u60 Z2262 60),(R (R Z6940 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3455,(R Z7676 u24 24),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,(R Z7822 u64 64),(R u1 Z104 1)⟩,⟨Z991,Z4832,Z991,Z991⟩,⟨Z1829,(R Z5732 u106 106),Z1829,Z1829⟩,⟨(R u113 Z2508 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4032,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1304,Z4991,Z1304,Z1304⟩,⟨Z1967,(R Z6450 u24 24),Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z491,Z4218,Z491,Z491⟩,⟨Z1415,Z5159,Z1415,Z1415⟩,⟨Z2158,(R Z6819 u24 24),Z2158,Z2158⟩,⟨(R (R u62 (R (R (R Z3180 u30 30) u54 54) u61 61) 62) u64 64),(R Z7572 u24 24),(R (R u62 (R (R (R Z3180 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3180 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4569,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5397 u84 84) u106 106),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2306 45),Z7016,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3503,Z7705,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R Z7736 u54 54),(R u65 Z21 65)⟩,⟨(R Z745 u16 16),Z4739,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1657 u80 80),Z5545,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u45 Z2336 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z163,Z3826,Z163,Z163⟩,⟨(R (R (R (R u22 Z1117 22) u24 24) u30 30) u54 54),(R Z4884 u106 106),(R (R (R (R u22 Z1117 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1117 22) u24 24) u30 30) u54 54)⟩,⟨Z1853,Z6014,Z1853,Z1853⟩,⟨(R u113 Z2550 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4094 u106 106),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1346,Z5060,Z1346,Z1346⟩,⟨(R u39 Z2001 39),(R Z6726 u54 54),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2928 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z543,Z4399,Z543,Z543⟩,⟨Z1442,Z5236,Z1442,Z1442⟩,⟨Z2224,(R Z6847 u64 64),Z2224,Z2224⟩,⟨Z3320,(R Z7635 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R Z7775 u64 64),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4763,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1737,(R Z5610 u106 106),Z1737,Z1737⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7138,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z192 u84 84),Z3877,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1181,Z4926,Z1181,Z1181⟩,⟨Z1869,(R (R Z6298 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u49 Z2591 49),(R (R (R Z7418 u16 16) u54 54) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z389,Z4139,Z389,Z389⟩,⟨Z1370,Z5103,Z1370,Z1370⟩,⟨(R u56 Z2046 56),(R (R Z6780 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7494,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z564,Z4470,Z564,Z564⟩,⟨(R u93 Z1484 93),(R Z5270 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2245 60),Z6871,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3399,(R Z7661 u24 24),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,(R Z7802 u64 64),(R u65 Z70 65)⟩,⟨Z957,(R (R Z4792 u84 84) u106 106),Z957,Z957⟩,⟨(R Z1817 u103 103),Z5667,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2473,Z7258,Z2473,Z2473⟩⟩,⟨⟨(R u22 Z267 22),Z4006,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R (R Z1251 u86 86) u120 120),Z4969,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R Z1950 u54 54),Z6350,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u60 Z2648 60),(R (R Z7436 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z455,Z4171,Z455,Z455⟩,⟨Z1402,Z5132,Z1402,Z1402⟩,⟨(R u109 Z2128 109),Z6800,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3062 60),Z7532,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z594,(R Z4527 u106 106),Z594,Z594⟩,⟨(R u29 Z1554 29),(R Z5352 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2277,(R Z6947 u24 24),Z2277,Z2277⟩,⟨Z3462,(R (R (R Z7681 u24 24) u54 54) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R Z7831 u64 64),(R u65 Z118 65)⟩,⟨Z998,Z4840,Z998,Z998⟩,⟨Z1833,Z5755,Z1833,Z1833⟩,⟨(R u113 Z2512 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4055,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1315,Z5002,Z1315,Z1315⟩,⟨Z1972,Z6506,Z1972,Z1972⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R Z7454 u16 16) u80 80),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z502,Z4231,Z502,Z502⟩,⟨Z1419,(R Z5194 u84 84),Z1419,Z1419⟩,⟨Z2189,(R Z6823 u24 24),Z2189,Z2189⟩,⟨(R u127 Z3242 127),(R Z7576 u24 24),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4596 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,Z5511,Z1606,Z1606⟩,⟨(R u109 Z2315 109),(R Z7022 u54 54),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3527,Z7710,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z7742,(R u65 Z25 65)⟩,⟨Z750,(R Z4744 u106 106),Z750,Z750⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5554,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2357 109),(R Z7083 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z167,Z3831,Z167,Z167⟩,⟨Z1148,Z4907,Z1148,Z1148⟩,⟨Z1857,Z6114,Z1857,Z1857⟩,⟨(R u113 Z2554 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z357,Z4100,Z357,Z357⟩,⟨Z1350,Z5064,Z1350,Z1350⟩,⟨(R u39 Z2031 39),Z6737,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2942 u125 125),(R (R Z7477 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z547,Z4426,Z547,Z547⟩,⟨(R (R Z1461 u84 84) u124 124),Z5241,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2231,(R Z6851 u54 54),Z2231,Z2231⟩,⟨Z3333,(R Z7639 u24 24),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,Z7780,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4773,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u106 106),Z5619,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7166 u54 54) u64 64),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3903,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1187,Z4931,Z1187,Z1187⟩,⟨(R u109 Z1905 109),(R (R Z6310 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z398,Z4148,Z398,Z398⟩,⟨Z1383,(R Z5108 u106 106),Z1383,Z1383⟩,⟨Z2067,(R (R Z6784 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u127 Z3038 127),(R Z7500 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z569,Z4476,Z569,Z569⟩,⟨(R u93 Z1489 93),Z5279,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2250 60),(R (R Z6886 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3424,(R (R Z7666 u24 24) u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R Z7807 u64 64),(R u1 Z89 1)⟩,⟨Z962,Z4816,Z962,Z962⟩,⟨Z1821,Z5693,Z1821,Z1821⟩,⟨(R Z2483 u80 80),(R (R Z7286 u54 54) u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z284,Z4012,Z284,Z284⟩,⟨(R u29 Z1255 29),Z4974,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1956,Z6374,Z1956,Z1956⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7441 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z475,Z4203,Z475,Z475⟩,⟨Z1407,(R Z5141 u106 106),Z1407,Z1407⟩,⟨Z2144,(R Z6806 u24 24),Z2144,Z2144⟩,⟨(R u60 Z3072 60),Z7555,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z601,Z4535,Z601,Z601⟩,⟨(R u29 Z1565 29),(R Z5364 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6976 u24 24),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3467,Z7689,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,Z7840,(R u65 Z128 65)⟩,⟨Z1005,Z4849,Z1005,Z1005⟩,⟨Z1837,(R Z5796 u106 106),Z1837,Z1837⟩,⟨(R u113 Z2516 113),Z7326,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4070,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1323,Z5007,Z1323,Z1323⟩,⟨Z1976,Z6546,Z1976,Z1976⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z7459 u16 16) u80 80),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4258 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1423 60),(R Z5199 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2204,Z6829,Z2204,Z2204⟩,⟨(R u127 Z3246 127),(R Z7583 u54 54),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z671,Z4604,Z671,Z671⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z5522,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2321 109),(R (R Z7030 u54 54) u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3536,Z7716,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,Z7751,(R u65 Z29 65)⟩,⟨(R Z772 u80 80),(R Z4752 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5587,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2382,(R Z7107 u24 24),Z2382,Z2382⟩⟩,⟨⟨Z178,Z3861,Z178,Z178⟩,⟨(R Z1171 u24 24),Z4912,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1861,Z6178,Z1861,Z1861⟩,⟨(R u113 Z2558 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4122,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1355,(R Z5075 u84 84),Z1355,Z1355⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6758,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z555,Z4435,Z555,Z555⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5251 u106 106),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2237,Z6857,Z2237,Z2237⟩,⟨Z3341,(R Z7643 u24 24),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,Z7784,(R u65 Z62 65)⟩,⟨Z907,Z4778,Z907,Z907⟩,⟨Z1765,Z5638,Z1765,Z1765⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7191 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3979,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1196,(R Z4940 u84 84),Z1196,Z1196⟩,⟨Z1924,(R (R Z6321 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u113 Z2615 113),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4156,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1391,Z5116,Z1391,Z1391⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z6788 u16 16) u54 54) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u127 Z3044 127),(R (R Z7507 u24 24) u54 54),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z579,Z4494,Z579,Z579⟩,⟨(R u93 Z1494 93),Z5298,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2256 60),(R (R Z6932 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3437,(R Z7671 u24 24),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3716,(R Z7818 u54 54),(R u1 Z99 1)⟩,⟨(R Z984 u84 84),Z4827,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1825,Z5712,Z1825,Z1825⟩,⟨(R Z2487 u80 80),(R (R Z7294 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4024 u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u93 Z1287 93),Z4982,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1962,Z6410,Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z483,Z4211,Z483,Z483⟩,⟨Z1411,(R Z5150 u106 106),Z1411,Z1411⟩,⟨Z2152,(R Z6813 u54 54),Z2152,Z2152⟩,⟨(R u60 Z3076 60),(R Z7567 u24 24),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z611,(R Z4563 u106 106),Z611,Z611⟩,⟨(R u93 Z1582 93),(R (R Z5375 u84 84) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2297 45),Z6986,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3495,Z7698,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R (R Z7847 u54 54) u64 64),Z141⟩,⟨Z1042,Z4854,Z1042,Z1042⟩,⟨Z1845,(R (R Z5970 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u113 Z2521 113),(R Z7348 u54 54),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z332,Z4078,Z332,Z332⟩,⟨(R Z1330 u30 30),(R Z5022 u106 106),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u39 Z1984 39),(R Z6609 u54 54),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7463 u16 16) u54 54) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z519,(R Z4294 u84 84),Z519,Z519⟩,⟨Z1427,Z5222,Z1427,Z1427⟩,⟨Z2212,(R Z6834 u54 54),Z2212,Z2212⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7606,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z714,(R Z4656 u106 106),Z714,Z714⟩,⟨Z1643,Z5527,Z1643,Z1643⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7069 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3564,(R Z7722 u64 64),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3579,Z7733,(R u1 Z18 1)⟩,⟨(R Z721 u80 80),(R Z4735 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1654,Z5537,Z1654,Z1654⟩,⟨(R u45 Z2333 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z159,Z3773,Z159,Z159⟩,⟨(R Z1091 u86 86),Z4870,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1850,Z5998,Z1850,Z1850⟩,⟨(R u49 Z2531 49),(R Z7383 u54 54),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4086,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1343,Z5042,Z1343,Z1343⟩,⟨(R u39 Z1998 39),Z6666,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R u56 (R (R Z2866 u24 24) u54 54) 56) u64 64),(R (R Z7468 u16 16) u80 80),(R (R u56 (R (R Z2866 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z539,Z4387,Z539,Z539⟩,⟨(R u60 Z1432 60),Z5229,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2219,Z6842,Z2219,Z2219⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7622 u64 64),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3637,Z7769,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z4759,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1734,(R Z5601 u106 106),Z1734,Z1734⟩,⟨(R u45 Z2395 45),(R (R Z7117 u24 24) u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z189,Z3874,Z189,Z189⟩,⟨Z1178,Z4923,Z1178,Z1178⟩,⟨Z1866,Z6238,Z1866,Z1866⟩,⟨(R u49 Z2588 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z383,(R Z4128 u84 84),Z383,Z383⟩,⟨Z1360,(R Z5082 u84 84),Z1360,Z1360⟩,⟨(R u56 Z2042 56),Z6772,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z561,Z4447,Z561,Z561⟩,⟨(R u29 Z1478 29),Z5262,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2242,(R Z6868 u64 64),Z2242,Z2242⟩,⟨Z3392,(R Z7653 u24 24),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,(R Z7798 u54 54),(R u65 Z67 65)⟩,⟨(R Z934 u86 86),(R Z4788 u84 84),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1813 u103 103),Z5658,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2467,(R (R Z7200 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u22 Z261 22),Z3998,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1235,(R Z4947 u84 84),Z1235,Z1235⟩,⟨(R Z1947 u54 54),(R (R Z6341 u16 16) u80 80),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4166,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,Z5122,Z1396,Z1396⟩,⟨(R u45 Z2084 45),(R Z6794 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3056 60),Z7519,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4516,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5345 u84 84) u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2264,(R (R (R Z6941 u16 16) u54 54) u80 80),Z2264,Z2264⟩,⟨Z3456,(R (R Z7677 u24 24) u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,(R Z7824 u54 54),(R u65 Z115 65)⟩,⟨Z992,Z4833,Z992,Z992⟩,⟨Z1830,(R Z5733 u106 106),Z1830,Z1830⟩,⟨(R u113 Z2509 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z299 u86 86),Z4050,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1307,Z4992,Z1307,Z1307⟩,⟨Z1968,(R Z6470 u24 24),Z1968,Z1968⟩,⟨(R Z2731 u125 125),(R (R Z7451 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z496,Z4219,Z496,Z496⟩,⟨Z1416,(R Z5172 u106 106),Z1416,Z1416⟩,⟨Z2159,(R Z6820 u24 24),Z2159,Z2159⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R Z7573 u24 24) u54 54),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),Z4571,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5398 u84 84) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7017 u54 54),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3505,Z7706,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z7738,(R u65 Z22 65)⟩,⟨(R Z746 u16 16),Z4740,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1658 u80 80),Z5546,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7079 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z164,Z3827,Z164,Z164⟩,⟨(R (R (R (R u22 Z1119 22) u24 24) u30 30) u54 54),Z4889,(R (R (R (R u22 Z1119 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1119 22) u24 24) u30 30) u54 54)⟩,⟨Z1854,Z6018,Z1854,Z1854⟩,⟨(R u113 Z2551 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4095 u106 106),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,Z5061,Z1347,Z1347⟩,⟨(R u39 Z2002 39),(R (R Z6733 u16 16) u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2933 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z544,Z4402,Z544,Z544⟩,⟨Z1445,Z5237,Z1445,Z1445⟩,⟨Z2225,Z6848,Z2225,Z2225⟩,⟨Z3323,(R Z7636 u24 24),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,Z7776,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4770,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1750,Z5611,Z1750,Z1750⟩,⟨(R u109 Z2412 109),Z7145,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3878,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1182,Z4927,Z1182,Z1182⟩,⟨Z1870,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1870,Z1870⟩,⟨(R u113 Z2602 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z391,Z4142,Z391,Z391⟩,⟨Z1374,Z5104,Z1374,Z1374⟩,⟨(R u56 Z2047 56),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2999,Z7495,Z2999,Z2999⟩⟩,⟨⟨Z565,Z4471,Z565,Z565⟩,⟨(R u93 Z1485 93),Z5271,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2246,Z6872,Z2246,Z2246⟩,⟨Z3413,(R (R Z7662 u24 24) u54 54),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R Z7803 u54 54),(R u65 Z71 65)⟩,⟨Z958,(R Z4794 u84 84),Z958,Z958⟩,⟨Z1818,Z5674,Z1818,Z1818⟩,⟨Z2475,Z7275,Z2475,Z2475⟩⟩,⟨⟨Z275,Z4007,Z275,Z275⟩,⟨(R (R Z1252 u84 84) u120 120),Z4970,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1951,Z6358,Z1951,Z1951⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7437 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z459,Z4172,Z459,Z459⟩,⟨Z1403,Z5133,Z1403,Z1403⟩,⟨(R Z2133 u106 106),(R Z6801 u54 54),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3066 60),Z7546,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z595,(R Z4528 u106 106),Z595,Z595⟩,⟨(R u29 Z1555 29),(R Z5353 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2286,(R Z6954 u54 54),Z2286,Z2286⟩,⟨Z3463,(R Z7685 u24 24),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,(R Z7832 u64 64),(R u65 Z125 65)⟩,⟨Z999,(R Z4842 u106 106),Z999,Z999⟩,⟨Z1834,Z5756,Z1834,Z1834⟩,⟨(R u113 Z2513 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4056,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1316,Z5003,Z1316,Z1316⟩,⟨Z1973,Z6510,Z1973,Z1973⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R Z7455 u16 16) u80 80),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z507 u106 106),Z4232,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u60 Z1420 60),(R Z5195 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2197,(R (R Z6824 u24 24) u54 54),Z2197,Z2197⟩,⟨(R u127 Z3243 127),(R (R Z7577 u24 24) u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4599,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),Z5512,(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨(R u109 Z2317 109),Z7024,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3528,Z7712,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,Z7745,(R u65 Z26 65)⟩,⟨Z767,Z4745,Z767,Z767⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5566 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2359 109),Z7084,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z172,Z3832,Z172,Z172⟩,⟨Z1167,Z4909,Z1167,Z1167⟩,⟨Z1858,Z6126,Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R (R (R Z7406 u16 16) u54 54) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z360,Z4102,Z360,Z360⟩,⟨Z1352,(R Z5066 u106 106),Z1352,Z1352⟩,⟨(R u39 Z2032 39),Z6742,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2946,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z548,Z4427,Z548,Z548⟩,⟨(R Z1462 u124 124),Z5242,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2232,Z6852,Z2232,Z2232⟩,⟨Z3335,(R Z7640 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3652,(R Z7781 u64 64),(R u1 Z43 1)⟩,⟨Z883,Z4774,Z883,Z883⟩,⟨Z1761,Z5620,Z1761,Z1761⟩,⟨Z2435,(R Z7171 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z226 65),Z3974,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1190,Z4932,Z1190,Z1190⟩,⟨(R u109 Z1906 109),(R (R Z6313 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4151,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1388,Z5109,Z1388,Z1388⟩,⟨Z2069,(R (R Z6785 u16 16) u80 80),Z2069,Z2069⟩,⟨Z3041,(R Z7501 u24 24),Z3041,Z3041⟩⟩,⟨⟨Z573,Z4479,Z573,Z573⟩,⟨(R u93 Z1490 93),Z5280,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2252 60),(R Z6889 u24 24),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3427,(R Z7667 u24 24),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,(R Z7809 u54 54),(R u1 Z90 1)⟩,⟨Z979,(R Z4819 u106 106),Z979,Z979⟩,⟨Z1822,Z5708,Z1822,Z1822⟩,⟨(R Z2484 u80 80),(R Z7291 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z286,Z4015,Z286,Z286⟩,⟨(R u29 Z1260 29),Z4979,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1957,Z6378,Z1957,Z1957⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7442 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z478,Z4206,Z478,Z478⟩,⟨Z1408,Z5142,Z1408,Z1408⟩,⟨Z2145,Z6807,Z2145,Z2145⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7556 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z605,Z4536,Z605,Z605⟩,⟨(R u29 Z1567 29),(R (R Z5366 u84 84) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6977 u24 24) u54 54),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3488,Z7691,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R Z7841 u64 64),(R u65 Z129 65)⟩,⟨Z1009,Z4850,Z1009,Z1009⟩,⟨Z1838,(R Z5797 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2517 113),(R Z7336 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z328,Z4071,Z328,Z328⟩,⟨Z1327,(R Z5014 u106 106),Z1327,Z1327⟩,⟨(R u39 Z1980 39),Z6578,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4270 u84 84),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1424,(R (R Z5201 u84 84) u106 106),Z1424,Z1424⟩,⟨Z2209,Z6830,Z2209,Z2209⟩,⟨(R u127 Z3254 127),Z7586,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4651 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z5523,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2322 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3538,(R Z7718 u54 54),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,(R Z7754 u54 54),(R u65 Z30 65)⟩,⟨(R Z773 u80 80),Z4755,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5589,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2383 45),(R Z7110 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z180,Z3864,Z180,Z180⟩,⟨(R Z1172 u24 24),(R Z4914 u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1862,Z6182,Z1862,Z1862⟩,⟨Z2574,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4123,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1356,(R Z5077 u84 84),Z1356,Z1356⟩,⟨(R u39 Z2037 39),Z6761,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7484 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z556,(R Z4442 u106 106),Z556,Z556⟩,⟨(R u29 Z1473 29),Z5253,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2238,(R Z6858 u54 54),Z2238,Z2238⟩,⟨Z3351,(R Z7644 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R Z7786 u64 64),(R u65 Z63 65)⟩,⟨(R (R Z930 u84 84) u86 86),Z4779,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u39 Z1770 39),Z5653,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7195 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3982,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1197,(R Z4941 u84 84),Z1197,Z1197⟩,⟨Z1925,(R (R Z6322 u16 16) u80 80),Z1925,Z1925⟩,⟨(R u113 Z2616 113),(R (R (R (R Z7429 u16 16) u24 24) u54 54) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4161 u106 106),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1392,Z5117,Z1392,Z1392⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6790 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3045,(R Z7509 u24 24),Z3045,Z3045⟩⟩,⟨⟨Z580,Z4495,Z580,Z580⟩,⟨(R u93 Z1496 93),(R Z5329 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2257,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2257,Z2257⟩,⟨Z3451,(R (R Z7673 u24 24) u54 54),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3718,Z7819,(R u1 Z100 1)⟩,⟨(R Z985 u84 84),Z4828,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1826,(R Z5718 u106 106),Z1826,Z1826⟩,⟨(R u49 Z2505 49),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z295,Z4027,Z295,Z295⟩,⟨(R u93 Z1292 93),(R Z4984 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1963,Z6414,Z1963,Z1963⟩,⟨(R u113 Z2714 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z485,Z4212,Z485,Z485⟩,⟨Z1412,Z5151,Z1412,Z1412⟩,⟨Z2153,Z6815,Z2153,Z2153⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7568 u24 24),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4564 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5376 u84 84),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2298 45),(R Z6987 u54 54),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3496,Z7699,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z146,Z3761,(R Z7852 u64 64),Z146⟩,⟨(R u29 (R u22 Z1044 22) 29),(R Z4861 u106 106),(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨Z1846,Z5974,Z1846,Z1846⟩,⟨Z2522,Z7354,Z2522,Z2522⟩⟩,⟨⟨Z334,Z4079,Z334,Z334⟩,⟨(R Z1333 u30 30),Z5023,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u39 Z1987 39),Z6629,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2846 56),(R (R Z7464 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z522,(R Z4295 u84 84),Z522,Z522⟩,⟨(R u60 Z1428 60),Z5224,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2213,(R Z6838 u64 64),Z2213,Z2213⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7612,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z715,Z4674,Z715,Z715⟩,⟨Z1645,Z5532,Z1645,Z1645⟩,⟨Z2329,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2329,Z2329⟩,⟨Z3566,(R Z7723 u54 54),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7734,(R u65 Z19 65)⟩,⟨Z722,Z4737,Z722,Z722⟩,⟨(R Z1655 u80 80),Z5542,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2334 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z160,Z3774,Z160,Z160⟩,⟨(R u22 Z1101 22),Z4871,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1851,Z6002,Z1851,Z1851⟩,⟨(R u49 Z2532 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4087,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1344,(R Z5057 u84 84),Z1344,Z1344⟩,⟨(R u39 Z1999 39),(R (R Z6716 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2921 113),(R (R (R Z7469 u16 16) u54 54) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z541,(R Z4395 u106 106),Z541,Z541⟩,⟨(R u60 Z1433 60),Z5230,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2222,(R Z6843 u54 54),Z2222,Z2222⟩,⟨Z3317,(R (R Z7626 u54 54) u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,Z7770,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4761 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,Z5602,Z1735,Z1735⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7122,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3875,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1179,Z4924,Z1179,Z1179⟩,⟨Z1867,Z6270,Z1867,Z1867⟩,⟨(R u49 Z2589 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z385,Z4134,Z385,Z385⟩,⟨Z1365,(R Z5083 u84 84),Z1365,Z1365⟩,⟨(R u56 Z2044 56),Z6773,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7489 u24 24),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z562,Z4451,Z562,Z562⟩,⟨(R u29 Z1480 29),Z5263,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2243,(R Z6869 u54 54),Z2243,Z2243⟩,⟨Z3393,(R Z7654 u24 24),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,Z7800,(R u65 Z68 65)⟩,⟨Z936,(R Z4789 u84 84),Z936,Z936⟩,⟨(R Z1814 u103 103),Z5663,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2469,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z262,Z3999,Z262,Z262⟩,⟨(R (R (R Z1249 u84 84) u86 86) u120 120),Z4967,(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R (R Z1249 u84 84) u86 86) u120 120)⟩,⟨(R Z1948 u54 54),(R (R Z6342 u16 16) u80 80),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7434 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4167,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5127,Z1400,Z1400⟩,⟨(R u109 Z2121 109),Z6795,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3060 60),(R Z7521 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4519,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5346 u84 84),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2273,(R (R Z6944 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3458,(R (R Z7678 u24 24) u54 54),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R (R Z7826 u54 54) u64 64),(R u65 Z116 65)⟩,⟨Z993,Z4838,Z993,Z993⟩,⟨Z1831,Z5738,Z1831,Z1831⟩,⟨(R u113 Z2510 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z4051,Z300,Z300⟩,⟨Z1309,Z4993,Z1309,Z1309⟩,⟨Z1969,Z6494,Z1969,Z1969⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z497,(R Z4227 u106 106),Z497,Z497⟩,⟨(R u60 Z1417 60),(R Z5173 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2161,(R Z6821 u24 24),Z2161,Z2161⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64),(R Z7574 u24 24),(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4572,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5403 u84 84),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2313 109),Z7019,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3506,(R Z7707 u54 54),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R Z7740 u64 64),(R u65 Z23 65)⟩,⟨(R Z747 u16 16),Z4741,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5552 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2338 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z165,Z3829,Z165,Z165⟩,⟨(R (R (R u22 Z1120 22) u30 30) u54 54),Z4904,(R (R (R u22 Z1120 22) u30 30) u54 54),(R (R (R u22 Z1120 22) u30 30) u54 54)⟩,⟨Z1855,Z6058,Z1855,Z1855⟩,⟨(R u113 Z2552 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z353,(R Z4096 u106 106),Z353,Z353⟩,⟨Z1348,Z5062,Z1348,Z1348⟩,⟨(R u39 Z2003 39),Z6734,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2934 113),(R (R (R Z7474 u16 16) u54 54) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z545,Z4403,Z545,Z545⟩,⟨Z1451,Z5238,Z1451,Z1451⟩,⟨Z2229,Z6849,Z2229,Z2229⟩,⟨Z3328,(R Z7637 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R Z7777 u54 54),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4771,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1751,Z5612,Z1751,Z1751⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7148,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z194,Z3879,Z194,Z194⟩,⟨Z1184,Z4928,Z1184,Z1184⟩,⟨Z1871,(R (R Z6306 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2603 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z392,Z4143,Z392,Z392⟩,⟨Z1380,Z5105,Z1380,Z1380⟩,⟨(R u56 Z2049 56),(R (R Z6782 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u60 Z3009 60),(R Z7496 u54 54),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z567,Z4472,Z567,Z567⟩,⟨(R u93 Z1486 93),Z5272,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2247,(R Z6873 u64 64),Z2247,Z2247⟩,⟨Z3417,(R Z7664 u24 24),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z87,Z3686,Z7805,Z87⟩,⟨Z959,Z4813,Z959,Z959⟩,⟨Z1819,Z5675,Z1819,Z1819⟩,⟨Z2478,(R Z7278 u54 54),Z2478,Z2478⟩⟩,⟨⟨Z277,Z4008,Z277,Z277⟩,⟨(R (R (R Z1253 u84 84) u86 86) u120 120),(R Z4972 u106 106),(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R (R Z1253 u84 84) u86 86) u120 120)⟩,⟨Z1953,Z6362,Z1953,Z1953⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7438 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z471,(R Z4190 u84 84),Z471,Z471⟩,⟨Z1404,Z5138,Z1404,Z1404⟩,⟨Z2139,Z6803,Z2139,Z2139⟩,⟨(R u60 Z3067 60),(R Z7552 u54 54),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z599,Z4531,Z599,Z599⟩,⟨(R u29 Z1556 29),(R Z5358 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6959 u24 24),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3464,(R (R Z7686 u24 24) u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,(R Z7834 u54 54),(R u65 Z126 65)⟩,⟨Z1003,Z4843,Z1003,Z1003⟩,⟨Z1835,(R Z5769 u106 106),Z1835,Z1835⟩,⟨(R u113 Z2514 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u39 Z316 39),Z4066,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1321,(R Z5005 u106 106),Z1321,Z1321⟩,⟨Z1974,Z6518,Z1974,Z1974⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z7456 u16 16) u54 54) u80 80),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z508 u106 106),Z4234,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1421,(R Z5197 u84 84),Z1421,Z1421⟩,⟨Z2198,(R Z6826 u24 24),Z2198,Z2198⟩,⟨(R u127 Z3244 127),Z7580,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4602,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),Z5516,(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2318 109),(R Z7026 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3531,(R Z7713 u54 54),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,Z7748,(R u65 Z27 65)⟩,⟨Z768,Z4746,Z768,Z768⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5567 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2364 109),Z7089,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z174,Z3859,Z174,Z174⟩,⟨(R Z1169 u24 24),Z4910,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1859,Z6146,Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z366,Z4103,Z366,Z366⟩,⟨Z1353,Z5067,Z1353,Z1353⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z6749 u16 16) u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R (R Z7480 u16 16) u54 54) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z550,Z4428,Z550,Z550⟩,⟨(R (R Z1463 u84 84) u124 124),Z5247,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2235,(R Z6855 u64 64),Z2235,Z2235⟩,⟨Z3337,(R Z7641 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R Z7782 u54 54),(R u1 Z44 1)⟩,⟨(R u22 Z894 22),Z4775,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R Z1762 u106 106),(R Z5632 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2456 u64 64),(R (R Z7173 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3975,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1193,(R Z4938 u84 84),Z1193,Z1193⟩,⟨(R u109 Z1917 109),(R (R Z6314 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2613 113),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4152,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1389,Z5110,Z1389,Z1389⟩,⟨Z2071,(R (R Z6786 u16 16) u80 80),Z2071,Z2071⟩,⟨(R u127 Z3042 127),(R Z7505 u24 24),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z574,(R Z4487 u106 106),Z574,Z574⟩,⟨(R u93 Z1491 93),(R Z5292 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2253,(R (R Z6902 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3428,(R (R Z7668 u24 24) u54 54),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,(R (R Z7811 u54 54) u64 64),(R u1 Z91 1)⟩,⟨Z980,Z4820,Z980,Z980⟩,⟨Z1823,(R Z5710 u106 106),Z1823,Z1823⟩,⟨(R Z2485 u80 80),(R Z7292 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z288,(R Z4022 u106 106),Z288,Z288⟩,⟨(R u93 Z1281 93),Z4980,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1960,Z6386,Z1960,Z1960⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z480,Z4207,Z480,Z480⟩,⟨Z1409,Z5143,Z1409,Z1409⟩,⟨Z2150,Z6811,Z2150,Z2150⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7558 u54 54),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z606,Z4555,Z606,Z606⟩,⟨(R u93 Z1580 93),(R Z5367 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2293 u124 124),(R Z6979 u24 24),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3489,(R Z7692 u54 54),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R Z7842 u64 64),(R u65 Z130 65)⟩,⟨(R Z1014 u24 24),(R Z4852 u106 106),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1839,Z5802,Z1839,Z1839⟩,⟨(R u113 Z2518 113),(R (R Z7338 u24 24) u54 54),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z329,Z4074,Z329,Z329⟩,⟨(R Z1328 u30 30),Z5015,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u39 Z1981 39),Z6589,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u127 Z2828 127),(R (R Z7461 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z512,(R Z4275 u84 84),Z512,Z512⟩,⟨Z1425,(R Z5202 u84 84),Z1425,Z1425⟩,⟨Z2210,Z6831,Z2210,Z2210⟩,⟨(R u127 Z3255 127),(R Z7587 u64 64),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4652 u106 106),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1637,(R Z5525 u106 106),Z1637,Z1637⟩,⟨(R u109 Z2324 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3540,Z7720,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R Z7758 u64 64),(R u65 Z31 65)⟩,⟨(R Z774 u80 80),Z4756,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1712,Z5593,Z1712,Z1712⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7112 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z182,Z3866,Z182,Z182⟩,⟨(R Z1173 u24 24),Z4915,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1863,Z6190,Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4124,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1357,(R Z5078 u84 84),Z1357,Z1357⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z6764 u16 16) u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u60 Z2962 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z557,(R Z4443 u106 106),Z557,Z557⟩,⟨(R u29 Z1474 29),Z5258,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2239,(R Z6862 u64 64),Z2239,Z2239⟩,⟨Z3352,(R Z7645 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,(R Z7788 u54 54),(R u65 Z64 65)⟩,⟨(R (R Z931 u84 84) u86 86),(R Z4785 u84 84),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1789,Z5654,Z1789,Z1789⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7196 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z3983,Z244,Z244⟩,⟨Z1198,(R Z4942 u84 84),Z1198,Z1198⟩,⟨Z1937,(R (R Z6326 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u113 Z2617 113),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4162 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,Z5118,Z1393,Z1393⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6791 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z3049 u124 124),(R (R Z7511 u24 24) u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z581,Z4496,Z581,Z581⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5334 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 Z2258 60),(R (R Z6938 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3452,(R Z7674 u24 24),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,Z7820,(R u1 Z102 1)⟩,⟨(R Z986 u84 84),Z4829,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1827,Z5719,Z1827,Z1827⟩,⟨(R u113 Z2506 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4028,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u93 Z1293 93),Z4985,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1964,Z6422,Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z486,Z4215,Z486,Z486⟩,⟨Z1413,Z5152,Z1413,Z1413⟩,⟨Z2156,(R Z6817 u64 64),Z2156,Z2156⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7570 u24 24),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4567,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5377 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2299 45),Z6989,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3498,(R Z7700 u54 54),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z147,Z3762,Z147,Z147⟩,⟨(R u93 Z1082 93),Z4862,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,Z5978,Z1847,Z1847⟩,⟨(R u49 Z2525 49),Z7356,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z4082,Z340,Z340⟩,⟨Z1335,Z5024,Z1335,Z1335⟩,⟨(R u39 Z1989 39),Z6630,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R u56 (R (R Z2862 u24 24) u54 54) 56) u64 64),(R (R Z7465 u16 16) u80 80),(R (R u56 (R (R Z2862 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2862 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z531,(R Z4296 u84 84),Z531,Z531⟩,⟨(R u60 Z1429 60),Z5225,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2215,Z6839,Z2215,Z2215⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7618 u54 54),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4675,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1647,Z5533,Z1647,Z1647⟩,⟨(R u45 Z2330 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3570,(R Z7724 u54 54),Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35093 ok35093)
