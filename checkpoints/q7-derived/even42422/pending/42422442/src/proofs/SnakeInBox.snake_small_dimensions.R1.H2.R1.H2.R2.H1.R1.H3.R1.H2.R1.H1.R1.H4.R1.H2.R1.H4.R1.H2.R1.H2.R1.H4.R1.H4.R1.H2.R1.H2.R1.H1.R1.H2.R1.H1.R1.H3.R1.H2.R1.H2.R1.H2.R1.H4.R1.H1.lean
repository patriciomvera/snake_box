import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s35937 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 140748494602276) (lf 77978150488493595035746308)) (node (lf 3288637449) (lf 6715398548333900709904) (lf 3288637449) (lf 3288637449)) (node (lf 48933166964805) (lf 9298122895628379537484) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 9127198728) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004101) (lf 1008885487810928656) (lf 1098986069003108400) (lf 13490004101)) (node (lf 91277957943850287122169870) (lf 900806791724957726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449747531) (lf 828747553117241358) (lf 7449747531) (lf 7449747531)) (node (lf 2007157) (lf 101164465455116) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398543) (lf 918829992434565166) (lf 1071965570347958342) (lf 44533509398543)) (node (lf 135802505322663) (lf 7822320301741961707564) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 1130504672546062372) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345000124) (lf 1044913185855504398) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101165137297544) (lf 1008913531800387648) (lf 101165137297544) (lf 101165137297544)) (node (lf 4228309039) (lf 954873077803057204) (lf 4228309039) (lf 4228309039)) (node (lf 193520556769360) (lf 891820488761327684) (lf 193520556769360) (lf 193520556769360)) (node (lf 3359023) (lf 107764488110136) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3178861) (lf 8707836070477622345764) (lf 1089541)) (node (lf 3154468875) (lf 7084369458605781860368) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852041) (lf 828747552714588168) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 9002749773083725561864) (lf 1941613) (lf 1941613))) (node (node (lf 3020038157) (lf 864780749256523806) (lf 1108004263508508720) (lf 3020038157)) (node (lf 4362477615) (lf 7896071241543333707806) (lf 4362477615) (lf 4362477615)) (node (lf 6510223433) (lf 140754333843470) (lf 6510223433) (lf 6510223433)) (node (lf 134706416615636) (lf 9076536751577721241612) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 5570207763) (lf 105557411659811) (lf 1044953867785797712) (lf 5570207763)) (node (lf 4362543157) (lf 900815587817979950) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348821) (lf 1130504672680280102) (lf 53332287348821) (lf 53332287348821)) (node (lf 3219847) (lf 140747420860436) (lf 3219847) (lf 3219847))) (node (node (lf 157232243326990) (lf 1135017070347386952) (lf 157232243326990) (lf 157232243326990)) (node (lf 1441187619047702576) (lf 7822284278442500816950) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 1044943975603830854) (lf 1892581) (lf 1892581)) (node (lf 3359031) (lf 135253084520516) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 1107976775717486630) (lf 11074117765)) (node (lf 59926672416805) (lf 8265042144118633463824) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044945627757707400) (lf 1130538755527983112) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906480301) (lf 1044909887320358920) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 783720904101576748) (lf 1153030368606601272) (lf 7527046280383705464964)) (node (lf 31339638579221) (lf 9298122870339612098590) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 85222218137622) (lf 14430134419) (lf 14430134419)) (node (lf 135805928128694) (lf 7969885229540465754124) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 14295408773) (lf 138549404860468) (lf 9076897081329353392216) (lf 14295408773)) (node (lf 2056381) (lf 7896071250339426730030) (lf 2056381) (lf 2056381)) (node (lf 123709622493385) (lf 1130537658029604902) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244301) (lf 9076870023447705403414) (lf 3244301) (lf 3244301))) (node (node (lf 1400995) (lf 1135023667417153620) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 8265105215404137693238) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 135250333057104) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 2097232) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 774708755769425936) (lf 9003056034351061729318) (lf 11208302727)) (node (lf 846771849111306380) (lf 7527046288075924013086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124497688531386436) (lf 85221547048972) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140753462198504) (lf 9002902895471056437256) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 96216999387271) (lf 1008900880973791267) (lf 891820483728162884) (lf 96216999387271)) (node (lf 65424767508503) (lf 1008900880973856812) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307415701) (lf 14496784472) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872483031964266987576) (lf 108861181181966) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 100615985488019) (lf 1135007169977540662) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389140541) (lf 9298122879135705120814) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 134150821412912) (lf 1728715) (lf 1728715)) (node (lf 3359007) (lf 129753513033766) (lf 3359007) (lf 3359007))) (node (node (lf 819750800901554310) (lf 7526983229984559317008) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670170696942895236) (lf 9298122889031309770816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 1130537662727225452) (lf 15369543845) (lf 15369543845)) (node (lf 3408207) (lf 17181884534) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 9002839860469435924516) (lf 1335429)) (node (lf 7046733833) (lf 7822203192758487072784) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874311) (lf 9298167937122211463254) (lf 57729796874311) (lf 57729796874311)) (node (lf 860263) (lf 9127460872) (lf 860263) (lf 860263))) (node (node (lf 2885787659) (lf 1134996725959720976) (lf 1062958370958917680) (lf 2885787659)) (node (lf 131403384971431) (lf 1008893184392462366) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449698375) (lf 1130512367651176462) (lf 7449698375) (lf 7449698375)) (node (lf 8389566565) (lf 129751768203276) (lf 8389566565) (lf 8389566565))) (node (node (lf 44533509398537) (lf 963865988708352046) (lf 8560262136579375169606) (lf 44533509398537)) (node (lf 9076653869361651925142) (lf 7822338316140471222316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419007622332438) (lf 1044925283906158628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 210014640652350) (lf 9932505108) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118759605059720) (lf 918844280247222339) (lf 118759605059720) (lf 118759605059720)) (node (lf 516143) (lf 954875276826345524) (lf 516143) (lf 516143)) (node (lf 193520556769360) (lf 1130522266879852612) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178801) (lf 127555697705016) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 8781695104366632828964) (lf 4630585349)) (node (lf 11611234443) (lf 7896026197850478526480) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485877768) (lf 891797947497889800) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13429788191944845590572) (lf 6789149491433807593480) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5167489029) (lf 900827138461597726) (lf 140753058463792) (lf 5167489029)) (node (lf 3288702993) (lf 7822320294045380313118) (lf 3288702993) (lf 3288702993)) (node (lf 44535388905489) (lf 1130494775867523092) (lf 44535388905489) (lf 44535388905489)) (node (lf 974963) (lf 8560036924712169029644) (lf 974963) (lf 974963))) (node (node (lf 12013707411) (lf 109964249595956) (lf 1108004263508508752) (lf 12013707411)) (node (lf 12886417590) (lf 1008901980485484590) (lf 12886417590) (lf 12886417590)) (node (lf 6510288983) (lf 1130512369261789222) (lf 6510288983) (lf 6510288983)) (node (lf 3416479) (lf 108861718052886) (lf 3416479) (lf 3416479))) (node (node (lf 855771350710796430) (lf 963882483530252364) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197728441) (lf 7527172402059630149686) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 1071965573368102982) (lf 1876131) (lf 1876131)) (node (lf 3506487) (lf 127556637229126) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 8560118003799113007142) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 8265060158517142978576) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 698139315498287116) (lf 1663051) (lf 1663051)) (node (lf 9298226494919463764140) (lf 828737103596027912) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 107213926858796) (lf 1071957873766563896) (lf 1171471)) (node (lf 64325255864357) (lf 7379481350381815316524) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158293) (lf 16845668388) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913369) (lf 1098955282677628940) (lf 7986913369) (lf 7986913369))) (node (node (lf 47832447049751) (lf 900819985864507427) (lf 9076897093423981297774) (lf 47832447049751)) (node (lf 2056383) (lf 7822320302841473335342) (lf 2056383) (lf 2056383)) (node (lf 1008925627905638600) (lf 138001863180336) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3457297) (lf 108862657576996) (lf 3457297) (lf 3457297))) (node (node (lf 88255274414894044026257412) (lf 1135024764781297750) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 7822320312737077985344) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 1130533263338471512) (lf 7852564549) (lf 7852564549)) (node (lf 3260741) (lf 135254426697816) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355835527) (lf 819734301515366416) (lf 882806686598234160) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 9297933719155262193694) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1130531059214909452) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181819112) (lf 1098953083654373384) (lf 17181819112) (lf 17181819112))) (node (node (lf 6420178585566483398790) (lf 1135001675037114412) (lf 1153030369411907652) (lf 6420178585566483398790)) (node (lf 93694038668630720082395158) (lf 7527091331768779194412) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406036) (lf 16846258284) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056435) (lf 129751902421006) (lf 2056435) (lf 2056435))) (node (node (lf 118209782145159) (lf 900827140743299136) (lf 118209782145159) (lf 118209782145159)) (node (lf 499757) (lf 918834384642424884) (lf 499757) (lf 499757)) (node (lf 1663131) (lf 17181138992) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 17181229094) (lf 3490079) (lf 3490079))) (node (node (lf 8486322024707295297670) (lf 9297870661063897497616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6912925767) (lf 8265060189303468556360) (lf 6912925767) (lf 6912925767)) (node (lf 7986864231) (lf 1130538762775740532) (lf 7986864231) (lf 7986864231)) (node (lf 3277139) (lf 8560036937906308562980) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 8560172045895129923620) (lf 1335431)) (node (lf 7046897673) (lf 819734300642934800) (lf 7046897673) (lf 7046897673)) (node (lf 57729259986953) (lf 1130485978969063432) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 135249057988616) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476770955) (lf 774706001822973982) (lf 127550328799280) (lf 11476770955)) (node (lf 1071961176664260774) (lf 7527091324072197799966) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1504262754050588742) (lf 1130531059349127182) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7852433461) (lf 738667307924226060) (lf 7852433461) (lf 7852433461))) (node (node (lf 79724190736521) (lf 1008901984982138926) (lf 1153040265150922822) (lf 79724190736521)) (node (lf 1515577) (lf 7896161321232462676012) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1071946881670430756) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050849) (lf 134150351650836) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269899) (lf 954873085252239432) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 963886874261880884) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095064) (lf 1130533261996294212) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162419) (lf 135252279214136) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 8781713118765142343716) (lf 2483200005)) (node (lf 1417261) (lf 7527136352371890192400) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 972862740790706184) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726061) (lf 9002758780282980319240) (lf 15906726061) (lf 15906726061))) (node (node (lf 112709673787531) (lf 963857187447791646) (lf 882806687403638840) (lf 112709673787531)) (node (lf 1466419) (lf 7822338308443889827870) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 972862741596012564) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 972854491231944716) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 116561319460916) (lf 1108013059601662032) (lf 1220629)) (node (lf 516147) (lf 7527091332868290822190) (lf 516147) (lf 516147)) (node (lf 5973385289) (lf 1130522264866586662) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 135249997512726) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140077751713934) (lf 1135019267223158860) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922744) (lf 9298059833138968330294) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892515) (lf 138003205521488) (lf 1892515) (lf 1892515)) (node (lf 3522875) (lf 135253218738246) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617319431) (lf 3473791) (lf 9002893904764476096550) (lf 2617319431)) (node (lf 90673421238059478307602444) (lf 9298113855443775946768) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772246155) (lf 1130493675819008012) (lf 15772246155) (lf 15772246155)) (node (lf 909359) (lf 882780299124572168) (lf 909359) (lf 909359))) (node (node (lf 3154255887) (lf 878307491996762156) (lf 8560262128882793775160) (lf 3154255887)) (node (lf 93091568025198314593337380) (lf 8264925065921484406828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 2056240) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986683961) (lf 9076770938758344933388) (lf 7986683961) (lf 7986683961))) (node (node (lf 12282159251) (lf 963870381587324982) (lf 12282159251) (lf 12282159251)) (node (lf 1400987) (lf 7822338317239982850094) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 16844980272) (lf 1810643) (lf 1810643)) (node (lf 3211543) (lf 129753378816036) (lf 3211543) (lf 3211543))) (node (node (lf 125355399856260) (lf 1135030262339436640) (lf 125355399856260) (lf 125355399856260)) (node (lf 97926681115943859833552900) (lf 7822338327135587500096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 1130533264412213352) (lf 16443580645) (lf 16443580645)) (node (lf 3342663) (lf 135255500439656) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 878307490117713936) (lf 1062950674377408560) (lf 1122313)) (node (lf 26941189316623) (lf 7379481342685233922078) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 1098963530625744908) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986896979) (lf 1153040260990173192) (lf 7986896979) (lf 7986896979))) (node (node (lf 783713206245908614) (lf 107214061076526) (lf 140750642348100) (lf 783713206245908614)) (node (lf 93696104730989123407757334) (lf 9297978762848117375020) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 16510050422) (lf 1761367) (lf 1761367)) (node (lf 1711436585663037500) (lf 8781388847497343172622) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14563860629) (lf 954868679756505152) (lf 14563860629) (lf 14563860629)) (node (lf 16980123837) (lf 1135007169977434164) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 891813891691561016) (lf 16980386013) (lf 16980386013)) (node (lf 3162407) (lf 655408) (lf 3162407) (lf 3162407))) (node (node (lf 7046750245) (lf 7084324422609508073488) (lf 7046750245) (lf 7046750245)) (node (lf 118210990497927) (lf 9298113886230101524552) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 6124949611188743929864) (lf 6912794663) (lf 6912794663)) (node (lf 3424597) (lf 828752495148138532) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 8707755005684329529380) (lf 1597579)) (node (lf 1400875) (lf 954842291477315600) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 747682759421771784) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960235) (lf 6789140484234552836104) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 86865915314206) (lf 1044953867785797680) (lf 1155085)) (node (lf 8781505959233624260750) (lf 9297978755151535980574) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1504262753647902734) (lf 1098963530759962638) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 139104664461525) (lf 8560027917512914272268) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731948684) (lf 1135002771931029550) (lf 9076870049835984470086) (lf 9731948684)) (node (lf 4362543159) (lf 9298122878036193493036) (lf 4362543159) (lf 4362543159)) (node (lf 9076770979996205891734) (lf 140748495478820) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304157438144) (lf 9002758786880050085908) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 19059408916) (lf 1008916274136809539) (lf 19059408916) (lf 19059408916)) (node (lf 1581121) (lf 1135024762163740724) (lf 1581121) (lf 1581121)) (node (lf 140752589652184) (lf 1130538759554515012) (lf 140752589652184) (lf 140752589652184)) (node (lf 3424565) (lf 118760409858116) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 828753594659766310) (lf 10000343173)) (node (lf 24741897609229) (lf 9298023783451228373008) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 1130533257969762312) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676941) (lf 882780298319101960) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552868493) (lf 1008913529518686238) (lf 1153029269094957112) (lf 112711552868493)) (node (lf 92487031301390908245950482) (lf 7896161313535881281566) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430150867) (lf 1130537656821645332) (lf 14430150867) (lf 14430150867)) (node (lf 135805995245751) (lf 828739302619283468) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5704687637) (lf 123151745187875) (lf 8781695132953935151192) (lf 5704687637)) (node (lf 1564861) (lf 9297978763947629002798) (lf 1564861) (lf 1564861)) (node (lf 14564384981) (lf 1130533259983028262) (lf 14564384981) (lf 14564384981)) (node (lf 3326217) (lf 9076545764274534137878) (lf 3326217) (lf 3326217))) (node (node (lf 352291) (lf 963886881576763476) (lf 352291) (lf 352291)) (node (lf 581699) (lf 9298077847537477845046) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 138004547862608) (lf 1990851) (lf 1990851)) (node (lf 3440961) (lf 15838576720) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764917767) (lf 123158389325859) (lf 1107976775717748774) (lf 4764917767)) (node (lf 103915460010125) (lf 6420241643651337650206) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 137998104920076) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960233) (lf 1153029265873731592) (lf 16040960233) (lf 16040960233))) (node (node (lf 3154370575) (lf 918841537910636588) (lf 9076843020541638803512) (lf 3154370575)) (node (lf 1499191) (lf 900814488306352172) (lf 1499191) (lf 1499191)) (node (lf 12544308434414017740820) (lf 13288824902) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7047159865) (lf 90169483231246) (lf 7047159865) (lf 7047159865))) (node (node (lf 14429708439) (lf 1008906378532118582) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 7896161322331974303790) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 129752774836272) (lf 1827027) (lf 1827027)) (node (lf 3440925) (lf 11140464678) (lf 3440925) (lf 3440925))) (node (node (lf 6912663591) (lf 6420178585559972954128) (lf 6912663591) (lf 6912663591)) (node (lf 117111747289221) (lf 7896161332227578953792) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 1130537662458789992) (lf 15906676933) (lf 15906676933)) (node (lf 3391821) (lf 17181802604) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9731907719) (lf 954842291477438480) (lf 891820483057057840) (lf 9731907719)) (node (lf 61026049777679) (lf 8264925058224903012382) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 747682759824424974) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880275) (lf 639588118269378572) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854093) (lf 864786796906020910) (lf 9003056050843736145988) (lf 26939175854093)) (node (lf 101717107859607) (lf 7896071249239915102252) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 747687708499165220) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304224719085) (lf 891790796914212878) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12416360585) (lf 963877535526600768) (lf 12416360585) (lf 12416360585)) (node (lf 4362592311) (lf 963875879145439284) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 1071957876786708536) (lf 15101321431) (lf 15101321431)) (node (lf 3326251) (lf 15972810800) (lf 3326251) (lf 3326251))) (node (node (lf 3825524745) (lf 7895981161854204739600) (lf 3825524745) (lf 3825524745)) (node (lf 8486466154191170060422) (lf 7896161338824648720460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 6789041405042750504968) (lf 15638257831) (lf 15638257831)) (node (lf 3408215) (lf 1062939679261065252) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 1106053) (lf 3440987) (lf 7305739405685070168100) (lf 1106053)) (node (lf 7046832165) (lf 7084333429808762830864) (lf 7046832165) (lf 7046832165)) (node (lf 57729259987013) (lf 9298167931624653324364) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 101164197019656) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490069641) (lf 1008885487811190800) (lf 140750642249776) (lf 13490069641)) (node (lf 91277957943850287122137102) (lf 918821190502875166) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449747527) (lf 1130504671069667342) (lf 7449747527) (lf 7449747527)) (node (lf 8389566579) (lf 107761535320076) (lf 8389566579) (lf 8389566579))) (node (node (lf 26939175837705) (lf 918841538044854318) (lf 1098987168514834502) (lf 26939175837705)) (node (lf 135801968320663) (lf 7896107278036934131756) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104419557713788998) (lf 882795697320525860) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9445872513899808129212) (lf 140747018469390) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118757323341960) (lf 1135012670153392192) (lf 118757323341960) (lf 118757323341960)) (node (lf 4228309023) (lf 963880277192015924) (lf 4228309023) (lf 4228309023)) (node (lf 193520556769360) (lf 1130512371275055172) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457327) (lf 108863999754296) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3244397) (lf 8781623046772594769956) (lf 872488965)) (node (lf 7181033515) (lf 7379517363785671557136) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874249) (lf 1130504670667014152) (lf 57729796874249) (lf 57729796874249)) (node (lf 59930564993069) (lf 9076536749378697986056) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 5167521805) (lf 864777994370547742) (lf 140751984590896) (lf 5167521805)) (node (lf 3288719377) (lf 8265006123018195828766) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 10403086356) (lf 5436416017) (lf 5436416017)) (node (lf 1135041812513980628) (lf 1153011673955860492) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3422740499) (lf 105564055535668) (lf 1062968266563715152) (lf 3422740499)) (node (lf 466997) (lf 918829986595897390) (lf 466997) (lf 466997)) (node (lf 48934106603593) (lf 882796796832153638) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260675) (lf 828743700665794580) (lf 3260675) (lf 3260675))) (node (node (lf 157234323775510) (lf 954875276826345539) (lf 157234323775510) (lf 157234323775510)) (node (lf 1441187619047669808) (lf 7896071254737473241142) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 1130531063107223622) (lf 1925349) (lf 1925349)) (node (lf 3408183) (lf 17181474884) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3473789) (lf 140748628820006) (lf 13221601413)) (node (lf 59926672416781) (lf 9298059812248247402512) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262138234951729288) (lf 140747891343368) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590605) (lf 1098953083654111240) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891648401546) (lf 878297596391964716) (lf 972878680488017976) (lf 918828891648401546)) (node (lf 64324987412517) (lf 9298167906335885885470) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 1071941933532561430) (lf 1744981) (lf 1744981)) (node (lf 1112522164304265398) (lf 8707754992490189996044) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 116558232961156) (lf 138551552344116) (lf 1153055659521900632) (lf 116558232961156)) (node (lf 1564851) (lf 8265006131814288850990) (lf 1564851) (lf 1564851)) (node (lf 15101272277) (lf 1130538757541249062) (lf 15101272277) (lf 15101272277)) (node (lf 3293453) (lf 91270471270436) (lf 3293453) (lf 3293453))) (node (node (lf 1466531) (lf 1008923970718318627) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 9298122883533751631926) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 138005219033168) (lf 7852630117) (lf 7852630117)) (node (lf 3178821) (lf 127557845188696) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 878296495001272336) (lf 1153049059096592422) (lf 13355786375)) (node (lf 1062952877763674276) (lf 7822194193255813709854) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12248998395249496195084) (lf 137998105182220) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140753462198504) (lf 1153030365385375752) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 96217938927759) (lf 1008900885470511148) (lf 7969885260326791331908) (lf 96217938927759)) (node (lf 65424633258023) (lf 1135001672419278892) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 15570526312) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693418338057388088) (lf 9530114062) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 118209782145171) (lf 1135014320695902262) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 9298167915131978907694) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 138005084799024) (lf 2056403) (lf 2056403)) (node (lf 3408159) (lf 130853024677926) (lf 3408159) (lf 3408159))) (node (node (lf 1035927981531652258) (lf 7822131135164449013776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670172895966150788) (lf 9298167925027583557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 1130537662861443182) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457359) (lf 747687701318516772) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 9076626836764408348708) (lf 1597573)) (node (lf 3825606665) (lf 7895990169053459496976) (lf 3825606665) (lf 3825606665)) (node (lf 44535120453641) (lf 698134917183275016) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258185) (lf 118756383326216) (lf 7047258185) (lf 7047258185))) (node (node (lf 5033271307) (lf 1134986279256612880) (lf 1098987168514752560) (lf 5033271307)) (node (lf 131404458746023) (lf 1134993975837884446) (lf 131404458746023) (lf 131404458746023)) (node (lf 5033746447) (lf 85221681266702) (lf 5033746447) (lf 5033746447)) (node (lf 8389566549) (lf 134149814779916) (lf 8389566549) (lf 8389566549))) (node (node (lf 10035244958226898321416) (lf 963865983540813870) (lf 8707836089169320017990) (lf 10035244958226898321416)) (node (lf 9076626847213796245654) (lf 7896125292435443646508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 1130531060825522212) (lf 135804250415303) (lf 135804250415303)) (node (lf 25636552766) (lf 107762072190996) (lf 25636552766) (lf 25636552766))) (node (node (lf 118759605043336) (lf 918844288233209928) (lf 118759605043336) (lf 118759605043336)) (node (lf 516127) (lf 963882476215304244) (lf 516127) (lf 516127)) (node (lf 141302345490649) (lf 1044942876092203076) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211569) (lf 129754720993336) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 9003056033251550101540) (lf 1409392645)) (node (lf 15772000427) (lf 8264961079325340647440) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 1130512367248523272) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429720636300764741676) (lf 7231871349203642138632) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5167751181) (lf 918821190502998046) (lf 1108019656671526960) (lf 5167751181)) (node (lf 35737416605713) (lf 7896107270340352737310) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395921) (lf 137998641790996) (lf 53331750395921) (lf 53331750395921)) (node (lf 974951) (lf 828739301008605196) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 112161125400628) (lf 140751984590928) (lf 12013723795)) (node (lf 516157) (lf 1135002771930906670) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 91269867634726) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 118757322850326) (lf 3449251) (lf 3449251))) (node (node (lf 999886538786652302) (lf 1008918477656555596) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624304824) (lf 7822320307239519846454) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 1130534361642156102) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 129755660517446) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 9076626837863919976486) (lf 7231862348606289805445)) (node (lf 90673421184014633310388236) (lf 9298077826646756917264) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 630859) (lf 10403020812) (lf 630859) (lf 630859)) (node (lf 1957999) (lf 8560117987306438590472) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 819749701120606252) (lf 1098979471933440056) (lf 1140973575)) (node (lf 64325255864341) (lf 7527055302971760164908) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 11141341222) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913337) (lf 1107962482066587660) (lf 7986913337) (lf 7986913337))) (node (node (lf 10256632915856606773254) (lf 900819985864613942) (lf 1153056760509939822) (lf 10256632915856606773254)) (node (lf 1466539) (lf 7896107279136445759534) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 108862053597232) (lf 680011) (lf 680011)) (node (lf 3178773) (lf 11006509092) (lf 3178773) (lf 3178773))) (node (node (lf 94569074278532) (lf 1135024762163740739) (lf 94569074278532) (lf 94569074278532)) (node (lf 97926090784102505085681668) (lf 7896107289032050409536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564517) (lf 1130537661385048152) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 17181638744) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 878301992559493136) (lf 101160438923312) (lf 11208417415)) (node (lf 1062952877763625100) (lf 783713200071098398) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 1062934733606715404) (lf 130305886871693) (lf 130305886871693)) (node (lf 17181802728) (lf 140746615816200) (lf 17181802728) (lf 17181802728))) (node (node (lf 711647915559436422) (lf 1135014320024813612) (lf 972885277557784644) (lf 711647915559436422)) (node (lf 93696104730989123407855654) (lf 7822239236948668891180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 15973179502) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056427) (lf 130851414065166) (lf 2056427) (lf 2056427))) (node (node (lf 7896026205551422750854) (lf 918839888039215168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107757) (lf 954863182198259764) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 17181925424) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522847) (lf 12348489776) (lf 3522847) (lf 3522847))) (node (node (lf 3288653861) (lf 6420241635954756255760) (lf 3288653861) (lf 3288653861)) (node (lf 5839052807) (lf 9298077857433082495048) (lf 5839052807) (lf 5839052807)) (node (lf 7449927751) (lf 140754334679156) (lf 7449927751) (lf 7449927751)) (node (lf 3293523) (lf 9002758795676143108132) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 9002893903664964468772) (lf 1597575)) (node (lf 10920724719606016802824) (lf 864770297587728400) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 48933703852101) (lf 10402988040) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541542600) (lf 17180983304) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13624254603) (lf 783715955963707422) (lf 129749620490288) (lf 13624254603)) (node (lf 1071952929991475342) (lf 7822239229252087496734) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1504246260973486094) (lf 1062934733740933134) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 68727329300533) (lf 6789140486433576091660) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 79724123619464) (lf 1008901980485607470) (lf 8781695123058330501190) (lf 79724123619464)) (node (lf 35737953558581) (lf 8265096202707324796972) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571270) (lf 1130534359360454692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249050817) (lf 135249863294996) (lf 17249050817) (lf 17249050817))) (node (node (lf 4093812749) (lf 963880277192015939) (lf 4093812749) (lf 4093812749)) (node (lf 12819292335) (lf 1008922871206674484) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 1071964473856475204) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195187) (lf 17181376568) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 9076870031144286797860) (lf 4630683653)) (node (lf 26941055131685) (lf 7822284257551779889168) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 1130522262853320712) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639757) (lf 9076545756577952743432) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835723) (lf 963877533244899358) (lf 7969876246530466807864) (lf 112711552835723)) (node (lf 3691421747) (lf 7896125284738862252062) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1044920335634071572) (lf 5839167571) (lf 5839167571)) (node (lf 7986896951) (lf 1044912086343614476) (lf 7986896951) (lf 7986896951))) (node (node (lf 3556941843) (lf 117658683621428) (lf 1108019656671526992) (lf 3556941843)) (node (lf 516139) (lf 7822239238048180518958) (lf 516139) (lf 516139)) (node (lf 6510288969) (lf 1044926383417786406) (lf 6510288969) (lf 6510288969)) (node (lf 3178761) (lf 738672805482364950) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 1135019264605519939) (lf 1335331) (lf 1335331)) (node (lf 140750441906360) (lf 7822338321638029361206) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990891) (lf 127553751547984) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 17181491270) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 9076689888258703278118) (lf 4764803079)) (node (lf 95119232770189) (lf 8265105194513416765456) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053954476615417994) (lf 747682759690207244) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943791) (lf 7969876220142187741192) (lf 16040943791) (lf 16040943791))) (node (node (lf 2080497675) (lf 900814488306286627) (lf 9002983986652628320312) (lf 2080497675)) (node (lf 93091568025198314593337364) (lf 9297942734051098345516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623812) (lf 12349300792) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852597337) (lf 1153049057351761932) (lf 7852597337) (lf 7852597337))) (node (node (lf 14429642899) (lf 963877534855512118) (lf 14429642899) (lf 14429642899)) (node (lf 2056363) (lf 7896125293534955274286) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 138003205521456) (lf 1810635) (lf 1810635)) (node (lf 3277079) (lf 134151425392676) (lf 3277079) (lf 3277079))) (node (node (lf 1026915284114751620) (lf 1135030259721961539) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 7896125303430559924288) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1071984265065775208) (lf 15638241477) (lf 15638241477)) (node (lf 3375433) (lf 17181769832) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1140924423) (lf 900799095143424016) (lf 1098979471933243440) (lf 1140924423)) (node (lf 61026184060967) (lf 7527055295275178770462) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464516) (lf 698140415144149006) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577896691) (lf 9003056017858387312648) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206178758790) (lf 819750800632234030) (lf 8560262135479863541828) (lf 783713206178758790)) (node (lf 101717107957927) (lf 7379562415175108132908) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254355) (lf 16846340214) (lf 65426915254355) (lf 65426915254355)) (node (lf 208915598835772) (lf 828740400520232974) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 12416376969) (lf 954870336271843392) (lf 12416376969) (lf 12416376969)) (node (lf 16980091053) (lf 900825483422728244) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 101165472284728) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 14496235568) (lf 3326247) (lf 3326247))) (node (node (lf 3825606695) (lf 7379472327789397770256) (lf 3825606695) (lf 3825606695)) (node (lf 1035945575462789314) (lf 8265105225299742343240) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 630578717843881992) (lf 16040927463) (lf 16040927463)) (node (lf 3490133) (lf 891802890870849572) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335443) (lf 3228003) (lf 9002902910864219226148) (lf 1335443)) (node (lf 3154485291) (lf 963849490866274320) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 1130494775062216712) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726091) (lf 7305649318299359805448) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140957195) (lf 107212987334686) (lf 1062968266563715120) (lf 1140957195)) (node (lf 3288719405) (lf 7379562407478526738462) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 1130537656418992142) (lf 5436448841) (lf 5436448841)) (node (lf 1135041812513980628) (lf 8707601870102859120652) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731948680) (lf 1135014320159031342) (lf 9076897071433748742214) (lf 9731948680)) (node (lf 4362543159) (lf 9298167914032467279916) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061472918) (lf 91269867372582) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 828743699055116308) (lf 3162371) (lf 3162371))) (node (node (lf 19059408908) (lf 1008916280780783688) (lf 19059408908) (lf 19059408908)) (node (lf 11806208975238779568176) (lf 1135030259721961524) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942181) (lf 108862053679174) (lf 942181) (lf 942181)) (node (lf 3473717) (lf 127556503011396) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 882796790993518630) (lf 11074084997)) (node (lf 59926403964965) (lf 7527172381168909221904) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906121) (lf 1071941932593037320) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676909) (lf 891787497708060680) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835717) (lf 1134996726899245086) (lf 891813886658396216) (lf 112711552835717)) (node (lf 12282388627) (lf 8265096195010743402526) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 16845553686) (lf 16309199059) (lf 16309199059)) (node (lf 135805189939383) (lf 8707691942095406694412) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 46732801122309) (lf 123156241842228) (lf 9003056061838852423768) (lf 46732801122309)) (node (lf 1548467) (lf 7379562416274619760686) (lf 1548467) (lf 1548467)) (node (lf 123709622509769) (lf 1071947981182058534) (lf 123709622509769) (lf 123709622509769)) (node (lf 3358987) (lf 1044917583901753366) (lf 3358987) (lf 3358987))) (node (node (lf 417827) (lf 1008922877850550356) (lf 417827) (lf 417827)) (node (lf 614467) (lf 7896161326730020814902) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 130852286480464) (lf 1990819) (lf 1990819)) (node (lf 3473729) (lf 15972810832) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4765048839) (lf 734173610343907344) (lf 8560262118987189125158) (lf 4765048839)) (node (lf 130304812884133) (lf 774706000816341022) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 882790748511567884) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936173) (lf 891787498379329544) (lf 17248936173) (lf 17248936173))) (node (node (lf 87420906365067) (lf 954857684640038947) (lf 1153049060304551992) (lf 87420906365067)) (node (lf 31339772796951) (lf 918828887084269612) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308436063486509076) (lf 16845946950) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1693418338862825560) (lf 91268994875406) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 12282159239) (lf 1008913531129298998) (lf 12282159239) (lf 12282159239)) (node (lf 4362575925) (lf 8265096203806836424750) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 138004547862576) (lf 1827019) (lf 1827019)) (node (lf 3473693) (lf 101166210285606) (lf 3473693) (lf 3473693))) (node (node (lf 88859811120685952352403462) (lf 711647909451644944) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 8265096213702441074752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 1130538761970434152) (lf 15906676901) (lf 15906676901)) (node (lf 3457357) (lf 135255903092846) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13490004103) (lf 954870333050617872) (lf 107757508788272) (lf 13490004103)) (node (lf 91276186993368266130636814) (lf 9297942726354516951070) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 1130494775464869902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 90169349013516) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898509) (lf 864786790463569966) (lf 1153055658179723332) (lf 44531361898509)) (node (lf 135802102669479) (lf 8265006130714777223212) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 90170355744804) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664527037) (lf 7969885230639977381902) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14563844233) (lf 1008911876090232867) (lf 14563844233) (lf 14563844233)) (node (lf 4362592303) (lf 1008911876090232884) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 1130534360702631992) (lf 15101321375) (lf 15101321375)) (node (lf 3375405) (lf 16375513136) (lf 3375405) (lf 3375405))) (node (node (lf 7046897703) (lf 8264916043329066860560) (lf 7046897703) (lf 7046897703)) (node (lf 1035945575395639430) (lf 8265096220299510841420) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 8559955857719852957704) (lf 16577847527) (lf 16577847527)) (node (lf 3424599) (lf 1071946878650023972) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1138821) (lf 3490139) (lf 8560118002699601379364) (lf 1138821)) (node (lf 3825508361) (lf 7379481334988652527632) (lf 3825508361) (lf 3825508361)) (node (lf 40136939708425) (lf 9298122900026426048596) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 107761266884616) (lf 15503777959) (lf 15503777959))) (node (node (lf 900799099506311300) (lf 1008913528579162128) (lf 972886377069330480) (lf 900799099506311300)) (node (lf 91277957943849737030778894) (lf 954849988058710046) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436399631) (lf 882790748645785614) (lf 5436399631) (lf 5436399631)) (node (lf 7852679221) (lf 9395896332) (lf 7852679221) (lf 7852679221))) (node (node (lf 44531361882121) (lf 954858789453594670) (lf 1107994367903793222) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 8265042159511796252716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419557713788950) (lf 891802896575283236) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9335178535360133824700) (lf 8560262105793049591822) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118759605059732) (lf 1135012667535679552) (lf 118759605059732) (lf 118759605059732)) (node (lf 516151) (lf 1008916274136809524) (lf 516151) (lf 516151)) (node (lf 23623114840) (lf 107762542051396) (lf 23623114840) (lf 23623114840)) (node (lf 3506479) (lf 12348686392) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3309933) (lf 9002983975657512042532) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 7527091316375616405520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745161) (lf 882790748243132424) (lf 57730333745161) (lf 57730333745161)) (node (lf 59930162339885) (lf 1153011673687425032) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 42334217707533) (lf 878307491057238046) (lf 1099005860212703280) (lf 42334217707533)) (node (lf 35737416622097) (lf 9298023791147809767454) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510223377) (lf 738675560972320788) (lf 6510223377) (lf 6510223377)) (node (lf 138554908639444) (lf 747674507178983436) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 5570224147) (lf 109962102112308) (lf 1071975465952673872) (lf 5570224147)) (node (lf 532537) (lf 954858784151732270) (lf 532537) (lf 532537)) (node (lf 5973401685) (lf 1130511269750145062) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 1098959680724140052) (lf 3293443) (lf 3293443))) (node (node (lf 157234323775502) (lf 954875284275494988) (lf 157234323775502) (lf 157234323775502)) (node (lf 1441187618913452080) (lf 8265006136212335362102) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990885) (lf 1062958374113345606) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 13288210502) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3506557) (lf 7231952430489609371686) (lf 11074183301)) (node (lf 59926403915789) (lf 7822338300747308433424) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296258696) (lf 140754333794312) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 130307497500845) (lf 140746615554056) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891447050372) (lf 94561490010147) (lf 1044936275599687736) (lf 918828891447050372)) (node (lf 64324987412501) (lf 783720896652492844) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972369429) (lf 1130534358420930582) (lf 48933972369429) (lf 48933972369429)) (node (lf 135805122822326) (lf 972854491232206860) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1237015) (lf 864791194952532022) (lf 1153056759033544792) (lf 1237015)) (node (lf 1564843) (lf 9298023799943902789678) (lf 1564843) (lf 1564843)) (node (lf 14564368585) (lf 140754334040102) (lf 14564368585) (lf 14564368585)) (node (lf 3375377) (lf 11006246948) (lf 3375377) (lf 3375377))) (node (node (lf 1351717) (lf 1008923970718318659) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 9298167919530025418806) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 17181139024) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 130856380121176) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134610055) (lf 79168327147536) (lf 9076897053841562697766) (lf 10134610055)) (node (lf 1062944631225090188) (lf 7895981169550786134046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124497688531386380) (lf 972862741059141644) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15973843176) (lf 972852292208951304) (lf 15973843176) (lf 15973843176))) (node (node (lf 96217938911371) (lf 1008900880973979692) (lf 9002902928456405270596) (lf 96217938911371)) (node (lf 65424633258007) (lf 7084369473998944649260) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834406084) (lf 16846225512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693417238545760312) (lf 118756785979406) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 100615985488007) (lf 900825483422728227) (lf 100615985488007) (lf 100615985488007)) (node (lf 499765) (lf 864791188308672564) (lf 499765) (lf 499765)) (node (lf 1728667) (lf 135250333057072) (lf 1728667) (lf 1728667)) (node (lf 3440927) (lf 134151559610406) (lf 3440927) (lf 3440927))) (node (node (lf 1035923583015338118) (lf 7895918111459421437968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 7822338331533634011208) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1130538762373087342) (lf 1892455) (lf 1892455)) (node (lf 3539279) (lf 6789149506826970382372) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1153022670682914852) (lf 1138823)) (node (lf 7046897713) (lf 8264925050528321617936) (lf 7046897713) (lf 7046897713)) (node (lf 57730333745223) (lf 1130481580922486792) (lf 57730333745223) (lf 57730333745223)) (node (lf 860233) (lf 127552476479496) (lf 860233) (lf 860233))) (node (node (lf 9814001136676590682123) (lf 1135014318145765392) (lf 140750776483888) (lf 9814001136676590682123)) (node (lf 131403384938639) (lf 7084369466302363254814) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449698319) (lf 972862741193359374) (lf 7449698319) (lf 7449698319)) (node (lf 8389566517) (lf 135249326424076) (lf 8389566517) (lf 8389566517))) (node (node (lf 10035389073414974177288) (lf 963877534318641198) (lf 8781623065464292442182) (lf 10035389073414974177288)) (node (lf 9076653869361651826838) (lf 8265060173910305767468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 1062939682415673380) (lf 135804116164807) (lf 135804116164807)) (node (lf 25636487230) (lf 108861583835156) (lf 25636487230) (lf 25636487230))) (node (node (lf 1302683) (lf 954873077803057187) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 1008918473160097844) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474265) (lf 1130531062973005892) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244337) (lf 130854232637496) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 9076843009546522525732) (lf 2483134469)) (node (lf 11745452171) (lf 9297978747454954586128) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 85221278613512) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484331) (lf 7969741112153366380552) (lf 16980484331) (lf 16980484331))) (node (node (lf 81000834017446539126980612) (lf 918841536971112478) (lf 140753863868464) (lf 81000834017446539126980612)) (node (lf 4362477585) (lf 8265042151815214858270) (lf 4362477585) (lf 4362477585)) (node (lf 53331750363153) (lf 891797948303196180) (lf 53331750363153) (lf 53331750363153)) (node (lf 974935) (lf 891789696731316236) (lf 974935) (lf 974935))) (node (node (lf 14161436819) (lf 116553870114851) (lf 1071984262045827152) (lf 14161436819)) (node (lf 499763) (lf 7084369475098456277038) (lf 499763) (lf 499763)) (node (lf 53332287332425) (lf 137999850012710) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 127553416003606) (lf 3482023) (lf 3482023))) (node (node (lf 999903581552459926) (lf 1008918473160097859) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 7896107283534492270646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1107994370387132486) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 130855172161606) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3408255) (lf 1153022670817132582) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 7896161305839299887120) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 16845471756) (lf 15772262603) (lf 15772262603)) (node (lf 909419) (lf 9076626821371245559816) (lf 909419) (lf 909419))) (node (node (lf 25840603766799) (lf 864785690750451747) (lf 1107986671322398776) (lf 25840603766799)) (node (lf 64324987297813) (lf 7822203208151649861676) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 16845684774) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986815065) (lf 140746884251660) (lf 7986815065) (lf 7986815065))) (node (node (lf 10256777044238822162438) (lf 954863187500105782) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466523) (lf 8265042160611307880494) (lf 1466523) (lf 1466523)) (node (lf 23220338762) (lf 138001997414448) (lf 23220338762) (lf 23220338762)) (node (lf 3277077) (lf 118758262374436) (lf 3277077) (lf 3277077))) (node (node (lf 125355869642914) (lf 1135024766928781398) (lf 125355869642914) (lf 125355869642914)) (node (lf 97926681079912863791333380) (lf 8265042170506912530496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1130538760896692312) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 129757942218856) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 864780748316999696) (lf 972878680487821360) (lf 13355901063)) (node (lf 1433647) (lf 6715398556030482104350) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 1071941932861472780) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 8560262102494514708488) (lf 1990771) (lf 1990771))) (node (node (lf 783705509597364358) (lf 95661001654307) (lf 1044942872669454404) (lf 783705509597364358)) (node (lf 93696104730989123407855638) (lf 7896026213243641315372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 16846274670) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072701) (lf 134149948997646) (lf 2072701) (lf 2072701))) (node (node (lf 10134659209) (lf 918839882200670272) (lf 10134659209) (lf 10134659209)) (node (lf 1024061) (lf 963870381587218484) (lf 1024061) (lf 1024061)) (node (lf 15101305045) (lf 882806692436803640) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 13153894448) (lf 3195173) (lf 3195173))) (node (node (lf 3825524773) (lf 774698304234946576) (lf 3825524773) (lf 3825524773)) (node (lf 98531217821732469624815622) (lf 7896161336625625464904) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 76974940848136) (lf 7449927719) (lf 7449927719)) (node (lf 3342675) (lf 9076545771971115532324) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 7969885242734605287460) (lf 1204363)) (node (lf 10920940896786848202788) (lf 900799095143563280) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57729796874309) (lf 738675560167014408) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 6125057697579801018376) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 783713201077731358) (lf 134148203872304) (lf 13624270987)) (node (lf 1071961176664260750) (lf 7896026205547059920926) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1504262754050588686) (lf 1071941932995690510) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 68727329169461) (lf 7305649320498383061004) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79724123619464) (lf 1008913530592428078) (lf 9003056051943247773766) (lf 79724123619464)) (node (lf 3825655861) (lf 9298113870836938735660) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 1130537657895387172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224555201) (lf 738671705970737172) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 156134677839884) (lf 963880284506996808) (lf 156134677839884) (lf 156134677839884)) (node (lf 12819292319) (lf 1135023662652096564) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668572) (lf 1130534361507938372) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375413) (lf 108864805060676) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 9076897052742051069988) (lf 4630814725)) (node (lf 26941055131661) (lf 7896071233846752313360) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906181) (lf 1044920334828765192) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307900154029) (lf 1153012773199069192) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95117487743109) (lf 1008893184392323102) (lf 8781532985775163473976) (lf 95117487743109)) (node (lf 3557187603) (lf 8265060166213724373022) (lf 3557187603) (lf 3557187603)) (node (lf 7718232147) (lf 1130531059751780372) (lf 7718232147) (lf 7718232147)) (node (lf 7986798647) (lf 1098955282677366796) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704425491) (lf 117653516083252) (lf 140753863868496) (lf 5704425491)) (node (lf 417835) (lf 7896026214343152943150) (lf 417835) (lf 417835)) (node (lf 123709622509781) (lf 1130531060959739942) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211529) (lf 8560027923010472411158) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 1135019269370642508) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 7896125297933001785398) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 138004279394384) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 14496235600) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543626759) (lf 3539327) (lf 972868784883367974) (lf 1543626759)) (node (lf 130303739125925) (lf 9298122862643030704144) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 1130494775330652172) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 8560172030501967134728) (lf 16040911023) (lf 16040911023))) (node (node (lf 25840603750407) (lf 918828887084204067) (lf 9076770962947600744504) (lf 25840603750407)) (node (lf 93091568025196665124454420) (lf 819749693805723692) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544182333624451366932) (lf 13154607172) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852597305) (lf 1153056753933271052) (lf 7852597305) (lf 7852597305))) (node (node (lf 10671546503) (lf 1008906378532012067) (lf 10671546503) (lf 10671546503)) (node (lf 2056347) (lf 8265060175009817395246) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 127553751547952) (lf 2056413) (lf 2056413)) (node (lf 3375389) (lf 135250937036836) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 1135030264486920288) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 8265060184905422045248) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 1130534363923857512) (lf 15638241445) (lf 15638241445)) (node (lf 3457353) (lf 134156257230956) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4899086345) (lf 918813493921341456) (lf 1107986671322202160) (lf 4899086345)) (node (lf 61026184060943) (lf 7822203200455068467230) (lf 61026184060943) (lf 61026184060943)) (node (lf 990904631520952460) (lf 10403037198) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662547) (lf 1153049057083326472) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 819750794189783086) (lf 9002983993249698086980) (lf 1187857)) (node (lf 101717107957911) (lf 7527136367765052981292) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 2097307) (lf 65426915254343) (lf 65426915254343)) (node (lf 208915598770236) (lf 828740402130911246) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 14563860617) (lf 963875884313002048) (lf 14563860617) (lf 14563860617)) (node (lf 138551351550124) (lf 918839882200645684) (lf 138551351550124) (lf 138551351550124)) (node (lf 16980353237) (lf 1130522266074546232) (lf 16980353237) (lf 16980353237)) (node (lf 3375401) (lf 15570108464) (lf 3375401) (lf 3375401))) (node (node (lf 3288653833) (lf 7527046280379342618640) (lf 3288653833) (lf 3288653833)) (node (lf 963880284776317062) (lf 9298122893429356281928) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 8559919828922833928200) (lf 16577798375) (lf 16577798375)) (node (lf 3539285) (lf 972867685371478052) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597587) (lf 3309923) (lf 9076689887159191650340) (lf 1597587)) (node (lf 3020251147) (lf 1008885487811067920) (lf 3020251147) (lf 3020251147)) (node (lf 57729259970569) (lf 85221278351368) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 7969732104954111623176) (lf 16040943819) (lf 16040943819))) (node (node (lf 3020005387) (lf 819744752982736926) (lf 1071975465952673840) (lf 3020005387)) (node (lf 35737416622125) (lf 7527136360068471586846) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223437) (lf 1107970730014720014) (lf 6510223437) (lf 6510223437)) (node (lf 138554908754148) (lf 8781388846397831544844) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731932296) (lf 100066497314868) (lf 1153055658313941062) (lf 9731932296)) (node (lf 466999) (lf 819750793317351470) (lf 466999) (lf 466999)) (node (lf 9076798001593970114710) (lf 137999849750566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 1044916484390125588) (lf 3187075) (lf 3187075))) (node (node (lf 156134677839884) (lf 1135017068199903304) (lf 156134677839884) (lf 156134677839884)) (node (lf 11806208975238779568176) (lf 7379562420672666271798) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 827427) (lf 138001997496390) (lf 827427) (lf 827427)) (node (lf 3506485) (lf 129755526299716) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 1044926379994775590) (lf 13221568645)) (node (lf 59926403964941) (lf 7822320286348798918672) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044953874296258756) (lf 1130534357481406472) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16980484301) (lf 74772159791112) (lf 16980484301) (lf 16980484301))) (node (node (lf 774698310208405636) (lf 1134993975838007326) (lf 7969885253729721565240) (lf 774698310208405636)) (node (lf 16308953267) (lf 9298113863140357341214) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 738675561106538518) (lf 14295916691) (lf 14295916691)) (node (lf 135805928259798) (lf 9076626823570268815372) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10182981059645083369476) (lf 123151745310772) (lf 9076843038133824847960) (lf 10182981059645083369476)) (node (lf 1548459) (lf 7527136368864564609070) (lf 1548459) (lf 1548459)) (node (lf 15101272279) (lf 1130534359494672422) (lf 15101272279) (lf 15101272279)) (node (lf 3178765) (lf 1098960780235505686) (lf 3178765) (lf 3178765))) (node (node (lf 1351843) (lf 1135023665269669972) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 8265096208204882935862) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 138004682096720) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506497) (lf 16375513168) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 711647910458277904) (lf 9002983976757023670310) (lf 9597689991)) (node (lf 130303739076749) (lf 7084324430306089467934) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1130511268005314572) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936169) (lf 7969885227341442498568) (lf 17248936169) (lf 17248936169))) (node (node (lf 96216999387275) (lf 954857689941966892) (lf 9076897063737167347768) (lf 96216999387275)) (node (lf 31339772698647) (lf 954857684640104492) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007239381) (lf 1269840) (lf 134705007239381) (lf 134705007239381)) (node (lf 1693418338862825528) (lf 9529851918) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14429642887) (lf 1135007169977434147) (lf 14429642887) (lf 14429642887)) (node (lf 4362575917) (lf 9298113871936450363438) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 130852286480432) (lf 2056415) (lf 2056415)) (node (lf 3490077) (lf 11140726822) (lf 3490077) (lf 3490077))) (node (node (lf 100617059360903) (lf 7084261372214724771856) (lf 100617059360903) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 9298113881832055013440) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 140754334580840) (lf 16443547845) (lf 16443547845)) (node (lf 3490125) (lf 135256305746036) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9731907717) (lf 963849490866135056) (lf 972885277557686320) (lf 9731907717)) (node (lf 91277957943850287122169894) (lf 819741997224329246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097415308) (lf 85221681004558) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16309182643) (lf 91268860657676) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175854089) (lf 878307492130979886) (lf 972886377069412422) (lf 26939175854089)) (node (lf 135802102669463) (lf 9298023798844391161900) (lf 135802102669463) (lf 135802102669463)) (node (lf 47834326425623) (lf 137999715532836) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513900345131228) (lf 8560181040999756775438) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14564139157) (lf 1008911880586788928) (lf 14564139157) (lf 14564139157)) (node (lf 4362592287) (lf 1135012667535654964) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 1130538758749208632) (lf 14967038111) (lf 14967038111)) (node (lf 3391789) (lf 16509747248) (lf 3391789) (lf 3391789))) (node (node (lf 7046750217) (lf 9297933711458680799248) (lf 7046750217) (lf 7046750217)) (node (lf 1646665) (lf 9298113888429124780108) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 90169080578056) (lf 16040911047) (lf 16040911047)) (node (lf 3490135) (lf 1098968476816900132) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 1204357) (lf 3539291) (lf 8707691955289546227748) (lf 1204357)) (node (lf 7046897701) (lf 7527055287578597376016) (lf 7046897701) (lf 7046897701)) (node (lf 48933703852103) (lf 9298167936022699835476) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 108860778528776) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 1134986279256350736) (lf 1044943972181000240) (lf 1006739467)) (node (lf 96218744414351) (lf 963857187447668766) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449747471) (lf 891797947900542990) (lf 7449747471) (lf 7449747471)) (node (lf 68727329415221) (lf 118756651761676) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 44533509398541) (lf 954858784151855150) (lf 140750776565830) (lf 44533509398541)) (node (lf 9076653869361651925158) (lf 9298059827641410191404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419557713690646) (lf 1130512369127571492) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 25636552814) (lf 9076870019049658892302) (lf 25636552814) (lf 25636552814))) (node (node (lf 972878684649324680) (lf 1135014321366990912) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4228243487) (lf 1135017065582231604) (lf 4228243487) (lf 4228243487)) (node (lf 23623114832) (lf 138001863278660) (lf 23623114832) (lf 23623114832)) (node (lf 3522863) (lf 118759604551736) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483101701) (lf 3342701) (lf 8707908128071660404772) (lf 2483101701)) (node (lf 11745468587) (lf 7822239221555506102288) (lf 11745468587) (lf 11745468587)) (node (lf 99135164195684672269221896) (lf 1130511267736879112) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68726792233005) (lf 747672308155727880) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3020005381) (lf 900806791725080606) (lf 1108013059601662000) (lf 3020005381)) (node (lf 4362477613) (lf 7527172388865490616350) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 747682760227078164) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 747674509326467084) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 109955995164724) (lf 1098997064119550032) (lf 10134659219)) (node (lf 12953526455) (lf 963865983540690990) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348809) (lf 891803996086911014) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326211) (lf 10066722838) (lf 3326211) (lf 3326211))) (node (node (lf 1288063580368977934) (lf 963882476215304259) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 141300197744825) (lf 9298023804341949300790) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 1130533262130511942) (lf 1876163) (lf 1876163)) (node (lf 3473719) (lf 118760544075846) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 7305739406784581795878) (lf 13221666949)) (node (lf 90671650296583557193433100) (lf 7896125277042280857616) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044953874296242312) (lf 698136016963354636) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127393965) (lf 7231952413996934955016) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891648401540) (lf 94568939159596) (lf 1062950674377605176) (lf 918828891648401540)) (node (lf 31339638464533) (lf 7084333445201925619756) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 11007123492) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913385) (lf 1062926485121794060) (lf 7986913385) (lf 7986913385))) (node (node (lf 47830836371475) (lf 878307492667850806) (lf 9076897090125446414440) (lf 47830836371475)) (node (lf 1564827) (lf 7527172397661583638574) (lf 1564827) (lf 1564827)) (node (lf 15101272265) (lf 138001057775664) (lf 15101272265) (lf 15101272265)) (node (lf 3408145) (lf 101166076067876) (lf 3408145) (lf 3408145))) (node (node (lf 3557138469) (lf 1008923977362178134) (lf 3557138469) (lf 3557138469)) (node (lf 1613893) (lf 7527172407557188288576) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1044953871208480856) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 134154915053656) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208351879) (lf 107212047810576) (lf 1153055656166457382) (lf 11208351879)) (node (lf 1062952877763674252) (lf 8264916051025648255006) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124496039062568972) (lf 1044920335097200652) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17181819116) (lf 1044909887320621064) (lf 17181819116) (lf 17181819116))) (node (node (lf 96217938911367) (lf 1008913530458210348) (lf 9076689904751377694788) (lf 96217938911367)) (node (lf 65424633159703) (lf 7379517379178834346028) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 15838961772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2072827) (lf 127552879132686) (lf 2072827) (lf 2072827))) (node (node (lf 118209782210711) (lf 900825483422752832) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 900819985864507444) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 138005219033136) (lf 2056395) (lf 2056395)) (node (lf 3473695) (lf 135251071254566) (lf 3473695) (lf 3473695))) (node (node (lf 1035927981061849222) (lf 8264852992934283558928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839069255) (lf 7896125307828606435400) (lf 5839069255) (lf 5839069255)) (node (lf 7047274535) (lf 140754334629998) (lf 7047274535) (lf 7047274535)) (node (lf 3244369) (lf 7969741127546529169444) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 7305793448880598712356) (lf 1204359)) (node (lf 7046832137) (lf 9297942718657935556624) (lf 7046832137) (lf 7046832137)) (node (lf 48933166964745) (lf 698139315229851656) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257865) (lf 134149546344456) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 774708756708950046) (lf 118753162035248) (lf 9597722763)) (node (lf 855780147877691534) (lf 7379517371482252951582) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449665551) (lf 1044920335231418382) (lf 7449665551) (lf 7449665551)) (node (lf 7852564533) (lf 17181016076) (lf 7852564533) (lf 7852564533))) (node (node (lf 10035389090457605734408) (lf 1008901980485435427) (lf 9002983994349209714758) (lf 10035389090457605734408)) (node (lf 9076653868811560468630) (lf 9298077842039919706156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 1130533259848810532) (lf 135804653068487) (lf 135804653068487)) (node (lf 210014640652350) (lf 118757188632596) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1269907) (lf 954873077803057219) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 1135019264605519924) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942040) (lf 1062957274601717828) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326257) (lf 134152767569976) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 1153049058962374692) (lf 4630618117)) (node (lf 15772016811) (lf 7379562399781945344016) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 137997836746760) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726093) (lf 8560036922513145774088) (lf 15906726093) (lf 15906726093))) (node (node (lf 95117487743115) (lf 954849988058832926) (lf 7305793459875714990136) (lf 95117487743115)) (node (lf 11215908654132681342992) (lf 9298059819944828796958) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632368042000) (lf 85222083919892) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974903) (lf 76971183046668) (lf 974903) (lf 974903))) (node (node (lf 7748434236364146507923) (lf 116559171977268) (lf 1099005860212703312) (lf 7748434236364146507923)) (node (lf 499755) (lf 7379517380278345973806) (lf 499755) (lf 499755)) (node (lf 6510288981) (lf 972868789379727398) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 134150485868566) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552459918) (lf 1008918479804039244) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922748) (lf 8265042165009354391606) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 140754334302278) (lf 1892547) (lf 1892547)) (node (lf 3506491) (lf 134153707094086) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543577607) (lf 3441023) (lf 7305793449980110340134) (lf 1543577607)) (node (lf 90673421238057828838834188) (lf 8265096187314162008080) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 738675560435449868) (lf 13758980235) (lf 13758980235)) (node (lf 909415) (lf 7305793433487435923464) (lf 909415) (lf 909415))) (node (node (lf 2080514063) (lf 864785697394393132) (lf 140749837041720) (lf 2080514063)) (node (lf 93089501971846011145191444) (lf 7895990184446622285868) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610133) (lf 1269808) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986815033) (lf 8707836057283482812428) (lf 7986815033) (lf 7986815033))) (node (node (lf 10671546515) (lf 963870386754863158) (lf 10671546515) (lf 10671546515)) (node (lf 2056371) (lf 9298059828740921819182) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 10402529328) (lf 1827037) (lf 1827037)) (node (lf 3162391) (lf 127554355527716) (lf 3162391) (lf 3162391))) (node (node (lf 1026915284114751620) (lf 1135030259721961507) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 9298059838636526469184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1062977065811017832) (lf 15906709733) (lf 15906709733)) (node (lf 3162439) (lf 134155988795496) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 864770297789153296) (lf 1044936275599491120) (lf 13356032135)) (node (lf 26941189349415) (lf 7084333437505344225310) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 1130534357749841932) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986913395) (lf 8781623031379431981064) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206245908618) (lf 95668450787374) (lf 1098986069003206724) (lf 783713206245908618)) (node (lf 93696104703966975552176150) (lf 8264961094718503436332) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834291348) (lf 16846323828) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 208915598835820) (lf 135249460641806) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12416376981) (lf 918841539252813888) (lf 12416376981) (lf 12416376981)) (node (lf 12953559213) (lf 1008906378532012084) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1130511270958104632) (lf 15101305037) (lf 15101305037)) (node (lf 3309861) (lf 13288128560) (lf 3309861) (lf 3309861))) (node (node (lf 2617548809) (lf 6715389541134645952528) (lf 2617548809) (lf 2617548809)) (node (lf 127008023060679) (lf 8265096218100487585864) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 6051162634893771505672) (lf 7986798663) (lf 7986798663)) (node (lf 3375445) (lf 1153012775078117412) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 8560181053094384680996) (lf 1335435)) (node (lf 10920940896786848186376) (lf 918813493921480720) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 44535120437257) (lf 1130493675550572552) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 738665108900970504) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 89620801290270) (lf 17180524592) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 8264961087021922041886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1504262754050555918) (lf 1130534357884059662) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 139104664576213) (lf 7969732107153134878732) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 79724123619464) (lf 1135002774548742190) (lf 1153049061244076102) (lf 79724123619464)) (node (lf 3825655861) (lf 8265105209906579554348) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571222) (lf 1107975678689460260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248821441) (lf 9002749779680795328532) (lf 17248821441) (lf 17248821441))) (node (node (lf 19059081228) (lf 1008916274136809507) (lf 19059081228) (lf 19059081228)) (node (lf 12819226783) (lf 1008923970718318644) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668568) (lf 1130537660042870852) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391797) (lf 13153992772) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 1153055656032239652) (lf 9463472261)) (node (lf 59926672416811) (lf 8265006115321614434320) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502109321) (lf 1130531058946473992) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980484325) (lf 828737101985349640) (lf 16980484325) (lf 16980484325))) (node (node (lf 112709673787525) (lf 1008893184392585246) (lf 9002893914660080746552) (lf 112709673787525)) (node (lf 7717953587) (lf 9298077834343338311710) (lf 7717953587) (lf 7717953587)) (node (lf 102158438002440724053245970) (lf 1071941933398343700) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 1107962482066325516) (lf 7986667575) (lf 7986667575))) (node (node (lf 3556941829) (lf 117660831105076) (lf 140753998102608) (lf 3556941829)) (node (lf 1414164371881738282) (lf 8264961095818015064110) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 119311441764553) (lf 1062940781927301158) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227913) (lf 6789149499130388987926) (lf 3227913) (lf 3227913))) (node (node (lf 319523) (lf 963886874261880899) (lf 319523) (lf 319523)) (node (lf 565315) (lf 8265060179407863906358) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 129752774836304) (lf 1925283) (lf 1925283)) (node (lf 3408193) (lf 15570108496) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617434119) (lf 10939293748) (lf 1098969576328790054) (lf 2617434119)) (node (lf 130303739125901) (lf 9298167898639304491024) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710733) (lf 85221546786828) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407344877742) (lf 9002893888271801679880) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 2080497671) (lf 918828892922937388) (lf 9003056044246666379320) (lf 2080497671)) (node (lf 93091568025198314593222676) (lf 864785690750517292) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308436063486623764) (lf 16845930564) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852466233) (lf 675618014800035854) (lf 7852466233) (lf 7852466233))) (node (node (lf 12282224791) (lf 1008906383028650038) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150015983770) (lf 9298077843139431333934) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 138004279394352) (lf 1810587) (lf 1810587)) (node (lf 3391773) (lf 17181212708) (lf 3391773) (lf 3391773))) (node (node (lf 3691372583) (lf 6346391609265000529936) (lf 3691372583) (lf 3691372583)) (node (lf 125908377247941) (lf 9298077853035035983936) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 1099005862830047336) (lf 16443613413) (lf 16443613413)) (node (lf 3375437) (lf 135255768875116) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9740205138888510980100) (lf 918841536031588368) (lf 140749836845104) (lf 9740205138888510980100)) (node (lf 61026049810471) (lf 7895990176750040891422) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062962225558880396) (lf 738675560569667598) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662515) (lf 78074720927756) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 864786790262095907) (lf 1153040265016705092) (lf 9346855575561)) (node (lf 105015777091751) (lf 7822284272944942678060) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 2097403) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436585663037500) (lf 882783597659455502) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14564139159) (lf 963875879145463872) (lf 14564139159) (lf 14564139159)) (node (lf 1564735) (lf 954868679756480564) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 1130531062167699512) (lf 16980353229) (lf 16980353229)) (node (lf 3457321) (lf 15838576688) (lf 3457321) (lf 3457321))) (node (node (lf 7046832167) (lf 7822194185559232315408) (lf 7046832167) (lf 7046832167)) (node (lf 1035937878814244998) (lf 9298167929425630068808) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 78074452492296) (lf 15638257863) (lf 15638257863)) (node (lf 3359063) (lf 1044925280483147812) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 8560262117887677497380) (lf 7158066364012550996100)) (node (lf 7181017131) (lf 1134986279256490000) (lf 7181017131) (lf 7181017131)) (node (lf 57730333810761) (lf 137997836484616) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444023324234301610) (lf 8560027915313891016712) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5167489035) (lf 819741998096760862) (lf 1098997064119550000) (lf 5167489035)) (node (lf 26941189365777) (lf 7822284265248361283614) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436448785) (lf 1130538755930636302) (lf 5436448785) (lf 5436448785)) (node (lf 138554908754132) (lf 9002749775282748817420) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1543675923) (lf 107214597963828) (lf 1153056757825585222) (lf 1543675923)) (node (lf 4362543157) (lf 864786790262145070) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 828753601303609382) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 1098959680723877908) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 1135017065582231619) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 7527136373262611120182) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 972886381565771846) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522869) (lf 134153572876356) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 1098969576328527910) (lf 10000375941)) (node (lf 26941055082509) (lf 7896107262643771342864) (lf 26941055082509) (lf 26941055082509)) (node (lf 972888033719779464) (lf 1130537656016338952) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16980484269) (lf 972852292208689160) (lf 16980484269) (lf 16980484269))) (node (node (lf 918813498284261508) (lf 1135014319085289502) (lf 9076689898154307928120) (lf 918813498284261508)) (node (lf 1089971177395601554) (lf 8265105202209998159902) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16309215443) (lf 891797948437413910) (lf 16309215443) (lf 16309215443)) (node (lf 135805928259766) (lf 9002893890470824935436) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14295408787) (lf 123158389325876) (lf 8781713147352444665944) (lf 14295408787)) (node (lf 1548443) (lf 7822284274044454305838) (lf 1548443) (lf 1548443)) (node (lf 14564384969) (lf 1098969578946330662) (lf 14564384969) (lf 14564384969)) (node (lf 3195149) (lf 140747555078166) (lf 3195149) (lf 3195149))) (node (node (lf 1368227) (lf 1135023662652096579) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 9298113876334496874550) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 138005084799056) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 16509747280) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 878288798419763216) (lf 9076770953051996094502) (lf 10134560903)) (node (lf 130304812884109) (lf 7379472335485979164702) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 891797947766325260) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248919785) (lf 8560181037701221892104) (lf 17248919785) (lf 17248919785))) (node (node (lf 87420906365063) (lf 954857684640227372) (lf 1153055657374416952) (lf 87420906365063)) (node (lf 65424767508519) (lf 963864884029063212) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 2056272) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693418338862694456) (lf 101164599672846) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14429905047) (lf 1135007172595253302) (lf 14429905047) (lf 14429905047)) (node (lf 532541) (lf 8265105211006091182126) (lf 532541) (lf 532541)) (node (lf 1826971) (lf 138004682096688) (lf 1826971) (lf 1826971)) (node (lf 3522845) (lf 127554489745446) (lf 3522845) (lf 3522845))) (node (node (lf 127005875364007) (lf 7379409277394614468624) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 8265105220901695832128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 1130534364192292972) (lf 16443547813) (lf 16443547813)) (node (lf 3359055) (lf 17181868148) (lf 3359055) (lf 3359055)))) (node (node (node (lf 110510650499205) (lf 963849490866397200) (lf 1044942872669356080) (lf 110510650499205)) (node (lf 91277957880799342247591950) (lf 864777994169122846) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5436432455) (lf 137998239137806) (lf 5436432455) (lf 5436432455)) (node (lf 9224480056519836713138) (lf 9395634188) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361898505) (lf 900815593925050414) (lf 1044943972181082182) (lf 44531361898505)) (node (lf 135801968418983) (lf 7527172396562072010796) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003799) (lf 828752501791981604) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872513900345131196) (lf 972855590743834638) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14564139145) (lf 1008911876090257472) (lf 14564139145) (lf 14564139145)) (node (lf 532543) (lf 918844280247222324) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 140749837656120) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 2097200) (lf 3457325) (lf 3457325))) (node (node (lf 3825606693) (lf 783705503489703952) (lf 3825606693) (lf 3825606693)) (node (lf 44535120453701) (lf 8265105227498765598796) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 91268592222216) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 1107975676205858852) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p35937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11a623784690ad51436286856a86030bfc1808356a55706fc0f352a98bee10ac953c5d30c254a9600a80c4a5470bec0f34435877e10d2950c6730df21a6a925c7570ec51f1692587c4a53f19cc35e4435808e10d294ec5f9241910d621a83e08a37156c23945198a32156428d529b808e06028fac06f23e94a6629c92978972145a94ac6730bba16f2949c5dd09be10da3b8c3bf0ee117be2f7850107d90c36300806307f10c2e18583430619030601b811101814a462e8861287e70f041f9475390521d4a947c06907ed4a361c5870b2517456c0d152898ada4a1e2bc8590a3ab01bc8ea528582b215f428b52838a160fca940c1bd0082072a93fc37d24391a962b685410b211a7e35285a50d3d49f62b887110b2949ee2b7847ca4f3210c3bfc82b0efd49de346869117b949d610d828083a717840e95273811e02f2938c6730d3949be33985dd0d3949b632b866483d30e541cb81e8a4d70e4c18250c5a4d644bc89086d7218949ae93591270daa430a935c6d90da6432a934c08f01d9030604780c0a4cf1b9c38c46c5a3320d5c33d82be8d831b042d686c4a4cb0e3c8f54599877e15b42b783e28b2f16642a785968f63215419b87c10f61498e1769261909e1e9641987a4a4bf1afc35e83030a290bf617e8514a4bb15ec2c8525b811e02fa92cc191017d495e25d867ea423023c075506da0da484292ac1c10452007a8a0c38f0755437600885bca1ab437436a86d321a9437686e86d92281494e1dc805b07d9434636586c921a149460df85ff0b79493e2ff806103c949369268a1f0d162862926c68d0d222942925c8390e691e36416878c8f9f1f3c41b87329093212442587eea49307dc1078e32a48f003c00a80eaa48b358c921c6c71acd49062118409185548fe113828e997304e43458cb8a47b0dbc901523b89a621043f8c8330fe110de1df8437007a0f8233cc5bd0dd219e42b5476f836a1dbc0e4483d86f60e72394c83d0e5248e640685849063210436f872b8e5620c21e6c3b7079948de41b87cea46b48d491b8f5f03d63d3a91bc20303ee3d0a91acf451eea07c47ac52338aae15a423a523186ce1bc233ac6e90ce948be6788ce10d9a338a33ac6750ad548b6916810701f23b8a916ce7702023a12915c44b08c5031e0ac857d0361030e0618005018d45ce1ca9172a43b48742c252298ae60f4c23a5227870e03640d2513186f644c2912c6990d2e16f2911c6ad0e0d48861b586270de9487e2c3921d8742486e40988150f7906b60c681aca43314148e587648e43161426781988e0715dc38143b3837a00ec2ef81d087630ecc19c83b08e3f0004390871ea42f161c90ac70d242745644055211a13241bc36890a6a0db484483686cf2141484636c86cd20e9483e2e983daa41b06fc17c81e6a4170af41ab52098ae611e2898c3610741433689890c3218a1b348665131a41244843689130a4131b643679128a40f0efc0de8049003d481621591fe88db176423683e2a407089c1304c95992e32542b552018bc201241ef47cb90121f2a3b6c8390ed947fe2fb91fca39b04a41ab40978322025a3b0d1cd0ec10fd61e083f4a3fb0f041fb51fb8bfa181414851f5878247d2398c76b0b0e1cc440b51f9867a0a528f7d1ef0ec147de3258294a2e3124c3b3c72d0ecd1f8e8b887e2a3eb18141fb51f38c06079a8f8c1bf03d11f7e24985870fbe47be425880aa3db04fc0a0801ea3d7089c14a51e98ae6139a1fdc3c107f5479e1e0860507f5479625c84eca3c71f1c3a0c82d0e8147861b883aea3bf212c3ef47c98f921d36414874c904720b441151dd8ce61a6a8edc63d0c822c6a3cfc7310f3d424632f9090a3b31b9c38151d790721f128eac60503cd474e40587f790961fda8e8c75710191cb639687e28efb20fc3be51cfa2ca20328e6c84b10751ff640a87fca3971cac3fd51c98ffa20543d4476f8f9620243b751c786de465a8e2c79910661d628e1c159031147060c6819101d50b7e37282df0db546fe1bf8389167546f63cc8833108146ee424884b0f2946e61138290a36f168435f51b5a36a1b4c36a8f86a36b3e2436b8fc2a3671b447e851b18d9a3e428d7cf8f1f8e1b647e751ad8e5e21128d5c19b0dea02643109196a35317ec35f51a787162a3a8d2c70b2347456441d51a1909a467e8b2918aa33b0dbc1d5518b86ca462a8cdc30f06960a628ccc1c103860d5a8c9d193073d465e1138266a32b057c0c15193a2aa1c328c8c6e706e6191c382518f8d921b1c7e1518d80ba021400280eaa3171a34379518986f245d28c3d177073d46163db8757907e1d5a8c1d177073946061b0835d160d1e5e41f8796a2ff0f0c1e2856aa2fb149425984d6a2f712cc282517983321bcc098868109d145de8b287b6a2eb0acc1765173831a055c0d647718bba0f82078c8370ee103be077800d01e1206642a839d0f7f1cc43df47878e621e1a38ec71d1032167a8b8c82b10a145be386916d850245ae428878390561e0a3c0c84b0f0145a6093801e835f06340d75167897213a28b2c83f1079458e0d291618f6a457e4258760a2bb06948adc8530ed320543b45159909621228abc3a122ab212442587b48ebb0e8405087bd03361cbe397875c874b1d5c41f874687470e9419583a2a2a70d7c0cc515186fa068a8a7c44d08e5453630f83510ad5) (ReplayFast.packedGroup 6 0x1f929bbc7db0eb54dd63fe885287ef18041fb47b38f6621129b9c5df03994dc642187db08c94dbe02281caa6db05143538308a6d717540e6536980da0fd29b3c38d064e0eb29b2c5d5263b00ec0e751af886646ba8b4c06522d104a609482bea58f019c98e416b80ca4b1c0b5536380d2493a987c4d1261d2076033881ca6a317849a85361808a4cb29afc00303a14a969528142a6bb00fc0a1535b8bc201240e8520d80d648329acc045267d4d5e02183dca6ab178402483e2a6a716cc2d186a0a6a301241f0534f80924cb2915c04724554d3603691fea69717341e650d18b9a43429a4c44d0c3d4d1e2fb928ea68b17dc2159290a68717dc2178612a68318140f247cf8f9e01da99fc5df03a14cf6272933b8a9e145a99cc5a123f94cde05c8476a66b00ec99653338baa073a998c56d09ce4cbe2ac859084b309640e5532d8baa0742995c36f07560d1413353298076072a993c06308660212992c063257d4c8e01e843901094c86188818488fb1e8c176447788ee154c23e531f8c82199298ec28d0bfe47c240ec28d10390fb602c83ec907320e476c531b864e0eaa98cc75f03354bbe2c287911019495e30181e4a3c70af492b5033845e16f241ccf4b090a20e27a4c4e307c520e67a4883900c2479a814c391075d20e641c8ed8a0071714043802f048602b48f183cc90734bbc80184331071400e7a58485200605fc7a6900302fe3d2c9779319205210f2801d2ef103e10ec2199002a053018c243902907f61b3430085fd20654c66977842d1e914c5e2b886fca62b17641f152ff8f5a1d5280ec38f0759406e2fe83faa0073d2c80184852029400e7a5848520061b5c368901b25fe4072989c56d09cd4076242901ca62315bc2395029890e0fec2fe9028a61f17241e7530d86720c3a985c03d2613174c1ef53078bea184a982c39103514c0e1068f44a57717d495d530180c2021297fc5f5253d4bf6515814914a54bee15d812e903f207c8028fe503ee3fc297cc4d117c94bde2b992f589ce158423a52f38ab616423f3c7e70f8d4bbe9778ed8a5e31dac2a652efa36a20e294ac57b035520e641c8f4aa4bf021c38f522b89c61dc28dac06307e946be0318814a3373414683856aa3130e4c8cd514d863a0c8c53e50d188b60f32778ced9020203ec748484b8bfa0fe241fc23505820cda41cc4851e9120de2ec83de90670e4c183482d8e2e0ec2415c57b035d20a624284831de1207e40f8ff703e63fa240fc1fb041a3f8a40ec5ff03c91d363a68000903718141fc48158bee0fe2409c60324bd202602e91fc900f1bac8a64805a36a46ba401c3bf252917be1dc85ee90031b1c86847ff893a48aa0e4c1b503910f2e1db83ca87a30edc1e847c1862646220edc1b703b51dae3e0876a8ebf1f043af4793902a1e4a3f9c81510251f7640a87f28f6720543ee42258f660892393c7b30e4d1e3e3d9878e8e731ecc39c477990121de2392c8090e491d0e40487428fb720ac3ed47d590561f523bbc82b0eed1d2641587488f3320cc3cc4791907e1e4219bc83f066d1f6641f87d88f5b212c3d6408d909602323d0c84b0f411cee414873a8fcf20b43f342b990720ae239fc8390e7d1c8e41b87228e3720dc38d459f903e167a3f6c81d0b3d1fae40d859e8a9b201c2a647e9900615323d6c7ff0a991e4e402854c8f2320042a644b78fda12da3bcc7eb096d1cee3f484b6866f1eb419b42b98f260ae2391c791057108963bc8224811b1cec04640018e46000238dc71b00011c9639280008e4f1c9c00052ed8bfa0fca975c53525110c361e0830ca51f0f0494741e9837e07a20e9c1bd03a5495e3749256818f063406347038dce1c0a974c38f233911b61df846ca41f0efc907412f831e04ba33fc6e90cfd07960df81e483c706fc0f144538786114a0e8c1bd03a107360de81cc839f06f40e741e1837e07821eec3bf07b90f8e1df83e28c3f1bac30f47018dce1c0237fc6e70dfd1bf637386fc87f30f041fc42bf83860afa0e5c1bd039506ae0c681aa836306340d841a9831a06a2382c6e70e094b9e1b686f287bf0efc1ef43db877e0f6a8f9c06b23e54a76035929ca4030efc90051918aee4642972c01f0b5e0792135c14f003d0996132833d04d54b8e21691fca5c3018c1fd42898a9a0cdc1448804a5bf18048fe524f8bfa47f23d7c4310782142c186446f8bb211ba144c8150f5d079e03081bf249e17fc144828b03cd4b7603092a28ee71ecc3b952db889e11e20f3c1e725b30bcc1ab52d78b7616c435e52d58bf61af28f9c1bf060647ca951c1bf25454a0e3009282a5a746141cd43ed87720fb2968c06f23cd0f3e1db83cea543175c95051d5837e47521f6c4f707d94b3e8fa830a8ff715343fd88331005475617c91d4a59b01a41fd52a38c064a8a286c50f0a194b2e2b984e8a59317dc1fbc3c100c60fda958c2430b8a117c95852c7802a03ca21ac5d309c210d23d5c84b0f560cda962c5f50c26169435f52c38596134409e52c18ce61afa95fc3c10bee10cc1fb44ef837e4752275c4eb0aa213ba1f0c3bf07c14af62b0855b0a254aee30985a50d794ae61c6830506760eaa95bc5f9256b10e495352b38066133408f83cf029a1f0c3a7c8370e9d11be1df804308dd4ac630a862aa55f047c0a652ad8b5e16c400f42f585ea0d5a237c47107bd)) (q (ReplayFast.packedGroup 6 0x52fc024803d182952fe612803b1a05529ea538cc7297e529ca558201040607942fc8c34a97f312c2ab85691a6e00f423d833f06a2099ca538ceb18d600f4a5f94c11a0552fe01e820303d652fc22f8d8b297a348aa61c0f31929529ea538ceaa97b17e40f254a78aae15a40c8818f240e11ec69b803b067e0d4413394a7048652f4a60c45f297f194456554bd984a07d469181e50bf252ee1078d8aa94f06440c680f3188e121c63052e5837e4b92635d4b9294e31aaa5cc23f04863432a5bd4b704ea09c469d54b78ad2157c2ab856518f209cc64a54b5832206340794d37867e0d4413385690aae34dc6ac8c57296a11e467d8245295e11746a754b5867e0d4413394b3831e0644a594d8f98a607ac0fb8c4f2666319a69bcd37067e0d44133818f0322363c12082432966313a6c7cd37067e0d4413385690aae363c23d8db7295d52ce0e781bd0b4e007aa58c37d073d52be0c7819111ae236400f4db79b6e117422c8c5a9b6f318422f8d849b1f0cfc1a882671b1e063c0c892071b6e52b6a548439295752ac0f58201183152ae67c81f5182952a6a54820303ee33e2a54cd0903d634ca6dbc191031e0efc00f85a90ad2155ca554d37867e0d441338d8f031e064469b8db7003e06f4a5454ab88f20f7a6dbc33f06a2099c6c78d371b6e52a60f58d0c9b6f169c0e74d8f8ad2063c2ab8191037e007c1df85a708f652a46358d8f039e34326c7c3bf1b1e08fc46c845b1b6d52a62ab8569077e11eca5485570ad20efc23d824111b252ac62d845918c152ae1df94aaa953169c1df94a904862364a55c45f08ba3612a54c1cf189d230e0c781911186230400f54a78482313a171c70f05c609f2a52c0ab0335528e32a91fc8c5f18bc31c85bca6ef1274055819b26ee50a2a50d1870de91876375861d0ad5527e0e081bf051d527631e8577097214dc1e9947b09ca453c912549b897214dc2735499845a0a5231bc3bf078611ca316c6370c5a16f2a4bd38724261612a44c21b01a25222a4ac3950afa059c0d654938b5a16843505491888e10fc2fb83faa91f0e540ab81a8a91b15f40ac81aaa91715f40ac81aca9130a7ca43c3890ca245ba0b2c39502ca06a2a42c63d08f5520ea1591d10b095206252947fa85651f68e88586a8f7183c1f7843ca8f315842ad8516865f0694128d1ef0b09092e128832f049550ae1b480a1033516ae2d085ab0c9219929b8c099019204628dec61b08a546ee9b8942a85ab46f416b429785664e148dd82d485270a5c1a28292a8ef4ee491054758536086c126411581320452a39c63d08e551c625987aca8df1a9c183546d86420c6c5b3546b8192069a9e7c70b27360c849e754278d5a509aa34d1652741519e35684b308964e5c385546581b20a063288280a8c7455438554618af2517e29e8590a8bb1a343488bf0a8b71e843ca54438ae2510a8b6c65122da1c3aa2cc64b03aa0e3c1485457a58e046aa2ac4c1025d514e01c8084a8a30dc438a9366a89f0dc48ec544d86e2512e38a83aea893019c0f05425a84a2102a23c38b0e1951161b181c706460b5a0b5c6b702d51e1e14087870929510e38a91d88f631abc15987b10e155106356943f90624b9aa1ec6df27361c2a8fbc0c923ed1e163c28280a877176c0e647858ed21e12a1cd1a3274550de8de82d0a6f315b49bc5435866a0b42a19c2b3062e0b42a18c68d246150be38983b0a85b07342ef85db0e0950ae31386f684670cd411982d0a853112c23254278966149428248358f3e20d2a12c7f109ad508e31d86310b79508603e811ca83f1a04973541d8d5a506e1bf870aa6370e3498d5419908e4e82a0bd3891015505635786de909312cc29286ad09ae21243855413a2b250461c593dea34b0e2c35691a527414f961b993e4a81f15bc2c8540b816a502aa06c81d0615502e057801ea813156c23c54078fe2112426983c708e9501623a94038bb20f82a00d1830de54ffe3cf87f4a7ab1a549ea53fda71220ea9fdc39d0f6a45649c253f9a2ee1bd29fbc131028a060a9fac1d505d54f561b393d48ecb1e943b253f38a7a165a9f2c57127c94fc62ee83dea7df17fc0f153ed838a4e9a9f5c4bd025d4fa60f7903ca7cf1d7c3fa53e58e224eea9f1c7110b2d4f868b286f2a7bf1ab438553dd9076462a9edc0d9034d4f6613093d78bb607429eac2d30f32210437953d386de4e429e8c4b90a294f3e34886dea79b075c17553cb85661abc0eb82eb0f4a213c9c353c98d5a1abc5d653c78af214f42c953c5889612529e1d2f308f14f061b686f4a77f019c00f53bd8d161a345c0426f84de0baa9ddc63f23b14ee642287f30b014ede357939d270d4ed632093b38172099a3b3c76709294ec62bd9172a7271adc1599392a75f0e241c58a70a75b0dc49c8537b872e4dea9d5c38b22ba1c2a9d4c60107e53d0622587e29e0f1944386416b8ca203647a0816b1e0d1f8e38687e309294e9e04c8264a74b02640ce53a38d161bca9d0c68b25cd4e7e8d186f2a73b1b7c9cdc72b109d4e66259870f272f1e4c42953958fe2134a9c9c7b10e1d4e461c783aea71f0e3c14a538d87ce141a9c5c6b70e154e268ac9387870a4e16357870aa707156427242c38586093a9bcc57926f14e069bb8462a6ff0d8c055937d827206729bdc0e310554de629a85928fcb038c14a47878f0e) (q (ReplayFast.packedGroup 6 0x262c66581f719c610ec9b084e719c2328c26689a483270f0466c4089837a00ec00f40278cb63712011c351068e06440c68c0b0046366c39f8dbb004e0a44079848f1915009e0118c2d1816366c0138ccf194a32bc0c98053031e0644100820b1e9635cc903929d254636146608dc1080a1f3a011c74f0046333c6578c0b03260084144808908b6317c2ce872285131d3c6678caf1816064c0108569031e157c2ab85650322481c32c82890906080468847238e46317a013c18f0322009c9038c5a8047008c3a7cccf181632bc61281928e7f333c0108caf181619640c94023999e302c2b4818f0abe155c2b281910046102c20b8d81240e0a26100919a8047333c6578c0b0326008c1448c5e8e47120c636459d890a209462342898042120c69b40899b02196439b4023999e08046678caf1816064c01085690abe155c2b280232336120c2ce40238e46333c6528caf1816064c1448191031e481c6c0802303ea082c6938d710bf20794955929d26c209b416c8cbf011232b22cdcd930b363212144c723199e32946578c0b0326008410582888b37207469142898512166c24184850cb215a41a8855f068e155c2b28191031a0a44a61459b8322063c90380230bf20794955929d04da0b6432c87370906166c0448cc28e6f120c6c9428980a6008c0fa8d1f05121cfc6388c81103a120c6bc4723999e00846578c0b0326173c118823f0e461ccc91b8737039a15a42af85570aca466c67f805329564a749518cbd0bde345a39bc20b199d1c8e6678caf1816064c391805300a2013c6938cbf253a082c6b84723999e008c65280768b3b1964688459b9a224d8465b42898e6a01da0c9cc67186a36cc6d08ca50326014c20580230ad2063c2ab8191040234240de920708ea11046c5898b003e01146598b7f027201dc3e283ca8327063c0c8845b1b16481c045c2011a110226027811f00ee1cd4399873723ae1cfc3a7878d079a0f2c056814b055e166c2ce84c70272022c044819306fa1c8c1444c0b995e338c01085cf1816157c2b29205186247549a192a30a2e524440a4c31999e0084612865f041635fa612cc0f004130669838516981f197c6214c0b994e30646168c0b196200842e78ccf0ad20d440c783470aae15940c894ab240e4d849a18475184a303c2738c3108b6133432c8291187609cc5a84ca7804232c42e78ccf0ad2063c2ab8565032232940fa94ab18a634ac9039361268611d469184e7194e34bc22d84cd023a291269bc65918d933e66958d2319f2116c11f8afe996332bc6678c3503ea34ca62dc0230052316a013c0270046313a60acccf041e080c60a4caf999e083c6094ca58212040c6304c658c324942624c1f119f5110e1df83c10885308617d86be8f9f1f3c2f74827831e0644956478f8cbe35a2010c021199d1dbe1e383fd0f1e1dbc1e64743820e116c4fa402199ce34dc19f835104ce15a42ab856500421d0c41382431842312401e803908f6139c632807f194a36146db810713e93296121845f161227d46b68107195d31962b28557007a00e4273856908f6209c1218ca508be2c246b68cb118ca493c6564d6d899a3382652c03d19a931c604380f9015931962b48557078e100423d8afe98931d0c6094c21867e0d441338d3700421d0c6098827007a33542ab8569007a11ec01c803b0486117c46a8ca5195e041c4fa807f15fe07ac1ff8ca7195a17fca5181e491ab00ec46a807f087627d4a5480f9020e207464548d591aa00eca54881d00fa48b44fa48d5807a00e446a85f3252123562ab856509da2b6c09c8b08904f15a42ab8c0b007a00ec01c847b18d6313c1018c670be6209c6db88d508764a4246acc4918b6155c2b28c6509ce133458448279892313c62d85570aca31c427694c08e871d0c625482583220634079828d03ea314a403c103080a19fa3a1c743100e11741078db2900f15a42ab84790206090c038833f06a2099c08e89f48e8708043a1478f8aae159409c8b090a8a139a3a1c0210e860cfc1a8826726d51d0e32e8d188cff117c80145eb867e0d4413385690aae11e408b8f4b08ba27d2010c33f06a2099c6108201041e17ac0108d1126d6374a2f5cc4f26d6319a010c5570ad234dc2af8565100e0d441a394a705223084100820f041619fc23d829500420024005833f04ce040c2f58ce31b6e090c2af856513ea1d0c6818d6d1b0217548ea92a323ce4d0c28b47438486063453085c52562209441387430f961e3ca6383d08bd717ac6c585c52562117c202866d904a1f2c1e645eb8bd60ee412186150bf24d1467f8d6d0baa1714958845f0b7a208446a866d0e394d1694e92a326d6157c1f285650a3a340c65e8d1708be1404585467f8012002c1a685650092342467f85f90ba64a8c2de867f268a3414614c4831e9530861a88347294e0a442ab855f0ad215944038d370012002c1a68ceb298a53241e394bf040607fc61a8c210bf2174c95185bd0cfe4d14614848318595326a628c0b04860cfc1a882671a6e0d1ca53829519d600842b485570322063423d8c250b8a4ac422f8825104e29843a187cb0f1e0f4407594c7819209b407a80ad055e022c1be835f034a1d8c3ab8791098e0662a62cd3719d6531403f866523fe33742418cd8a98b06440c68351068e529c0758294a98313441668adca97f) (ReplayFast.packedGroup 6 0x9e3c780270bd6022c044802100de1e3c013808b011200842f580670f8a083c6478da1090a36ca3e2c78f004e17ac04580890042019c6a58c7d090a353a045c08b1aaa082467d408b841e022a013c02718251e3e3c780890042000c2e781d081130104044478f804e303c3c7865f1a311e3e100878e8f1b52ac68d8cfb03de30723a6c7c51b6516760af81848113176c12e81ce804f02246658061004e333c010878d0b3902260138cd303e6333a013c17f11aa0224951922f06a20d1c0c685cf0bf24aac0f283270cb2184c013808324220a52044c17302fe157c2b288070112173c2198c19235d022646a8807078202243a6480791aa201c8e081110041201e46a87231052020c0408191100e0082414c5cf02e6157c2b2817f0a2a0d441a3834d105123560b9817f00f6017403080630e46157c2b2851506a20d1c1a685cf105319649838299061e20a466588d5190e36b46d48d9f04f20b9c27c8b3491ab33ac2478c8d193a13dc1738651166920a66398cbf091e330a3c6c25d0f191f163e28da0904b000c01b8020900f496432080bc8e9b52a46aa8c491a3515a606481128aaf0d4419f8191017e030c020826289c300dc0424089831e0644044416b8a8e14f41f940278e9a0464010800302d60cfc1a8826700461d342b4855708f20d1c66e802700c2018c14784e11b1e201c649845d048627d2403c4851b4a349c22e8271140d13862708c7c804f0084011818d004e315c63e8d59100e117450380d913c1201e63e8351068e0a3c03784e1890a352a013cc130042000c19f835104ce1384013933318d51d360b58351067e0084133805d00ce1d323f3c00301e51d3601080030e9a363c62b474d98260084001874d0fce52e499984e08fcf356412287e68e9b304c01080030e9a346c0f787e799f64ccc2f5474d9826009c270459b8fce0f320b5c16b0b361d323b7d2270e9f45841cf474d86a20d1c0108067052201740c6811d01dd1d0e03793408e7f1edc1cd4737a546145a0b5c59b0c420c441a88347031a0084011829502d6018408b873f0e6e280c4ec82a706be0df44f5863f2942283a39bc5690abe155c2b2818d0542277406c8651192905ae2cd816b18261cdc39fcc7d1a9e121c6ae473783ea31e469d84871a5505ae1a8859b068e0a5401180210abe155c1a68565031a017c031807902fe01ec2c885150e6e173c32f9307061e05ac6b494b7140a282c25083e71b3505ae4f38a0d1456294c97e816a8e6f0184391cccf19c607dc66545eb8bd6346c1078d328bd707d40fe8d548b37196c67a44e18042000c0fa8201041e34246998c671b9e074c033806f2976323c4038da0804f304c0118021000608040139333189e343403385ea80ff1d3409e4027a66652aa011c021199e312c07c810318ea01746094021804601fc01380208327102420a8d8080471c8c0c9807f0c96008c0df882503aa13846c084850b3513860c8818f032606fc270801f199e01fc40e8c4b020e15a42ab8023104a11d422d811910ed13863918ccf09c2064c011807f103a00ec1018c77090a3412391cccf09c2064c01181bf031e06441e0801f0076080c66344e18042064c2b48557004606fc412847500fe196440e8ccf18960d440c7833f0322362c22d802f09c20f0400f803b007209846848cb3047e17343b788d515fe104c6e344e1991e12146d042898072050a03fccdd0046064c0df818f032201fc01d801f07821cfa03fcccf0046064c27082890ad2155c0df882508ea00841a8833f04c21d3c391860510521cdc3a1807f23f91c8e2b4855708ea1c8a39bcd8b0406340a391c7230e6e116c3a1807f15fe0ffc20a8da08e6f1cdc6c0474f831e064400f94af0b4e16d43248669093a1c44473428984621e34144874e8f1b00eca5942898abe15943c682890c0a20a411f8d09041a33fc8ea92a307f647f421885169053313c1018c668f1b0f94391823f090634423a7cc61047e3d2a270c351068e064c2fc802303ca0a54270873f99ba33642418cea8b3b331c0ff8cd289c310cc40441938e9e064a144c5690abe155c2b28c5f047e466a0c9c193199e00843c68ccf09c20d1c1a8828f05120cfc0c98261004616742d888c1047e02ac682890125c648ca2cecccf0512064c01188250e7e0ff4a5485690abe155c2b291ff0b3920960c78191077e00f400f473f999e13841a88289067e064c13080230ad2157c2ab856508ea52a439f84330b3b1674693473fa95215a42af85570aca47fc67c859d83d6466a270c193199e314c0f58c4e851333743a78289068e0d443a7828f0ad21cfc19f819304c233740118ccf0042155c270882508ea167422d88ff105208fc57f807f0e8523fe47f94ae904b0d1c1a8828f09c2063c0c8803d104e007c2db88250cae52da47fc23f1053121463b4825a95a23fa270c18f03220ffc2ce803d003e138432c94b7118208fc41447c587fe362a270c3fd0812101ca018d091b8e137c270823f1bae32cc16688c68e7f1cfc3a7c351032600846678347296a1d3c148473f86a2064c01085690aae0efc23a8cdd199e0d1c14782890e7e1e36a5b874f8cb252a239fc90308b616762428c8485131214623419399ba06440c792070ad2155c23a81bd004600ec00f8193199e312c0c8818f037a00ec00f920719aa155c2b2845b07fe)))) (q (q (ReplayFast.packedGroup 6 0x49e4127550f897214dc2b983d309c954368ac950d0c96511aa86c38322be45640d2950701921eac10c8294aa1753741495509aa0a01ac1475507870a317c17281a2aa0b0a5414795038bfe4aaaa80c00301d953fe33991b70d3553f69ba8502a9f70d741d049ab935626bc00f50d187164342a78c83b274543468af915921a11e1e1c480d10ca2127c22587869a6734cca788b42a9f308f419b54f786d64e8aa7ac8530e1d53ce1c58cbea9df15dca7754f1854a0a7c57d54ef8c7a1c126cdd15918bd09366cd824ca9db1c4c1d642818f020a02a75c37b06be537ea7494df0f6953a61bf83a09e0f0e247835283870245643d092830f55539e10d8246a9cb45dc1d054e3a2ee4b9a140c38901a20a02647c459191d53862b98472836315f40b381b0a9bf456478345058d6212cc29281490a09537630186bea9b71cbc42954d99b3e50aa81ec20720791bde3af86f6a947528c1844e159c5238541038e2ea9af153c27354d58ac615542735429a852380c7ad81fd1f11534e8c2839ea7d34d145514e279c4e3fdc9f48e409c4f389c0fe82091fc553463078664a99f127c7a054cd9c0604247c254cb80ba01841475389a7121d52a64c2ad05462d0aa63ce45208607bc8004e279c2e07c471343ad87220eb20cbc0a3032d53163aa94c3a2be32faa60c36d120538ae0f98e2aa97f194477554bb8d5a4eaaa5cc36d033139d673a82031c4952de3568bc0a96b38d472281f71ce9375e1b68dd69e9302647a446f7908e1bda403c80704c152ce41d915919293de67ac8edd04f23de2985c389261552bea568c23041a30daa56cc1f1a8e08446ab54ab8d5e4eaaa54c34b04c1529e38c8fcaa94b042477154a38c06019c0f254a18bea1afaa0cc36d03321d7ca0c526980ba49a2a42c4cf00fd510e4298c5ea5170e2c64a8149251550d6a1a820503f23d0aa1acdff03da37f2a14d42903f607e470654299ebe08446ff53bf87124f7a985c651261645ac38753a58132374a9c5c03704c14dde0309256a6db0a5414785ff2697018495553458d5e4d0e06793aaa683133c379530b8ca24c2a987c45d0de94c2e0688282a5fb04c49d252e186be0e828e0d1c117894ab61b086f29f271c647c952a58d4e4eaa941c2770e1149661d187b522b20dfc9c2475d85561d72928c37f063648ce357922fa8c60e7a916c64104c948666c78902a40f492c4815205814239fa8ffc37925a6240a381c63d0e0547de3208262a3cf0d7c48151c183ae2d8a8d3c7191efd466e29c84eaa2f7010c27350dd80ba01940c150d582ee06b2869d1f50a31434662f936d034540ce2a8856108f5400ea2391f703493d263978c929baf1bd46e9d1ad1925373e2a794089b8f192c3324dc598a6334a135c15504d5370602e80849b771edc1d04db7829e4faa6d9c4a307ce124a6d6c18b030a017c0424da985621eaa13bc33504ee0baa6d2c36d1b3e06626b8c53f031133860738d708f6748843d98ce09b4303341c381a49b3f46b49734d9b8efe1d6a6c9c3d3293534460d7808f1a21363e8c283a09b1715cc67f4d85a2c20e826c0c3d308ed33863138ce09aff0c6c7c94d7983ae0c6481c4d7386362a5a69dc34b067a0d4469d4d7181ca007a6b6c8e311ce16f26b4c57307a632dc2724785a44e0e1c3c24d5d8eaa457c0d24d598eae50aa6aac095011e11d26a7c2911a4e0a526a5c043088d34ee8cc903306ad34de1be8379152d34ce15282ab15a1346e1bd8d1a9a5f0df465f4d2b80ce4a8a693c0672555348e8c283a29a3f48b473f8f7101f63b7268dc379166d34660828e7e9a2f0efc1e0843c8d8716942d086c29a2306b40d7806501d9343602183e29a13111c970843c9a0b01840f04d03866a09f267fc3d308e533e61e98cf58a8a13aa673c2a522613386052849f2851334e3df839e99974b9c098868109d5330e1be81a499831d5c4814cbf819e069265ec31b073d32de2b08472996746b4a154caf844e098a656c6530caa16f2653c36129411d361b4937684670d8c11941e980de07a20c9c1930e99329624e94288cff03e433f4ca38aee5212016c02d21a11de61de87788e770ef439d44b7877a12da15cc1bb057108960dc8224993b0da4a524c95870a4e2a649c36d0335323e01a934a991b00cc987425980820962645c3c1250517be02c85ee990f0e444154c85a1aa1b1c36786cd21a523fe2ee88fe99030dc4a214c7d88724c2a40dc06f1035074e02481d298ef0e2c8af915918ed31e61c8948a98ef317c0d186a7028a145a63ad435048d31ce96994a498db15ec2a1859298d70e7c8c294a498cf4804237826098c320ec423915f22b21efc0d2944704ea44c262fc38b0e15316e2b0809909da04c40ca4c578ade163a629d15f22b2068c170870a989f202c2c24c4ba432068a03fc087005601fa624c385234d311e38991e0988715ec38b85949877161461ad2130e1530c6290917a985b112c2a64c2582ae0e541824c1d85220a5404793be98330d849d14c138c82099a607c0a3178d302e32387029207028c0cd44fb89f61e42178c65116950bbe178833105dd07a630283fb0afa07a40d64901807e4a9247fc0471e911e3e0c781910f1d235603280f290533354670840119b1064e0c98d9b08063612403c641017d1f1600990dc8f1f06f4020801e8bd717041e6408b99ce) (ReplayFast.packedGroup 6 0x473c3795657992a2e82b1dc5290a5e2ae2635c36918d53466b1d8d18acab15dc239565393ae32744f056518e620682b27c2ab054a2302b26c5331795592e54e8c9d14b9592605b801eac8f16a42db8648a63b176c98e425184a20682b22cfe901fa0404704564393ae0a9cb10564189562f1ab1fc757033558f63ab8c9cac4f43f489084111cc958662ec83da9a1b1764686552d864a58626f6d6112c4d041676f8f8501f63a0207fc10501fe3a1407b8e0881ff03ec07f8deca0b7018c01d8084a00b47bc0d141059dc639dc0828df69fd33b74a968f709fcf09440d14e2d814238b2725c37d22c538b605589e09c2b00ec6e042119c5a084472581f104123852108ce2d042207ec70a4e4b9c3207f47f24e2d9c5a392c0f682051c29392e82481ef1c9538b68028fe903f2387a70ed05b1c3a07c41048e2c9c3b38740fe8fe6a0b7407c73681ef20b558eeb1d8e8502063822b1dc107021237b268ccf711a323802b1cc5290a5e2f62b1bc1590a7e1452b06c1ed1e8928162998a04ac175834b055635895a2faab19c063023510a630684289ec709d41388f62ac631fcc2c3562f8a5e14cc51e560bac162b1c1548a02ac1b0ab4b06562d8b5a168434d46118c220f8aa72c36129ca4ab2b15c60d0dc958a6b1582ad2c5158ae4ec82a113b958a61518a6eac4f29bc14d8a5ca30f30641b091869d633ac41228ff4ac4b0df4b11c58723de0692b10ca5d05522772b0fc533153558763a781a4ac370e1c1975619863a2a32b0bc4ad09562d1ab0ac5330a5e2f22b09c3812799584615082a714b1583e1be832eac1b0a8415389eaa377189c1b591baac170a8c14d89f0a00745648af82270726400ab04c00f0006050a8c2cc9d230a53eab03c37f10324f7ab02c5b90b4e1a8213ec29b043609f2b01c315279558060e9943b2bff4a0423b55c186da1d5c8b28c930dea0264ae055fd8d22572aaf5c2b32bad57262ef869cab875724ae18b9aab931a34af540e9ab9203a42de55fb806e496aa80c0052a0157e60b981acabef001400180eaabb7074400785a5057d03a63e2801901d137ce7528df303fa3aca24ac0d109294df61b2937c9a07075c18e8d03279945aeaed93dc84ff45ac13f55f5864e0ec2af9c1492ae157c618a8389279555861b7838f2ac157be0fe9042a7eb0d949fa55ed8afa4a5aab1c3932ac5547e9b9943b2502074c9b7951eabd71a2c5c955e9838e3d5aaf3cf572bcb4dcca1d86feabc7071c7a255e186b60b4a3e0c1450f81577e1ad835d15c157761b086f4abb70d9cad54673a58219ccaa355d38262574a33cc6010cf1567e2d0959eaa331c3ca90951905d55766ad7883aabaf086c1b18336892b194424a55d586c64fd2ae9c79705a55626064958898170dcc6055207a40e32faa4fc0170022527aae8c37306ad55e61b29578aaa355440cc55cfa33e1edc19083a2ab9b04e478855cb86ca54e4aa755c9802e004407455c7802a003c07655c587b2012aae1c691180d570631082648cef19dc34e55bfa30a564aadec63f2a6e1bfaaddcb6f06be48caadcc2bd060d56de15982d0a3270dfc8c955b59d023e140838f6aab67568438655b1802a001c05f55afa2be456480155ad86b6564aad5c2b3250556a6152921986be4862abdc35f2af5569e3ab954eab4b555caa755a186da5682ad1d1ad29815686426885519a75554669559f8b46195a24ac44b093e1252a9cc1392a71567601b80beab370aec184559990761d541b28199058a4b9aacbc3912b2b0dbc1d752838d5e4a0aab3d5670f69564e1bf9576ab2318f437e558f8f6a56368ac93dea7eb1abc9fa558b8afa4a6214cd15f22b25484a2380c9053108f611e87aaab130514353864b23110a663258298a7eb0e1418b82b318be4eac3d8884f019208643d293f5051d561e342868f0b3d561609c869105a5560e2fb85bc85071a04141558186760c22abfc4b309a906c61ca81b0aafb19cca4986beaa7f0e44623467b8cf654faabdc37f2af3467c3db957786420e7aaaac36d2aa955d619e83aaaae7055c95c5571870a1adc9318c948e4f04cc09b8726a947523c0ab94a3184955962ed9564aadf0aec1ab556d84c655ae020932caad305449f55567a2be5482ab2c03b03a1492e9259520aac7457c8ac90d10696400aab0c227235621343b1900285070714168427f85060ccc13f555fa316468c9ef555da6b60992aadc62108ed5566a8985612451555e3af8847231555563ab916503320b2c97355538d4e4a62aa8c2cd25cd553e1b2813903314f5609c93d4aa9b0de41cf51ab86da1d5c8b291aaa0070e2c801554b8d1a5362aa4c68b29b1551e2d0869caa8b46849c355438eae0662aa0c7590f320b3aa9fc007057d54f62e8869caa7754ec5b7831f174954ee18a831916f554e68e282d28def0db437b8c92aa6f099c131953580824cfaa99c017001202faa98c55b08e954be0618e8ea96f1abca5b552d81fe3802a95cd9b0f6954a61c78c46aa4f0a5414880672421549600c800b0179314e1c28c530ea9548e1c581a2aa430e2c0d2551f8ae611ec2b084ecaa3b457c0a281a0a4670dfc919551ba2aa4e1aa8cc1d52a2f192c0648292aa2b14dc25c951387a647a29f4d3e9174954460e081bf05211d968388ff1048a3aaa174c76505d14576a23838b22b9527e075949ea4f3)) (q (ReplayFast.packedGroup 6 0x344465a805b1bb51ce66488c7f03ee31ea26fc81d090a32821e6cc211afa1bac37381bd09060f346ef80890bb619246378d5f08b6121464b8739187a1f346ea820d03ee35ec69e83b325ba137a3e6c65f1bcd1ce61f286e90aba158c107820b03ea37546bd8d3d253a17e4695851d198a508c6f2850113510f362418c21009a171422c8d95187a014c01483cd0f9a1ce46af810900ed365631084831afa19941a9834126ca121464b82671adf00ec613c11124b530866c38c2109063652610cc211b1a17540de86e90dd617cc2de800b03a130866a4820d041e07dc6b78c271a4a01849518c209b3302146cbc17f087930862e08d98805f00bcb6d448989121eb202dc05b1b19179637486031841016e64687c301e248dc6d185e50c0617ec69a8dd500b6494c2788d970d81368e37486bd0d7e13c417d92531a69365e16c81db8ca2076a2f0c5df0bc1362602281d09a2337743638dea8bc31ba437393590bc1179e6a281f51ad51786a6a869a809b0ff42f085e724020134367c6cf081610146c346cf985e0ffc613404d8bc20ff42f39201009a30acb6f8d828bcf179c2f0804d06a60d042ae83491afa074cb6885f90be61b3c9da82911a2203bc66d8d89185e12146064d898816337a6bec5670aaa11d404484728d9f159c2aa86cf1827074c23a46cf86a60d0460945e799ca01342f09241185e10446ce45e1809a00ec996935b0bc25b5c6d145e1a6b600ec996804d2dae36341ff8db4836f0d4c1a081cb03a2176c133404d809a17840db96ef0bce35f40bf87af0d9d179e1fe85e1036e416c1a9834103a64ed490045e1809a560c2f38d8d2b0606f42f09645182334d43b9c1f51aad179e0268423084a179c3b986c72dca36fa3b9c55d078206f42aa86eb0ace0d542f086791b85179e3748d890b825b9c6cc45c18d8e5b946cb44df9bca1b1c6f141b7837a013461385e10aba0f042aa86eb0ace0d5433c8c412b0630dc61783fd26a2107c61984df0d8e30fa026d6ef009a10540db4279983607dc60f41b7837a59146a881f71a590136b778419083a0ff42ef85db0b4217041db928f26720134036806f00c6304460d8c33187230fc60685e72dc230f430a8279036e5ba462041b7836e19bc173859f0ee6076ab77cce52b0706f42ea9582ac8b1bac37483c12c895bb63288b40add717fc37584850cae0a3460656e98dd25b9e300850b0d795b9637486e72b915b8e03480ecadc31bac1a983490bfa4d8c1478656adbf105c6ce55838dd61ba41e09582adbb1bac2b383550aba15546cc8d83078219e2b6dc45f07995b663568b3492a71ab44a954a18dd252826becd7d1b1210546d84d7d8832107c6c346cf9b321b3c6b7459b9afa166ab6bd6d7081210546c156d79b3a100c6c3459b8b3635d2b6ac59124cd5b4e2d086bcada31bac37481bd077e17842de4d7d8db21b346be459b8d9e3732257c4590b8a166c25756af86e25aba74bc2411d2d5b3e2ee9166a9eb1da4a7a56ab86fe5aaab66c52f0b095b2e3208666ad930df490f56c7819e1294b1256c58f6e1ef4390c75722ca1fcc39092e6aa9b0c6caa645cb8af60e440d641c98062172c0e4434d869a0d1c182450f8a1e4ea2b61c1ed2085494e2f892528cdb117c017866d25615b06209840721d15afe7a590cb1e470b3479156bd9e8e3d6c0f78e02ad7721348b293c09b1f363c8a956b98a421612a31c37f28c653a2b42d68528355ade2b684e4ad6b15842a984e489c35a2c27056b38ae61392b58c3710dfd5abe38a8700a2cf15b429a9166ad5b16048e792e6aab720343ab916519264f0404c955aaacf559c1d156ab86c2161461d880d102e45943df92ad0d960e7ab54c36f26355a9e1b887130e055a960e38f4aad4717dc1f956a18b12486cac953498642581a319c6332691190e32186990e0955de1ad9576ad3f14a4371569d8a521612a12d18b0d2a5092b4dc36503315a6603394bcad2f0e2c0d345078d5a141ab4ac38918754d7e0f181e10b424d7ab49c1cb039a000c2d092aaaae70c9cab9567986be59e26dbc13f1b6d31b62b68c6caa230d440458621067e099a60ed511183931d61b18c74852f0e1414b5393870a4e4a3d8c3850f614ace1db92b298e70da463953cf86fe4f3ab48c3851659391e1af8e4698c30dec6305215a42a1612729ce53082a39b2b47c369033559e61b496788a5b14b44ca85211321534e0068003018914b6293852d13714116a4b8ae4a0770d7c1bf8e47a9a6066a715ce2b208a07d47234e2b841638aa0fcce39207607e4834561b8bba0f8a066c0cd2c3546b68d69220ad1b0e2c61d568b801a000c05e56458c0a16f2a52c7550eae457c40681a50202161a686c4711a193fa68f985129bef3fa4b2294a51bed5a261af921ead0f15842a984e8ad0b58c44295683986a161a763c6271d8d5a061bf921eacff117c7425643837a590ab3ec2a12c0d59ee2a28444a95f0dfc90b54ada95e52b2b3cc36d15f959de22f898aaceb08247a256739c023dd40fe8f58ace3107487554afa95e082c1078d768e631cc4a90566f878a16e42d786bf0a3959b61af819aac8707041315621ac420ab4b2154e986c253a2b35c5db0c9159a69a88476accf051428c5665848208fc7635663895a12ac2978be4acc3051428a565f8ba60f82b2ed16129f5596e1bf94e4acb3) (q (ReplayFast.packedGroup 6 0x151439b4c4581464e02610c4cf135d304634596ac935f0efc7cb44cf88ae30846088c45099e31544d744cf988a133c1df8c5518d226ec66b8fa319aa31be2c6858b22fd31a62678c450a7e150461f884d138e16bc1e085b9077e1af435692230906439a62ac6ed0b4e16e4261869b077e1a2c7cf4c45899e147c6228c3f247131162678c45101a31a2622c4cf077e1d5c8b28c93278202643108477274231ba610c457099e311462a8c21135e31a4406916527820efc3ab8c930132188423b8c6f8a8a2692634c51f0b0930862678541189a26924d7c9bb135e15cc6104c5588ae31044068c11099e147c2c28c549823151c267c3c1077e10fc2678083182131661bf839e982316e437685a712521a6c62683bf1822316443b868b188a3e7a62cc929182216e437685a70d360db41df868b274621143978c93020e4204265909e9823002c00c8c4d017e0efc43d89a50146311474144cf877e0f04267843f0dda169c00e8013001616e400c8c55137630444d58c450106221449f80bf01461a3434e8ebe98ab569449f4c4d8ade3082613c45d1f39133e1df84cf101a1d5c8b28737187e324c97393c10132188423b868b134926e629489b8899f16141df83c1087e309c2978083099d30fe1b6875722ca4c3c6494c2798220f041df843f094a127404188768e6f1d5c8b28ccb2971133e252887a88af1cdc4cd8457187e264461384cf101a161c608849d131530f661e84e4988b116c22c8dd6984f115c1df8f99188a20343ab9165184e324c9e085732ced311639b8585133530fe39b899b08ae0efc61f8f99247231063ab9165297213449734c3f8e6e14bc4cd473788ae24a44c8868b08ae24a44c886ed0b4e16e41df92e7108a1cbca5c869b0e6e3f1a494c3bf078a15b44948c3d89ce30ce34081311b4924a61df83c52d6d115e22b8929132213c437685af0b4e16e434d86bd0d161ab47ee49298a8624a2613c3bf078a1d5c8b294b925ce04c434084ec9253147c4cd8585101a4594973868d1251115e28f8c271316265429e899b0b0a20343ab91652972324c97393c108ae1e4426485391321309e1df8c210ade266caad858498430f0c1df863708ea188460dc0991bad132e26584cd1b4930461e183bf078a15cc27294e108ea1a0431080990ded133e8b28757077e4b9ca5c86810262133c275899083f338ac0fc4c0d8842103c87043d189a20f424d4c0371a951f3e7628f4b047e423a17bc2f725b11f3625c94d727a11dce02787ce8bbf15ec2c9402f8b8a00ba27cc5df1f863ed42048fa689eb13d479484f91f6113d627b84f51e611ce639b8f0b09963c4239bc4cf099a3e7a33cc4e727e213a2302c6050cf246cc7c44679a36208343688f7c8c0b3f0c7b9820d1f0d081e7db82071f09178690080b903a5177e2ef8fb7081a3e922efc41f080e3ea22e0c56d0b21137e26f8f75040e3daa26fc20303fe3e221e7c035079d0f362b896ae86ab1804401404da6b601320fdc3551a3a07ec6a3435583ee083469042798906357a02dc55d0aaa5b52026c7392b0633940de873900b659142ef84ef2b060134038820f1ac652b417d924280b7013439c9583182207f41078d1c809b0f346be805b06a60d04026958318564d941aa826709be36ac6b7827889bf19746d7435580b6560c32f8dae809b013439c4279890e3222026c1bd0c0a1dcc0268c390bb6591413c404d80b606f42e0804d078235f437481bd0bc20d5436986cd1bc237a426f860128450d561e086eb0ace0d542ae8555037a37246e585db0d8e19e46e6404d879a35f40268349069e10c43d787370f9a05d4277845b19762ea466682e719e51f36674808918991dce30283c1079a35f402686eb06a61ba41a481bd1ba2363461b80890bb631a4b2285bd1aae116c69a85fd020e37541488273168e020c50346058ee6339466b8349069e1f3427786050e6f1ebc0ba817f061118163e68605037a59142ef8cee8c0b1f34031860507f61cdc3698d53041a35d239bc55d0ac6475439b47cd879a116431083c11afa013437586e9037a19942fe85bd0bbe1f346a089a90da634c24d4cd410aaa158c218817b195213b497c47cd83ee07ec6b18d470da605fc6a947738ee60f0437586e9037a30dc61e85fd0b7a177c61f86c70da63104b748c328ee718846e3473980b6336a2f3c1f7199917066c885db0b825b721e6c05b1b3a560c6da96e50799137e37586e72cd50f366df86c70da6370cb748db080b7337c6be86eb0dd206f41e6805b0baa17cc2de800b266619640058353068219741338485194220742f38c27188906de32d8cf680b7016c1e683e5036e355c63484851922207469a81f503e630dc6bb81111b2e38520dbc3cd00b606dc242873918fe083c1068c0d19064b741d98c9f0d8e326a0dbc3e5103a06dc02087731a3a083c1068c1b09be34823b9c04107ca07f40fb81fb183e351c26fc05d022236620dbcc5903ee315202dc3cd1842016c0db8485009a1ba46ad8d5718fe1714017881d0f86347491b81fd24a6307c27883b325aa49120dbc05b1842121404c83cd009a137c10781f7199a5bac01d81b689bf1ba46e88c910b8a00bc40e87c31a6a48dc92984f10d5a4b546ed405b879a196c2ed83cd09be351402d81fd0ee5016e6a28d6b03ee30dc02681f703e635dc1d98d891bb2) (ReplayFast.packedGroup 6 0x345e04c8118917f196432d813b0c960f041df8c3d117e0e2c90a851f2d82345c4d04e89995e511c22b884d11d61d5cb474d7588b611647444c7f9aea31fa468c8d1193a25ba767c17d09d926d61df8ec51369393e064811499bb0dbc66e8e4e8e6f1cdc4d04ec59f2e59fc7dc4ebfac7e20324a9c6af12a53ab602682629c9f32a40f392e89c6751f464e4e1d86d2090c0cd4cc19982203242fc04d06a60d04131452da42e161c195838b101a217c66088ac88873874221852c9c570d7cb644e03aa9e250a6f4cde912f137ae22b891a9bd30f9c4b44de788ae22326f2c2a729f5378e90d839e9bbf58f44064ddd81563a3a6edc49d0b0d3756041811a9ba316046e5d19f1019261e22b89869b9340dc85681eb20cd3666252888c9a2315cc2764caf88ae22fa650c49d12dd312e04c968e985b0f042be8159292a59ba4eac69122f9266e1b993ba930306643ab87b718b124fe0e382a71fe104ee2bb8d1080a7014c09d898106be06643ab87b7064a316226bd54f27ce135a3c2c21b01b21e12473c3231e8d216639c8f0e827730b41e083bf027605e40be8c55087e266a09dc8e710b224fc02985af0b4e004c00581d103ca04ec4dd8f1f1e3207ac78b49bb8b4e16e434e86a112b715d448ac7130c7e513a473cc2d10b2239a09dc3bf078a1a04346869113aa04ec4dd48e78b4e002c0e788e7122a24fc2d7801303ca071c14d8fe303ae0c9c4ad4c2d985a50bc4ea4c2d927e216448a89c7a31622e6267883a90b3216449f805311722754346918b10821e649e9944511cd22e642c93ac910b18fc65748598b4e002c0e8893f06ca014c38989d50d1a462c42088450f321cbca22819d11ce026491e45eba2ee52c21dac37f1b910b9e17390be827715d42764053910a32844c08d990a3e04c409d8dd1030205146e5899b0a7e15144e389bb0966014c18d895b02ae22e41be86ad1895014e6cc8ca11302221409d8dd11b96266c29f89c70a8a26ec25980f510b20f041da83bf1f023e0c701803300a601dc39a91d706be04d438f8dd51f1217ac616809f263137567c283c11f060efc7c084af09063e2c32c8f8c9b9737441e083bf1b960c8449f4dd18b5e169c041899b0c2618341928f88827704ec49f417783ea3df209dcd9902fe05dc44280f50b4e0f04009800b0b7237441fe854513761a84348813b1c1e3ebc79781d10ee63d4c7ee81ef25463d926e8c17f0b5e169c1e083bf1336184c6e6c60d1f363ea42028e0c910b366465088851b9a24fc0bf89810b4e16e41568dd10a8a26ec35086911ef537462d785a71336184c03a860d1c19373649f8ca1130236641e083211f0604e44dd85450a72266c1f389c69b97380c7c084051f0537261ad958f2b2536be15983172be532866d78ca09b8f1ab46dad1a118bd36c67fe8feb03ea38826d7cd990b5e169c009800b0b720dc4389952926ce24544ad91f10762074435f817f03ae1abc8208fed040238ca6d5c3612801368e1b39183231536762be96369b3304c42d385b9077e24fc09c89bb1b2f13ac6c6869c9b2b020c0c54d8d877e0f146c4c57509cd35d63458d749afb1274a3b46ff86e618fc37f4d7b871248526bbc457138135d634689309adf05146b6c6a70a3135aea1a96bc9aa712ac2c34d4b871a5652698d2130b0134461e183bf28e524369ef870d0ca2243231bcd110b2e1c5c32f87110c6e115c4c389b506fe0c946358e4711d602646984d45864a59f269ec457117e27343568fbf1fb6121c9d54d318b4e002c0e88264993f15c437383c3078a327a695c57119b1327e0c68c9e9a23165c3888d171a21348678391a31831344662a8cd988ae268266ac2b327a9332e27a8f2a998b0accaf94cbb8af2145265ad0891fe609147564ca9871e48fa650c45713a9163e2b885790b1d327e2bd856a99370e5ca454c83848a320a64bc96f079225ca648c1f320a9322611f8ece9907117c46c4c7f93821a444a14c7b87ce5bb2637c0a311b131a67cc8fa7080a382a626c397035d30862bd89af91521214241915c8c6f15bc31b482987820efc4d78c4d184220a466c83ff099531361e08cdb080631346724c2198420f0c1e28c550b1616342b54c558782313427c4c21935e0f047d98c210802132c7e549af935e0f041df8cd71f463e5466a840718de3e6222bc3bf187a3e5c22b8c3d189a31542018fb698ab30f41e08fa4989b0ff4620c5af0b4e184a61ec45707fa16bc2d3861307820efc61e8f9508123e6a61ec3ff082a3ea2610c3c1077e3e8c1ff8fb2935726ac72784071ca126ae20984011cb526968d68c9c925306e40dd8336899f4564783445792521cdc22b89bb1842133c37694191376169c2dc84d10d363ef2263c4c70f59115e26784570997337466f8c6f1f81115e22b84cb10f70f041df8c408997132c0058019189a02fc49484cf134a21ec0518e84899716e437689290b4e1a6c61084cb0d163f1a494c4571356150449449ab8e6e0074009800b003230f42a785731356308462a884d0e6e16d42d785a70b724e1c4ad8f07122a31a441d884522e61cbc45c8c9d200635b261ec4570a8a30f2634d18b127d30f61df83c518793106041843e8e6f133c2c38c410e6e0efcaad4c41984231044068c558eae4594649845f2781310626785868e6f133c2c38c2108ae0efc4068c41134a))))) (q (q (q (ReplayFast.packedGroup 6 0x25bc438805292df002c31b8547105225a2438c9c1001621c42d785b912de31044528c2d12f21af43568fbe988327044b785871882202a4b7c00b095604ec4b74c41a2be53ca4e0c00b130d23667dd88d91f49234640b87bf101a1d5c405915909f647ac2d785b90d7a002c09d88d1052a506c1a58953061226ee188886691d7457c8ac91511ade506a3f2c3970fc922362be8c3c90d7161440b87bf10cf0d7c62c444386da06720b7c0c9138103a6195819a803b0e3c8dc400b803a16bc2d38013001616e4475816f10d6310435f91f101d231e44a989bb03a2110c4338deb05463df2433c88d0d1a219a2dac52f292d03a60b785af0b6a21ac2dc85a701d2004c62091f111d613ec6f38deb05463de2620d6a9003921ae00e836f09f616bc009838f23724c6c955416f803a0dbc27d85af263605bc1c782271a9d05be43580530b5e16e400e836f26361afc47585a70026002c1df83c523e231041c88c790756254c0e889bb02de153c2218c7f18df3b3c2724443a0ca40d40f590aa82df16bc2d383bf035a57e486a816f10f613ac309844298830074475836f26363104009801901e613ec77586511bd5310600985af23e2032427d8deb13833d8c7bc49b99a624e1a475c01d09f618fc3898666903f3564406452d903e14b40ff820303d64122296c52d03da40f243bc5a70b720efc6cb48638a5e26e22e3c52929050f0e8c58529277109464a98c3a803b16bc2d383c1003a004c00585b9077e00642e388770786020c21f851f0a7e1514b53869b0d7a046c064825113824b94ab9895318fe13ec1e091332292120c88d425190d6014c00e800b0286218c19382510301218e4a993ab195d0f0e4358053077e171ca9284770c420f0c43b92292d4e218c2e396a708ae23aa4e0c39109f616bc0718295260a0a4c19e920d0755218e6bb852f2906218a46cc48f1dc521de27d887718821992128c14504a232ba43bc87710d6014c25088d89317560498d48d98c4221dc62a851f10d6014c2e396a711b202644c593b92781262e28f88eb06d23afc2c048d990ee315428f886b00a6171cb5383c3077e11d42b98581101a1d5c8b293c11c062702431c8631c32223243bc5c72d4e33622e3c5c70b5e169c3098eac8cdb091411f90928b8f171c756800b003203144c5887a8b8f171c389800b11b2169c0e78f4b001600640628ecd212e08fc324cc6f10c5171e0058019018a23641fe88771d5a10ec9b28f4b0cda16d42d386491906171a336c5af0b4e0f042dc83bf02e60c9c0bc86bf0d3a13ac28c8c7f12a644ca2e3c4fb077e431c75c906b219242c42e3866c990716d42d38649077e3b840ff8eaf190641ea770c1ff212521de46c8877001600640628d189d8f17143364c4d850e0bda4c5c43b023923664358053189a2364756843b13160472756c4fb0b6a169c33486650e26192246cc86b00a6002c00c88d906e2313438980c50232004c00c9391075e0e4407948d98b6a169c32483bf078210fc21e936510d6014c27d8c4d1e163ab424e88d91d8e120c842824120293b1e84e824120453ab627d83c1227e120c8854e2f8712194406887e29c330dac69ec7290de909e613c8d4c9a5701347a582411aa121ae38b886a936b0d4c756486b8c6e004c00c886b136a4f4cacb80f3076205fc08d49b5936a15c42d384fb0ade16d4695486b936a15bc00c800b017e15c469e85af002616e400c836f27a60ebc076838d1a3e1afc43586af198134f627d85b50b4e34ae3248666936b16542bc89b528a216bc2dc86bd12a63f8266ec3271059330627d83c1226e452c241911e890b121427d83c11f4a3b842438fac9843033ca5d448589f6308424284831dd5308677184fb091e3eea4dac4fb0b5e16e42ca85790af61af469e4947a346488245fc20103d6080c71744fb89f6014c31b84cb09f6014c31b8547117e1c444148cd8917f13ec02988bf0c6e151c2ca83c1105230847d948bf8c6e151c4148d2a915b3f947f881f51c3114b681c81f120dd13ee32588ad295e192c45f88ad09f614b44a3896f242e161c1958cc0928f52bc43848778032002c05f888d10ee16d42d388630c9202ac763452d8b6a16bc32b852d072213ec45688bf0b6a169ca9489470cb6565432449478032002c05f8457136914b627d88ad117e192c29644fb8c9622b445f8947295e13ec2da85af0016006490b838b195e195c66f80e30232046c66e80c4928f22b43258947295e13ea4a3c713115a3f0227dc8bf115a192c90b858707160e244a384fb114a23f407181b0992f325c4b44e89864e4ba24c5c00b00320312456c8bf0b6a16bc74488ad0cae262c787c0e31ba922b645f88ad13171274250898a915b3a2445f864b1e1622b41c59214915b12744564f0b8a3e21ea744c8bf189b129424e8876928f0dfc1c2894689f7192c405880d22b2477c386870706fe25bc4bc844b09f612424b1d001205e07dc7f7491b8552071c74848bf827622fc32583c3077e115c90b858706560e2c1c2880d195e258c3ab819b013211d42a79172917f0f0c1df813b117e11cc23b891b266e31326ccc0c922b9313648d80990a9e192c2da85af1d12195c61ec0e31899246e22b8d98917f1964320813b117e30f432588eb06d20f041df84a1134210f428f858529064854406888d07121d5c48d819b01c6) (ReplayFast.packedGroup 6 0xf3e0e9931d08ed0e961558d2328550b6e2e684cd079d0ae603483f48217042c1d2819a8247048c16d82b90ea2053249bc47703a63d2a498c83b108a457c39781a500ff52e403f8c92923f15bc2ca490d82a2056c3c7461ba00a160a049c61b0126114a005c00b22d109ae005826a91fb002c67048f1801634ea468c00b1839232600594229167002c65648a9801647b2316c00b0c592296005949c8c5f002c317487b8016502a410c00b24a9204e00592248b7b002c2de401f8016007a404c417191d166e03192e283f726ac20d8c0c80b730ec2c2832b2cb100d601a805b03f633dc01a859b00b60d041a488090756499c2a1887a901347d466d840919bd1f2e01e83dc8e3b495c18481e08b371c7402d80350f961ba42ae85631026166a3e5d1f50e3b00d40fd805a8dd70fdc28a434f8d3e49bc273427995ba02ac5c4405b806a016c13c804d1a8e33f41028c1e84f3013413c8c2303fe305a13cc04d0402082c680405b99ee00d4672805b02ea1baa02dccf7006a0d241a083ab00b60d243738cf7006a0d041d5871904f2174c01e854307c109e667b92c9069e17d42fc8278869f33dc01a834906820eac96486e70dd21c641a7871d061214f435e471da9424d2c13cc3530cba197c026834104c622a445988c904f11bae1a483410756016a367c5f9269517960268cfc806b00d466841b5840607ac69a40c19a5636e201ac03519ca080c0268cc8806b002c67b804d0dd60d4c2b386e90682155445281bf0bf217942de865f252216fc2e9865d04c611cc4688035036a335c674804d1992090457f820108b2117c61780c118c506d62aa856708e606d46c38d910d9e03043e5845d18b91b3e36791f51b0506d600585550ace11cc37486eb037e16f42df85e5101236e46df8dc30cde36f40268f4b036a0edc30a85e90e3a20849588c6304020304617480987fe105c4788c391012369a478c4590f9647d461547cb809a15542b18179018213b43e58241048631423e5c6e716122c3c65c8ada806b01346a88cfd1abe356c6a48d631ace06d401a861508b20edc2f4866f0fda1f2c64783d1082e32ac0bc8c1e91a333dc452865d23ea234413cc2791aa1234645285f919ee0d4c32e8349052a078ca5e8061009a0d0432f826302364c6cb0548c98aaa159c239834f06920c3c0f58d2d1a8634e4692824108b21abc57448b3809a30a468948a99a52013468381eb1a9922960268cc9199a07ac668487b8dce1a7c6778877a8ba4ef45c34871894a161a431c37d06be066c3ab94a51b75092e0e3824a8f1f002c05896488e6f002c2ed8c64890b002c3c78020878b2f545c683b517fd0f06b3983c11c1a07d47af43c1841e07dc6ff413baa9e298a029c31f054e0e8a009c32d073d002e1e28053001604ec1e08013090a1cdc28f8c55115214bc47589910eaa21dc09891528e6f1cdc09d837f078a30ec02947378d4e1cdc3578863123d1cde39b887110f6226e783915b244d21ee43188f090e312141e0815f0a3214e439b813b06fe0f14029886312625b34405881720061efc6f288c890c70f14029813b10530c844354737802604ec1e28053001622a4250889b0b5f0d6cb504485801604ec24288b3076a226a242c13b078a014c242941b10a61fcc2d78585078a14a402945af878a014c09d801306fe26542998c3a890b1ab41e280530276004c4ca85332d5627344a9837f0b0a583c7f3880b019205148ac890d0726234200cc3112ac5004e09d837f078a014c41480131e1630ec2d7960f01921212009c0190026002c39b48298016004c00c88fd0e6f03ac2424637864a16e615683a28b5f002c35688b28a03454c43384fb82624c82265c5011f4d115e15594fa878b16bc2dc86370a7a1af44b7800b09f60f0441484cb1152265435693ab135e121c88c400b80160f1402985430c6d0f1609d845706be0f142c288170f7e1cdcac989428e6f04ec1e2800b0b0a20343ab915302620d7c6c685450a721cdc4ca893709425a8239bc13b078a19262c285a79016123e8ac941c878b147c62a800b031a04ec1af84570a520f1437385751b1a45fc098857d126e56fc8a943c587820f144e68d9d0e6d09461af954c8017123c0298c2d001609441ca917302ae153c029825102760dfc4318585102e1efc4068757101616bc2dc86bd06be21ac8a9819b07420c440988309030a0604158833b2c0a152404187ab0e0a08d431e863f0c91002e2478053185a04ec00585a70b720dfc43187190d3630ec7ef86cb10d5094609d837f10c60942247c96f08ae327c41489a0877f0f9c882413b877e21c443d800b07820f141df848f1b3a25e44b780530b5e16e428f85450d7a25cc35684891942330409d8718891f002c45283bf10e2123c405915918be21ec29f86ad12f1123e1df8871091e23f629f887a891f0efc4b7800b12f25a7402943bf801625a462a851f077e014c29e854312f225cc35684b3091e229462f884f239637a4281448f801625a462a83bf00a614f44bc86ad0b5e16e435e887109f60f049bd88fd1bd2194488c43bf801625a462a85af078216e41df853912f21af43568de9094244121dfc57f001625a462a85490a3e0f041df8c2d114a261c1c5832f242a04ec64b848f1f292706071948e92df151c31b44898966160440591590fee1c1c244850290e3)) (q (ReplayFast.packedGroup 6 0x2474479829b038e3ff2463c5a90b761554376869d00420e342d886bf01820e3c0de88c7118223bc0e386af2069231e2d485bb0dda1a740df81d70d5e41922b3c6af062e0accaeb87a3279915560608021071e0e341bb8555118223bc47983630566071c18a82d10f2a45649c288f28aab00841c688c7123a15542b348c78b7600841c685b10d7e0ddcb0188c70d5e0a6c7be4567837a232c2b1c1c7053640022aac021071a0ddcb01871312bd030634080210672155406088c70d2223742ba87130e0103062aa80210d020f341c7838d06ee0ce42b187130e0215d4060891d125e1abc2978c3a81830d8c3488905018225322b1c957122211c449d455580420e3c1c68c550aaa158c310838d18de5aec9c34563871a0e3c2b18567124a15544958cb90bce31be346891c925716dc2d887170cae199a474c68d112d179e29994968ac731942b985628acf3194340856307a633fc2a296b48ac716ec2d886bf0aaa158c3138fd70d1a1abc48e45638d1a24aa2aac94112be245c238c3630183086c3d840218b5216ec01086e70aaa0d042b3869d0bce23a41d78035190632646328cc108e233fc4d8849d018111c601086e70b5216ec34e85e706820ebc64c8c65006a0eac2b385550ac6591c914847118dd330601085a90b761b9c34e85e706820ebc64c868d06d6319401a85670aaa158c0de8cc1198e333c6874cc1ac8e33049144cc78d1a1b9c63280350ace15546638ccf8c4e33fc4954cc7837e356c0f58d38998306fc0e086212c8e196c37a8471052220ec27288ef22b214dc9df8932993306f468a8d630482378432f82031bb1320e2d485bb0dce1a740de893b1972071c68a48e980420d0438b83ae8bcf06f42d485bb00421b9c34e8c551a2a358c0df81eb1a810ea6357895e836b06fc0de81b51aae33f40f88d1c836b06fc0de85e7036a342a010c009038200440e1801707520dc41ab80212d4e0312461c58523a25a3a1d4cc8311d232640bc83a91186335c2d885a9037e16ec0de817f0d3a330463284eb256a48d2660c5a90b761a7431085b1001206f400b8ce9017a020c309866a9933230c66b81c103860d5c0de8cc70482333a461c8e9190616a40df8009038200442dd81c319de0d5c0108cc10d3a044414788c318aa358469f8271193133be2d485bb07521a7462a81bf037a3722474ccef118e23a468081bf037a14b2680c1bf0382070c1d8865d23160a4441d88c122b20e249c3870b28de232a677cc8319ae06fc0e085bb037a14b41d8953d0cba0a446778941122e071c14d83231fe133be67788ef05363142677c1bd037e14b42d885a90c26002400b8083017a1a34674cce9048a090c7fe4ce99d3e090475a4c8399ae320c67485a9037e16ec0de869d18d133a60df81bd18aa531c1208e2503ea3fba641c1c10386320c1ab81bd037e1e32641c3a9037a06fc6b54c6599061a346324c699b6231a481f81ef1c8522fe45f8e2699cb038c1474963837e06f44b14ce1a05607dc7f54cdfa00e41c411f8eba99b722b466cce3703de40e266bc1bf038206f491a8cd7118e33647a88f450cb20a6c14888ee99b3231c0de81bf246a00240e0801b19b207ac11f829b1ec239f4477865911a133660de81bf246a3ddc32f8f7e99af06f40df92350b5207042dd869d19a21a3462a81c71ea23d1432c829b0522245a668c1bf037a33267b28f7b03d63d4a075c0eb1a3d33060048011002e02f401040278382070c1b79643004e0d5a65cc93b0d1a2742657c64706e6590a634c20103d638c2403c36f001207040de8017100e590a0fdc1fb18d132b62b793c299570514ab84ca18eae4594aaa95511e8d20ce0df81c31065327ea0d95c1109931762b88c570c7a502239fc3370e7d26761208e7e924b2494346899c98ab231c34688e8984b309407a8c55193e0c4462e4c9f994232aa62acc9f0552314662a8c50995706fc0de8e7b1cfa07b47404c9f81ea0b6464f4ca18012005c05e4c9f8552318a64bcc8f1ea208fc7bb4c8f848a090c7a24c8392821a444de4c7f86720c12632c68b125d309661280f505b231741548c6318a1317607a81bf05b2314463182ad18ba55cc4674c63837e3d640de8f45037e48d4004801103de38040b9817f010a4c9c9918f271ee60ff40bc8f6f1eda015c27b8f090b9a4aca62ec0f5055a0a8c46788c1071e527a628c1bf037a3d1c7ad81eb1ed530960df81c30622309407a8011037a026400b8c5101ea00440df801703da3d7407d80eb1db531560df81bd2c1a3d62628cf4b01d63bc2620c5f7259930e63578a2a982314bc6084c2f893a2782616d67b07c526d60268353136a098432d88d0801b003400180be98570e44a264c2982920c5c358838322e91d3e3a781a28357003400181aa9847028c7234c1d86f60a748c24c1786fa0a946c28da089af135c3aa4633845e18ca606c39701c606a24e6c5310792136a4d7d161244d26ae1ad934893430a7441e49958d2221220d5c57b04d6037c0d549918ba247724c3d4f323de21c24c0d3df12f34554433497388fe120c3c8884d0e0d25be1b093f907411d761af875c8e531ca48c54737844e47ac14791970e6e09824b4c35f1301254e325926492871d5c8b2917889af457c91344cd86fe30ea12dc13909ad095612a825b06ad00fe040807b003d002e047803f0015) (q (ReplayFast.packedGroup 6 0x3d9a4eacfb109063f6a4e8cf7d256e080470849c983d63df24d8c03d136126f62418fdb0cba3f824ddc4831f7d26c6031842d010926562ad855924524bf4a8948318d1a20c48c549818ba2173c37e497d864e1b024bac11f05c205324b5c0af10f622a4ab44941831e21eca88492f86fe56ca42dc85b2961245e1328911a6b611da103c2071e951cde1c98227051e077437383730e6e21ec0c7956e8e6f0dcc3738393044e5444905873692130d7c90e48f386be16da336c66d1d5d0956026825491e31c4462e48d7827227521e8c03307a1190e1b7901c88d715dc32142cd8ba249c20e4c2cd03910d4e1a28352812711ac04948c18702340a45dc3652aa1227618d925884ef0e0413b4893871245b21a9c35311e1223e1c68c46911314cc2d7485baac61ed23edd41310151af61be84568b6f378c2c243a985760544935427386e6191c9d941c38e2e565a0e0c3730b6d06de05c922c8037223c0db801b06de590c31f81c3122e201c4a08365038206f41b782610132066c3aa875b22b21f6c0e081bd06de098405c89b10132590c3108ca513a21c5c13988f306ee0e341d48708838707040de836f04c20264b2186211bad006e0db888f037a070cb21826506e6026400d86bd1112260a35ec01b01320a8435e48338642391a35ec889122d070e0db888f1066070c19c81c1037a098404c86210c7e375c15089168387188404581c1038606f442b86bd0542245c48895c1101a006c2f5969d1126522c48448578dce5742419c621111e20cc04c863f10ad09ce310808b233206fc6668cf704e6196c4c048579bae260a419c88f038206f4130888f06e6260c49185a90b761a743468cd0836f223c41981b710ae06f443680111306216c132809912462226aab8c9290b721b40e081bd0c4219044b5885b2a66098242dc01113060d64ad186f4836f223c0df801d132a06dc42f485791ba228442b8983037e06f4ae0884d0ec624aa42bc1bd017d20ce44781bf038206f41568833017e22241b0837f1182216c1cb82910c961c3442a87bf11ae0e7a419c35f037a237446080bf11760dfcae0884d0f6e506c42b839f0d4e22741888832918306fc0de893b12c60ce418881f303fe590c296865f1fdd223e01088cf125e0a8443088c10042233c46e835f111e06fc1928963998e52c249dc1bf03820a44147864b1b3109d6a908275288d23ce0df8f6904e63dfa474c54724b905be0b7897491c706fc4b188e3208607c485448e383d6080c83148d783fe07cc7a148cb837e06f445681eb040238a2013c0270041221618982b32bc116de31f964284d30d7c1be8e2b074203ec8b140eb86be5a02008c0eb11d200440de80bf04d203d40048017017a16dc2528e848b6f3094465941710e109a607a8009002e02f44be88e30556481205fc3731109004607a8009002e02fc47480eb04d2309400885b701a223e4479964f06f224ea2dbc0d11221004613480f50022005c2db88d701da39da2dbc26901ea16dc2d88011037a005c31e80ed1dd23b6473b82450cae52fc4604269838206f41b9863f04d126561c7802692eb3b6c77582731db925161af8d8e92770d7c252921e91970284465493386ca240a498c1bf037a3a4475281ed1d5524be15682a9119d24761928c6a920b06fc0e186a70d5e1ab44a2897502be0e4c187489782722652075c711112e15c407a8011002e16542bd80ea91d3225c0e081bd06e20984010489781ea002400b80bf817a32bc05f46938ae2497200dc01b124506d6b21865f03691a1e34986870b3d215e1b68cbc8d47149c2c2401b803624740d9d51b04a1006e0df81c300360e540ab830f0d4e4b5c35187b522b2506a00dc01b09861af449d8941112e241435e893b0036130c4a0889711d20df442b835f03661d3c62a8e471b1e49fcab3811f00aa5212482c6cb0dae133244bc85706be06cc6d292ad10762114423915f0fe61efcb4e954d12662474351889706fa06948a88055023e24c2351c1bf03860e540b389bb0609006e35e801b12762504497852f2d55006e00d8009028631942d485bb0d465734190835f137a0dfc4ab48ef8d0223ba35ec6bd06fe24144e4832518ab0d7c0de839f12ae329c72387b70486570462a49c992820c841bf853d0af20d7c4e4839e920b0dfc29e857906be24144a08321073627263da87b70eae553c4de856d0972497463b88ba920b0dfc2d485bb0d3a0d7c1d094e50f6e31943ab890491af028405188d6930307040e18ceb19da0d5a4a7c4b304b51af64a7837f0b7616c435e81bf03862604188832106160c1c0a28395112e24cc9ef915b2a4526061bf8c9f1302272264fc37f06be257c4ab868d1265257e1bf8980929f16ec2d886bd06fe253c43387b522b2335a4a7c37f037a0c6c4af894f0d5a4f7ca318c9f109a232c3ab8f55047e324a674c56d0a86497266bd3df270e253a667c56f24b9331e3da915f22b224aa660c1eb0406418265cc2a72c0d17ae1b083210bd6462a64cd1cf2d39320e29d859698df17042b69382933b323c4ce8e7a92af538c1cf494d86be2492495d5212a2e511a492c39f1c8e1ed404c915f0ad20692482d4b911df04c48b348dd837e07041cb8ce4918f02840ca4555a8f211e2060c1bf037a4004b619076804300841c7838d0b5216ec0de80c10aaa1bb434e88c71196) (ReplayFast.packedGroup 6 0x31dc3aa87b50332219c09883110315135640988a5139615e435288a50a8e1354459898489ab22944df837d0a8e0edc1de83b907763e9c7cc854d0fd210b43b587f103464fdc26a48a59026151c452887b11520df41b083bd077615343b587bf0ebe068c65f94b12972051443c83110262020c0c348a9902622a2464c44f017922a61de83bb0f2621148c592eb126922962a388a5115222ce38b859691534bac4bb48a59142200c38b89709143151c2cb487b876e0ef4345923b183121b61b092ad0d9652c233fc3bd07720eec3c8867e90270ef41dc86ad100f140c8e5884f2821200e1db83bd07761a2c9ca87e88cff1fe433f478f8afa4f4239fc37f04360d7439f4787844e0cec15d8263232e01040084737ac6a300a13ad15f22b209d2399cd5323a224ca13dc38103ae0a8c13d46d387760ef43c8467f8d5a140a336c5731b4a4b9c09888451e924bd2317c069102918b6b32866c8bdb19fc36945bd86fe0d84b55839f0da21b5c9cf941a8b77055ca47818101b6037c05e45b18712129432892168b5319048e3443b86ba5a021f6c21b053e1e1a1aac84d10a61d5c3b4819b06834dc4a9042db845a025a004c0090e6d09ae004896a84b300244a0400b8012002a0d5c009035500fe004803e83b7002448641c180121e3a0dfc00906a906f6004826a836b002447e40f180122322060c009116502f600488a880a30024316402780122292012c0090c5d0086004887a803f0024401401b8012204a00bc0090b79004600f80098012238c0128c50801306fc0de80250a5a030400880090042197cb21401186720d040138009924600240df81bd004a14b42d885a90c26020c1918258801300940048011100e21b2008c0250012201c0088983004a0024118801b037e06f429685bb124654f44dd832307da4022004c009002e008446780bd10da0aa40508930804b014401288e300360a6c47c82a9046210ec46e88a105b60ca2028c0c100420dbc0da8050804b16a42dd80250d3a232c4c189bb19a101de7fe903f03e24292028c0c1074e009a012c01111960304389886d120a06f449d88cb01821c4c49181c1119e071c78a81bf1fc60ca416c80110b6216a47138e170cba184c02880251ff60ff403b85ed0e6603c40ed493b82f224ea4e8cd8b0ac2544a465c8cb127706fc0de8f451eb207bc70048cb87320ca416c890518c51e1632887848183232c06049058b6216a40df81bd0106184c91a48e3854e006a430c5772b211f0e1008e348be307d4712443b804221b4153886081830304010823100363dfa060c1bf037a030421d85f103e607fc7f745f1837e06f480681eb209910ee18880c10036238c15382a90536181c4c1886d11f22374450890518be213c39589bb0db90b6e1c9893a8183030416d81bf037a05e4a6343ed837e40fc0f6907285b73c840df81bd298e03044719043200216c42d48613256a0ff421d84332106428c84682db0be21f0c91b83ed02e63cfa4e4c533094237424dec38922dd26ee34689229197070400481bd002e3dfc7ab801b047e09047478fd90c7a0312456c6b1005920262a185c08f8f15ec93e4741899e1ed2090c1210ef11cd64d791308da735d4741467f9d8a35d4613461980ea0f9c70d45cd8d5e00b2247c6ad0059116e60c848f107510c69cf9410885f0c846d543cb897214d428b4287872e215a12cc1bf037a22b44658cd8808b074c02284ea841713bc7f441e78cd2186433541778a764a1a017c11f00aa1c6a016c02d1fa227247d0802f082a3efa02cc04124b500be02c802f1c2101660168c651fa100be0168fd1197a00bcab28fd6805f00b47e889c91f423df410781f7040608347088f671eaa3e440178e8d0cfe3b1c777881d1fb500be1d98fdd005e00b47e88cf119e609640f38fdb13763ec421886d2805f3df40178e11005a3092017c02d1fa232f4017802d1fa227247be820d13a23e447e483b302e605e427a84eb0e7214645f6402f805e3152027c2bb28a900be0168c9f1fa100b60168e111f7e4c944de8fb0805b05dc7df8059005e00b4105402f9f7e38440848f7c805b0164708929d1e62013c4e48fa1082e317478980330bf201dc39a91d7191a3f74948802d1d1a54d47aa880905b63f5c7e48659085e2752016c9c91f42116c016802f07963d547eb84c326e618fc34f405993923e8462e8f1300664cd47aa8059050e3df47778e8d1f7e27247d0845b047e31c43a081ff0f8e3e44016817f08263f22143c061103a3f6c7df848319ad01664e48fa1266a3d542e68061297a17e49a5839305b231747898037195e2074143811111a24c9c9808fb107fa10ec0a88fc91e6201646634caf9dde01847df8caf199a335e95f8fb0999b3cc402a89c91f424cd47aa85cd0bf24d2c16c8c5d1e260f941ff8cc71f9205fc6664cc789ea4aca657d3351eaa4a746634c5d99ae31749b08caf1ea9335e666820b9c22082c7c84ccda66a3d54663cf9103fe3df265ecf5504063df2105c20b1ef932be1008f7c993f07dc7be4c65841e3df2369c6d31f9131760bc8e10939327247be4c55a3ea3d9a4e4c9c91fa2315462e89d1841a274262ec9c91fa231547e48c5d1eaa0ecc3698fdc98ab31547084c5d9392080c7e84c55939230961078fd082ef05dc7b349d182fe3e424e4c9c9269e3d524e4c9c913a2)))) (q (q (ReplayFast.packedGroup 6 0x134c4e54355914a09c41aa8941077a0eec33f87910a562134483494186aa172c0a287fa86ab1f4c4db87d306aa25dc2a188b29247229413883bd077619fc3fd87910a56051442685cb120f504445348a58fa60d54138896712ee14ac33f47fb877a0eec3fd8922912b15e42b8859490f70ef443d47d38a7a1f4a43dc3bb0f5921b62bc927c9007511c24395208fa722cc1aa8579111626142c8835504e2259c2b684d312e1164e97f94b889a714c440143b78ae21c542c9435589a621ec4a0837f112a0d7c1db856f077a0eec92e85970fa622c438889cb0f5a0d543da883b10da1c2a43fc56f28bd21ee2bc853d281e0ede4a083b704e20dfc44a89a70af214f444589b310f6268c48388a5115521ee298887a8fa722c43e9887e928309c41db89890da621344a0940f0af615e4453899306fa4f7a4a0c51f04e214f460d899291df45943ab94b911de4b9a1e5c5790795241e1db89a3120e0df444a89a70af212e463b87b5064a241249dc0bd00220f642734907876e150c4d148dd80861dc23e9c4a30fa5118e3888c56884f0fcc1fa85a100060f7a1dbc42708c60eda44ac52b1305118e1dd83bd09a61e4c429837f08c64bac44a47d386fa1f4a452d48d02b24a6425c88798a2a180494744278af60edc26985c0876f134c13884270af623741db888b11490ede21383b7128221e49bd890711bf0ef41dd89d4911715c44b543b791ba0edc388842709a6497446e84270af6134c138855110f6222c60d81ab11be272a1dbc4d308aa09c41db488b9282222a1dbc3b7077243dc88883dd07b6000c99c48dd884e23742bd82710a621f1c4cf917318324ff44a548dd884e15ec2698271131e237443c925d0aa214ac4db81ab11bf4a140ac92df0a292376138898f077612a471789070a560e5ca4589b6884f109c46f88af09a64f8c46e89be91bf09c446f8531114d237e2698462884f258421388ae8fa7033c49d442784e2263c1db83bd07720eec1af89410f5a1e4443c87550fa620ec3b1966d193a548404c88df01924f944df811700e24c3c213496190f6134c4b04bed8d223f1a4b5c7110b2525869f18463117925062548940914b267c43d898e89a7134c45248ad85b222b248cc6c10059229628f853d114a15ec8b986c1005a306c3578950914b306c458482b87b658642ee86fc89a70ef41dd87ad0da61ed43f7884d18be147c1db83bd1056134c36588669057147c2a1853d183626da349c3bd07764e5c64a44fb82b2264a26ac7b52b59118e1af837d077a0eec3c987ad114a1ef43aa832d828a52c427d819884e325ac26a86930af630f423183b907760dfc5f689191e0e1944427885110aa1e9439687bf093203244159295072a05144b086af06360bb4177832d04e20e725f6c6930af61a9461e8bed292a1b4c4268f07270e23d25f6c46306fe0ef41dd84d9121634844db44d592d6135445e846306fe13541de83bb0f221e4c426884527be306445892eb115d25ae3e3846306fe15c426a817727c622c428f89828d27151c4b584d50d264f8c45e46938a8e25ac26a869317d930961ea949a8d27151c34984630a8e25ac6128ccf136530968f387570f6e09449d8896098370dfc4c14bed90ba1a4c445425b8d22096a456c6c11159260e1de83b90d5a53f49ef466d87a619b43408d692d6a188460d922892d7118c1bf8361077a0eec3d687910f6a20ec426839f0de62436365941a89b31e44486446389b225ac61584631306222c2bd86a510f2200c2928c7910fd260e26c89830a3e22ca4c1c96b0af613643528c3d0b96051461589830e2e320a4c1c3bd0776260c401890713ab4e5c7834983877a0ee41dd89d492d713544b588bd130613624b5c4d90e2a228226cc4d5114613643e3898489b3118c43784d5114615ec3528971076e0ef42a380830d164e8442087f109b204c426981830a4a25aa4ddc6810dea18846b448918eae53023fcc3b7077a1a2c269446389aa224423187f9117a172c0a289bb09aa22f42bd83bd07720eec2b7940f02ee147c4eac9cb0ff6141a4ddc89108c61fe426a88bd072203d44ea89b28ff31fe4459851f10051fe64dd857b0d4a172c0a2839101ea1fe44d189d581461c5caca952e8ff31a941dc856f281e05dc28f89b70a0e1b4c3fc49bb89aa260e1de83bb130622bc9d087ad1075260e2a088b292db1c5caca4895a7be22c2231c891130a0edc1de83bb0f5a1f5c44a896d093e118a44ac4d5114615ec2b785910d4a147c401897088c7028c2314891912213543e388a29123135461593e52d4e224445583ed2a5222524b5c15912ed25061db83bb188a479a49dc3b9077645c40d24931a29e006a491c3bd07721ab428444d589aa151c9f148a5877a0eec452490d909a4f7a36fc82f0dbd24161b094b091c7457c3b487b510a652c4368941a902720ec9d044d589aa204c1de83bb0f5a1e4441d884d11c64b9a47ec7ad29e123e6041818291c71b2462f48dd86c20ef41dd87ad0f6a20eca5888cf8dae4ab2409c81309a9232e098818a9027204c1c585791396151ca0888530ed232fc44580831196032408d48cb8716165ca0888530ed221543df81a7028a062438b831110ce2612454c79310a65042409c81313961a9429289be914b4bc40d148138a8e16442cb85510ade1c5c4d9898506fa0d7c903888b0106) (ReplayFast.packedGroup 6 0x462c593442f8d1a10ba45ec33b294522dea2481e100d64c12458c0f10f0d22ae328849d1e81229e9fe93a28ecf1274225922701b219443b342cb8f6e094214ac29513ca0b2c52988a7185628d42b8857b0e2222ac50583972762177c86a8d7f145122ae45382cb14a64f944fc829513ca30ac44c8a34914f29544538a350596294c14a89e52762198451448a78596294c453829503862792453ca5513f20a544f282cb14a62694523856f1885227e328919291330dfc1ae8f07053a455a419c8ab1bb51e4e9d18693a39e5b32165c2cb0d261c4c51a837f0f261614b668a4d0a6628fc6ed8a470c7a36044198a1a8f27205c3df95ad14350b2e3c989f914aa22645238ddb101620348ac875722ca3c1c64993c11416026431091c7059628d244cc89914a91e4e44f8a548d271a4c52a87931816291c24e869314aa1e4c4cd8575149a161c40687572a9e286a349c8a7146a1a4c2c382cb901a205c3ab91650f7e52e497388670596286a349c8a7146a1a4c5238c3f0f6e16f2457c49d0ca252ba349c8a7146a1a4c455d21b0b79229e3c982952b2e27923c9c793146a27e41bf88a7148e31ac64e87550eae4564406941b0da21612453c793146a0dfc4fc889f14aa18f450d84d522b21c343258666914b161c451c8170f7e56b23c9c9f90f26227cb538a548f271e4c4fc489f934a291c44cc693101a45948c58a1a90fb1ed4405883b073e21ee467858490d30df414e965d244d0a5614a889b14150a661c5915f22b2541c3d5404583964dcc0224295852a0a62330c36124a10a563308a3510d2286c14a8a550cc228d41c583730c7e465c419c099106521a615389f88f27291c0618ddc852b198451a835f07161e4c4fc822714365684386864b052a46acaaa833910ce56bc3da429587161d8c3db9521073e03241898295072628a23c9c661054e28d2330c87b071e21f41b6956113f2286c30a915f2a1a18cea9187932a4118563aa883b1c3a4f0214cca1b071621f41b2886914a6226451a83a10f6a1edc8af91590eae548ca90870b0e1a553c02a85e9149a185452a838b22b21c3432593e50e2227e48c28a470c7a1c0c319866106720cf445b85f905311856138836507421edc3ab94e512de324ca5c8615010e1c9c343489990d221bc5294883abca57a2437c7171efd21a650d8365071621bc51a83a10f6a457c8ac952110d21c32437ca1b10de21eea948a548b9b1b042e6486f871621bc51a894529ca24bc16588692acd21beab089f9134a291c8c591cf0d2521a62438e2a90bb0e2c7238c532cd91e4e138868d00aa462c6d28845023e04dc397814d1926497c3a84693ad9a1614526851f0a6619b451f45938ae607041ec92f489f7026472343bd8eaa202c41d8c93261e161a1ddc5dd07b509c613883bd07761e444268763101a161c40186930b2615d427d8271077a0eec977851f11061d7c3c8880d109a1e4c63c88990a664e1cb4d88a7113e04c46c983271b2a22ac6a9885c8f271a4c13883bd07761e44406858725de147c441875f109a5a742999387116212744d3899312a245cc49a83651329164e34984fb04e20ef41dd8791101a161c977851f0f262114441875f10d221bc63c88af06da164c64992e70dea4c3c09880990d021884b4392092d3a269a437c69304e20ef41dd8791101a161c3c9884511061d7c97788bd0a660db42c98c9325ce4c3c45381310d0233e4455486984e20ef41dd87910fd320342c38763109a200a349c4fb04e20ef41dd8791101a161c9778763109a1fa463c8803114913ee27d887b04e20ef41dd8791101a161c3b1884d1006228a280c51f030913ee13883bd07764bbc28f88830ebe1e443db84fb02ae1a4c606850111c91a4e13883bd07761e44406887b10e221ba27dc271077a0eec3c8880d0f6e13ec438886f04a221a227dc271077a0eec3c8880d0b0e237c25084fb11ea3c3c4a544fb84e20ef41dd8791101a161c25088df0d2613ec47d888d12ed13ee1388693070a0ef41dd92ef0a3e220c3af87910f6e0d7c1cf9153062204c46ca84fb0309239646f88fa916f15d400d86fc91070ef41dd854c8b0712842c1467fa312009c8fa427184e219fc4bf887b864a219c43d87b48ff725e4a0d467f84e21fec4ac83bb077a19fc63c8971116d1fee138887b107624f48c5888f13a519fe4418271138a19fc3fd851f0a5605144cc808303120c9c4894593877a0eec2c9488384e2239444149138d262562472c27107760ef43d68755285624f447283651266066c4d680990b52237c48949718d5e1e4ca214967819212624b0c37d1c8d25061bd95a8924f1b24379492381821992485c559097a05040da81ae920f0d6caa648af8a52272a452c52f115d1fa629487e88ff3020c08e47e98a5e26da3f0c08f0306437401b80108fa714e4a5346d38e5a214478345239b6e12440de81a88923037c24844d3a91e0594248c0db00210ee61cb81b50351059606f816486ab32648c542ef83ae0bba138c35510f61d5413883b92a9e249a1dcc3b906aa148c33f43b989a61fa445287d307720eec36987e109261244064864b0ca2242c1c791f927211fa63f484d3914a1c541aa87d304e2248c26989928fd31f4c13885970a3e1fa433f89928fd3165c28f867f114a0d543e983bd0776126c4d387e92d4e1fc43fc89ca89a7)) (q (ReplayFast.packedGroup 6 0x62414481849907276c4f195a513d128fe4068c8322ca28fa64cd227140532361be95769907203440b91650f7e294c1be8c712aee287a638d24d2559319624e8a4a98c72cb418b8b1e82d305a40b1801098bb462c1b0868b2a9a2daa62bd27716fa1a2c5bb4c55942e2784ad6835b06421ef447191930fe65484629c4870b0d314615f85ad25553116297889b1411310e2978a44984f56b45084c1b86fe202c6e2881698171ef45f6c7f31bb529968c589da94ab12745224a53947229368c58a12948f154499d4a3f93c6277460c89e88c8b14bc4f146358c8a18d400b4a35945e56b450a47c58d761ae43e24a29a70e2cb250dc37f14170e24b4844518dce15f425c95ed0f1e1a5c2b586010d7e006c0d884512dc503de7358f0301ee3b321ebc3d72d652806256964093f347d49b191b89377205c3df957682bb05744dd49e58c7e465a4eac36727c1215e15d885693a7525c5d349cb8d5e23024e2c31d2c25270e623863f0e261bfc1a295368dbf1abc36f49bfaa8a2a4a4ddc153002126de1f8843e9347551450049998d2225fe9c386af062e4e724b6c069002124563579263270d09fe328827f1e0d1f0e3e18fee91f725443188d4b020e18c448a857512a2302c14a896d095623ea4b6cbb5171623d45fc48fb91f6161a4a8c1070e2618c247dc80b101a45643ab893311f50bde17b87eb01820a4249ec2a9162d18c60838631127a25442b893e50c7a1c4437e82950b2e16542ad8dcf08e65a2c94992111bed254608387c70c6124f63188295020e4f944bf80c30e223a3a3b0c5310d221b92318c76117be041c14a893d172e18c45af8935162e0c841d24631972e0d6c318493d8ec22f7c14a8bff23ce1d5c3db95ad172d1d863b08295055a24f414a48c99b02362c4e8968b119124f625280ea926b464405f83730c7a54d48cb4913a436161247dd38716d91d8608382950ec22f4c47d863d06e616c44388b41101a465c3ab809903360d945bc4761852a21c4406875712662de23aec14d0ea71d4c00041af86fe1d72083c295035e041c3b082a916311d86083876106de4c6c49a4761820e06bc14a82ad17c11736a958250820f06bc14a8761020e1734416832712fa00b415489a290c71abc5d145cd855a0aa457c41078ec21734083838f12d9041e0d781070b9b06bc14a82ad10c6089c2e68aa1122620ec4a84913a2b256bc9c389128b9b17343b04863852a218c0d748f585660c5cafe4761852a1d8447a82950ec2129449e47618ec226645cb91a106de4c6c9c38bc093331d8414a89990ec206bc083c29506de4c6c4d9891881f30e2ca528c93020e03e439849b3854626223b0c1af0ec20a5247dd48115f11d86156876117bd218e15682a3168106be0d7886311f620b41938934935b53cc8af84d491f7218c0d7829517c223ec9d8893490c706bc14a88631811264e1b2819a90c712947b8426984d2218a4c2c52f17d921be3ab880d10e108960069210835f089443781ae92df25fc747482383ae4c2a0d7c225052a264c4d68361035e0dfc3ae896f074218843da87b722be1d5c8b288232cda462c1138099232e2a1c19c95ae835f26141b0857b072e06bc0d6837f01ca06f4a7283a10d021edc3ab94b902621a1c2a183d909d526161bf9219130926b6112829513662a84a7989ad0ec526ce9d88ba3270e21344d6d16512a1264e1128295135a53a43da915f22b226cc4c995211e0e29da4d9d3b10d8200b47838988935b2d0411285cd11362a822e6d3b10b9a2e8a4d3c0991b9d1b260a081848d0f1a343458b90844b269c36489ad052a0dfc4e1836104da53a45cb87b50f6e45643ab91650e1a193c326875d192652e4973809b058a1a1c11287aa935b269c3648b5f0e8253a24d3c6c9052a53a44cfc7bd0fe621c24acc37b12b12616ae78b8a8d930a5436491a7133e2e5c4c2954b162d26164cf836f1309267e14a899f094a0a5449ec587101a1d5c8b2942b1279267e14a8999894a0dbc46f85868e3f1c7c392476196f21b4e6e588708d93266436486d3052a1b2455f8b5f172e462c3b08da0932b551459a48cf8a8a19b2369c295132a29dc467883b108a457c39787f32a42324c07d85868d930a543648b5f133e0c9c369499f872252248ce8b168d930a544cf89a7064e25f436449a7852a267c1c8829507563dac19d94a30d8200b44d186cb29b11b2601689a329b21b24a4149a38d5e2bb24cfc36f26361b0401685b1131126665ef8b41132b16c414a4993819e034453b498f8d3e3dea4c4c6af2db1261698d86d293070dac3c948919aa62244406497f8146028458548fb95820dfc47d92e092f315ec3524823a9e629923f5c6e924151a2609780108d07193432786890d0618ae315827190461faa017c271005d1a1e138868680ff09c403f47ed84e2561a393c2710e4d000613880008e3709c438d47eb84e21faa392c2710fd9167e138859e8e3f09c4392464384e21c7a318c37b054a537a17ac38f06de089c17a92e88b9f188404585cf06de190c1139265003a18c42fc8d27002e1ba417b45ed8bda3b124bbc44908f125c69138b4092b30de459a4951a3162de24a5c64b23251b4e2e68bc0892b1b4c24a493da3162b7a49ac5cd178524be4dd86f292270e4c5d148fba9861ed247acb172a962e5a472c2a92bc5237e8d5880c919f) (q (ReplayFast.packedGroup 6 0x188413489dd232e3262134c57506e614dc0c6815913ca11420b3cddb146206fc0138a3881f309a4aa7401f81f2228c07580f7003e03e40b38ddb0b0a10bc234802718a911a64f48a4b06420df432084fb1b0110be6ed81bf0bd627820b3c0eb003e14dc0b3857506e6063431f8159085d059e07c801f097203dc07581671016203440b91df0eae1efc8a9890708d204c406495151b3a0f94196957b14950cb6225849d0925059e29b84b91bb655ec52586410ae654546c0813f016636741f8893a81f303ac00f853701ee0d7c07c89db02ce287c263880b101a205c8af87570f7e0cb48a844c79bb6009c50b416786fa0d7c43284c3037e21f450b915f0896376c8a881a50f5a203409280d70eae01fa07cc0f7003e03ac07c8a1f004e285c45786a113fd03e60df8833142d007e07b80f9098e007c40688170eae1efcaa78ccc803f131c07b80f902ce376c2c28c430a3e19141be835b0642391c3a78099028a007a263c0f701f2059c45196cd06b60c84350889f14110946190819786fe16da0b3ca530b7103e607b835f14321e4cb668a1f101620341b991590eae59b404c8f0701f103de075825102ce03dc0cb8871101a1d5c499969b026254544c38a9c832f03ac07b85370972059c128818d0afa1294438880d0eae4594499969b026254546ce928507ca18048c58bd70dce15d42b584e908921a5c3ef80c9193d03de0b38251032e21c440687572a9e03da134c757101a5b320cbc16704a203ac1b28871101a1d5c8b2954f0e6e066c04c918b0a7e056400f8bdc82cf094407584a50b0e202c406915f22b2477c3ab8197098e2df43738575114a14dc25c818d0afa15ac224938716ca06c40b380c904d21e3a0cbc251032e2dda452d4f314fd065e12884a518222df42c3880b101a1d5c3ec819716ea16c449a8b1e898f06fca608b74832f028c2258197098e1ffa128c4a504a11c6e3ab85b98f6e56b2128c0eb0e362294b638871101a205c3ab87bf22a609440988a7d0a7e167418885b88e3703ac438880d102e1d5c3df91e722a604c438d9515114a0944a4a8b688e372294438880d0eae59b404c91e7102e1efc405915901d61c6c29f8159121a14bc00f86a11401007e32385772322524c9a9847908ee007ca3c490d86e62e242d88647232e2c9238dc57f0e321a7c29f871b0a5e21ac48691428e3716f45ca442f8d421144382426987ca124a0dfd50f18665452075c0eb037e28bc50983650942161c405880d22be1d5c8b2819b2a9e0264519918b14720dcc21789dd13ca32620dfc0eb046209a42b081bf14520df4abb837d0f6a1edc8af875722a20694b36915300aa021c09b81330e3506fe0758269037e128451a41bf8f6e1d5cb369153013204c424e84a1147628f432084772412056429c878f2bda5a1c22681be90e714cc2c2471b893a128405688730e361cf2514c4a113bd15862508a1484d303ac134837d0b0e205c3df957706fa2854299835f064a16da134c0eb04d215843e9c88913bd158613480eb0ac210bcb178589101a205c3ab87bf2a9e525466345618b0e203440b8a530f7e12e448384690a7221e2234c1b1184d09a60758a1513b614cc2c488170f7e0944a4a8a1081f327944ff40eb894a261c13480f901d6587c29c8fb484d35b1c075846906e60d7c1348589101a1d5c0cd809913ca16bc2d88a6a84d309a4451887088d303e42bf80eb0fa621c4406916504d214cc1d9d18b155d09a62998a8081f3129407580f92c2a1624405880d22be1d5ca79846881f35b1c07c80eb0c7e0dcc2c3880d0eae479cb368269013246448cb80ef04ca0ecc07f4469953e553c53f42699562553c54140f981d603e207bc987153d03ae25280eb097215f40c680350afe10bc29c815910f24a143c781b1018e1a9c30083f70e320e5c96080f704d110be0c6863f0aea0dcc382853902b21a8422840f7ad6611a407b40eb894a10bc35080eb2c2a16244059159292a16c451440eba92a10bc35080eb0a3e28048c8957d29261a840ac863f0afa5234a80928f0ee214742b096548d430dcc1cb8935017e279402c80c6895704e44b440eb885e05641b9863f01d606c443c8551097e1c14350949326a6174493640eb895603ac500c589101a1d5c2d785b1140112ae8c885772afa51e4b2a88dd08f110be2bf869f085e315c38c8fde885f10bc28f8589101a459440b87bf095510be34f857f085e585462b8719228510be0ac842f072e031c4fc85190d4e5a12217c57f0e3210bc8954a3f9792553c5b9487982b215f443c9284850f089c1434a0b8a6628ba07cc57f0e323f0407c8a3f2c5e1612217c53306be0dfc2178b870f262e02217c52f17e22d24152842e9403479c591473792665a6c09c8bd081d7598c2998587101a1d5c07582a5168e24cc59044aba92a0dfc2558c192aee09445b844ab895609445df44ab98ba4ab207cc4ad01f21cda134c2691402282a134d41b10a621543f987bf0956161a07cc35f01f25b1c55740f986fe09a4ad296c5150203e41d04269955203e41344a0b8b0e282c61a473797922dccad28bce895715fc255873719ce585a48bc0bb122d31c601e883694a71d5c8b28a5318e22944aa78a1e999b28cc50c8c8d13c528f651e954f1429331e5198251144d32f651e8a152b4a290a657c6cb226d327e0d886be8513) (ReplayFast.packedGroup 6 0x456406a4d2d8eaa24ca695c3650f610356a91952118be047c06a86af0eb9173635785cc9a53008408b4d25805a463c7e386cd1f9d12fe28a8519097e46a4a85470586e654dc3824d23a1da448420d8e669a4347f494796329a3b0ae42fe4857844e0e4c42b45fd8bfa47d41494d15888e17dc21f4d138d3e3f5203fc11f00fd1c7e0a283ca87d71ac441843e987d20fac38f4d0f8d5a1bda685cf071679341e3ab8e1c9a0708b40084d018536539a2edc22d0bb50a0e13182830e0933fe64e89f699fb1ab4b424cf7866a0b3a679cc9d13e133c61aa8b4486570cac4814cef901620348ac9165192a27bc9108a2c99db077c00e4ceb81c654246064ce78d82123a17acc0d187a15740718397031a32a48f582f500d619549554cd98d5a5a52493c7b50c2a53ea2dec36106fe5aac2de887d0f6e45648b289272835335e1ae835b15b518ce8c5883b22be18ca40fc81f0b1133461b588a6999f377c6ed4ccd804223ea663c2a9049532f605589d6996f26e454c4ca181ba03840084193809a064a64fc575122d0ef61b683bc993356bc9ee45db8232046c01b80c485ef089c90195110bb6013417b4c918156112c24e868d237509f61c081d704f9320e38983712b79319e24e89b88e0f127422846f79a621c1a126cc9d01560932161c36b0c4e327405587550eb61bdc3d5877f0585311614d95e29887074c9b784e6984b0e24af54a05868a311a4f2c6510942485a39dd1f52ccd000639d8000937b15d4612415d894a0572437c04710dd001e001800691570e244554915870a24522e7c65f0b9d00ce01992c2936b12749e248ad89e222b247dc37313c9172600f88fa87a317241e849a386da32824abc35f12ad1d3e1be874e8913148424449a1819226f248bc3730c7e1c12486c49d09422f1a2d4c37b053a53ea28bc35d134111461c486511a621c3217fc6af2d09057624e8a30804759e40cd401f803e11449e9801f08a20e3c113802306de31e417f85a90c8202cc42f82632a4e19740ae8327032632a490894cb2851064e1138c4282bb31e42d48227071e549c05d80b302ba0dbc320826310be064c92381d126b6169428d85168327197432a85a9017602cc0ae836f044e1904131885f0e260e3c654934b03a24d6c4d184ef0b4a146c1ab844123524a640c98cbc85ff007c2288c790e260e3c113802306de155c4da832702be1fac48680f1238e217c02c826301320d5c65495c905fe4d6c48b84b90a724cf248bcc83122e56bc2c38755192631924dac01f08a2155c63c838f044e0dbc50292472bee26d41ab82bf186716942d68a65844e31146a74a05803e11442ab838f044e0dbc932865b1866471c13180411347576ca8245578116155ca88491790162034ad7916514c9135ea2384870349114600f836f2636008c00f845112b631e4502853909ae268c320950f07a6362c48b851b28f6113c0ae92c12531268e6178c6518ce226c4d14c67913627fa26bc4d70b0d28166338a050ca2226c1c48a29242d319e2c284d7901a4594532889b141e462c4ff4451803e0dbc26b8451075e0d14ade44518046007c63c845089af007c0118c790e261146641838b09ae114439492150ca227fa532ca6513d13176642913a98ab082480043e3807a0f8a61ac6b92b712296aa789da83ef480463382628047007c01193d303ed198e10781f520c518d61078201205d17fe0f193ef0bf2198a2b2c8a50a3114761c687ea85930b247914023803e07dc113838f18f2008c2d495270046007c0fb85a9016602ec0ae836f044e1904131885f0bfe31e41c7828d0cba491c90894cb03a24d6c2d2851b0a2e0c9ca144517844e46a415f85170aca0d5a28bc51d0a2e14fc4fc45ff871e089c1b79265195217fc31a85a90c8202cc1318c3518870774458848506ad008e0fb80231d12007a011c01f03ee008c63c838f044e0dbc62195f7248e1cdca938c33057e1694622c1d10cb6098a621d265195230d62ff934b1bed0bce9328ca905e630ca486c1df1219001e0038c5080b3089c1b7805898670e3c113836f06ae196c42f40238116008c2abc6210aad22c615e81df1161309e0ee8ca896931a4455e4a53897236220fbc01f03ee31e407741f7803e12940fb451b8a9e146a51ed59f03a107de1b78d1f1bee3dc401b8a3d03ee3d7251ed31b1a0907de0f581f71e964cb47db4821869604bc4104a35a11e32448614a018b4a46da07ecef520d603f4724490d8d760c2a452c4bf0d7d228e30092c090df20dc915870490cb00f401c84e690b3017c03193d087ef47d41fb830a82c71bac523404f82c6013a419c6af16d101668e3805904c51ba6ab682668c6b1ba431a885e8fbf00f4b0d4737844e0dbc9ec91c68e43089ca65808500764e2a350c8591f8e13447cc418f831e4732349c66903ce195a322cdf503ee37c22edc2670bb6098226bca1f141e29444f484d72a9d17d6a1b92308bd7109420c8e508b731a4c9d0453786da2134390885287932e845cf83c91739131e06780d114dd11a62a88cb688c312847e04451988a1912217c3610b6d09a630085f50889059e437966c81ef0d7c25282ad2d0103ae9c38bbe803f03ac07b801f14260d9407c8a33097214dc0b3880b101a457c3ab87d922ca5a6c0cd813101325454518844b093a462c51c83730aea13a4a4d83c708c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e4498d831105b22dbc5c68b290d5e075c14d824d0c425ac42ff957d2081093614d821b06d2093245cc3370f46271216cc2d916aa2cdc5ad80ab05c70acc6c442d985b20acc61286af0f46584a16ccbb71b222ef2169c2d92a760b4c5bd8b6f05c62ca43578cab09b754ac43342e396f62dbc1bc835d2a76086c14e851705c61ed2169c2d92a760d8c26d88b917b62e94348813905660b4c6b7879517be522c44683771686086c3d548b985b21d76ad68d3b0f6e569c5de42d99aea2dec5c982d91382523c59480c911710b661ae82d915120df46f8832505e61d3c72382a70f6e0274ab3875700aa1d726f8c37d06ba504442a87bf05e535d66ba84db138252545a18b5b16be361e1bf889689b7361c31e8df117b61a4409c94450f3a1f74397937d013211dc08e83c70106136c70cc531179937c61908df109562aea6f8c36310ce464c3da864b22be1994a90936b1b97121cb524d879b0e2f6c5ea8d918d224dfc09c8dca9b0f004c5fd871b8e36553a3f7cd8511ae12cc04c87ef12ee1eb26bacdf122e652546ba863d1b9e02646c88d869aeb385c5ed8d7517a9385e009829d13562ffa6f8cdf110d22aec09c86910642145c3db87972889361e6c38bda9aeb35d46c34e11974a004c5db4d51968635445aa4e038c7a346a700c37f06be258c5338c6b1569346e0e08d1a82c30e540b281a902c204626ffcd75033937d657083b5162d37c644d8aa29bd71b347fa4de9871251926f3c05703b21fb26f1d2812652044a6f0c0830a8a062a465c8cb03393776612884c9bb314ac9c6416182c207026b4c5451ad1372e8e294449b9308d43d542e38ca245643c082e30f55371668a801a9ae315141e994909adf235c9ff8d8c9a3711dc23c83d9089e00421ebc69907ad1d76aa789391c8e06640538135826a1d7251ec35f1479206640c8f06947b2ca454494951a8a2e5a4d7c0d511362ca244fc0831ae10a6643c948c85070f9424c414d935e35ba06ac14d2a76004c1b9863f01aa0a6414141bb8f2e06ec19b42998aea54ec31f82990e0a0d2c1a282290a4602d4a10429986b62a5c53c95ab0f6a35ba141d53b05320a0ca45834504ce1ba413180b5059728f4332429986b62a5c53c8abb2b561e5444242839a360d6ca5b941b109a213c42a87570f2e1e943df8dc5073a2ef41378b5a8377086414140d59a360d6c1b9863f033e391c6b780990f6a099c10c82990596035459b414d8026053419081bb292a0d6c44f8a789b8b04e4348937d27da0b5a0ddc35b06e618fc0dd816522e6055ca4783950a9e036c48b953706962174a498dc384d650842914db18d5a4e749df485da53e079418741bb94f2351455f414d85b20d6c1b9863f033e0df41908e471ade25a43a78099013e02a43da813304ce457c10c95210f5601540dd86430ea20ed40a6483da6fe04e4aa040139b6220f40098ae1107a36c442e8d3f1ae6326c6dfc6c1296e00b265cc35d19722afa655c35d2a762a2464d891d99722e5a42ec37d12390a2e42e8b6e802754ec6df8aef0566004c5338c9b181a32ac58b401386b64fd4009828b12c536fea9d8d3e9b7b1e8c3d28337109e0864387864b0fc936c641e8dbd1b622b826dec9c106be0dfc6dc88e114ce0ed4ad683210e9e1ed44b48e4722be45642258137026604e404f952118be1eb402a86a9000136e61908d3e907b20f46dc4dbb802202f44de4db995a236c61928d3e9aa30dfc5688d35864231aa41ecd35107a2bbc639c35f0636227a41ecd35107a2dbc18d837b053a31ca6a1c44b28e120f669a8d4315de0c4c159835b06f64a0c3da8d51107935de577831305660d6c94187951aed369e32893929b3302f40c14d4386421d063a085169a6b34d460e8ae09a6b0d7c6a18d3514ce52546a28b169a6b238469a4d97854235026c9c3952945048e8ac87ab18be1aa40914d9184360a741ad83210a2e1edc3be81c7048d363e1f284449a870a741bd8d4293432684a4747ed8e4e167c3f682b705a133ae1138cea9a830d7c6a042cb86be06e40dd8955066e0b2a282c6b1063a052428291c905dd36361b295849b130d949be86912a71361e5ef8d85a6fa4f9c46b4ceb93820e5c6754d8380f200426bfc885238a4df2141c3730505221609c88849aef2c4c57788858d2222126bac0ab15f535bea58839f06f629e26b5c4b30a4a096a6b3c1b903761eaa6b1c31722d5357e22586511abd358624d83be9ab3356408e43bf8d5a0efa6afc6ad2731356e27e84989ab3534c04780f29aa7112c1c584d891fb12cc47e4ced928e4f7a4b3c3e70ca2141c28181450a96259c94a48b984360a74a43451d91724882179c2a7064a0e7202cc22706de0634179851d00b2196c67680f0896f1c9c25b4d519e0e4984137c6af062e34ac159826e939721443c1884f0f4a272a142c335050935362b684e880270df4357831b2756506c064884f10aa0a4c3d287bf03aa004c1754d498c1a01d46fa494386da250a13ac37f0eaa1d5c13a8dba81ab0dfc72380a9013e219c4b487b522be45649df80d49a3b34741f94019993a1d541bf801918d5351e02891d889b312cc26c4d43864231ca61fcc3f0ec53506aa7831f25a534fe1bf8c6a8587086c161473f853a0c4c159873e9a77546cad64d39a9b64f7a69ac37b06420ed4ad68e4712d21ed4054809f22be) (ReplayFast.packedGroup 6 0x270c06a422b813240ea0a6c0790a7e26da06ac0130c7e035447d8099001254ec675814d0aea40ec5bd8ba515461abc1b283850566177462f414d80260354675800911f6026415b814d15122a5c6bf8aba829b1d74145400980120384666825910ad0356009863f0456286c06a82e3043205345a18b7b174a0d9435782b311710536009863f01aa0b8c1148345069608ac1b9814d08ca36dc29182d30006008206ac22b2a7603545a18b7b174a2f6c35782b32c26516c6c640d580260924232822b0c7e0dcc169809901aa2ca46398b6e85a7099c1a2948b1b7d092611585ff05a61892115c0130c7e188c171834b068a08a4115824902ca370a135c26b284108ae31180130c7e0b8c1158575122e006c1c5814d16862f5422580d90ca23c1c3f1885109361cb45e68499010615143078d8e829b067c19289af16aa0d7c0a646238026188c23285ff16f62f545ed86910272189404c80af0ace36149be8bdf0eb21fc44e68bcd010614fc08d81832c1203ca312c0130bfe2dec5ed81390d220c8c1b28bd50c7e09940e282d70f3a1f744e687f91799188e31f837302ae45cca4a81650a9e245ca49953706960d1442e45ff86fe26bc5c68b551b2e2fea2fec6c1258214e4300878e81ab03545db8d7f17f517760dd884c88cb2a8c2328ab48acf056c0a8802088cb0354544424984922a8a171c5750e090b665028c8285a7026415bcba517b654ec1718b7a849f20d43b0424d87a64cda124c399156a035451e4237864a136a027c3630436369a009c04f15c2004c38983710762311c9c8931b06220ddc56893cb15dd004e0278ae115f60d6c009823706fe092415a8b170d5a35149ef8ad1109e270460687a50f822bba124c37f16261a4409c8849162e52544468d7715a108de027801315c22bec190835b14ce34ecad68df509b6464c57787b50f6e057c353864b22be1d5ca90954f01922c4c29c8519113619fc568401395f6004c586404f85a615d402782370e260dc4b539391289e2e345948621049908de169804f06d22dec11b824915120ad4192891c8493013c5bd82492a7656ea124c04f05a62dec11b889b16520da4192874f12c605140ee8cab049508de5bd80131719013e1698575009e54fc389837107625a9c6239391289e4c6c380831106ee1a0411b82b306c61abc2b38a7916aa02ac0e395b70f2a1e743d0872f18520bb40ce8b5f028a04c429c818314a6020c03e8836846f1c4c2ba944f0c4254fc1b18a97166e086c0e3829b04921b843bd404f809e54ec1278237174a0acc1b183850d5e11c45a18c0d028a36f417642b58a7212e40138298849f013ca9d82d3046e2a8c5d2838305660ad431e86af0e1657cc4278bdf0f4a14e425c802705d60f5c0ea8329049e14b40e3930720150ad60278237174a0acc55182b517aa2e94a9d86af070632743aa915f22b21e84a8c42b5846e013c5518b43174a0e0c2b34237809e08dc31e953b0652093c49f42379a763842027c2d3009e2704a478157292a05940648cab049608dc6a8829b17be086c3568892849715d470142378026385c5aa404f8e820b4c2ba8c4316860e4c027863d038e092c1278237056a0adc0ed8cab1a3603840ee8293051e194c32a833d003653ba15bcf4b0c7a11dc6c08bcd0c1a3a6432e92a91d3a120c74a42b59e9618f404c824308ee36045e6860d204e1974954903109064062127c1d32bfd092e2ba86fd0cce1a6434b80c0846f18f42ba823703b632ac68d807901c20774713865d052508de7a5863d08ee36045e6860d1fee19749548ffb090632d2027cc4315461d045a182d30aea2f5405583230896092c02781d326e64dbc27691e5096222a45ef404f95460c8c0274233a9a632e2027cbd5089602ac1c983630aea08cc12794d31aea1d543eb882f1bfe04c411b86a70d5a2f7c0af8539009e060c3f08519010617f48fe423782620e2c1b1857518be21343c884b1056a1a0416284ed066e0f1c11b8466856b15d436e85ff0c0e139c27485dd0d2e248a127c44b038e02ac4bd836309863a6c3128623046e093c3aa8c9c849f0e2c8ac87ad0f564f7c62f82b7056a1de4355872484672f5422581c706c6188416c8d750eaa1dec3ca87d71bfe093c2328467026208cc24d83c70d0233d45e64d75a9a60e2c8ac87ad27be511c2588bdf0c9614e43ba8cb9818a02f48bd477581ba526216ccea30cbe3a64306820f179a020c6f7424b97aa2a8c22584c305b2092a363c53914a5092e12586c685b3074c940936b26e64dbc2758eb30a8a0b62363c1c717aa0e4c1b18ff920023fc474886250c46534c65c87750ef61e541238c75043235d40ea92a3042a1b1c7ff4d75851e0a44088865d1c4d32e61c5897b22b21eb49ef8c5f17be1aa4355815f0e4a3ccc09287788497071c310943b049640043bd86f90cbe45647fe8ff70d8e317a621c2d306c615d41bf83211aea18f46c88cb9038e0a9c17985390972009c3dd8c43155a1ddc7fa8f4b0c1a108410b4d9186420d8c433874f23261ed40a2915f1956548468d80030396372a6bac3210e820b4c2ba8d5100262ad4ad683c509b638043dd8539097207543bb8c43038e0a9c6f582148e830c8c3a0829b0f0a2a8a63fc33b18fd32ae15d813f27d51b863c08de88bff147c2a286e105b318345e642d385a61c4c1b883b12d4e)) (q (ReplayFast.packedGroup 6 0x2c0c4487d93d2520453447e3894211423e0c5cd177d1d2e3b3802e8e7b0db41978fe70b0a474403f4583870e0f5e1978fe70b0a20343ab836d0b7224a403f424d8c8209320dfc1bf0b062f3a0e7c89b005d06fe2998bce828f195c2f9866a827b01f400840ad909a3c1a017c06f14d621f401781bf06de4c6c58e94970d5e14cc9d587e3164100be58f806f14d60df40df823110fa03d4476835f039e14a4b4e960f1fce202c40681470eae066c0cc8087005600bc39e874b015a350c09e41cf963e06fc43e835f00de29ac1be88ed026a1aac5918ddb08961274405880d0f5a5894b41915f0eae19c406b80d322a2066c09280a9000104d61af837d0a5e5b34b0785b71fce203406b80d306361d5c09a819a837f01bc5358ac506d2073c59589a50f262c8c59281bf0e0a2c9a0dfc573037e14e425c8b21128614cc91c41cf839e2c7c56296a707ad073e562836900de29ac476837d039e1f0459541cf80de29ac1be86fd158a21f40378a6b11da2c9c4468b25039e0f5e6678b22839f01bc53585cd163a057c65584b90a720df4562824b0c7a009c1eb80031642073c29984a11e9624241209122911b0df429796cd2c1e23cc7f3880d00aa0c6c3ab809c90fb27fc037898714d521ee38285c88f8321f43c9915f22a2069403f87570ebe1edc406884710f6241203fc05500fe06623bcd4971671135e8af915909ad1c763aa86d11b351c16a09880b2d3902761b4968f013a04d60cc802b026917f66989410875b1234a3842ff894a280a037c2ff00de0eb458f8c79164e14a42fe836f26361aac58e8c67164517f603782ff075a2c7ca9f8b2b18f22c9c2948391158a35f459182df0bfa128459080830236047406d80b7038206f43828b1d064e55cc15d871c8e0b01bc17f83ad163e31e459385292a7e2cac5628d7d16460b7c2fe84a116420dac64a88a7109a2c948b28545125d17f603782ff163e31e45938529072226e458e851d864e055c98d957306761c721d6c06f05fe2c7c1d6836f18f210a698d875c875b0bfc0378b1f18f22c9c4ff85c715890ac603a83e7085109f629489b884f716b4aa3406f875a0bfc03786ab04f60e4463c836f26360eac45b86c106220e2413e86ad0e16213c429872b0fe6194429486e310e6114424e8b7f16d2020c92489ca84fb2e2c5b6849d0d5e075c82c406f875a01bc13e953f18f20b7c15886510e090ac61c4821b06d21474783884d109e214c19b91cb0fe60ac429486ad10e61144244849d17122dfc6db80830a8a046c08e94910086124228ecb990a3a2e2a13ec27d00dd12c645e931a84fb54fc783884d10a61d5c8b287f304fa2b8c1b693c10de64e8c43986210d022b743e08ad884fb0eb463c953f05be3c1c42987f3109a45943ab83890722086c1b48337056217f413e8327294509f61b483891e0e213410d83370562213c8e586ad09123c1c4288783109e1e94328827d0c4212c45b5829b118117f65cc887327821bcc5c186210d021f0434344b18ae636dc68d42df80f2037c08d406f875a0bfc037827b96ea1de45bc8529277e214c3f9849d0b0101be1c486510e1a213c42991cb0e561fcc4398b730106218c5bc85290d5a12242288b7704f60f4c2a284b1292210fc22396b302aa059403786070d0217f45b282df20bd218e0418159292a14fc19481888ef31de4a46427d9e0e1944426885122ca1e0c37a8ae304fa2dc242ec21b0536521a1d6c5b105fe284c1d6836f0722007c14a83ab26360c444be8a11116e1ab429493bf03ae213c820905f0e5605fc92486e290af25f424743ad90ae0bfc5098c79052a27b41c485290d5a4efc42688530eae45943f9858110ba287cb53871306e2285c06183ad015625f476a485d93da0da463c829519da4e8c9e092e7142e286431086810f82158233ec67d057d215e42b8391188e215c63c877b020d215e17f948915ad21263bd85c8906f520c5714835a4d24c122b0c4a50ac120be3f988728fcf14a4b2647e3819237523f0c6ad10c51e060e0811c891312cc290848904f725cc28142778f421e04151831d118209dc13d47dd8dfa17223ebc52129051f062b98d8b07a6316c6c0462b8b8618aa3c7c4ad28fd0bfe3c787d70f1e1f045919495163a127417f47c18f1e1f043ebc5a7164d1f063c785bd1656525415a8b1d0b6a2c923cec5291a1d1c1656f8adb0a521ab4382478f854253aa3bdc52919b11de606488aa8b27037c06d8db7017a164c248476181721904b3481b68ebb1b044c4802c8e8312043864705893a1bda2d3c5a72d3919263188649073214a431846fdad3a563440546e18d6e32549ba8c308dbb325451346ab8172190448881b688fb0acc1c095d708f91a666d490d08d2b0e1c9ed423d924e329c11e8e468d1315cc49d467f83b632ac0e046458c8a07d41078ea88c4b189c05592792441188e29c859c8bff01f40bc86888bd74a0460942d5a3161a5409c82d48bbb3d2ca1d893683fb0544acd41ef83de388481581fd1fd50a2e169828a88cb1104b3d931483e30cec98641ef83de07c41048e3083df41840f78e72860b305467142d385a617ac69142d38826107c2108e54856f399cb13840d1cb50a2e7298e648493299c0e38a88800b00143f340d5ab86437a024c71d0609004e00980d5036e18fc99b8049267e464206ac01306e6) (q (ReplayFast.packedGroup 6 0x15cc8b9948f02ca055c2ad80db0cfe32ac2f58011017a01f4ae24113815a05c403781130a020b7c45385938afa056429c84b90a2a4a142aa88a32a1d0b7e05681710226140403784f10d82164c29487e317620b7c0418d708b270e2415986b7192a213442788532bae1e943f9826f10e614a48508545160d14060378b39062e1abc9c3884f10a61cac3f98873169e020c1e98545088e164c303969f16c1044e056817100de1404a9f82b5022616c45d1847115f116c669d889915d9044e05682b50d8254fc08987e10059044e0568171022514060568171056a1d720b8c573187a303459580970a02156c0aa814f037a05c40e083d91826012a2c9d48b291a0d0c2c9455589720a62280cc3d181a025c2ac8155029e1a22258c9ed142e35f450f4489ac722cfc3838bd0815b12c463c8489015a03dc32440ad896231e40568159091227dc50c8a3306fe56b4abc83210f6a29446358e4711e6456452280990a3e506c262c5770c7a1a9c2aa44b1891216c42629481096113162d8806f098a12240568a09052a27dc51986dd02ae0c9ca4795c72a0219440a185011af516c626284890b6219241cb948110e22c4456e880b101a0d948ac8757192a0664575813102ae0c9c0c093291346311c58a4649a9022bda2d8c4c5091202b414a8a1914660d54a948a50898b02b41cc8648896316c45664489815a12c407c806f072e1dec39f874102ae08e43538489098a041a244d6b923a612223bdcc791426520456b47418e821deca408ade8ef71484a418cf315a91d064d782948e7f18c450987d715ad13164a8837126cd12c6056871b06fe12c425282ad2d1112c61bf89ed12260a9cb44837f06be25141d084c50f6a1eb48ac874084730c9c4c540ad8f9202b41ca84b1015a52543e48cf504722c445ac889917b108e60898b3f15ee232c10d86511e0e2f444d09159047218545ee4113876a01ba056c7c900de33d40568c7902262eec588847116b1044e67a87c9015a0e640898be51201044e67a87c9015a1dec08940ad80de1cfc48380ad167d241e03788630626340a431d48b06ee0d0c0ac948d12d223cc098851f28aa318c0c1473f80de1cfc4318b3e8e7f241c5dd8b110e7e2d62483c9071a072bac44c8b32920f32548aa890699ff1274b414cf58f9203e40374c6380fa12421f5c52907d52f9629487c9093a114456694772a7e2d72465cb7715ee02ac5f2851f0a4e2f2404188cb167e22ac02780c9291e2e82465c365181a27040a28ba105663254ab8884d06221d5c4654be5893a11442c08b3f101627048ac965692032f442948b0917121f245a887e3009e2f945d98083064e055c0c0890102392d5ea9f8b56986354fc5dc4b3188a22cc23e4cb2b0f913096a47949501922f4c4558b408dbb289c6ee86dc935f33cc5084977a92a18c21f5c31707d5229e5e184711631044e089806f2d4e229c5ae89772a8a2cca453d6a718f2044c037836512ee229c29089ae914f2d844538b34935f04e42598cf3284a2ce24bbc1130c3f0e44258c327096102b630f80ac90c72bdc5ec804f17411b7e2908dd0852f0acc18b8d6e847301bc1b2863d047245cca4a816502ae15646e7851b013207041e382bb025e04c4b1c819d0eaa1d648ac87f11e0e2cfcabf8b40847318f403783650aee08e414b948b067253bc340886315ca2b1418b95ab0dbd218e783884d184a218c61887e317390a5e14b8ae515f233cc57b42979e0e21343ab8c251746187c9be84b3013225dc3c8423980de0d945968ac7167e0acc09c8cf31682522c19c94ef0d02318c14b8d89047234aa30fcaf7184a2e82089cb2b181a038c0aa814f0382044a1a9c3530c3d25ce0d68973135d33ce3578c9526ea12224a3c947270d33b604b88ed01c20704a1080108dc3052437045a9901a205c3ab87bf0b52592a671d48313d133661be82a7121132e641d884522be1cbc65c4ccd8f6a1edc3ab807e9973068c03fd15f034a359c03f4c8397c205245d348e386be238a51ed159270e28f257ecafd13e2530457a471d8e0a2be211ac37d193a1c7463541238b0a49fcb0785b71fce202c406805522b21d5cb478235283a048a1d6c52f013b0df41b485852c1e48547f3880b101a306c02a875712520eb404e44d786fa135a639c36d0eae45949a0819892270a9c4894c67a3ea23aa488d28d2756244462f473b98be548c49586a70e75316e03f9522918314bc4604c55a9062bf2489c32512260e8a621c0a301422982549d6cd152530c62978ba0985313bc95585f90889272e27789cb2555305629f92cd08812cae6068155029e2704071839700fa24ea3e4c0e302350f4630686da8067047c1e887c900652c8e64a8bbe964333fc5224b1d99ce18c2580ccf314612b162978af694d7485461d832f2b123f9a361c6c3260d28f64c389ee940b123c08349ffa12e3d2c1008e6a812f08b406e844f0162025a4e6c23f1e99272e301851888e715ccb5996b508e6009625d80249387550c40649b7881644224d7c1a9035a49cc6e749739b9e010c28d463592e618d473a4973a15231547224663a96a198caf790a8927f5a3c6498b149277340ca82492386d206622b2c5650a2924761ec84ec9223536c03f48ed8236046403c81c0918314cc58048bd80fe068a45bc4ad145122a603e8d82911b2a642f38aae8017) (ReplayFast.packedGroup 6 0x21c04e88c515b6190c266844b0ea251c44ba41378a3e013c09e851f1051031e19088f2815b147c02780ad026e1614405880d22be45643ab81711006031a0b8d15922be200c53f41378a3e04da09ec91314b504de09b8584815b147c2c4880d0eae04f4056954f1326026457b81c70bb902b628f8589102e1efc646851f0b12205c3df880d009e02b209ec51f0b1220343ab813d15ae04fe68b968e827b147c2c48137901a1d5c076cd172cd9031eaa78a9e815b1d5caa789932d360504531404b87aa13ac9b9804a811b40cc8f440578ae615ac2278688809f015c02780c7011a31e4061829512a225ba046c0ad009e015c318857d02b24a64063808d01da129435385872d0a20343ab947f15f903b606380ad009e015c318808d2cf215f40ac92990d4e03b4632815d06fe506c4269159093a27d450b95552b3208f2076c0c7015a013c02b86310afa056494c86a70a7212e428a83e5291a0324a458c9b06ee1c2c428872d092e19441968a06811b02b402780570c620234063c0c700ae0e440278c7912a2478408340c7815a015c0278631291a031c29c84b90afa056428a857310f201a407683d31aa9031e29c84b90afa056428a8397018e21e403480e5027902362be8159253214e425c8515031a1b9c2ba850d011a06c4655887900d202546dd408d8afa056494c818d0a7212e428a85750dce143430086bf0b66114c04a948c809f04fc046804f094a015c24e89f4809f171c0468057027e02b409b849d142e013c0ab9173064e523c2ac854f0192128451d854502e22174503404f809e2894a9483eb149504de046813f037204da10dc757101a5a7209bc057142e28c41b4831f00a621ac8c987b50f6e12048ac879109e6506a046c13f00ae023409b821b08761ccc2c3880b22b2325457495f50e260f0c587443b80ae14a41e189b913fa223c4f7421b80de2b6c4f6952911222b8a09bc08d027e015c09b827d076a086a09bccfd15ad023602b813f06d251fc09b83910876311c23a80ab0a521ab41e185810dee221c405880d19de45648ef87570fb2523c9ef819d0192023223ac3c3149510ee037952907d314a42584137a8fe04fc02b814b1c6610ea046c333026e04cc225864d065a1ffc6528791011a171425a83e888770ed4518404f944a013c503414ba8fe285c50980ab28fa59b209fc13f094a10ec0568587101620348ac87570296124c4c9809907863254b53857315e24efc0ab917315a632ac1dc855b07b211d2249c43b02965a9c1c88587101a4594278805715c64f04673862108e3055c4b9414b827e161c406875710161fdc8ef91590876015c056819f08e25a6c4c981330056026c64a85290d5a0ed40a5835518a9052e46685290c7a10bc5798dd907ce140c2a584930196052a238d41d15ad10ee2e3813f80ae04fc4f6843b2d4e0d544fe443b80ae27b413ec3b513e1052e3a9814a82830d8c1bf843b107e316209fc057015a11c41c896a7028209f41aa813e88fb0c8c418413f89e2015c056806f0a521ab42b083d30a8a10bc09f86390d3a49c42d691450cbe342213ec3910ae6287c13e815722e60c9c2ac855b094211f4521427d8a5216ec5168c95062e213c250872b14865054340813e828302b402b84712d4e09f41e196a7072215cc278852913721604516880b02ae45cc8ac8cab0ab24efc50783b9047255cc0a083d90c064a7c276427d8ae601bc13e8a1f0a522844b56815722e61a0465583b90ab2050448e45bb945a013c507447d8a8a48a40c48171106911c602b84710b4e284c23dc355147111c6056857309e218f42948585101a1d5cb47809919ce45cc2ad847b03a6325a217c5451191086e57a873315ad05c60c48865022504fe2a283d30ae633e448584e4827b02f4a894113877204fc0c240db862e1ac423e4057815a164c089805702e2086c06d842f00de04f45da8aed132a0e24161442f93822ed45b68c9115d9036e10d817100ae044c056859308e2523c0b2815701b60dfc65580bd002201f42dd81830622147c2174471976a2694576421b8f9201bc1aa805682e3015c0b8954500dd05c610d8057022602b42c98c0d028a11c40b88ade88e305c44a38b8a8437015c3e483eb00dd015e08980ad0b26015c10d84710c9217ac09ec13d184919264e085eb978654fc5d14471822602b42c9821b00ae0d7c238948f02ca055c06d837f195602f4008807d0b76060c188851f0b6d11c65da8b6d1b722bb210dc057022602b42d387c90436523c0b28157027a036c65580bd002201f42dd81830622147c2a2890d0b02202c40791590e561ab49ef86e30c1a46fa10dc06f08e214a410d87072a7e2ce210dc36514362b9459693df0156086c42683370eae067416282c11b6111c66188b9e827b523c0b28157064e036c655813d0b7506e66ef969c80af044c0568593115a0e140d985eb00de0acc3248471062e1abc9c38d2b02e22134427885110a605143ab87a50e5a1fcc98282eb0192015c0dc88ab159d06e60dc8365015608740ce87270fa221cc929832c88e32c2c2388b528c932be42388b408bd730340a28171173254fc5bc4593a91a037c06d80bd02b214e447c855482e30c5c1598914822702b40b8806f05be044c2c985eb138e26522f5c0ad05be164c089817100de1d742d8d1a1277d14062508fb485bf)))) (q (q (ReplayFast.packedGroup 6 0x4fc0278a5914b63c1c258884d14be1d5c012813a827f013c01383f106fe125c01280f9113229d2013c001009e009c52d80ad0f6e1ef43ab87f322a659b4aa785870262026453184a1010e297a056c04f2b5a296a013c04f01c20d7c01395ad0f6a1edc3de91590eae45943f991532cda16142c38131013202b404383b30942092c0a59251151d02b628f87572cda026402793872c7602b4a0d8a9302be1312056c7572a9e454c8b2835f157a02b41bf813f25cd0546676814b82a232aa056c7572aaa553c55e4027809e0d7c01387b70f7a1d5c3f991532cda16142c381310132128405680871501009e1bf82f28003009c02780010296057406b8587101a1d5c4c38b008297013c000802702825b1c21d89ed142e12740a541418282310c0b3414193b6275c61781408363520452d4027809e000401380d7024b261c02780d7142627c41c5836307fa553c0cd8199146604c42b986fd0c6214e425c951509ce282c0e989cd1ee5009e027800106be04940d8837d2d8e27b423a89f704fa16f4190863113fa23cc013853313e506c64eb84a52c425a02092c125000206c411e96c706fa16f437e8a1f0c62009c50a8533122506c60d8823d828216dc26a41b1ad8e0eb450c4125835e013c00089db024a06c44f4863d085e28a43e941b186fe276c1af9621128a596c18f813f858a08f2092c9db01f2278a06bca5d29022772069c74b16e9031e3ab9165193a2dd48c58bd6814f2d142498bce805700ac2f5889b199e2cf2015ca5d14de2a742d48dda8003177409f80c70056130c1c58001119a2bd456b8ddb093a112c1b286fd10162034b1196830f5a457c3ab80d701a61aa4a918199024a12da000c369071606c42c396232d06485c405880d01ae034c246915f1ace1d5c3c895232d1e19c427f8125014e00020d8c5b7121a1d540d845dd827e013c063819194ba333c54e413f809e031c015813f0b66064446785ad11362d120c8c57f0b8e14e425c85eb0c02177431e8719113612840c8912a8c03226c59d45eb91362b1a2eec5330b0a202c4068c770eae312c6e745c787161f9c2c2880b0b8b457c8ac93df12e116ce2b98a6f07121bf4550853909723c1c258884d1536250c0138aa489630e244f2413f818e00ac04b84b1027e0e2c38e8539013a2bcc29984a10c3630ec82281450d4e434c535413f827e16ca2ddd5450c6504fe2db8755027d16de8af9159100516ce2c3880d0eae04fa2d6c0830a8a0f4c68a85730c7a24c46b444b18056013c0638a7f14ba12c455288cf23162a6c4178844896318f42398aa12d3a202c40691590eae488cb47864b01320a4c3328477256e045a239c63d0a72009c54d853310e61284847880d1a0e448a09ecccf14b103b62998b7e818f031c07684730106013c1bf84b106be16b409e874a8b5b16b41af837f027916b6017889915b512c61bf83f109621606539889914c111ce063804f06fe03b424b81cf08e612c64dd8dda88e712c4227c89b168d0f0e2b083c31bb620343ab9165193a462c53443c3954e272455b40c79baa031a11ad66d0eae1edc40695ad0247376c54140c781da16040918235018e14cc57f8c0b2b5908d61af837d0786147c2998d3506fa1bf419095ad08e62f9a091c12315b214cc2274123824614cc11a8b7e82470d7c1be81228b03013c28641418b0e203440b87bf0281158652d8a83134a2a2a286c50d0b0e12742508aa68a1b203440b87570f7e56b426b41418eae59b40a0915289af296c64e8a82818f0df406344cd853a1cd21d9c4a107662a02076c0ed099a226c21d802e899b00ac076804f06fe125c012c04f01060f4c2a28d152c22251409889d1004a544a24bc3f1092e12c62508888892f29c444c8a5e87e3296c44c802e81db00ac1f880ed0eae20342c384d70ea911ce3da8c6712c50fc604b804f06be03b43ab875f0f6e203442385850b0e147c1f8892f01060f4c04e843f1a2a4b4423982930ca6006c2948ac087e31284ad68a80832314cc59d40578322015a09ec3211249027604183d32a2a10fc1f880bc810f1514aac402b827a05c401580870139124e1c380d90942588a04ecb77013a2f24041811708a702644c983fd8eaa1d5c8af9159101a09e64018586813b0ff4b0a40878a5e00ae09e802b0b0a20343ab9165013a2ddc57b8365010e58040e382791c3a3fd213cc6f5204218f45ee409d827a16144068757013a04f42c2880d0eae553c56b968f0132580409e8ad70b0a20343ab802b022e1f3c04184a1147d05c60278170813b021c04e413d827a09e4229835f06fa0c842db89250106230223ac37d2a9e1d543ab915f22b220340d28c530e19114e0e78add0a5e113e1af837d11e61614188880b1836558c56a427984f210ee1be95770f6a1ef426b963087870d7c1be890911e61614405880d0eae06640cd82c11b9109e61d68cd906be0df42998b8101060c9449241b98a522e4209ec13d015a0d6c02780f914c60a9c1bf9681074212843db8aa90eae06c604181152d1d02b602780ac827b20a4027813c815b14bc542402b8a3e02b40158585101a1d5c08f417194fe04de07c8a9e823f021c57b809daa9e2b5a043cc9d12462f4409c8b74805702b428f813706fa161440b87bf2aee147c2c2880d0eae583c1be8fe700aa202c1af88f30332066c08f802b04f2) (ReplayFast.packedGroup 6 0xecc299804f0096014c1e88ce32316092c42243d18096000402783710e265a9caf280c31c5a0efe0e38ea2876752044ef43ad809e06c2125c04f0fe622dc2c3405395021e3c4ed404b804a014c2a280830002375408e83b300960c9c0df824b009e0efc1e8405384960004012804f00a62a04557868d2a8a0d546d28a8f155604fe09883270c45014e299804f04961614406875722ca3274029813f0ac1014e027824b0a66161440687572d1e02648b29601133a4f040298a8a849f1cac1d64053804a013c125824f029633b429989c900a5093e29989c9094232da125c001004a013c1b887132d4e15d4a94931b0e024dcc340824b0a660cccaf48a808497093c125404b83964a049b7804a87a315843368a8a804b009402783d114c62b7400083d9162a2b7446d83550b750f661b887132a524d9c56695f115d50f461e8802501f216e457143d181f20004389837126ce00942da8ad4875b0c8cb1540cd8a5217f2012d481009e000401280cd075a28641e896a714a209e613c918a87a32c843ab880d14aa161a1d6d48113c509e641d884522be45643f98278819b0eb406683d907a20fc429f869f13090fc6aa4852f106d0f46066802507a10f660668025020e1484a4183d181f2260c50f40cd804a03341b1852f07a1033600096a7009e06c41ec852f019a54a401743d98a5e0bca0d8c1b113b50eb62979483075a00941b483d10f26287a1d6c025075a520c1ec8a14875b00941d680012d4e0bcc1ecc36307a304e40c843ad895a207a179c087142d091e1238eb104863a5a123d0211912426a012c001004a147c02783ad048e0bcc0418dd5023a032404c83b3064e06fc94083bf150a2dac1c18d5d127d0bce12383ad004a013c17985290a665174554898d17e24b9c41d9159270e18ca005c00b03150efe0e38dfd1e8607d47a243b38106002c6ca43ad8002009402783712d4e54a438995e5066614bcaf482f28667020c6ac8dd485e714cc5c042478a5e00920dfc067185106464e1858481d70e2c1eb40538fc629ea012c04f05e60004075838d00a6057c193889f26360d6419d83090d4e5a34012819108fa050455e402595162a1454080250d16210439583d081d70bcc0df87290b0a03e4075880a837f013c17981bf048e0dac1998583005d0cce000838f0b0a202c4069165274654345b54247a92e2dc20dfc1bf06d2091c0e3914d05aa26fa075d15901d50cbead78c4e85e700041b896a72a521c4c98d95e52bd2092a127c97f0ac629b2125c02f010e20ccb4a414182720502123cabd13322a620dfca8b150a334453e405380a6021e05588c280a7013c029808701f206fc3948c04837f091c55e868d06465102043c369010e06fc5428b95125a0e2c39e41bf837e091e3ed8584837f1e4c54540538002013c1b896a72a524c6c12381bf01f21d745fc8053176506fe55981bf1561091e5b48a8317121b845c541bf8d2204e446b87f50f3e51120c8caaf2b4a2aa20b8c323038e0aa463a415d8bae1a720a0c691064618341279444827711943324125a8222f82091c363038e50ca08fca5b139229a206bccf7048d031e1bd8a7a810f2e643c98b908057127455b4025a7462a2a011c5392329000601280010192013c011802b01ae0574398402b809e00940118191010e0004064802b01ba038405e838b2a424eacb11832f0ec6457c3b4876b121a202c4298ddb288e2bd4240854d09e62f4c9c380c702762e7a043c023004a000406481712496047a011c023024600940924023800200940918141049659e406481bf0716069419787630eae008c0cc8099026214cc0438600837f000401281230282092c2b980c901ba038405e838b2a420cbc3b1915f0a3e1d5c40580230132021c97b83d9002212f44a181be8497032431e85ad05e6092c070806500d2171c9d585391ad90bce0a5820506ca0e2ca9093ab065e1d8c35387e10a3e1d5c0a9819b134e4a5a102cb730bce2d920a0c123004a00040a0802500020324b3c8204847b03e45ee420587165484197876322be1d5c8b28023040a553c57b8bdd2b3253e437a420596ee31cc5be4141819215dc31e838b2a424eac19787630ed21a9c28f96152c722b143ab88532d1e511c04c864b08f211dc332842b2579048e012804f000229fc52e80d702e20d940918aa5119e2a6c2508587101a1d5c8b2968f0dea22ec04c8621126d048e2d685b315360384250824b08e634740a58aa10d820efa085ca7f153e569455240db805e553c59f40ad831206042a2814280a7052406d4025815a014c00080c906fa06948af87b52d8e0094abb89ec815b014c00080c906fa06948af87b51bc9014e027802502820094027805313ae267c0568053804a013c02987b70f7a1d5c3f991532cda50ac45281310132278c2c285870a3e55645144053809e009400080c900a60d7c4ed80a12856115c15583a502161d6c199877f040a091a012c001024600920e9cacb09262bfa0b3c49d161d04f624e8ada824703241be81a511c6583a012c001009e0094091813d14c2013c4578a58827b013c01280010246160460e813c8247013c06e80e1024629846ed88170f7e02b209fd18b156d048e027812306be143411a80ab01f249441da85bd15622a445598ab7017a04ee0a589bd0021048e26b8027a3a2048a012c02706fe)) (q (ReplayFast.packedGroup 6 0xed443182f1232504d64868b3b08a21f9c2c99614814f0004053822719d604d41b796a92a520e3c439880b101a46acad7888c826b00040538873101a1d5c09f8533000233ac4398147101645648af9497032e400c495838b282247d41eb89d312ba2f0c09a87c10a7223aa0cbca7f02ab16f45454147902e1efc4069165101614cc8c5800119d656b40cb9003154904fe47d80090132264cb36820481b7190406d40a7814e12c401740a780021aac05340db828e5b2a053c001027e036c05396a90a6616144069165231622342498778814f14cc2c2880d102e45943df918b2b5a029c55240db827e000431f82d901b614cc2c2880b102e45643df95ad1a15036e0008365094e161c40687570336026413292010a660d942c3880d0eae066409888170f7e56b42288a6f01b61b1c2e3413f800204fca9f8c79029e032413c8154827f04fc2bf871908c1065ead689d2827f0d942998259027e14cca4b84a1166104fe000863f06e645cc2a789170b0a04fc4058d9322b20c440cb8d0a84b314cc000863f06e60d942538589101a1d5c0cd809904ce0d2c1a2822929160d9429984a70b1220343ab819b0132202c8ef80f90b5e1224291825900fa15a20aac53313921f8c5ab414f86de0e441d5930502aa053c0b98d2884f32724439880b23be0cb41f388ab16c109661968c7b1369093e59f88ab17a1092e53d88ab156d04ee6ea80e104b2020c08e80b51942089c05c836f2d524e441c7813b0caa197432d885f04c60d5c0c7935b025630540c1413b871e089c00e8d4f09de183c09d41d38a8a36620d0c63f05c506461f2966080af015c344418786ca0b520b3c36b0c4904fe1a59536827b0774458412d8a3e0b4a08fc6ab2c01033632c85ce818b06341434087805e2ca2025c23100950146096867c809f0dccade402599d601ba000c04b010e0004012804f112227b48c58bed1089013e4fe873315c500960258001010e01444fa8b0f0da62b6a000c087009600940288001010615140278dd5023a0324a69808f017a03140c183d5028a13ac0d096510d021d8c09e89d502cd013e0008083010e012c0278a5b14d204749d2918a8003012c0278051010e0f0c08f8001019a2b6446980eb9b8e16ea066c4a70b0e20348b2918b01d500060258001009e009402880870786047c5838ae306ca129c29980cd292e064458c813f15e1047e5878adb13922bfa043c08700020dc40258051023e1c4c4c389f51136376c4f5880b147a0c9c80e411f80020144027824f0002021c028804b023e2bfc3b395291591047e000808700a2012ca94871303a6129c7e0408780020144027804b14b629841b28ddb101a1d5c4819653010e093c52f4087809e012c000805114c2127429984512a522962029c54507a65a6c4c9813101320bcc67c85d701190146043898704f2014c0288025009627f446789f2810f09e40298025009e012c53488cf14bd014e02880250ae6013c025805304f2041c25c8539023e14cc2c2880b101a457c4a1808680a7013c025827900a6296c1aa8a68810f53cc4fe4051800200940c380510ae6012c043824b15b22c0cb5384b90a722c1c4a1918b101a0d0441d424b8096009404382790666092c0284333963214e4299850084f35a9c0004087800200940c3804b010e2b641aa96a7160d021e02880538fb61a8a028c04b009e0004012818714be296c4e496a714d1012ea40804b04f20ccc0288053010e0ff464e4087942e21d42dd8a4a80a70fa42948355010e292a028c0250aea00041b882790666030c02580530e261c04a27869700a2183c1d980a128560efca4143b3804a012c13c8333000215d4389944f0c420dc41d943bf8eaa3b4c8ac86cd18bd0ece3a6889b142e281c1c793f526ce2892199c04b06d2009402980012d4e09e4217863905e604c41fe819885e7151467c951309761a7213cc04b004a014c2a28083030e375408e80c9011e0264a69968f017a1d54a8e8182849f54a419941879baa1fe4047809d810615141e9809d087e31042234053809600940008053030e520450a82f304f2093a1a0c5b70b0d0bce38996a70aea513c51d86210e99093ea408a42830f012c0c3824b939203ae29980ea830f012c3c7836900a60094000824b143e14cc306832303221614098880f0e561b8c35385851016457c1c594970dfa548c5168107028a0c9c29c851907ee061a125c78f00a6000401283710e265a9c2ba87010d0214cc1798585049e203a0d8c62d1e95014e0258369004a092c02989a503620ecc1a08763101a161428f918b0d1a21044228da50f321cbc098968f0132046406481a1034a051419881850622071c16843b3ac02011429c835517cd06c60258053134a092c5bf960106821fa2029c24b009600040d880532bd21c4c0e38323188a3d1c5a78327074e0eb69fa8bb080a7092c0008025038a5804022805317d6147c04341b183622e1a1a0c3690eae4594b478c8f0de9092e02585330b0a202c406915f0eae0d04b4741b18e2654a47bf829b005d014e1b887132bcd012e025805303620eb41b18025009e092c346918b1076210442291590f321cbca158323038e51141688131066a0cc431293df13c25454083424b809606c4027887c8363012c0008025009e5a9c71680c30e2606c42ba8371285a0efa029c04b009e) (q (ReplayFast.packedGroup 6 0x169c50940bb81d21bf205cc36f026d027e04f852900a9027e004809e8037006c8f1409f8172027c017800100aa1614405880d22b21d5c4c98099192a036c05d91c7145a190407c40db80aa0d5402a85851016456464a88170f7e56b45d340bb805e0dbc46f8584813f027c02a83b500aa0d5405d80b901b61ccc02a858510221f54406875717ae014c5e784ad0561036e02a83b508f5032e3648112817700bc05c80bb0b0a202c406881722b21d5c3df836500aa264caa78c9501322c8c0008d3d2aaa188443391c7174102ee1b2809f04a202e42c2880d0eae553c8b2918b17b902ce0c68393044e0dbc8e38357017602cc15d81b5184e004205cc02f0002161440687571326026447d409f805e3a24000409b844e0e4c3f580c1044e0e4c3f591b903be064c078826280df18fc48b82272a6d00be0178055800200242e4402f89e200bc085800106de10a2017c02f00de0ed40008055005e0024085806f1406051c43886411016203440791df0fee1d5c39589932d36045404d8cf107ce149c501814705fe23dc8c886810d5a1e7436d85030c9e1934305854b096a167c6d980cb0e4d01560178009021601bc09d800101b602e409f805506fe2d7404f88708173042c017806f23221a041da80b881b7042c01780db00dd051e3998b3c827f0bfc5a286df167d04ee085802f00de002402a8a08826f4c6c673410b8712000400487dc805f002409d8137027e29ec017810b000104fe00081370276276401785c9076a29bc4ad96a701b71ccc06d413b9092000209bc87b000104d642993de8267133456f411596765a6c4c9854507a604c404c808c82170d542e440f992662ee2076c5f9061502e605c8b3e81bf0e0c1b2920681b735ac5a840d386b60c7c156839a818f524c94840a786c6071c05340b98a42253a053c2b3062a20f202ac4b30a52096a015c3f526d201a40d44025823e5a92004c001004a015409d80090172031c0008055014e020c355802b16ea24845b28b7d0d5e1274608814680570e2c015918b174e2f5c3578cfe818f029c02a8083018d02e600480a700020094113805501060e4c06380b901a62ddc297832e81a7326411e40b98726089c041814b017203b2063c37d064a2532004c0c701a6000401280a711f6002404c813516ca16d45bb40d3814e0094000845311f5029e0008055004a04ec000802519d6029c53f80d3014e00040128ceb02a9034e000802519d600241bf88fb2a5a13ea053c001004a33ac05380d30216029c000802519d6034c5529545151a462c422872f00aa020c06d8c9281a7029c000802519d604dc063c001004a089c0d040a7814e03e4000802519d6031c06f80d281db045c14781dd0041037e000802519d6015404186ab046a036e05c811481a70d941bf957924a22a62063c5bd157902e607080dd0106151405e814b19420f54a4884eb088e057ca4d82cd148d029e0008025044e09cc67588fb013208d204fc365101a334c40b402b907621148af872f034a393c4c94027828a074a012c0550106000401280272d520b6408e811b01320324015802f070e06943b187690eae214c649938716e100ae9258992804f00940e7802b004a0e2c02a8083004e1c1444d88f70b762d12015c0c7004a000401586ab01a500ae02a8025018e00ac01780010c7e0dcc0cf80830d56027c04c826704ca045c1149355019203ccb07814d0a5e06e2015c02f033e00041268575122e00ac04c80d3013f0d7c13a966c805718fc1b9808304ce099408b822901e6000c99f402786422532012c0550002020c06d802b2d52047408d80990172032404f80250496009c649409f93261d543ab875f22b22034423969d23164e1c053402b81b600040158025032d00ae00080db0d56037c0158a6f154a2a7426783bc80570dfc04f95790056161a06fc0f900aa0004041811d02361aac04c80b5015e032406f899301521d5c0e987b72b5a093a06dc00105b20004063802514fe0004063802f004a1aac4578a82818f03e402a80010d56031c0008083023a046c05a80af019202a412785450aea074c0c1891700d2138c21f40c786420154041822b023902a60de88d4814f2f0c63c8a98813f205c3df880d22ca462c063957680ab0004053809f19d60154b549529071e02a4ab083ad170d02a60998a8080ab029c04f80db01da000467580a900aa04fc2e693870d5e25945e78537028f0db4488413f976216f45ce4055800233ac054838b0d560152076c00119d602a41c590030d56202c02a85850b0e127407640db814e000404f8ceb044e23ec00482730132312406d813f0b9a1abc4869682827f2e7409ac3fd2cd9036e54d81b3151d027e0538001013e5aa416c80db026a073c5404135a75e1bf409981352a8a25242dd413591362d3a099caaf2a8a2a3a06dc001013e0b64b5480a7004a31e40a786ab0192036c099954511562ea2099c8ab17d5036e5a58b4f07d62cba02ac6fd00aa2f3c4b285ba80ab16f402a8bea81532a6c2de8aae813f04d42bf80a90e32029c000809f0c8202e43b080db089a4822054c0a7026a000431f809f036e4d6c99b409fa37e04fc300844f0e9601562e686fd06be0c84ad68e4712d21d3cb0e87b5013e02a40998055255e359c3a9413f953629c44578aa6826b029c00086ab026a000401283650642) (ReplayFast.packedGroup 6 0x472c4278124835709d4552827317c200945e783e704f22f5c1c5852b0d5a4f7c427885110a6472c39687690a06141c2a584b30356320c5ee8151168909e60128bcf093609cc5f08025179e0f9c29586ad21fa4ea48944275800209cc5f08be30af6503c5eb813500022f8c2bd85c084e700040128bcf17c615e4a078bd704e62f74298849b1f6909ce000928917c509ae29d8579281d00960008be304d623a40bb8025154909ae0008be30ade15b45eb8bdd04e609ac5f0427380022f8c29d8273154a09d462f86a70d5e291c0af8ba684eb00045f180830ada2f744268757023a02649be8b7c8323214c3b488510e5a0364328869503221262139c00117c615bc5eb844b0aa24dec5a2827317c2194478388510e5a52346ce80c9050509ce0008be30ade2f5c2b6813584d62f7204fc0010d5a2f8c28184b30a862f72012cbe1071604d4000802517ba2f8c3fe80830a8e509c5ee838b028a06241888c570d5a027a012c00117c61da41c584f10a821a942cb855b01061ab40138b45004a2f5c6c583d30cbe345468440278106375406480e101ba009c0d340258716112c32880250e1d09ae6a98aa500022f8c2bd880917ba4ec45d3937b168a0e046af412580022f8c2b794610249096e03183f884b300046df4251aa8a021a127c00114f22a5c5448d631585093666f824104863a4a125c001003208f45518b43070e2f7c009823b16f508f6000801917be000411e8ba500262dec1c2823a847b00040098b7b13822d0c1c4823b8002557c5f14141800256945f7413d86fe504c4934133872607f467640db88963c1c012c84d10a2214c3c8872d0ed206aa00cc001047600640098b972af6302200cc23b0032036c3e3937b27620094674832112b20d7411e829d0a2e1ed40258da3178500969bd93b112b215ec5b68b2717320c6c14e8dab10121a1a00cc23b01b60064012813327c6150c2a38ab902822aaa099c32106ba219c3da87b722be1d5caa78133034a173426d91932a4654845dd86a70c96051406491890b6e04f20d2c54327c504ce8ac93e30a863c1c5ac402581b608ec00c832106fe55e4560886718d61ed4600915f22b2200c012401986fe2a1c2e68b6d02662e649f185470a8621a4593927d0e22077400c8b8a826708c4493915f22b20694a2380c90c9604cc2db8b2711b24b44495423b8476036a124c069203508ee1bf93df10aa1efc6f2423589ea132c01641cf86fa0d7c4338ccd0e9d036e0e780db046a00041bf823b2af2302211dc00106b60dfc11d955f163633ac6a28b62847700041bf86ad0642557c26d8ac2846b00041bf8b9712722e6c57086ad27be0db422d884d10a61d5c3b48235151233ac6a28086846b0db41bf8248827b4b4446c40db839e04f406d835f17322b7c11a8a870af64dec4048b27172208dea1c8f06846b17345b6823517224e8c41d8c6120062c9a11ac5430ada20242ac8943064a1edc43340db846a036a0d5c6950ca203646ad40db86fe4f7c42680db15c608ec2a1856d0356202206dc35f06fe4f7c42691650eae1aac06d85430ada20242ac82370de65774340862109d231bc098819d0132557211bc6ad046e2a2a06dc35f06fe4f7c426892910a61da43ab86ad01b6116c5428249917a4eaa06dc37f01b508d62bd8809046a08ee571845b15b908d61af857b10124dec1bf86ab01b6116c6a28b24835715644a1413d839e04f41bf83b52af22c6209ec6ab03560ed411d832106b60dfc09e85cd10ce08d4abc91930f6a19448018b60827b2b048c5883b22b24e1c3868f07152a192c53b814b044e0e4c8f582910eea0384650813d04d508ee190837f095655e46024235aaf22f0a0d5d3b119d615ec36081ab047617041908235047b2d645b08cd5166908ee28f8543046a2d644c493ce846b0c841ad837f1e0e2134427885522ca1e943df918b073a09bc5e141aba7620c841bf89ab27be361c426884f22ca1e940d5856d23162efc1378b5c83571ab40d588e924ba0fd428f8543287a21dc3468d6117f908ae010811c84370f4c6c586f909c9081635684da839f000400993e50e2249f49f188a10a86073c0eec63d10c2146c46e8dce839f073c56c8adb09363f020e7c71b076a2c4205dc0bb154906f601786bc837306e4542868b151506e63468b48836f06d462e8c8521ae1b448a341b58d022004642913d0dae43620d9c0011c322f6a0d4d2a903374c1c28c41978002287469d8a2a832700045c28d3b175d055600093e8825b0a2c09681551a46105c8794155884659c20a7c00116f61a445ed40d580021a7c06a414d80022bec0e38b7a822b04540008d32828f0004124413f8002577a09dc00115f60aa451b413780020c941918b7a821308ec34c40fd81fa04040848df8822b000451b89fb053a2832089c001179a0c845c2410ba7b24caa07cc65f0dd103de00094c91686208c5d240f1967612545e340e98d3a18eca9b40db971e519c5ca40bb953a1ecc52e40b9862e50f204fc5252879016e0008ba51b5e2a8a02ad4b30de5012e18b95aa805f1ed48af8d2e80130004004401f800252da004c1c715dd0006004800100aa007c05c804b00aa00bc06d889106da16f404f89210a521ab42528d3d00b61a0c37b402f813e036c01780f716f900be02a821b005e000447d80990176015206dc055013e))))) (q (q (q (ReplayFast.packedGroup 6 0x22a42608500856f4db403e81110e6d061e38b8186852301e4280428d856e15a421285731cb9061e1d8859702fe046c9e9803b01c60c1c69385f90c6905a62d296d281c73374071416784f64a7a0a8c5470ff2020c056811a81c7038c14681690d4e059c1e88c5f109a45940a8956105e9054614681690d4e038c1e88c5f109a45949d0815106a9059e0718291051a059c3558303028e061c0a88472860705a43538c5f109a45948c5828c82cf038c14681690d4e059c6da83d682cf0a348c596a91076456407181690d4e059c62f831481c705a41c780e32aea0c0a0b3c291051a05a4353838f26360cf4181883b22b21a3462f8166860730348f98ce482cf189c1b381470bea0cd40b342f5870e48841c0429186224ba414681690d4e270419183d1070e317c426916529ee48841aa815107010a36000832f02d21a9c1c7931b067a0dbc18f81c705ea239c17d828d051e0a4415880c90c960e2ca7a952085eb4c6c1b7816926d64dbc99483c106060bec0c04169864e05a20b0cdd325cd038e071828d05ea05842ed43078cc64dac2c094c703d617c2146c39301c64c1417c8ce48077072c940803b0239093613d929082d30a348a0833d271e03241c9833b061205143f28371076205a438b82b12d2e1da4429941102be0faa0b4c3b10e2e0a348a0833d0fca0e4c19d8309271e03240b4835925d20514346918b107621048af87992d2e051c19182d10662557c0af842882d30ec438b828d22820cf49c780c907260cec18481450fca0dc49748775065e0f441c396970ec61da48b2885325ce4f049108c5f28221b2c279862107020d04a8f824d016e05a2146c28d076109361268764851b45041b7839306760c1c1468de30cba137e26f8f4f26063d1a22ac32f076611541588137055a0df41ad802f805e0e6a22ac3b3055a0cbc07a83b3026e0e8c3db87572a9e11443da915902ae26aca0d86310d4e562a06bc13701ae0e9419940d7826e0e9422a823101ea030c09b80a5029a04ec06b813908c2167c022932926d615146a4839c8b3f03d40528231029a04ec22a80c31d21035e1b180d70339162605080ab092d161e1b9827a8b0b0dfc1c482ba8b0709e4346829c8b031f0c8214453810e553c2294475866611f447a846083330d7c8f38199070204e423a40d58e320352150c4d709320a842584489875a0b4c6bc84888aff0ccc23095a5076515de2468d4108c915ce2b484091cd915a615b8425083e101c72f4425884610844db430f80da0c3c3e293a8856f0adcb138425081e43fa2b1c551265d1586a018cac8aa71d0cb4c84448037006c00b454d8032315a2a0c56f123e373c2ad94048a77154c9794537948e5182299c56f2a62503a298c83b108a457c3978cc326e259b2297c37f245d0ede2bc853d076d1216021811c86a3130c2ac84e91972507a0adc31f00020cb2056c111001500fe008803f02b602b206bc75b0eb21dfc3cc80d6867f1e34297800309090c16298832706a20e3c19f82911a9e019c41385f9090a2094182433f871e0cfc1d78531064e4b1c32e87228a630e3c19f83aa8a5f1e349968cb08a530dbc8fb40d987a2036404345278e321a7c2798fde8a43552c17944cb8ba6176433542ef909a214c9d5875722ca1da49d08c5a84a3007c000825108f60f542468dc70995094600082ef04a20facaa2834085df0ac42538d6307a10946000838b02920bbc12884a485df0c440eb82ef1e721ea40b9876928d6046a28bd62d2521050614e814104f11436260945510420cec1314507867652a2280c1730bfd079603c81e4887310e401e83e0895f105c25740139f8613dc7d440018002004a27fc0011ae513ee000893c89eb000461c43c580020f12257c001095d13ce00095c289cf0004a9d44d78002532226ac0011a6d133e00091c0899b00048ed44cb80022f02262c00112a912f600088e0897700044e744b78002220225ac001145512c60008a0c895b000456844a7800229e2252c00116c51286000890e893b00046014499800228da24bc0011491124e0008b36891b00045b7448980022eda240c001175d11f60008ba488f700045e244798002293a23ac00117f511ce0008aba88cb00045de446180022f6a229c00116b511460008c06889f000458b443b80022fca214c001157d0ff60008bfe87e300045ef43eb800230221f4c00111690f660008aac87af000455a43d580022a5a1e8c00115110f0e0008aa2877f00044f343bd800225ea1d9c00117c50eb60008bd4873b00045e6438780022b821c0c00117190dae0008a1c86ab00045c9434180022e5a199c00116f50cbe0008b9a865b00044fd432b80022bba18fc00116350c560008a6685ff000458642f380022bea178c00116250b560008a5685a700045aa42cd80022d7a15dc00116850ac60008ac2853b00045fb428b8002265a143c00117d10a0e0008a4084f300045c2427580022d32139c001160908261b488c683470e2c477884d0ec6317c0d186a70e3d06ae0fe8142826b04d41018209183d04d661b82011aad049604781112b39026e310863b0116026a04fc32b197d00960008be30356009429e8be0804b00045f1809f154a4dec5a281ab0a3e00945e786ad277e213c42891cb0e5a259a04fc09f00022f5c0d58be30a8604d204fc025179e0f9c0d5851f013e) (ReplayFast.packedGroup 6 0x149c7ef857d02b219cc94c4155816604fe63c8258816702cc1e883d5004e0e141b2918b2af220ec1e181298d5e0e1418b82b322b21e8402587ab0e120bac253821928b102ce00d838b0166123465f876322ca048e8c58026816752ac067801b896e02cc1df801b024612d200dc13f09e204a400d80b3077e12dc1b585bb05aa0554196837111060daa0aac1290036352a09fc129003602cc1df829506d6371c16a8371077e4d9c94584b4825302cc1df81370932219c3da915f22b2006c4018fc080370dac09f8499032e04fc09b80b3077e12641be835f00361dbc258401b872604fc09b80b3077e12641be835f073e1edc3ab954f08f255e416a87b512c656bcab182fb03be0cf4113822f003611ac094413f81660dac1df84b70e2603ac16a4123804e0db427a954505de4e1a059c0b300b212641af81370a5e1ab44bb40b380b212641af81370ae501661c880590166467419640b386d60d94059918b0d1a21043cc8323038e0b441988c792abe0a52059c05905aa0dc4a76405986d60e4462382d523161a3441d884122b21e64091832d06de56547839387096212d411382f700b214a412e804d0165048e1938123096904a619684991a7e125a077c7110b1d037e116936c81a31c5c45040738a7a060a013c073004e034406f82d9004e03d403980d101be18fc27380ef054223ec05f822701320034ad8804105c6496c49d83771c8e11d207bc36506be0cca077c02700e6034427380f501be18fc07b826511f603bc9ad935f065241c4834845f091103de273863f06e60034ad880f7017e098c0f082292b3a0ca466d40f789ce18fc9ad804104a64cfc0e882e30b4a16840a186bf06523c6c83a906920e6134410a40ef86523aaa06fc0f501be139c09d813f01de030c09480f712364ca49b596931be503de179832b23fe0bfa06fc0f705fe0e1c19583710e2640a406f831481ef03d4154852481df0e0406b83868013002424640d180e65a9c01380f709ce06ec8c8832904b2055426a80d12afa00b415686af0aed03468c880f50a7212e40f180bf01de034476f41e3a6b64d648f4415581ee5a9c0aa41bb804e01cc07a96a709ce0ca409d8f6a81ef5a9c194821301ee139c1bf81bb02b2087449a919109ae55f4a4983a30aee078c3da87b70eae114c0eb904b1e6e0b941af9282843b0dfc27380f5027604fc1cd87b522b24e142bb41bbad4e03d431881bb027604fcb5384e72c0d084e07b96a709ce03d431e82b50652007c3608fd7037604fc217951f2016084c0ec82451d7a138403a8e4c83775a9c273893509ae06ec1d140f7ad4e139c23e821f06521abc15a86c1043a24d407b421fad4e11d210ec14d2a3e402a10ac6af08c904fe09f83650665084e09b82f324660caa0ecc39d246612020ddc7b522b20c0a068c0cf01a2129a09ac2cd053e113a066c0cd053e0cac18b8386825303d428040cd89260c5c04340a781ea030c2808e8080e7009c053847b063a03d419782b30d5e06ec118836f00e60e3c11384251b12114409a812903b2098c9018529019a18ec0069505011e049492d80bd0086084c36092712335084e816820f1c45076601380f5014e0cbc23d86af037601cc118836f044e1094159831d1b12114409a8129071e0d941c284bb0426022402081d10b7e16845008d4f1fae192c387884d109e1e5c19b87a52b6e185c17586850c5207641384213871e54448e3873704aa0334ab280070c8904a6113838f06de179410981292a22471c39b8eb70cf60952094d35b01120104a9b81d10b4a28046b2835700a204a415f8d112b61084e2f28227071e0dbc9018cfb0a523ffcad886c4826b089c1c7836f038a098c9018529019a56c400685572a0a049409a835718a222fa039c32f03760d94053847b0d5e0e1415984bb094a133c15189c511721e8c3d382190442088c3ab87970eee01cc0e2852912061272039c36505660c74adb82cf042a084c347860900e61fb20ddc47b065e1abc159831f06c6071c10e84a5014206ea10ec0a708f60e3c10e83eb18f20ac419795d5063d0876197831f038e0aa423d86af09e21b047ff80a125023ada0ddc9c51a021dfc3d340a788f60c741d982ad06521c6483b4027814e009c23d83b306320d7c2664027814e0b5423d8027063e0cbc0dd83eb062e0accab88385198a4f7c0a282b1109e21449828c0d0f4a1e0c06484a50ca209bc93a41bb814e06ec427847b0d5e31e462f82b08377029c23d82d5065e009c18f8c79056212ec3cc87a502461a3c1598317038e0d8c16783830d5e1ec417582ed043a087c6f34027865e0c5c15986ab0d5e0e141b795f1094a33ac1c782270562331462f83eb109a213c42987970f4a1da46c682eb05da11440ea81450a72009c14789f903ee037407080bd0f99029e0dd82d900020cb4b53849706e21c4c25a836b06c616240e380a708f215d4a2787010c421a04a19879b0efe51d4a9484b08377000425a849906f213d4a0d88550f7e06ec6f2832c8377000424c84b509ea0d7c09b8379283621343cb863f06d60acc44281bb0aea11e22b9c49909ea14ba2b4c0d1057504ee156813a8a4b030c73f85018146162417f44cda4660eca212c31f0132028c13384cd09390d563458525287d0c1e1b689032aae0cca181cf07113a124a116c079071e0d2c19e822d0756)) (q (ReplayFast.packedGroup 6 0x69e3e38112832f1ab4318407f834e06bc03f81130af2518429e855118ee065a0d7c11306fe01fca30853d25d6154414c8aaf1552461ca0c8311063604c42ce8020834f044c2b894610031065e3aa87b5032d05269d880a88227044c0a481af0505044e0a4828304f20e6413981a7053a0dfc08995ad18461ed414391591e0e24d413a41a786fe069a0a4c14900420c6c0008399053a0d840ec414980020a740dd83d906fa0c948c381488377270413a837b00020a740d3d57904f1065e2e6915310ce008409883110b39064e5798ad9076a2c0a0c3c71726f1029605281530eaa061c50a91e716e5061e05281530f6a061cad68a2e830f029469681538716457c8ac95230e1650440a286a7079618c2052c0a504e609e41418153073a32341ad8193182e1ed4801827482a70a0c13c895b053a462c41d915f22b254846d094470192254c13a40a5ac7a1edc0a9819704f256b41ce80a50aea0dc413c8283046250b447240a58506029413c81870b06210442187990efe05c20cbc1530002063e4d2829c82a758f43db8763109a32743af88472442063ca9181450716504438586a707962fd40a98de51795054e9138152831f32743ad877f015658f43b19523028a21341c594110e161a9c1e581070c620a546408b830c42331a0c3c29d04f2189ca184153830e1c549bc8b4a829355e40e7407f864a0e641bf810b0c622fd41b0839f0f6a45640a48aab06c20dfc1cf87b50e9e1edc3ab91872af201fa0a4c43b26f63c1c5a5410b8d5a0c943fd406b988632f44f0405189ee3eba010c10b173a00840358a8e8043042c5ce805117620084240937b165e0d8405492eb046e2eaa085c4810e2e165c29e80a8804312040858bb127ca00845ce810b1762288c57395292d4e2cbc1f68ba882170db4511810b1752240c3af884723162d9a085c149151e00845ce8a23189232fc44d8763165e1d5cab0942b15cd0086085815300422a3a0a9c10b029304ac240413d8a6a503a095c57b10fe02a2085ca2317520dfc1928c2280d712040358ba90ade5184054406b86be0dfc9038a23090201445d880a90a62068c9d08baa80a31204388857109024f1c05440218042288c24086ab15ce0d740358051176101ae388863d0cce51b44a5405191362cbc240837f027a249c5d6915f22b214f439d402189020dfc65f876322be1ed422b8ae727ca2ec4482955516cd004694e801102e60474028815300d6046c17c92c703820084906810b000216aa008c05102a605640b9929d05f201ac0ea8145062204ac008810b003634644d48043025a0f6413c84810716548c15982e8825705cc095801b1a32023c074412b80a20be4085c5790ac6082a07cc3df2d9e0f72074c11b1bee006a028d2d1253a05cc222805105f202a69e4891880a34a740b9828c809b12cc41d8841280e51c201ac0010e3100c601884a7094203aa018d18b1076456401893870c3e124a018c2bb0b0a55e200fc323065d001e00396a902a9007678384a6800f5aa40cb836f000e46748a08345003a007c07c935f2851007e003919d068a0dbc131801d22825aa40cb865f02365124a14401d800e46741a2836f22825aa40cb807900fa078408581df01f214b2003c197074e5aa41b786ab003e089c07c801d000e098413180b50c7629948fd8031006a30b42204031832e0e9c00f822706de00740038261016a5aa4131863b14ca47ec08d80c9000230cc074865b23725374310808b11a203e4675826d004e0c4407a82310732063c1ab812b0306147c02880a9009a00c4b3a8e3d090638ea018cf3b2122429c7208f1d1fee421c018840b0ee50136157878b0f121db491b804d029208047a58f35202e40b420585ee829337ec73981c91c3d0136101820f1e96120c70d401d844e5aa415b4007809a007c0cb83a72d520074a2b804d044e0dbc9c78d4f060a16841ab800703a1007600f822719d65aa40138197074e0c44000836f1952007419f80c901c2192c1ab822b0256063c0c1851f00a202a61c5870d109a214c8b287692316069c246814925ce0d0429c84f280a30f441ea868d276d007e0dd80b503be06ec05780b52d521aac0cb801f00f222a40bc8d0502e6049498292350cbe14343608250803f06ec05780b501325aa401386ab032e00041b683a706de046ca2480a903be078c310863b04ae022c9e0883b108a4564397819d0262060c10a85390a8a007c01a81f706ae014433b84ed0a9e317c0d6824e83c706ec05a81df015e046c05496a90132009c0cb800106da0e9c1b782630696084c0c18131033a1d543af9159108e1bcc2798523017a093c0348c5f0d4e078a109c11b2892000410a85390d82084a10ac69f09e631a2109c5230a7209420f1c36d0002060c28c8131003e06743aa875f22b2211c62f86f3049e148c27941df84ba4cb416541bb86de06ec13382612aca04720ddc229069606ec08e88a909820a420ddd6a904b1065e0cb801b06de4d9c00093910376021c2499545094906ee000836f26ce077c0dd847a83bf0dbc1d783772722565c00081df2be20cba0efc6af1ac64e1c06c884f10a2075c32887a50f060a144e241bb938e12320cbc0f52b2e0dbc9b380b282ab02cc0aa813f091a11f41bf9579004d05560aa813701ee009c0cb868d24660cca0cbc155004e1bb4059871904b2) (q (ReplayFast.packedGroup 6 0x1dc193810f010603dc00d80d306660f44156802f86fa00ba069c077064e043c041801b02fe03dc0bc80d3078606cc3188d6b08c20e2c11d9207075a18f44e8401380263cb20d9c327010603dc00d8179071653cc9038763075a1d5ca8a954f08c1034e0878083062201dc19380f702f207ac1bf801b055a034c6a087b708e61d5c8f381b307ad07ae04189ad003506cea8a81a9849e18c2087c077064e058c00d8253292a05cc0bf8179062201c40f1823f231a06a415686370f6a1eec8af87490eee085c0e28d2f07a2051cae782390562043c32393a683530f0c0678ee51dce06cc12881eb0ba206a4529423f8036525412a83c3075a028c11f80cf1d0a57ec77142558c6e1ed43db915f0eae479c69783d684a701dc19381630c6205fc11581e30d5a3f0c95d802c849f1ab42974163800201dc193817f02f2058c38c81e30002149c7e981eb849a09420b1c163000205fc0f181eb0d3e13cc89d91af039e443c87a8201224d07ae03b800100fa03d4193814b09a600640ea833307e2371c1e1416380ee0c9c115801907e101de12c824500360ca40039329000201e4041817302fe05e44e581eb00ee058c13d824f23fa1f32127c27b24de166c28c40778d3e13cc03b8cc119c107ae9948001049a094427981cf03d6093a128c4eb09724b2c63e41eba652000434f84f303d604a41079325220507ae812905d03d6427a127d013210207ac8284163897213a42a78162848b03d40aa402188360082121c41d0041090620c802080eb01d4010423f8952008211cc4a3004108de24d8020846b105c010422f882a0082116c421004108ae2958020845310440104223881e0082110c40d0041087e2058020843b10240104219880e008210ac4050041084e2018020841f1004010420187fe00820fdc423004107de20f802083c718340104141a3f605020f0c53d0a6d04ee07a813a805300a425741dfa4fa00020ecd3e3000107560128a38839f174c21c41c98f8e00020dec3930471064e8da96a3025904a6209802082470f441ea8193000e0c541b181290245064e0c98718824720ec09183d0834f08d466540fd81fa3daa0cac07f26c619a20c7c2a9055a2bd20b7c16f0eb9058627c8020812b025408c401583f60082007c015001e03ca0a4d3e5000104b609684470041050696892cd051d04f61f38020806300c4252412b82560fd2070c0831baa151c3fc80e1027a524468680430c22199209ec65d203603c2095d01b29a20fea089ccb502263a541208ec2822708fc121901882131c4438140f1888a0a3401040b389960f82054c3330c621ab4118801b1b0a118405480c32d1618f4217802109c20fd4940814d0c3102a6318801b0462035c0a683ad0c7a3604a8f80211d420f9c9d48e94814b0e1c1da82f280ff11046e6802080b302544b64009800e0c8c18883870142002407a8371263602ca004c231003e0c740048cb3071a071c07a823105ea4f04310847106d20f441c5942b1bae04243aa402180fe01645b9807f00b20e74078854300b201fc1ce812b179e00842bd807f00b20e74078856d12d5008602c807f015228bc0958bcf00421a040788a9b014a2f1c8c88af301420d941ce81130ec61d5c0ca813125961564231412b8d1a008602c807f073a03c4010812b0a6a1552095c02100fe01640a4839c804301fc02c8021031e2f3a010c12b00fe01641ce80f1004204f45e5402180b20db403f839d00aa10c401093b1153504ae03f8059015228bc607816081e3016403f80f1073a05040a48a9a81e3016403f8141153602a4517839d276204ac64d80f08283016403f80a9145e067c0a087630225050602c807f0eae28fa054c1a7028202a20d3c141004201fc02c839d034e2a6c3e392eb179e2f240d7d3fd2741069e03f8059073a4bac02c807f179201fc02c839d0af2050401086af18be21348b293a124fa2f3a0a0c07f00b225940a08a9b034e2f3c0758b72834f016403f8141031f2a6c1ce857128c22f2c0c7851f0a862f2425986ad071650449d584d9109e472c2458502831f01fc02c93e30739050603f8059073a15ec9bd9495237e49f45e5805900fe2f3caaf8b7280b3069c0a083b700b24de40c741a780b257d4054418f8d3e21dc7ef414180b205040d3828304f202840c7942b0eb61d643bf87990b0605c20d3c0592bea0084000829d2a8a09e20c7c6ed06e24d9c013405980b2063c38a8193800205520c7c0590e2e009c145818f03260f620c7c0590e2e009c1b6802118f210ec2c180548283001c13940598e2e0164143800704e6223c0c740598e2e0164a4a83d902820a2c0c9c0eb04f1016638b843b0e2e01640a0d6a7053901660c983d90dda001c13985830282536416f80588327371c13c413d8af204f2089c07f29e62a6a03fc1130326069c8c0807f06fe0e645218b0705560e843da915f22b24f7c3188d2f113a2abca4a8020834f06bc0c98b8702270d840d3837f055a0e8403f837f02260e643da87b722b245949ef92e70c6223bc9de41af86fe55e40d741bbaa0237020d7c1a70226064c1bf81af155e4ec401083130256308c5f541af8326069c1ad837f182e2d3c1138d3b00420e4cad787b501a5069e0d3807f032655ec52141a780fe28520c9c1a7022615c49f28711278e01fc1cc863103260ed454081bd1429) (ReplayFast.packedGroup 6 0x1a341838841108a36941d6872b0e5e04c402986411926078c04c86e504ca147c9ad808c8057326c12c802b02ae523c07380e50082031406580bd00d6060a020c1570056326c0039529064e06f4ab984fb0196059c96884f300a100ae64d825102ae523c07380e50056151402080c5000e54a40de84f30d3e05a47c781cd03fe3d4a062c13b0a4e18fc3c380c4808300ac2a2825122e615640ab817d064e4bec09d8527077223ec02080be8057094407a948f01ca039c8b9854f0ab2055c64d83970a9200ac05e814b0772095c0bf83270c6201d409e8e0684af03d40c08e15006e00f42768257027654a40b381bc84af141c05f81670611094664d82588437086c11681291c71086e71e802120f507ae2bc885883af206c185400380060f820d6d2eb1f6a3f0c0a4821d1f4d025e7cd80971f8505268da82b90235012e0258149003606b4abc8380835b0df41bd83d70f920b4a0a4c2ad00df573c1c0404b8096127401383990702052400d8373078a56b43da87b722be1d5c0cc8575292a0f5c6d0806f05a5012e0d68b0900961edc0eb916518322c3a025c04b0c6e27d20ebc2ff0f6a4564a0e886d161506b617f81ad0e222b6c190804b05fe0e646368a6110ce054e0a987b4835b0dfc587957915b5069e356810680970bfc0d38acb15b6335c0d68ae900961e5400c888525d62c220d6cadb06420bfc9d881ad14c1069e0d38ae90f92298419281ad95b60bfc00c84ab09b615e40af95531611069e3e485cd14c10696739912f043e44520b9c69f1c1d043e9ef83f080af0f4c373821b00ae1394226807b1b8903e6087801b0af627742bc829502e6069451980f9234a23c40ea41a5803615ec4ee8579052a069c00d810f02e6150c4784173803615e414a857b13ba069c04c81731466069400d4173803615e414a8d851425043e0878a31003615e414a844b0af627741c5817309b228ca0b9c01b0af20a542bd89dd02e6069e0ea819fa822468c52641738036150c2bc82950d5a4f9438889f101562284115813d1d82143c768410f803605cc5198543021d05ce00d8a31089615ec4ee838b0af2136414a410f8132006c2bc82950af627742ac80c327ca0754a08836d109a10c43ab8681033a04c46a640f99466006c28f8579052a12cc2bd89dd0d5a151c09e880681a714f400c406b802601dc0bf88b2802701dc0bf8179021e01ac0098579281e03e2009c10f00d600f4009808500c601dc0b9817f02f218c413c81a6802701ac01e810f01a6004c03b817302fe05e403c85970a76158c13682510ade1aac0e088a928c246d465682570cbe37b47ba8f7304423dba035c10f01a6004c03b817302fe05e4998806b03b2097418891b502ee145c1388a9f12be2ae2035c17902fe01dc087933101a6004c0cf888b27ca156c2709621194601ac73f419f81a6004c0bf8179033d043e069801300ee05fc0bc808311421c442b1810f2626067e34f8271153e278c55e8a85055a573a087c17f00ee158c450871101060204069801302e605e4216826f0c62069c0b48599069e35340cf40d380ee05cc0bf8179062215ec9d8929501a606b4a07888b01920ddc1cb810f1b8223a43528551163a4a1413786a729fe09c413981eb167e075c519427384e62d743308b3284e70d7c1cf87b522b209cc9c38a2684e7250413b8bb284e31ce4350420581462a720cbc1970059067e0dc80519f8e0144797417784e63ea47e1820f1f350436086822f04823ed2086cf9903ee3e5a04bc1291f6d004e138810d033e01dc0bf8179002608148c6811100fa025c0ec85970ac631f432f82610bda05da102c013021a08140b9817f04ea004c0868205236a09c403b817f0c62025c2cb8bd30cba08dc46c4275a36a4aec0d34013821a08148da807702e605fc0bc82750026069c139803d04f309e4a07855902d2165c1f0871102ce4b2a13cc16907bd09d61028271021a18c404b81e317a608dc7db40f9807a03e2139c273044209047ca42739f4e084c7cc4271821a08148da810d02e605fc1388169260e006431881e3002509c60b9817f034e00643184205821a01dc0b9817f04b9043603b817f02f2020c086863104e20c44102427191421c443188c2103aa46946e3836d071628cc2b683510d4905de5e88bd72b4a2dd2086c07702e605fc0bb8270813f028c067849f021a1d143a3915f0eae027a0bbc177148e1a9c9a1427182f205fc0b98077010609c42bc831102ee49f42a88a470d4e136c51981d518ee204a138c56d293609be2bc842d0ac61452136c03d04c20f72131c26304da43bc107912684db086410090f484c7443c8728129220509862b68678848f087410990ee8363407c80b820f2021044e0d882470432044a12ec5790ac61bac0f0425799420b6a04bc07702fe503c2bc855900f201f4041856f02e605e40ec86ab04a222a40e0809725b6094c1c5862109d21a0400c9679004a1bc42e2883a84a715842994251a5f60ca211fd07f210e083c84c4217a0fa088483c41d78ca209fca6781d7173d07ae59f82a31465043e0bc817f02e601dc069857b035a0e5ca80929481a715ec0d68343252a01f42488563025d01de0b9817f02f20c4403b8327021e0204041801b01a652548b986310ab24bec1dc80f7036635ac12782bb08c21254a8983ac8367093c19940d38622)))) (q (q (ReplayFast.packedGroup 6 0x3ec779418f831e3e5a038c07121e1063e70482151f490636702821f1f2905f607a801903a905ce334824900fd04362a38c41087d035608680d51c0a08bc70640d583f63e6c11a80d482cf315c34f81ee82b30564100821f1cb10566731823521d1023604691031cd20854877413b8d5a4f7c9cd86da826b2be457b8ae514ba141456341258af213bc1058cba82471f2c05e826c811b0234872821f1cad023611a808c822b0c6c9fd410d81aa3822010cfa31f96008470941019b3e110a072c5f71a41035e9ab87cb0239033e10d907d211e08d471f4097821a025a065c54f0aa2032a03dc07b019e3e6c1008fa8819f08bc10e8f9481970bf428940c58456078c37240a39c96219a04fc00100350216333825f023901ee7d28f9704263eda038ce6b042a441a037c5e90c9a4b9c9e0942b0c55019611f821704260904842405d81ea001c2924051826e3daa027c04f003601440668f7080a3006c0668051004e127c1d683c5292a0952028c49f00de0eb2027c00700360334292404b89e6263a01bc2f301ae0eb2015c04b0759002e01b8051019a013c00586c10af201740154061858e3c92015c02b01ea018202ec6c100ba019403482690ac900de01b80f500560454b1492a500a100de0058051019a1b04135804f00a2002c6fb807b0d8201c401b829280e347cc4e540379bee0144035800b00e201ec2fd9503258200dc7c281f320ad0146028800b019a09ac2bc8085009e37dc2b1806b0a2600dc99290cc810b021401580f500ca01869088060810b033407a80c503c218c201bc037299a040476f81252b6900de066804f00560404a9682ad010a002c07a93e5031e030c01b4085863a2e7c5d38c3f2a4101c60388101005603d4030800b00f64844035804f1dca1b5c76f407180d6013c7da86d71f09018615482ad00c200ac06680e501ea01c4b10934515c901c6320955d24f5018615680cd0056039403080f52c422a3454e93e501462a949c48c9280c3013c072800b006e4d145cf40378146033c24f809f00e207d473c81bf1d4d002e01b800b005603d406540379a32002e03080f5009e00dc00580e5065100de01b8dc080c30334072804f005603d46fb806b006e0214030806300be048c0808115146a04d41158630826b15e425f4123824608e477f412380c6048c02f80f504723b5c77c820f09ee3bdc31881eb039d048e09181351e02086477e413583ee088477c41239dfe3bec10e8f04822b0ab42634109ac5a06da072c0cd01ca20b2081d2470285039603580cd0e2e034403a8e12819b091402d888f019a001c15484bd070e03ac18f40cd80b6001c01582a90629016e26b80f502aa0ab409d805b044e0684020405b826e00ac15683c308c20cccafe954f06625312027c04f0a8e03d429f805b0c6203dc09b81b3009e151c2a280f50a7e016c31882ad1ad6118202dc0cd009e151c00385450552016c17840cd809e151c29f800709f5016e6b58386809f040c29c80e5009e001c02d888f09e60424a6c80cc82130aa418f40cd870e5694178405b820614e4072804f00b6009c376869f09e6001c01583b11f1e048c066838f22820d6419e95d90de5016e07280270dda040c29c817f00ea016a081c0e5009e040c19382588207040c01680f5009e0ec4356895082070394027800702d24c1c0e684de81cb013c416853d009e215c07a8951020e0ec44be944d28a200b41c789b281ab3edc1218f96811b39841008e6880b713cc0b9404f811a150c027805b01ca035415682a902061a449f28ad682070aa415693e515ed0236027805b0276023407282ad06661a3464f83b2811b013c02d808d01cb01d4707408d855a053a027c0f5011a0a8409d822702061a7c072804e8207023407a82a10276089c340851f0a72137408180f50c6204dc09d899b04b21ab4a1f845482071c64072c3730df254da046c53d0a86016ca49869f25221c441f9808d0df619aa046c7110ae20424415807e80b7016c2a1802b01ea023434f80d501ca463477640e582023ef206ac2ad18ad023602d80f5011a4f94b05408d80b614f401580f5011a1384065d18d1a3d023607a83730e420e4c028405b82fe00ac07a82a10276089c04685390c62068407a813b05420ab409b833300b60ecc34681e307263e3c7c487210b0e4a42046c13b01ea0a8409b808d06e61c841c98154811b05fc06a4059847204f47d240538f5e075a015c02b011a4ec406580530a7a05d42e580e480a7032c046802b01ea014c64380d10375014e029808d0af6503c44580cb276200ac0c680f52916056463c948d06720d141a495012b8e0174092805900d60214b0581e11142099ca7f865f055a0a8c59e849f2189032e0658103011a4ec42bd802b0a7a43541c880e48197040c04693b101961c5c19440cb811a15eca07888b276200ac07a88a10bbe154414c810701ca070c06180ca8207023441680e7276200ac07240cb8456032a073c53d23850396360875d005a0a943f040cb9c16040c74340598ada12e49e880590ad50316278805080a7014c046c02b011a001c26b408d805603d408a8391188e023414f80318062021a046c02b01ea045463c8135095a0e1c2d8831e80570e5c07a802b29160234416952912fa2812046c02b072e522c029d3b100a303d458e4041866604dc22a857f2316) (q (ReplayFast.packedGroup 6 0xbc0a3405d80b603d4043814d006e547c7a2400980123daa028c0f5003e0552021c5d907c500d60af80010a7e1c4401a830b0cca4a84402403582be0c2c35d834d000214fc01a86570b46477440240358af212e42b6861d0cad00869d581b8802706e49a1924c800300d49f98001006a004c08d811d0042012402180b2809301c49a381948043047408d808f02be14e401180bd004201a4265819b01e1004e00d82391f8100060248035002601ac0288001003604dc37f8861014d01460358049026e3e4a024d5f5006b057c028853d0a7202fc02e8035071a02a403c80e300924c6a054c0510a7a14e405f805d015200d205fc32700690176028853d0a7200d402e80510a72057c06580bf23ea01fc94d83e08197014429e805d0a72004c05f91f500fe4d442ec8665103a168c2d0801f0cae1c4c071801b09e6033407e80091ff902fe29c815f0616142c03f93510421017602885390a7a004c0af8035064e1c4c02e84f3011a322c96740a18c264c1c076405d886a0602028c0a102be014428c805d01e21aec00984b927a2153c95384e48143057c028805d03120c9c0659461006b00d4043405d82be014428c805d014202e603580a900f2038c92b92b8815301ac003801f0036463427080cd01f64ca40048f448143017400f806b00261c64000801b026e021c8c686230aea0414a2989172d1501760af825c80a3057c028806b07ed01460af91f500a20c2c19381f1148e07840c180a1025a17dc02e40a180261c64a77886e80a31aec8fe805100bb4a3c074405182be4bacb048182802701442bc880900a21a7c388801280a3004c02880010d3e00040af85390e32038c19392b9031209ec0f2405182be006c06680510a72017409b8f6b00ee060c27180ce80bb0144193838d0026057c389805d07ee47d461a80a880bb14e40af80bf0a310146009869f0e26021a009c15f01420144193801300ba021c29c818309c6008202ec051064e004c05080010d3e093413d85390cd2043c34981e701e2493c2d282bd072647d4187405180a2028402e80010d3d01c60ac807080bb021c447869e80a302840af8539017247d428c93d10d721aec2a7805d0036033405f8d4706e2014202ec15f0a72146435c95f5000249bca9e813700b902e60af8c7f06161ae435d853901724f442a78d47021f54f40ae866a817f14e435c801b019a49bca9e80648173057c29c83f7031102a6a9e95c9042102869bc88950d3d00e650b80391462028438d8a448143006c05089e1007202a451840398142278400d8039148a150c05c82951b8e292c38a85968173006c01c92eb148900e600d80b9144a51445258367064e4e8c42087f1107645641c684c30142278446b82950a7a057c2ce818918be00e435381aa817302e4aa28a4a8173006c1db82970529028650b801b276228940508a31070a31e414a8c2b2abe292a050c01b06be4ec49288a2480ab099405089f100aa27dc38d89ec80ab02e400d871100aa0a5400d84b90ada14f44fe81a313ae23a414c40b980aa0a5400d80b926f227da05cc0a113e202e44fe837f064a461a05cc055052a225400d40a982a656b2050c055052a02a44fe80a106e2512c00d40a980aa0a54054801b13ee31e44eb81af13de0e2c05c883b22b21c2c35380a10a7a057c19381fd051102e68c589ec8153006c02a81870529028600d8579068e0d241bb838f07220e344f589d713de1abc05087150e1627f44269165274227dc2b68535097215ac22481908143006c050851f0b2d02861c689ef0d5e0ddc4f680a1017101564f6827d003602841b280a913fa371c02a89d7276227ba054c01b28a230ac4f78daf13ad028600d86810d1a0f344fe406f854e045202ed0db2172084c860405987160dfc1e140418ca20aea00fc0410272006c05f815718f203341939573111e0ec44a8805d1ed607a400f88cf00b10106037813900360ccc05480a10766010429040a98272013a050c13906660d9400d80cd017e0ad431886ad003618f42ba8333026e02841798917126a1a042c282bb0ad236c408788930a3e08ac42683352ba62742050c01b014202a2037c06f029e04e409b801b06fe308ca4a83c4829f04e409b80f7017e0ad40d4406f82720dfc00d813701ee219c61187b50f6e359c3ab9165029e255c8c9806f0a5d053e09c8455003504e6a4a823d0f920e540b2851c80930cec02440bf872a522c05f81570dda04e498d83272ae60cec968869f09e64b9c41d814f0036041c066908b1e7a13f43d6847f2129053e3e48d92827308f404340bf817e03d40438139029e001c18f414f81ea223c0434139814203d40438395292a311c1f584511b0a0cba05fc01b03921f2422884a5071252541f58897065d021e0aa801b01ee033405f8137010e04e423082bb029e553cae58755066a0a0209cc01b019a03dc05f81370b0a0e6c3da87b722b21d5c7838452810f04dc2c283331032021a05fc0bf003603dc066837f027204dc1cd87b70eae1df43cb8199126a06cc0d08170836750ac1c34171aa9e0bc40508170834350ac1788691070d04e61bf80cd08aa596ca7492190f6a1edc8ac8d670eae4594a0d870d00df19bc03740bf86661184aa787590ebe1e644238461066604e407b8137029e0b5c8c581c5029a02fc1d941638106058a07dceab20d6) (ReplayFast.packedGroup 6 0x1dc402401180ee016432f801f00ee0164051801100d64a84302401f802201ac03b8185017200dc051804300b2197c022843d003e048c36b8262808b14440db401180ee060c0c58011078201dc32f8058806b011c23640318ff2023c08d401f8062049200ec08300d6007c03c802701360fd4022801d0c9602440918065006200d404486648123020c2378664808b0074325806b003e02b4013808300fa01e40228c7d2cbe19fc3678293013605ba018c091043200c2048d0b1041e42ea017c02f0121011603c8083004e026c1fa804501233e647d382011f690116013809b00f2020c1fa802e803b009c04d8059008a020c32e807907ea0072022c0790106009c04d83f50252016402e80270136020c022807d00f20fd403d83e102d201ac3b881b6808b016402d806b003e0264013809b0abe15742ac808300fa01e406580b1015e0244087804502620064b3c8375004a110c3af852d108e540c18081b50de5032e0418079004e026c1fa80590cb601ac00f855b0ab222a408b814b01f6540c2f0852c803f020c013807d01ee076400f80590cbe373c984824d0195007e07b808300f2009c04d83f5003d04a60948137224a0884880413783ee08748864129a272444c10c912c81ef020c03e80f701ae01e4013809b07ea01ec0ec805900b6020c03e80f701ae01e4013809b07ea145c2a68262822f045c03d4109861a04241fc4125a17a430c10090b28247048c87590e3043a43ca091c12321fa084c8904123840208bc884403583fe08340d84007806a001a090c125000d046698b8006822f048c003407380e6001a086c10d000d034e069800681a3034400341159976001a087c261000d0416989800681cf039c00340e181c2001a07ec26b000d03ee988800681ef094c00340ef81de001a076c151000d03ae0f0800681d3150400340e38ac6001a06fc53b000d03764bc800681b3228400340cfa81e001a066ccad000d032e6378006818b247c00340bf82d6001a05cd461000d02ae9f2800681534ec400340a7a52a001a052c82d000d028e9758006813f1a94003409b8af2001a043c58b000d02162a1800680ef14f400340758ada001a037c547000d0176388800680b71c5c00340598b2e001a02bc595000d01462c8800680831634003403f8ae2001a01bc56f000d00c609490ae804f001c013940f010600c47d388091f6a035c1008f988063001c013940f0106001c40480d7005f00bc7d2820f1f2d00be10c81291f29009e9928007281e020c40480d7012d007e00381ad003e3e940fb8fa8803f08641108fb6803b3eec7e282191f59006e9268d12800f0074013801f000e0f549c3884d22ca462c1e84007803a00bc01380070036007c12c8037091a52ac064803101b100deaa284c501d500c608d838f01bd0076003809f006e006c07180310712010402b801d00a2056c24e80ab000e027c00f82b106ca0e2400d8327007e0faca088d85109a11443ab95d7033a04c416282c11bc208ac6d84051803e0c9c01f80512abe10a2028c0510586371c1fe40519b8e113a01fc00700a2006a00ec057003e001c04f80370036038c01f82b1003a462a01fc007013e00dc00d80e300620e347838853064e1da41d5803f00b2046408d88ed03b602e40fe40598676007c003801b0192003cb4b814518fe0c24033860303ca1e0201fc01f000e006c3fc8dd5016e02c4007803e80a301440004057800e027c01b801b01c600c40208387003e0f4414d8784806f00dc02082f3000e027c38c801f078607547e08f7f0b6e1852020c037000e006c00f809f2d5207541e1871907160ccc8c5823b10760fc48ac8001288e020c6ea864b008203743338085013501460af889e803b468c00e404f8cd619a408d811d049205cc0788d0d0a8a11ba025c325049d00de192839900960d84003809f0e320dfc8c9864b0cce1884653402f89ce0144003801b0096013c1b08037005e058c4924051803e013c27f800707aa0fa400d804b006e014435583d708960d841cf852f2326255c65389690f6a1ad435986b70c9a170c3d6872509920482028c01f07aa0d840378314809f012c23e95450665012e003809f00360094013835f003e0ac400c80010106012c18887190146464c064864b090e045c333808913fd012e003801b013e0094197802706be007c158889b0642216c0184037803e0162017c007013e3e4a015d65f004700f4242401f803e04fc003801b0f92027c12585930a4d00269eb932d0cd5001e0288023019a03d400385252d4e012ca8f8f4502aa0c9c0044023806e008c11880f700b603d409b808706fe469c1cd86ed0c7e15d44cd89170f72009c340872b0296308c015802f0002031431840378046091419983bd01ea021c00f814b078603ac1d9863f0aea266c48b8681006e00bc0274037803e0f0c1c5800103c60fc4115813a805f15d42a283d308d2146c02b402381ea021c017832900ee007c01183bd0666053401b83c32a3e03ac6fe83b300ea18f4217402381ea00bc19480f700b604dc043837f07361edc3ab91e700ba008c18f80a5005618f4318842f0001008e02d80f5005e0ca407b813706fe0e6c3db875700ee021c10481310046581c318405da856029a017c05b026e0174017801f004e0e94053d5cf070d00be07a813701ee021c053951f1e8e))) (q (ReplayFast.packedGroup 6 0x58641dd8119009d008e00b800900de021401b8057009d007e00b806f007e063a00bc17f0012005c0378077010a1ebc0b4843700f601dc03792ba802f029403b8196801301bc04280770046005c0bf807d003e035c01580330012081c95d80c7219e32bc029402b80ba005c0bf80a5010a008c03b869f0a9a3ef200fc01702fe029403e807902f605d4011806f010a01dc28f80370ec2007c02e802b079e3d2c34f80192cf21534022802516ee2de402693a2805704440bf8023010a01dc34f854d0076425486581ff1071007e011806f010a01dc06280e90ab207740e092fb0d821a7c00c854d0fc244ca00bc06f010a005c00f805d03ba077a00fc02b002f01bc03b808501ae005c00f805b0092023202dc06f010a035c03b8017003e01c402e805b0a9901260378077010a035c00b814900920174038404980de021428b402b80de01dc0a48023010a0194024808d220639a4015822903490126042806f00ee046c08e80b70a9a0254024404f80de01dc001807f005a041c09e8fa52576013a03fc077034d000e037807700065a8c06a406580de021403b80652c5a0fcc28b81e3009e3eda032c06f010a00dc02e805783ba015a027c04f043e07ec7d44053a1f644741009134808b0114b5f404f9c1a0874703403f831a0804045403380c60242011c06f00ee0214019808f007e008c015801f014a1b0c01687e1009e19747d1404f864a42bc24190b4804700fc047808500de008c03c804f26a210dc2d092ab0a59013e037807700c9008e0378077010a00cc047803f0236013c01194030cca4b1ca14404f80fe206c0fc403f807e023c042807700de013c0418053012d020e01183e0809f00fc047808500ee01bc027811d023605a404180d70bb2076ca068664809f168c2d0803f011e01bc042807704b601ec06b85d90cca195c0b48132807f023c0528033010a01bc015804f02ea02842e885d5007e034c62b9013216e07fc840403f807e01744c0404f80de01dc00f80850056013a029c17500a601ea047c06f02fe021404780d700ee005c00f804f8066063200bc11b00fe013c9b180170cc9023e0bf811d010a01bc05b808f0126025602d80b28127023c0bf811b00de012602d8048811f0214037809326a2023a049c09500de05fc08e846f00ee029c00f8092814f05fc04bc06f00ee020a04ac17f023a02dc08d808500ee01bc047965f0032013c332805d103a059a047c17f00de00cc03b8149031900ce03b806f040208d40a4803302fe381a019c3c7011e00cc07d844908ee02dc058851b08d24cdc0378077029208d41008e07010a01dc03c817b02ea044445480a7025e4bec19d83430696072c00c83ab2a0a20e409a81c703be0da45bb8b7911fa2df2019c06f00ee052411782011f5202540378201011e01dc0a4808b02ea3ca40bf817b012e17447868faf00663e0a04bc06f02fe02940ba808500ee184c98380a10be617e4333805d012e02b417082dd20a502b61739046812f0f245d98bb508b62ee204ac06f00ee023c0a4820108b23eaa047c06f00ee0524047806f078e01fc049c65f02b1023e047806f00ee05240ba817f045e080431e8639014a3ea4042807700de028428b9307003215343f0911a812346bc4258668811f01bc00b8077011e05241178201222d023e0378017040201dc00f8fb2811708d4703408980de060a001c077010a02fc1fa85a10005010e00e8042810f197c066406180c2021c73182191cd5021e1168223220d01868958e71043e4442021c06100b20474043804301e21974044808b1f4e087c7da408b9cca39bc2418e5c81130224030811d010e010c70482231f490226030811d010e010c11682191c0d021e03a803726ad018604b80e5005d010e028809b029100d6992802e802f005c32f8061006a010c008817f00f6206c82d852c80870184021400d801a0fd2021c0110cbe01fc020c81b078100d60088149002e0214030805d0cbe016c01a804301a6315a01ac0850c42022c02e80870082175c34d80350ce9010e0218089045e080488a4089a1ca087487c4083829201fa032c14900f5018600b80852c31010e8978247220500d604980952379005e00b865f012d005e638865f01e204b400b9618804f08e411b8038803f46bc317811a802f028c21381928017597c0e780470315001e00380770c0e026c028803f014601ac03b869f1009001e01a80071f364cd499280770136038c01a806b0a261454857900f23e607b4827400780ee026c028803f006a038c05180270086001c21985131b3a1a9c4c880131f5d001e003807700d610f406f801101f6026c013800b0072005c0c285111f9a1164866401780d6005a005c07700d610f40058017a6b2007a005c07700d602942ce818500161444836400780ee0164035843d07de020404d8051007e037c00880e3014601840b680eb00ca1ae40039377002e1a7c2f14017802e03041a94007800e0ea40a1406580ee01ac04d8051007e028ca7f801e80c301ac03b859d024214b2021c077006a00040219325012d011616480608087038c04d8513258a05da01ac0a3006a026c03b8027136201ac7c14035839e026c03b802713623ea436c809b00ee009c4d881cf2212033c3ef86d5221d004603b80590cbe02e40518011006a01dc02c812d02f205b407592a1003f) (q (ReplayFast.packedGroup 5 0x1a005c10b0009002600280010152339a002c00301a2000431880ed000a02a419440058006000406886310ff20264076831100de038c0ec801d006237540048005003205f403a809d04662a845bc85670d1a022409880208013000400180d10c620ca40764007800e0024002c0030ff201bc0ec8dd500b2007406880010d3e001401b854d01c2154c634956b26aa04b2002c00301a203b419480a900de076434f8dd500b2007400080510aba157c00280e10d56047c2a68375189a31a2002c06f003a00c400280f3001e050c86e4009800601bc07187f9003a00c407681d91baa0344000807501ba027411980b5001204349ad83290032159c0a580250112074c65088ff00ce31a43468a7f16ea036c58f400980ea000c037801d0062375404e87f901c6000406e8233013203240ec812d2cf60f1c1f292d100d209240e980bd01e604ac0a284e92372188434083770d5a4f7c426884f10a61f648b291cb0ed21424b4b854b0dde119c55b400780060344003800902160752004c00b0006034407c86ad033e2774054809f00120d54519400b86c2012a003c00300ba0362001c00b0006001c02c801100d60054078865f019a3464900800c80230004b5191b500020102006c04302260152005c0030002002c0c98017001700340018043004e00440018161002600f400540138006001c00880f1010e0182008c00300024ea49548604801b0004001805901c60174006801100260614082805f002e46bc0844017800600ba009c04328a6018c0174011802a04b40c4806d10290036001800d2456011c862800b8006037c02c800700164c2432f9208801b010c0c5803d1b59001e001800702c2000495d8001008601642478950800f000400380432d160fd2003c001000e4bb4b51931e800f010c0064001813601dc06780070002004405183db1402004400380a30776483c03b8d248023001c03b8011002600549a6800700024b140754013800e004403b8034802301dc096801700f50026192831d1441001e03780070012062c0c4812701c6007c07e80a301de004434f935d0035001e03780e30012007c05180ef01360204003801d07ca0454289815f23e61a9ca7f8a0103a2004c664401f81ce367400bc3e5000d002600b80a90011005e03780ef014601ac00b80730d3e038c04d851501d61a9c07e8011003d00864b081010049007e00d935d2b6203d408d80c900423ef47078fd51ef600a47cf842b26aa3f3c1018f528037047400d80ff2bee040a00dd24d0072006c7de845d1d15005e0af800981a20ca2001c0170006005c004801f00ba013a00fc01f002e002403780850046) (ReplayFast.packedGroup 3 0xa000c068800900160034356800f153a001c1028001093e004455280131d9605a453f92710d1a3b22009c0050d5a00b4007800900060344002800701ea0894009800b001a081454e849f002202ec24a8a6f044e01bc00086c1072647ac0a0828f0cba10f417d935b040d004e06c80028023001400380f500ba02ac0618ecc801f002c007838b0012000c068800500222a944678a9f1ad629fa008c00301a200140038009006e03d4008400f800a34e40074011815618f42178a7f0fde2a7a007c00b001e0014a158006801f002400180d1000a003452e80ab154a4f7c467884d28d22a7a006c0051842)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35937 : (runProg 6 (evenMask 217) (s35937,get4 s35937 0) p35937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h46 h60 h63 h64 h76 h78 h80 h88 h90 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35937 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R (R Z7511 u64 64) u88 88),(R u1 Z18 1)⟩,⟨(R u20 Z1001 20),Z4814,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1820,Z5805,Z1820,Z1820⟩,⟨(R u113 Z2615 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u76 Z182 76),Z4029,(R Z7649 u88 88),(R u76 Z182 76)⟩,⟨Z1172,(R Z5237 u90 90),Z1172,Z1172⟩,⟨(R u39 Z1980 39),Z6126,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2946,(R (R Z6935 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z363,Z4386,(R Z7772 u104 104),Z363⟩,⟨Z1404,Z5466,Z1404,Z1404⟩,⟨Z2209,Z6360,Z2209,Z2209⟩,⟨Z3207,(R Z7146 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4536,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1564 29),(R Z5610 u90 90),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6534,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3536,(R (R Z7434 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3810,Z7547,Z35⟩,⟨(R u29 Z1056 29),Z4838,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1836,Z5986,Z1836,Z1836⟩,⟨Z2734,Z6803,Z2734,Z2734⟩⟩,⟨⟨(R u14 Z261 14),Z4210,(R Z7671 u88 88),(R u14 Z261 14)⟩,⟨(R u20 Z1206 20),Z5262,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u39 Z2035 39),(R Z6168 u64 64),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2996 u90 90) u124 124),Z6957,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4425 u90 90),(R Z7797 u104 104),(R u1 Z415 1)⟩,⟨(R u60 Z1426 60),(R Z5511 u90 90),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2243,Z6408,Z2243,Z2243⟩,⟨Z3320,(R (R Z7237 u64 64) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z4584,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5656,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6578,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3572,(R (R Z7451 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R Z7576 u88 88),(R u65 Z67 65)⟩,⟨Z1108,Z4863,Z1108,Z1108⟩,⟨(R Z1867 u104 104),Z6024,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2776 120),(R Z6823 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z296,Z4314,(R Z7704 u64 64),Z296⟩,⟨Z1310,Z5301,Z1310,Z1310⟩,⟨(R u109 Z2122 109),(R Z6262 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7002,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4462 u90 90),Z7830,(R u76 Z500 76)⟩,⟨(R u93 Z1488 93),Z5536,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2279,Z6440,Z2279,Z2279⟩,⟨Z3375,Z7393,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4668,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5693,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6622 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3620,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3990,Z7620,(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),Z5213,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1945 u46 46),(R Z6070 u104 104),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R Z2887 u104 104) 120),Z6853,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z332,Z4349,(R Z7733 u104 104),Z332⟩,⟨Z1370,(R Z5438 u90 90),Z1370,Z1370⟩,⟨Z2177,(R (R Z6322 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u60 Z3076 60),(R (R Z7073 u16 16) u80 80),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z550,Z4507,Z550,Z550⟩,⟨(R u29 Z1504 29),Z5575,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),(R Z6482 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3460,(R (R Z7418 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R Z983 u84 84),Z4775,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1762,Z5741,Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z6680,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3682,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7519,(R u65 Z22 65)⟩,⟨(R u20 Z1005 20),Z4819,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1824,Z5855,Z1824,Z1824⟩,⟨(R u60 (R u20 Z2637 20) 60),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩⟩,⟨⟨(R u1 Z200 1),Z4042,(R Z7655 u88 88),(R u1 Z200 1)⟩,⟨Z1187,(R Z5242 u90 90),Z1187,Z1187⟩,⟨(R u39 Z1989 39),Z6136,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u60 Z2957 60),(R (R Z6941 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z372,Z4398,Z7776,Z372⟩,⟨Z1409,Z5474,Z1409,Z1409⟩,⟨(R Z2215 u47 47),Z6378,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4555,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5618 u90 90),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6544,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3545,(R (R Z7438 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,Z7553,(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z4843,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1843,Z5994,Z1843,Z1843⟩,⟨(R Z2756 u56 56),Z6807,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u14 Z265 14),Z4216,(R (R Z7677 u64 64) u88 88),(R u14 Z265 14)⟩,⟨(R u20 Z1213 20),Z5270,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2043,Z6184,Z2043,Z2043⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6965,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4432 u90 90),(R Z7801 u104 104),(R u65 Z440 65)⟩,⟨(R (R (R Z1461 u84 84) u90 90) u124 124),(R Z5516 u90 90),(R (R (R Z1461 u84 84) u90 90) u124 124),(R (R (R Z1461 u84 84) u90 90) u124 124)⟩,⟨(R u60 Z2248 60),Z6416,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3331,(R (R Z7298 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z771 u80 80),Z4600,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1645,Z5663,Z1645,Z1645⟩,⟨(R u113 Z2510 113),Z6586,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3578,(R (R Z7455 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,Z7582,(R u65 Z71 65)⟩,⟨Z1117,Z4871,Z1117,Z1117⟩,⟨Z1871,Z6034,Z1871,Z1871⟩,⟨Z2785,(R Z6831 u104 104),Z2785,Z2785⟩⟩,⟨⟨Z300,(R Z4320 u90 90),(R Z7708 u104 104),Z300⟩,⟨Z1322,Z5421,Z1322,Z1322⟩,⟨Z2146,(R (R Z6296 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u60 Z3055 60),(R Z7013 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z531,Z4473,Z7849,Z531⟩,⟨(R u93 Z1492 93),Z5544,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2289 u124 124),(R Z6456 u88 88),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3395,(R (R Z7402 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z908,Z4686,Z908,Z908⟩,⟨Z1723,Z5710,Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z6636,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3637,(R (R Z7472 u16 16) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4003,(R Z7633 u88 88),(R u65 Z127 65)⟩,⟨Z1146,Z5220,Z1146,Z1146⟩,⟨Z1957,Z6080,Z1957,Z1957⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z6860 u104 104),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z347,Z4362,(R Z7740 u64 64),Z347⟩,⟨Z1381,Z5445,Z1381,Z1381⟩,⟨Z2185,(R (R Z6332 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7077 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z558,Z4516,Z558,Z558⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5589 u90 90),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2326 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z988,Z4782,Z988,Z988⟩,⟨(R u39 Z1782 39),Z5756,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2586 49),Z6704,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3703,Z7495,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,Z7525,(R u65 Z26 65)⟩,⟨(R u20 Z1009 20),(R Z4826 u90 90),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1828,Z5968,Z1828,Z1828⟩,⟨(R u120 Z2666 120),(R (R Z6791 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4195,(R (R Z7661 u88 88) u104 104),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),Z5249,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6148,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u60 Z2962 60),(R Z6947 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z380,Z4402,(R Z7781 u64 64),Z380⟩,⟨Z1413,Z5488,Z1413,Z1413⟩,⟨Z2235,Z6386,Z2235,Z2235⟩,⟨(R u120 Z3304 120),(R (R Z7199 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4564,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),(R Z5632 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6552,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3553,(R (R Z7442 u16 16) u80 80),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,Z7557,(R u1 Z43 1)⟩,⟨Z1095,Z4850,Z1095,Z1095⟩,⟨Z1853,Z6002,Z1853,Z1853⟩,⟨(R u120 Z2764 120),Z6815,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z277,Z4231,(R Z7689 u104 104),Z277⟩,⟨Z1254,Z5278,Z1254,Z1254⟩,⟨Z2083,Z6206,Z2083,Z2083⟩,⟨(R u60 Z3009 60),(R Z6975 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z459,(R Z4444 u90 90),(R Z7806 u104 104),Z459⟩,⟨(R u29 Z1473 29),Z5523,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2256 60),Z6424,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3339,(R (R Z7305 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z776,Z4614,Z776,Z776⟩,⟨(R (R Z1657 u80 80) u88 88),Z5670,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R Z6604 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3596,(R (R Z7459 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,Z7594,(R u1 Z91 1)⟩,⟨Z1121,Z4887,Z1121,Z1121⟩,⟨(R u109 Z1917 109),Z6048,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z6840 u104 104),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u39 Z310 39),Z4328,Z7712,(R u39 Z310 39)⟩,⟨Z1329,Z5426,Z1329,Z1329⟩,⟨Z2156,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2156,Z2156⟩,⟨(R u60 Z3062 60),Z7020,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u76 Z541 76),Z4491,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1496 93),Z5552,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3424,(R (R Z7406 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z4702,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1737,Z5718,Z1737,Z1737⟩,⟨(R u113 Z2550 113),Z6656,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3651,(R (R Z7477 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z4008,(R Z7638 u88 88),Z141⟩,⟨Z1154,Z5225,Z1154,Z1154⟩,⟨Z1969,Z6090,Z1969,Z1969⟩,⟨(R u49 Z2907 49),(R Z6868 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4372 u90 90),(R (R Z7747 u64 64) u104 104),(R Z351 u103 103)⟩,⟨Z1385,Z5452,Z1385,Z1385⟩,⟨Z2189,(R (R Z6342 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R Z3180 u61 61) u64 64),Z7091,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),Z4527,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1530 93),(R Z5596 u90 90),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z6498,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3498,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u20 Z993 20),Z4802,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1800,Z5772,Z1800,Z1800⟩,⟨(R u49 Z2591 49),Z6718,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3710,(R Z7501 u88 88),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,Z7534,(R u65 Z30 65)⟩,⟨Z1042,(R Z4831 u90 90),Z1042,Z1042⟩,⟨Z1832,Z5978,Z1832,Z1832⟩,⟨(R u113 Z2708 113),Z6795,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,(R Z4203 u90 90),(R Z7667 u88 88),Z247⟩,⟨Z1200,Z5256,Z1200,Z1200⟩,⟨(R (R u39 Z2003 39) u47 47),Z6158,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2989,Z6953,Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4415,Z7792,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1418 20),Z5497,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2239,(R Z6398 u64 64),Z2239,Z2239⟩,⟨(R (R Z3313 u124 124) u127 127),Z7224,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4571,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1606,(R Z5641 u90 90),Z1606,Z1606⟩,⟨(R (R Z2487 u80 80) u104 104),Z6564,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3566,(R (R Z7446 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R Z7567 u88 88),(R u65 Z63 65)⟩,⟨Z1101,Z4857,Z1101,Z1101⟩,⟨Z1860,Z6012,Z1860,Z1860⟩,⟨(R u120 Z2772 120),(R Z6819 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z289,Z4236,(R Z7696 u64 64),Z289⟩,⟨Z1278,Z5292,Z1278,Z1278⟩,⟨(R u109 Z2110 109),Z6224,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3041,(R Z6984 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u14 Z478 14),(R Z4449 u90 90),Z7819,(R u14 Z478 14)⟩,⟨(R u93 Z1484 93),Z5530,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u76 Z2272 76),Z6432,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3359,Z7330,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4652,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5678,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6612 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3616,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3954,(R Z7610 u104 104),(R u1 Z103 1)⟩,⟨Z1138,Z5208,Z1138,Z1138⟩,⟨Z1936,(R Z6056 u88 88),Z1936,Z1936⟩,⟨(R u120 Z2867 120),(R Z6847 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u39 Z320 39),Z4336,Z7721,(R u39 Z320 39)⟩,⟨Z1360,(R Z5433 u90 90),Z1360,Z1360⟩,⟨(R Z2161 u46 46),(R (R Z6314 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u60 Z3072 60),(R (R Z7068 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z545 76),Z4495,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1500,Z5566,Z1500,Z1500⟩,⟨(R u109 Z2318 109),(R Z6474 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3454,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u20 Z945 20),Z4770,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1756,Z5732,Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z6664,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3672,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4023,(R Z7643 u88 88),(R u76 Z172 76)⟩,⟨Z1167,Z5230,Z1167,Z1167⟩,⟨(R Z1974 u104 104),Z6118,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2933 113),(R Z6893 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z356,Z4378,Z7756,Z356⟩,⟨Z1394,Z5458,Z1394,Z1394⟩,⟨Z2199,Z6350,Z2199,Z2199⟩,⟨Z3195,(R Z7137 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z605 76),Z4532,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1554 29),(R Z5602 u90 90),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z6518,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3525,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u20 Z997 20),Z4807,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1815,Z5796,Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z6737,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3718,(R Z7507 u88 88),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3737,Z7513,(R u65 Z19 65)⟩,⟨(R u20 Z1002 20),Z4815,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1821,Z5809,Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z185 76),Z4031,(R (R Z7651 u64 64) u88 88),(R u76 Z185 76)⟩,⟨Z1173,(R Z5238 u90 90),Z1173,Z1173⟩,⟨(R u39 Z1983 39),Z6128,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u60 Z2947 60),(R (R Z6936 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z365,Z4388,(R Z7773 u104 104),Z365⟩,⟨Z1406,Z5467,Z1406,Z1406⟩,⟨(R Z2210 u47 47),Z6362,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3208,(R (R Z7151 u64 64) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4546,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1565 29),(R Z5611 u90 90),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6536,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3540,(R (R Z7435 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,Z7548,(R u1 Z36 1)⟩,⟨(R u29 Z1057 29),Z4839,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1837,Z5988,Z1837,Z1837⟩,⟨Z2744,Z6804,Z2744,Z2744⟩⟩,⟨⟨(R u14 Z262 14),Z4211,(R (R Z7672 u64 64) u88 88),(R u14 Z262 14)⟩,⟨(R u20 Z1207 20),Z5263,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u39 Z2037 39),(R (R Z6174 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2997 u90 90),(R Z6958 u64 64),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4426 u90 90),(R Z7798 u104 104),(R u1 Z420 1)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5512 u90 90),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2244,Z6410,Z2244,Z2244⟩,⟨Z3323,(R Z7240 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z4595,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5657,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6580,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3574,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R (R Z7577 u64 64) u88 88),(R u65 Z68 65)⟩,⟨Z1111,Z4866,Z1111,Z1111⟩,⟨Z1868,(R Z6026 u64 64),Z1868,Z1868⟩,⟨Z2777,(R Z6826 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R Z297 u78 78),Z4316,(R Z7705 u104 104),(R Z297 u78 78)⟩,⟨Z1316,Z5305,Z1316,Z1316⟩,⟨Z2136,Z6278,Z2136,Z2136⟩,⟨(R Z3049 u124 124),Z7004,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4464 u90 90),(R Z7831 u64 64),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1489 93),Z5537,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u76 Z2281 76),Z6444,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3378,(R (R Z7398 u16 16) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4673,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5696,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6624 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3632,(R (R Z7468 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3992,(R Z7622 u64 64),(R u65 Z118 65)⟩,⟨(R Z1143 u88 88),Z5215,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1946 u46 46),(R Z6072 u104 104),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6855 u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z334,Z4350,Z7734,Z334⟩,⟨Z1375,(R Z5441 u90 90),Z1375,Z1375⟩,⟨Z2182,(R (R Z6326 u16 16) u80 80),Z2182,Z2182⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7074 u16 16) u80 80) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z554,Z4508,Z554,Z554⟩,⟨(R u29 Z1505 29),Z5579,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),(R Z6484 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3462,(R (R Z7419 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R Z984 u84 84),Z4777,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1763,Z5745,Z1763,Z1763⟩,⟨Z2574,Z6692,Z2574,Z2574⟩,⟨Z3684,(R Z7489 u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,Z7520,(R u65 Z23 65)⟩,⟨(R u20 Z1006 20),Z4820,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1825,Z5954,Z1825,Z1825⟩,⟨(R u60 Z2642 60),(R (R Z6786 u16 16) u80 80),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u1 Z201 1),Z4043,(R Z7657 u88 88),(R u1 Z201 1)⟩,⟨Z1192,(R Z5245 u90 90),Z1192,Z1192⟩,⟨(R u39 Z1990 39),(R Z6138 u104 104),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u60 Z2958 60),(R (R Z6943 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z374 u16 16),Z4399,Z7777,(R Z374 u16 16)⟩,⟨Z1410,Z5475,Z1410,Z1410⟩,⟨Z2223,Z6380,Z2223,Z2223⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7192 u16 16) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4556,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5619 u90 90),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2467,Z6546,Z2467,Z2467⟩,⟨Z3546,(R (R Z7439 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,Z7554,(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),Z4844,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,Z5996,Z1847,Z1847⟩,⟨(R Z2757 u56 56),Z6808,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u14 Z267 14),Z4219,(R Z7685 u88 88),(R u14 Z267 14)⟩,⟨Z1215,Z5271,Z1215,Z1215⟩,⟨Z2045,(R Z6188 u88 88),Z2045,Z2045⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z6971 u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4434 u90 90),(R (R Z7802 u64 64) u104 104),(R u65 Z446 65)⟩,⟨(R u29 Z1468 29),(R Z5519 u90 90),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2250 60),(R Z6418 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3333,(R (R Z7300 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z772 u80 80),Z4602,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5665,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6588,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3589,(R (R Z7456 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z87,Z3881,Z7586,Z87⟩,⟨Z1118,Z4874,Z1118,Z1118⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6042 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2787,Z6833,Z2787,Z2787⟩⟩,⟨⟨(R u39 Z307 39),Z4322,(R Z7709 u104 104),(R u39 Z307 39)⟩,⟨Z1323,Z5422,Z1323,Z1323⟩,⟨Z2150,(R (R Z6298 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u60 Z3056 60),(R Z7014 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z533 u12 12),Z4475,(R Z7851 u64 64),(R Z533 u12 12)⟩,⟨(R u93 Z1493 93),Z5545,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),(R Z6458 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3412,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z4687,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1734,Z5711,Z1734,Z1734⟩,⟨(R u49 Z2531 49),Z6644,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4004,(R (R Z7635 u88 88) u104 104),(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),(R Z5222 u90 90),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,Z6082,Z1960,Z1960⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R Z6862 u64 64) u104 104),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z348 u103 103),Z4364,(R Z7741 u104 104),(R Z348 u103 103)⟩,⟨Z1382,Z5447,Z1382,Z1382⟩,⟨Z2186,(R (R Z6334 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7078 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z564,Z4518,Z564,Z564⟩,⟨(R u29 Z1509 29),(R Z5591 u90 90),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3467,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u20 Z990 20),Z4799,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u39 Z1783 39),Z5759,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2587 49),(R Z6708 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3704,Z7498,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,Z7528,(R u65 Z27 65)⟩,⟨(R u20 Z1010 20),(R Z4827 u90 90),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1829,(R (R Z5970 u16 16) u80 80),Z1829,Z1829⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4198,(R (R Z7662 u88 88) u104 104),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),Z5251,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6150,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2964,Z6948,Z2964,Z2964⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4403,Z7783,(R (R Z400 u80 80) u88 88)⟩,⟨Z1414,Z5489,Z1414,Z1414⟩,⟨Z2236,Z6388,Z2236,Z2236⟩,⟨(R u120 Z3305 120),(R (R Z7200 u16 16) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u14 Z688 14),Z4567,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u93 Z1590 93),(R Z5633 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2484 u80 80),Z6554,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3555,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,Z7562,(R u1 Z44 1)⟩,⟨Z1096,Z4852,Z1096,Z1096⟩,⟨Z1854,Z6004,Z1854,Z1854⟩,⟨Z2768,Z6816,Z2768,Z2768⟩⟩,⟨⟨Z283,Z4232,Z7690,Z283⟩,⟨(R u29 Z1255 29),Z5279,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z6210,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 Z3012 63),(R Z6976 u88 88),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4446 u90 90),(R Z7815 u104 104),(R u14 Z465 14)⟩,⟨(R u29 Z1474 29),Z5525,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2259 60),Z6426,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3351,(R Z7308 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z830,Z4615,Z830,Z830⟩,⟨(R (R Z1658 u80 80) u88 88),Z5673,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R Z6606 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,Z7603,(R u1 Z92 1)⟩,⟨Z1127,Z4889,Z1127,Z1127⟩,⟨(R Z1920 u103 103),Z6050,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2817 120),Z6841,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u39 Z315 39),Z4329,Z7715,(R u39 Z315 39)⟩,⟨Z1330,Z5429,Z1330,Z1330⟩,⟨(R Z2157 u46 46),(R (R Z6306 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u60 Z3066 60),(R Z7026 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z542 76),Z4492,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1497 93),Z5553,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),(R Z6468 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3427,(R (R Z7408 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z934 u90 90),Z4703,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1749,Z5719,Z1749,Z1749⟩,⟨(R u113 Z2551 113),Z6658,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3652,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4009,(R Z7640 u88 88),(R u20 Z147 20)⟩,⟨Z1155,Z5226,Z1155,Z1155⟩,⟨(R Z1971 u104 104),Z6106,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2921 113),Z6871,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4374,Z7748,(R Z352 u103 103)⟩,⟨Z1388,Z5454,Z1388,Z1388⟩,⟨Z2192,(R (R Z6344 u16 16) u80 80),Z2192,Z2192⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z7107 u88 88),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z599 76),Z4528,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1535 93),(R Z5598 u90 90),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),(R Z6502 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3506,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u20 Z994 20),Z4803,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1812 u103 103),Z5774,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),(R Z6719 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3713,(R Z7503 u88 88),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3769,Z7536,(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),(R Z4832 u90 90),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,Z5980,Z1833,Z1833⟩,⟨(R u113 Z2713 113),Z6797,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z249 14),(R Z4204 u90 90),(R Z7668 u88 88),(R u14 Z249 14)⟩,⟨(R u20 Z1202 20),Z5258,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u39 Z2031 39),Z6160,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2993 u124 124),Z6954,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4416,Z7794,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1420 60),Z5501,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2240,(R Z6402 u88 88),Z2240,Z2240⟩,⟨Z3317,(R Z7227 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4572,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1627 u16 16),(R Z5645 u90 90),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2492 49),(R Z6570 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3568,(R (R Z7447 u16 16) u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R Z7568 u88 88),(R u65 Z64 65)⟩,⟨Z1102,Z4859,Z1102,Z1102⟩,⟨Z1864,Z6014,Z1864,Z1864⟩,⟨(R u120 Z2773 120),(R Z6820 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z292,Z4246,(R Z7697 u104 104),Z292⟩,⟨(R u93 Z1292 93),Z5293,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3045,Z6987,Z3045,Z3045⟩⟩,⟨⟨Z479,(R Z4450 u90 90),Z7820,Z479⟩,⟨(R u93 Z1485 93),Z5532,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2273,Z6434,Z2273,Z2273⟩,⟨Z3361,(R Z7337 u88 88),Z3361,Z3361⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4656,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5687,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6614 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3617,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3982,Z7612,(R u1 Z104 1)⟩,⟨Z1139,(R Z5209 u90 90),Z1139,Z1139⟩,⟨Z1937,Z6062,Z1937,Z1937⟩,⟨(R u120 Z2868 120),(R Z6848 u104 104),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z328,Z4341,(R Z7722 u64 64),Z328⟩,⟨Z1363,(R Z5434 u90 90),Z1363,Z1363⟩,⟨(R Z2162 u46 46),(R (R Z6316 u16 16) u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7069 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u76 Z546 76),Z4496,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1501 29),Z5567,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),(R Z6476 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3455,(R (R Z7412 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z962,(R Z4771 u90 90),Z962,Z962⟩,⟨Z1759,Z5733,Z1759,Z1759⟩,⟨(R u113 Z2555 113),Z6668,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3675,(R (R Z7484 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4024,(R (R Z7644 u88 88) u104 104),(R u76 Z176 76)⟩,⟨Z1169,Z5233,Z1169,Z1169⟩,⟨Z1975,Z6120,Z1975,Z1975⟩,⟨(R u113 Z2934 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z357,Z4379,(R Z7767 u64 64),Z357⟩,⟨Z1395,Z5459,Z1395,Z1395⟩,⟨Z2203,(R Z6354 u88 88),Z2203,Z2203⟩,⟨Z3202,Z7138,Z3202,Z3202⟩⟩,⟨⟨(R u76 Z606 76),Z4533,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1555 29),(R Z5603 u90 90),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z6520,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3527,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u20 Z998 20),Z4808,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1817 u103 103),Z5797,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),Z6758,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3719,(R Z7508 u88 88),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3739,Z7516,(R u65 Z20 65)⟩,⟨(R u20 Z1003 20),Z4816,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1822,Z5841,Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4032,(R Z7653 u88 88),(R Z190 u84 84)⟩,⟨Z1174,(R Z5240 u90 90),Z1174,Z1174⟩,⟨(R u39 Z1984 39),Z6130,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u60 Z2950 60),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z366,Z4394,(R Z7774 u104 104),Z366⟩,⟨Z1407,Z5468,Z1407,Z1407⟩,⟨(R Z2212 u47 47),Z6366,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3209,Z7152,Z3209,Z3209⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4547,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5612 u90 90),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R Z6538 u104 104),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3542,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,Z7549,(R u1 Z37 1)⟩,⟨Z1065,Z4840,Z1065,Z1065⟩,⟨Z1838,Z5990,Z1838,Z1838⟩,⟨Z2753,(R Z6805 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z263,Z4212,(R Z7675 u88 88),Z263⟩,⟨Z1209,Z5266,Z1209,Z1209⟩,⟨(R u39 Z2039 39),Z6178,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z6959 u88 88),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4430 u90 90),(R Z7799 u104 104),(R u1 Z421 1)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5514 u90 90),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u60 Z2245 60),Z6412,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3325,(R Z7269 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4596,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5658,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z6582,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3575,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,Z7578,(R u65 Z69 65)⟩,⟨Z1114,Z4869,Z1114,Z1114⟩,⟨(R Z1869 u104 104),(R Z6028 u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2779,(R (R Z6828 u64 64) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R Z298 u78 78),(R Z4317 u90 90),(R Z7706 u104 104),(R Z298 u78 78)⟩,⟨Z1317,(R Z5418 u90 90),Z1317,Z1317⟩,⟨Z2140,Z6280,Z2140,Z2140⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7009 u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z512,Z4470,(R Z7832 u64 64),Z512⟩,⟨(R u93 Z1490 93),Z5540,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u76 Z2283 76),(R Z6448 u64 64),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3392,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z883,Z4675,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5700,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3633,(R (R Z7470 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3997 u90 90),Z7630,(R u65 Z125 65)⟩,⟨(R Z1144 u88 88),Z5216,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1948 u46 46),Z6074,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6856 u104 104),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z340,Z4351,Z7738,Z340⟩,⟨Z1376,Z5443,Z1376,Z1376⟩,⟨Z2183,(R (R Z6328 u16 16) u80 80),Z2183,Z2183⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7075 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z555,Z4513,Z555,Z555⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5587 u90 90),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2324 109),(R Z6486 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3463,(R (R Z7420 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z985 u84 84),Z4778,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1765,Z5754,Z1765,Z1765⟩,⟨Z2575,Z6696,Z2575,Z2575⟩,⟨Z3688,Z7490,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R Z7521 u64 64),(R u65 Z24 65)⟩,⟨(R u20 Z1007 20),Z4821,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1826,Z5960,Z1826,Z1826⟩,⟨(R u60 (R u20 Z2648 20) 60),(R (R Z6787 u16 16) u80 80),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R Z218 u13 13),Z4044,(R (R Z7659 u64 64) u88 88),(R Z218 u13 13)⟩,⟨Z1193,Z5247,Z1193,Z1193⟩,⟨(R u39 Z1993 39),Z6142,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u60 Z2959 60),(R (R Z6944 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z375 u16 16),Z4400,Z7778,(R Z375 u16 16)⟩,⟨Z1411,Z5476,Z1411,Z1411⟩,⟨Z2229,Z6382,Z2229,Z2229⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7193 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4561,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),(R Z5620 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2473,Z6548,Z2473,Z2473⟩,⟨Z3547,(R (R Z7440 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,Z7555,(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),Z4847,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,(R Z5998 u104 104),Z1848,Z1848⟩,⟨(R u120 Z2762 120),Z6811,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z270,Z4220,(R (R Z7686 u64 64) u88 88),Z270⟩,⟨(R u20 Z1218 20),Z5272,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2048,Z6198,Z2048,Z2048⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6973 u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4441 u90 90),(R Z7804 u104 104),(R u65 Z452 65)⟩,⟨(R u29 Z1469 29),Z5521,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2253,(R Z6420 u104 104),Z2253,Z2253⟩,⟨Z3335,(R (R Z7301 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z773 u80 80),Z4603,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1655 u80 80),Z5666,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),Z6594,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3591,(R (R Z7457 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R Z7587 u64 64),Z88⟩,⟨Z1119,Z4883,Z1119,Z1119⟩,⟨(R u109 Z1905 109),(R (R Z6044 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6837,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z308,Z4325,(R Z7710 u104 104),Z308⟩,⟨Z1327,Z5424,Z1327,Z1327⟩,⟨Z2151,(R (R Z6300 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u60 Z3060 60),(R (R Z7015 u64 64) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4486,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1494 93),Z5546,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R Z6460 u88 88),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨Z3417,(R (R Z7404 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z4688,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1735,Z5712,Z1735,Z1735⟩,⟨(R u49 Z2532 49),Z6648,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,(R (R Z7474 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R Z7636 u88 88),(R u65 Z129 65)⟩,⟨Z1148,Z5223,Z1148,Z1148⟩,⟨Z1967,Z6086,Z1967,Z1967⟩,⟨Z2893,Z6863,Z2893,Z2893⟩⟩,⟨⟨(R Z349 u103 103),(R Z4369 u90 90),(R Z7742 u104 104),(R Z349 u103 103)⟩,⟨Z1383,Z5448,Z1383,Z1383⟩,⟨Z2187,(R (R Z6336 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3158,(R (R Z7079 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z593 76),Z4519,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5592 u90 90),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2356 109),Z6494,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3489,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u20 Z991 20),(R Z4800 u90 90),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1789,Z5768,Z1789,Z1789⟩,⟨(R u49 Z2588 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3706,Z7499,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,Z7532,(R u65 Z28 65)⟩,⟨(R u20 Z1011 20),(R Z4828 u90 90),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1830,Z5974,Z1830,Z1830⟩,⟨(R u49 Z2682 49),Z6793,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4199,(R (R Z7664 u88 88) u104 104),(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),Z5252,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6154,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2965,Z6950,Z2965,Z2965⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4404,Z7784,(R (R Z401 u80 80) u104 104)⟩,⟨(R u20 Z1415 20),Z5492,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2237,Z6392,Z2237,Z2237⟩,⟨Z3306,(R Z7203 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4568,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1591 93),(R Z5636 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6556,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3563,(R (R Z7444 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,Z7564,(R u1 Z45 1)⟩,⟨Z1098,Z4853,Z1098,Z1098⟩,⟨Z1858,Z6006,Z1858,Z1858⟩,⟨Z2770,(R Z6817 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z285,Z4233,Z7693,Z285⟩,⟨(R u29 Z1260 29),Z5280,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2095 45),Z6212,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u63 Z3017 63),(R Z6979 u88 88),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4447 u90 90),(R (R Z7816 u64 64) u104 104),(R u14 Z466 14)⟩,⟨(R u29 Z1477 29),Z5526,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2269,Z6428,Z2269,Z2269⟩,⟨Z3352,Z7314,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4616,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,Z5674,Z1659,Z1659⟩,⟨(R u113 Z2516 113),(R Z6608 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3614,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R Z7605 u104 104),(R u1 Z99 1)⟩,⟨Z1128,Z4892,Z1128,Z1128⟩,⟨Z1924,Z6052,Z1924,Z1924⟩,⟨(R u120 Z2820 120),Z6842,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z317,Z4333,Z7716,Z317⟩,⟨Z1332,(R Z5431 u90 90),Z1332,Z1332⟩,⟨(R Z2158 u46 46),(R (R Z6310 u16 16) u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u60 Z3067 60),(R Z7036 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z543 76),Z4493,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1498 93),Z5554,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),(R Z6470 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3451,(R (R Z7409 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z936,Z4704,Z936,Z936⟩,⟨Z1753,Z5720,Z1753,Z1753⟩,⟨(R u113 Z2552 113),Z6660,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3656,(R (R Z7480 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4013,(R Z7641 u88 88),(R u20 Z160 20)⟩,⟨Z1158,Z5228,Z1158,Z1158⟩,⟨(R Z1972 u104 104),(R (R Z6110 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2927 113),(R Z6873 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z353,Z4375,Z7751,Z353⟩,⟨Z1389,Z5455,Z1389,Z1389⟩,⟨Z2197,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2197,Z2197⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7120 u104 104),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z600 76),Z4530,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R Z1552 u78 78) u90 90),(R Z5599 u90 90),(R (R Z1552 u78 78) u90 90),(R (R Z1552 u78 78) u90 90)⟩,⟨(R u109 Z2361 109),Z6508,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3508,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3508,Z3508⟩⟩,⟨⟨(R u20 Z995 20),Z4804,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1813 u103 103),Z5777,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),Z6725,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3715,(R Z7505 u88 88),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3773,Z7537,(R u65 Z32 65)⟩,⟨(R u29 Z1050 29),(R Z4833 u90 90),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1834,(R Z5982 u88 88),Z1834,Z1834⟩,⟨(R u113 Z2719 113),Z6799,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z255 14),Z4206,(R Z7669 u88 88),(R u14 Z255 14)⟩,⟨Z1203,Z5259,Z1203,Z1203⟩,⟨(R u39 Z2032 39),Z6162,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2994 u90 90) u124 124),Z6955,(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4422 u90 90),(R Z7795 u64 64),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5509 u90 90),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2241,(R Z6404 u88 88),Z2241,Z2241⟩,⟨Z3318,(R Z7232 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4582,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R Z1628 u64 64),Z5653,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2494 49),(R Z6572 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3569,(R (R Z7448 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R Z7572 u88 88),(R u65 Z65 65)⟩,⟨Z1105,Z4861,Z1105,Z1105⟩,⟨(R Z1865 u104 104),Z6016,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2774 120),(R (R Z6821 u88 88) u104 104),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4247,Z7698,(R Z294 u78 78)⟩,⟨(R u93 Z1293 93),Z5296,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z6238,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6990,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4451 u90 90),Z7821,(R Z483 u12 12)⟩,⟨(R u93 Z1486 93),Z5533,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u76 Z2275 76),Z6436,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3372,(R Z7340 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4666,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5688,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6616 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3618,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3983,Z7615,(R u65 Z115 65)⟩,⟨Z1140,Z5211,Z1140,Z1140⟩,⟨Z1940,Z6064,Z1940,Z1940⟩,⟨(R u120 Z2871 120),Z6849,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z329,Z4342,Z7730,Z329⟩,⟨Z1368,(R Z5436 u90 90),Z1368,Z1368⟩,⟨Z2174,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2174,Z2174⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z547 76),Z4505,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1502 29),Z5570,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),(R Z6478 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3456,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z979,Z4773,Z979,Z979⟩,⟨Z1760,Z5736,Z1760,Z1760⟩,⟨(R u113 Z2556 113),(R Z6672 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3677,(R (R Z7486 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4025,(R Z7645 u88 88),(R u76 Z178 76)⟩,⟨Z1170,(R Z5235 u90 90),Z1170,Z1170⟩,⟨(R Z1976 u104 104),(R Z6122 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2939 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z359,Z4380,(R Z7769 u104 104),Z359⟩,⟨Z1396,Z5462,Z1396,Z1396⟩,⟨Z2204,(R Z6356 u88 88),Z2204,Z2204⟩,⟨Z3205,Z7139,Z3205,Z3205⟩⟩,⟨⟨(R u76 Z607 76),Z4534,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1556 29),(R Z5606 u90 90),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z6528,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3528,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u20 Z999 20),Z4811,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1818,Z5800,Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3722,(R Z7509 u88 88),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3741,Z7517,(R u65 Z21 65)⟩,⟨(R u20 Z1004 20),Z4817,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1823,Z5845,Z1823,Z1823⟩,⟨Z2628,(R (R Z6784 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z4041,(R Z7654 u88 88),(R u1 Z195 1)⟩,⟨Z1186,(R Z5241 u90 90),Z1186,Z1186⟩,⟨(R u39 Z1987 39),Z6134,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2953,(R (R Z6939 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z369,Z4395,(R (R Z7775 u64 64) u104 104),Z369⟩,⟨Z1408,Z5471,Z1408,Z1408⟩,⟨(R Z2214 u47 47),Z6368,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7168,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z615 76),Z4548,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1567 29),(R Z5615 u90 90),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R Z6540 u104 104),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3543,(R (R Z7437 u16 16) u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,Z7552,(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),Z4842,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1840,Z5992,Z1840,Z1840⟩,⟨Z2754,(R Z6806 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u14 Z264 14),Z4215,(R Z7676 u88 88),(R u14 Z264 14)⟩,⟨(R u20 Z1212 20),Z5268,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2041,Z6182,Z2041,Z2041⟩,⟨Z2999,(R Z6963 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z434 65),(R Z4431 u90 90),(R Z7800 u104 104),(R u65 Z434 65)⟩,⟨(R u76 Z1445 76),(R Z5515 u90 90),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2247,Z6414,Z2247,Z2247⟩,⟨Z3327,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z4599,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1639,Z5661,Z1639,Z1639⟩,⟨(R u113 Z2509 113),Z6584,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3577,(R (R Z7454 u16 16) u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,Z7579,(R u65 Z70 65)⟩,⟨Z1116,Z4870,Z1116,Z1116⟩,⟨(R Z1870 u104 104),Z6030,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2780,Z6829,Z2780,Z2780⟩⟩,⟨⟨(R Z299 u78 78),(R Z4318 u90 90),(R Z7707 u104 104),(R Z299 u78 78)⟩,⟨Z1321,Z5420,Z1321,Z1321⟩,⟨Z2145,(R (R Z6294 u16 16) u80 80),Z2145,Z2145⟩,⟨(R u60 Z3054 60),(R Z7011 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z525,Z4472,Z7840,Z525⟩,⟨(R u93 Z1491 93),Z5542,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u76 Z2286 76),(R Z6452 u88 88),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3393,(R (R Z7400 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨(R u20 Z894 20),Z4676,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1712,Z5708,Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z6630,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3635,(R (R Z7471 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4000 u90 90),(R Z7631 u64 64),(R u65 Z126 65)⟩,⟨(R Z1145 u88 88),Z5217,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1949 u46 46),Z6078,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6857 u104 104),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z343,Z4352,Z7739,Z343⟩,⟨Z1380,Z5444,Z1380,Z1380⟩,⟨Z2184,(R (R Z6330 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7076 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z557,Z4515,Z557,Z557⟩,⟨(R u29 Z1507 29),(R Z5588 u90 90),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),(R Z6488 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3464,(R (R Z7421 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R Z986 u84 84),Z4779,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u39 Z1770 39),Z5755,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2579 49),(R Z6700 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3691,Z7494,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,Z7522,(R u65 Z25 65)⟩,⟨(R u20 Z1008 20),Z4824,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1827,Z5962,Z1827,Z1827⟩,⟨(R u120 Z2660 120),(R (R Z6790 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4194,(R (R Z7660 u88 88) u104 104),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),Z5248,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1996 39),Z6146,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u60 Z2961 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z379 u16 16),Z4401,Z7779,(R Z379 u16 16)⟩,⟨Z1412,Z5479,Z1412,Z1412⟩,⟨Z2232,Z6384,Z2232,Z2232⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7195 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4563,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),(R Z5623 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2482 u104 104),Z6550,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3551,(R (R Z7441 u16 16) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R Z7556 u64 64),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),Z4849,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,(R Z6000 u104 104),Z1852,Z1852⟩,⟨(R u120 Z2763 120),Z6812,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z276,Z4227,Z7688,Z276⟩,⟨(R Z1225 u56 56),Z5275,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R Z2056 u56 56),(R Z6202 u104 104),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z6974 u88 88) u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z455,(R Z4442 u90 90),(R Z7805 u104 104),Z455⟩,⟨(R u29 Z1470 29),Z5522,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2254 60),Z6422,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3337,(R (R Z7304 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z774 u80 80),Z4604,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5667,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),(R Z6600 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3595,(R (R Z7458 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,Z7588,(R u1 Z90 1)⟩,⟨Z1120,Z4884,Z1120,Z1120⟩,⟨(R u109 Z1906 109),Z6046,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6839,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u39 Z309 39),Z4326,(R (R Z7711 u64 64) u104 104),(R u39 Z309 39)⟩,⟨Z1328,Z5425,Z1328,Z1328⟩,⟨Z2152,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2152,Z2152⟩,⟨(R u60 Z3061 60),Z7017,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z539 76),Z4490,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1495 93),Z5549,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3422,(R (R Z7405 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z932 u84 84),Z4701,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1736,Z5715,Z1736,Z1736⟩,⟨(R u113 Z2549 113),Z6654,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3642,(R (R Z7476 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4007,(R Z7637 u88 88),(R u65 Z130 65)⟩,⟨Z1149,Z5224,Z1149,Z1149⟩,⟨Z1968,Z6088,Z1968,Z1968⟩,⟨(R u49 Z2895 49),Z6865,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4370 u90 90),(R Z7745 u104 104),(R Z350 u103 103)⟩,⟨Z1384,Z5449,Z1384,Z1384⟩,⟨Z2188,(R (R Z6340 u16 16) u80 80),Z2188,Z2188⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7080 u16 16) u80 80),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4520,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1528 93),(R Z5593 u90 90),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z6496,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3495,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u20 Z992 20),Z4801,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1799,Z5769,Z1799,Z1799⟩,⟨(R u49 Z2589 49),Z6717,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3707,(R Z7500 u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,Z7533,(R u65 Z29 65)⟩,⟨(R u20 Z1015 20),(R Z4829 u90 90),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1831,Z5976,Z1831,Z1831⟩,⟨(R u49 Z2688 49),(R Z6794 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z244,(R Z4202 u90 90),(R (R (R Z7666 u64 64) u88 88) u104 104),Z244⟩,⟨(R Z1199 u88 88),Z5253,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6156,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2978,Z6952,Z2978,Z2978⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4414,(R Z7786 u64 64),(R (R Z402 u88 88) u104 104)⟩,⟨(R u60 Z1417 60),Z5494,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2238,Z6394,Z2238,Z2238⟩,⟨(R u120 Z3310 120),Z7212,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4569,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1593 93),(R Z5638 u90 90),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6560,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3564,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R Z7565 u64 64),(R u65 Z62 65)⟩,⟨Z1099,Z4854,Z1099,Z1099⟩,⟨Z1859,Z6008,Z1859,Z1859⟩,⟨(R u120 Z2771 120),(R Z6818 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z286,Z4235,Z7694,Z286⟩,⟨(R u29 Z1261 29),Z5283,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2107,Z6218,Z2107,Z2107⟩,⟨(R u63 Z3018 63),(R Z6980 u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4448 u90 90),(R (R Z7817 u64 64) u104 104),(R u14 Z476 14)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5527,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2270,Z6430,Z2270,Z2270⟩,⟨Z3353,Z7321,Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4651,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5675,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6610 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3615,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3923 u90 90),(R Z7609 u104 104),(R u1 Z102 1)⟩,⟨Z1131,Z4896,Z1131,Z1131⟩,⟨Z1934,(R Z6054 u88 88),Z1934,Z1934⟩,⟨(R (R Z2839 u103 103) u127 127),Z6845,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u39 Z318 39),Z4334,Z7720,(R u39 Z318 39)⟩,⟨Z1333,(R Z5432 u90 90),Z1333,Z1333⟩,⟨(R Z2159 u46 46),(R (R Z6312 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u60 Z3068 60),(R Z7060 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u76 Z544 76),Z4494,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1499 93),Z5557,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),(R Z6472 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3452,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u20 Z941 20),Z4769,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1755,Z5723,Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z6662,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3671,(R (R Z7481 u16 16) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4016,(R (R Z7642 u64 64) u88 88),(R Z163 u12 12)⟩,⟨Z1161,Z5229,Z1161,Z1161⟩,⟨(R Z1973 u104 104),Z6114,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2928 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z354,Z4377,(R Z7753 u64 64),Z354⟩,⟨Z1391,Z5457,Z1391,Z1391⟩,⟨Z2198,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2198,Z2198⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z7129 u104 104),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u76 Z601 76),Z4531,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1553,(R Z5601 u90 90),Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z6512,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3512,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3512,Z3512⟩⟩,⟨⟨(R u20 Z996 20),Z4806,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1814 u103 103),Z5781,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3716,(R Z7506 u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3774,Z7546,(R u65 Z34 65)⟩,⟨(R u29 Z1051 29),(R Z4836 u90 90),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1835,(R Z5984 u88 88),Z1835,Z1835⟩,⟨Z2731,Z6800,Z2731,Z2731⟩⟩,⟨⟨(R u14 Z256 14),Z4207,(R Z7670 u88 88),(R u14 Z256 14)⟩,⟨Z1204,Z5261,Z1204,Z1204⟩,⟨(R u39 Z2034 39),Z6164,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R (R Z2995 u90 90) u124 124),Z6956,(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4424 u90 90),(R Z7796 u64 64),(R u1 Z408 1)⟩,⟨(R u20 Z1424 20),(R Z5510 u90 90),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨Z3319,(R Z7235 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z724,Z4583,Z724,Z724⟩,⟨(R (R Z1629 u16 16) u64 64),Z5654,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6574,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3570,(R (R Z7450 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R Z7575 u88 88),(R u65 Z66 65)⟩,⟨Z1107,Z4862,Z1107,Z1107⟩,⟨(R Z1866 u104 104),Z6020,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2775 120),(R Z6822 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4248,Z7703,(R Z295 u78 78)⟩,⟨(R Z1304 u90 90),Z5298,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 Z2121 109),Z6258,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6998,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4452 u90 90),Z7823,(R u76 Z489 76)⟩,⟨(R u93 Z1487 93),Z5535,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u76 Z2277 76),Z6438,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3373,(R (R Z7342 u64 64) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4667,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5691,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,(R Z6620 u104 104),Z2522,Z2522⟩,⟨Z3619,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3984,Z7616,(R u65 Z116 65)⟩,⟨Z1141,Z5212,Z1141,Z1141⟩,⟨Z1943,Z6066,Z1943,Z1943⟩,⟨(R u120 Z2877 120),Z6850,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z331,Z4343,(R Z7731 u64 64),Z331⟩,⟨Z1369,(R Z5437 u90 90),Z1369,Z1369⟩,⟨Z2176,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2176,Z2176⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7071 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u76 Z548 76),Z4506,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5572,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2321 109),(R Z6480 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3458,(R (R Z7417 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z980,Z4774,Z980,Z980⟩,⟨Z1761,Z5738,Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z6676,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3680,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z180,Z4027,(R Z7646 u88 88),Z180⟩,⟨Z1171,(R Z5236 u90 90),Z1171,Z1171⟩,⟨(R u39 Z1978 39),(R Z6124 u88 88),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2942,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z360,Z4382,(R Z7770 u104 104),Z360⟩,⟨Z1401,Z5464,Z1401,Z1401⟩,⟨Z2205,Z6358,Z2205,Z2205⟩,⟨Z3206,(R Z7145 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u76 Z611 76),Z4535,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5608 u90 90),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2435,(R Z6530 u64 64),Z2435,Z2435⟩,⟨Z3531,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4813 u90 90),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1819,Z5802,Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3733,(R Z7510 u88 88),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35937 ok35937)
