import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s39679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 8560081973902582349860) (lf 57349)) (node (lf 10846928735012479320070) (lf 1135012670153392192) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575599) (lf 7896161313535881281566) (lf 12953575599) (lf 12953575599)) (node (lf 1826975) (lf 828752501791981604) (lf 1826975) (lf 1826975))) (node (node (lf 13624270987) (lf 3457359) (lf 8707800048277673082928) (lf 13624270987)) (node (lf 130304812884109) (lf 819749699845537836) (lf 130304812884109) (lf 130304812884109)) (node (lf 7047028805) (lf 8265006131814288850990) (lf 7047028805) (lf 7047028805)) (node (lf 15503777959) (lf 1071984265065775208) (lf 15503777959) (lf 15503777959))) (node (node (lf 5704425491) (lf 112159850332195) (lf 8781695128555888640080) (lf 5704425491)) (node (lf 31339638579221) (lf 6346391613663047041048) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465229) (lf 9298167919530025418806) (lf 5436465229) (lf 5436465229)) (node (lf 1108019665060905138) (lf 891813885987192840) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1677893641) (lf 963859941058854942) (lf 1677893641) (lf 1677893641)) (node (lf 35737953558553) (lf 9298077831044803428376) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272585) (lf 129752774836232) (lf 6510272585) (lf 6510272585)) (node (lf 17249001711) (lf 8781397854696597929998) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1204363) (lf 3522863) (lf 8560226089090658467876) (lf 1204363)) (node (lf 15637815463) (lf 1008918479804039244) (lf 15637815463) (lf 15637815463)) (node (lf 106115557171377) (lf 7527082324569524437036) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892581) (lf 1062940781927301158) (lf 1892581) (lf 1892581))) (node (node (lf 774698310208405636) (lf 3539291) (lf 1062950674377506872) (lf 774698310208405636)) (node (lf 61026049777679) (lf 963865987433283630) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302214667) (lf 9298113871936450363438) (lf 5302214667) (lf 5302214667)) (node (lf 1941613) (lf 140753998405750) (lf 1941613) (lf 1941613))) (node (node (lf 954846693886673028) (lf 734173610880778264) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99517816152213) (lf 7527046284777389129752) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329702032) (lf 8265096213702441074752) (lf 123159329702032) (lf 123159329702032)) (node (lf 134705544077493) (lf 1071965570347876360) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269899) (lf 900827139401121836) (lf 1269899) (lf 1269899)) (node (lf 12953526425) (lf 774706002561171486) (lf 12953526425) (lf 12953526425)) (node (lf 761931) (lf 1062934733606715404) (lf 761931) (lf 761931)) (node (lf 141304157438144) (lf 6493992585651732906004) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 936839987327434790) (lf 11074117765)) (node (lf 11611234443) (lf 1135024762163740739) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 7527172396562072010796) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1071953476592713776) (lf 7315726437) (lf 7315726437))) (node (node (lf 96216999387271) (lf 3277175) (lf 9076897063737167347768) (lf 96216999387271)) (node (lf 8781442908838841073806) (lf 954863186225037366) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323595) (lf 8265042163909842763828) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598572) (lf 1098959680723648520) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84023517546404981246148614) (lf 89620398850072) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 6715425574329711493144) (lf 34638441930791) (lf 34638441930791)) (node (lf 5704818709) (lf 1008918473160114252) (lf 5704818709) (lf 5704818709)) (node (lf 1112522164304265398) (lf 140753326931976) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 794655) (lf 1008901980485607470) (lf 794655) (lf 794655)) (node (lf 1564843) (lf 810734799580200990) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 1071941932995690510) (lf 1728667) (lf 1728667)) (node (lf 3227913) (lf 936830091722784788) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 9076626843361478115376) (lf 13355835527)) (node (lf 90671650296583557193433100) (lf 1008889889079164952) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466154191170060422) (lf 7084360467899201519662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 135250333057092) (lf 7047274567) (lf 7047274567))) (node (node (lf 936845489248256140) (lf 83572547936280) (lf 1071986461069115460) (lf 936845489248256140)) (node (lf 11879686289) (lf 1135017066924834888) (lf 11879686289) (lf 11879686289)) (node (lf 61029271347279) (lf 7527136373262611120182) (lf 61029271347279) (lf 61029271347279)) (node (lf 7315529777) (lf 792724797103849480) (lf 7315529777) (lf 7315529777))) (node (node (lf 118209782145159) (lf 783715955963707422) (lf 118209782145159) (lf 118209782145159)) (node (lf 100617327796375) (lf 7527136356769936703512) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 10402881604) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050675347548) (lf 1062926485121695756) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 55528894341157) (lf 1008913531129298998) (lf 55528894341157) (lf 55528894341157)) (node (lf 1024061) (lf 8265006123018195828766) (lf 1024061) (lf 1024061)) (node (lf 14832804045) (lf 1098963531162615828) (lf 14832804045) (lf 14832804045)) (node (lf 3473693) (lf 1153018271696814102) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 90119) (lf 3309863) (lf 9076590807967389319204) (lf 90119)) (node (lf 12282355879) (lf 918844288233209928) (lf 12282355879) (lf 12282355879)) (node (lf 12819292319) (lf 9298122870339612098590) (lf 12819292319) (lf 12819292319)) (node (lf 141302345474257) (lf 1044925283906158628) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 3020005387) (lf 3424597) (lf 1153035865627951152) (lf 3020005387)) (node (lf 8707709976289488486540) (lf 94567664304172) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436416009) (lf 8265042160611307880494) (lf 5436416009) (lf 5436416009)) (node (lf 15638257865) (lf 140753058881640) (lf 15638257865) (lf 15638257865))) (node (node (lf 3556941829) (lf 13087408206) (lf 1153051260938453072) (lf 3556941829)) (node (lf 33538930286629) (lf 7084261376612771282968) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750395977) (lf 7896107289032050409536) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329415253) (lf 140749836845064) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3825410057) (lf 1008913529518686238) (lf 3825410057) (lf 3825410057)) (node (lf 4362543157) (lf 7896161310237346398232) (lf 4362543157) (lf 4362543157)) (node (lf 712729) (lf 17181138952) (lf 712729) (lf 712729)) (node (lf 17248936127) (lf 936826793187901454) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1597587) (lf 3375413) (lf 9076734923155465437220) (lf 1597587)) (node (lf 15637880997) (lf 123156241842254) (lf 15637880997) (lf 15637880997)) (node (lf 869299194305118384) (lf 8264952087519248678956) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 140748629696550) (lf 1876131) (lf 1876131))) (node (node (lf 918828891447050372) (lf 3195235) (lf 1153030368606601272) (lf 918828891447050372)) (node (lf 91277957943850287122169870) (lf 864790094165835828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053954476615417994) (lf 7084369478396991160372) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8389501005) (lf 738668406630367240) (lf 8389501005) (lf 8389501005))) (node (node (lf 954862087250813060) (lf 878296495538143256) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702591025317) (lf 8264916047727113371672) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 9298167925027583557696) (lf 14430150867) (lf 14430150867)) (node (lf 1103514964915290292) (lf 1062963868517138440) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1302559) (lf 1008900885470511148) (lf 1302559) (lf 1302559)) (node (lf 516147) (lf 9297933719155262193694) (lf 516147) (lf 516147)) (node (lf 680011) (lf 140747891376140) (lf 680011) (lf 680011)) (node (lf 3219847) (lf 1153011674492731412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3522875) (lf 9002947947960004640806) (lf 1006706695)) (node (lf 15771984011) (lf 1135030264486920288) (lf 15771984011) (lf 15771984011)) (node (lf 97926681115941660810297348) (lf 918828887218683948) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 101165472186424) (lf 7315693605) (lf 7315693605))) (node (node (lf 6420178585566483398790) (lf 3539321) (lf 1071965570347876420) (lf 6420178585566483398790)) (node (lf 35737416622125) (lf 900825488254632000) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301325) (lf 9298077846437966217268) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413527748780) (lf 936831191234035720) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 87421443301511) (lf 954846689523949592) (lf 87421443301511) (lf 87421443301511)) (node (lf 34638307581975) (lf 810731501045317656) (lf 34638307581975) (lf 34638307581975)) (node (lf 134155184283858) (lf 9298167931624653324364) (lf 134155184283858) (lf 134155184283858)) (node (lf 974953) (lf 6789140486433576091660) (lf 974953) (lf 974953))) (node (node (lf 532505) (lf 864790095440904244) (lf 532505) (lf 532505)) (node (lf 1400987) (lf 9297969747952281223198) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 140747891392526) (lf 6510321741) (lf 6510321741)) (node (lf 3457291) (lf 9003056024455457079316) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1188963496369373188) (lf 3227975) (lf 1044931877553078320) (lf 1188963496369373188)) (node (lf 90673421238057828838834188) (lf 810734804009386014) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 4899528773) (lf 9297969756748374245422) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 1062958374113345606) (lf 7986798663) (lf 7986798663))) (node (node (lf 1204243) (lf 107212988088350) (lf 140753461166148) (lf 1204243)) (node (lf 1466419) (lf 1008918476381487180) (lf 1466419) (lf 1466419)) (node (lf 61029271330887) (lf 7896107283534492270646) (lf 61029271330887) (lf 61029271330887)) (node (lf 1657385143260282928) (lf 1098969576328445960) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 7896026202252887867526) (lf 819744752982736926) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 8265006119719660945432) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 85221680726024) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852565098911132447113276) (lf 8707800028486463782924) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12148121765) (lf 918839888039215168) (lf 12148121765) (lf 12148121765)) (node (lf 12685058221) (lf 7822320294045380313118) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 792718756635082774) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 1153030366324899862) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 1153022670682914852) (lf 1138821)) (node (lf 15503646887) (lf 963880277192015939) (lf 15503646887) (lf 15503646887)) (node (lf 1564831) (lf 7379481350381815316524) (lf 1564831) (lf 1564831)) (node (lf 1153045214564942032) (lf 140748495478820) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9887797121270128132100) (lf 3490135) (lf 9003074054247129382960) (lf 9887797121270128132100)) (node (lf 26941189349415) (lf 1135001673762045996) (lf 26941189349415) (lf 26941189349415)) (node (lf 127557309112518) (lf 8265060175009817395246) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449976939) (lf 1108015258960576620) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190675) (lf 117657408553027) (lf 9076897090125446414440) (lf 99516071190675)) (node (lf 64324987297813) (lf 7822131139562495524888) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396644407632502292552) (lf 7822338327135587500096) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7852433461) (lf 129749620391944) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715094462613) (lf 783720904101576748) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 9298122867041077215256) (lf 12416639157) (lf 12416639157)) (node (lf 5704851481) (lf 747682759690207244) (lf 5704851481) (lf 5704851481)) (node (lf 140753999085758) (lf 9002947934765865107470) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1409359877) (lf 3522869) (lf 9076861023945032040484) (lf 1409359877)) (node (lf 127555698213028) (lf 963886874261880899) (lf 127555698213028) (lf 127555698213028)) (node (lf 1153027620231119024) (lf 8264961094718503436332) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892515) (lf 96765278191664) (lf 1892515) (lf 1892515))) (node (node (lf 43433863536651) (lf 3375473) (lf 8707908139066776682552) (lf 43433863536651)) (node (lf 97318524477583) (lf 954862086713409588) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162573) (lf 7379562419573154644020) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 1098956382188716040) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47832447000599) (lf 819744752580083736) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 7084333434206809341976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 963880277192065096) (lf 14430134419) (lf 14430134419)) (node (lf 7986896951) (lf 140751447654408) (lf 7986896951) (lf 7986896951))) (node (node (lf 122606218043535) (lf 1135014320024813612) (lf 122606218043535) (lf 122606218043535)) (node (lf 1007667) (lf 7379481342685233922078) (lf 1007667) (lf 1007667)) (node (lf 1827037) (lf 747682759824424974) (lf 1827037) (lf 1827037)) (node (lf 3416479) (lf 1153018271562596372) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543626759) (lf 3440961) (lf 9076861025044543668262) (lf 1543626759)) (node (lf 26941055131661) (lf 810731505474502680) (lf 26941055131661) (lf 26941055131661)) (node (lf 98531217785703672605851654) (lf 9298077842039919706156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 1062950677531951160) (lf 15906709733) (lf 15906709733))) (node (node (lf 783713206245908614) (lf 3391869) (lf 1062963868517138500) (lf 783713206245908614)) (node (lf 1369129474381430828) (lf 963875883037933632) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 990906280989769868) (lf 1135006070466002996) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040911023) (lf 140747554865160) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879239) (lf 1008889885857701912) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855638) (lf 9297969744653746339864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364884) (lf 1008923970718318670) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852597305) (lf 8707610877302113878028) (lf 7852597305) (lf 7852597305))) (node (node (lf 303139) (lf 1008905283517022260) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 7896026205547059920926) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 792718756500865044) (lf 8389369941) (lf 8389369941)) (node (lf 3244303) (lf 9076897043945958047764) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1188989885655097350) (lf 3375437) (lf 1107982273275789360) (lf 1188989885655097350)) (node (lf 95119232770189) (lf 918821195066474526) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874311) (lf 7896026214343152943150) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 140750777180230) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 95668451541038) (lf 8781587036667273412678) (lf 12013707411)) (node (lf 12148170899) (lf 123154966773838) (lf 12148170899) (lf 12148170899)) (node (lf 100948774286038799349235726) (lf 8265060179407863906358) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986913395) (lf 936845484885409800) (lf 7986913395) (lf 7986913395))) (node (node (lf 1677910037) (lf 878307491057238046) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 7822320290746845429784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 91269867290632) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224653533) (lf 9076861010750892507148) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15369412773) (lf 954868685058244672) (lf 15369412773) (lf 15369412773)) (node (lf 1564735) (lf 7822338308443889827870) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 936833944711200790) (lf 6376054863) (lf 6376054863)) (node (lf 3522847) (lf 1153051257046138902) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 1098968476817063972) (lf 1138823)) (node (lf 11879637157) (lf 112155421147203) (lf 11879637157) (lf 11879637157)) (node (lf 11806208975238779568176) (lf 7895990184446622285868) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 827459) (lf 91269867536422) (lf 827459) (lf 827459))) (node (node (lf 95117487743109) (lf 3391835) (lf 1153056756349190192) (lf 95117487743109)) (node (lf 61026184060943) (lf 900815592649981998) (lf 61026184060943) (lf 61026184060943)) (node (lf 127557309112518) (lf 1008901980485697582) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040943819) (lf 1108016360619688046) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235077) (lf 123158389719136) (lf 9076897092324469669996) (lf 117108257235077)) (node (lf 93091568025196665124454420) (lf 6420241640352802766872) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085524113) (lf 963875879145553984) (lf 123709085524113) (lf 123709085524113)) (node (lf 134706483601589) (lf 17180426248) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12349284502) (lf 819749701120606252) (lf 12349284502) (lf 12349284502)) (node (lf 12416639129) (lf 6715389548831227346974) (lf 12416639129) (lf 12416639129)) (node (lf 598041) (lf 891797947766325260) (lf 598041) (lf 598041)) (node (lf 17249050849) (lf 9076861011850404134926) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3473719) (lf 9002803832771928522790) (lf 4630618117)) (node (lf 3154485291) (lf 1135023665269669972) (lf 3154485291) (lf 3154485291)) (node (lf 614467) (lf 864785691690139692) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1044931880975925296) (lf 1990851) (lf 1990851))) (node (node (lf 9961593105863866925062) (lf 3506545) (lf 9003074058645175894072) (lf 9961593105863866925062)) (node (lf 131403384971407) (lf 864791193677463606) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827885064449117683724) (lf 9298023803242437673012) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 81368424022024) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 30238650327047) (lf 900809545872900120) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002857884217955877012) (lf 7822203197156533583896) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933397) (lf 9298113886230101524552) (lf 5704933397) (lf 5704933397)) (node (lf 16577880247) (lf 140753058463752) (lf 16577880247) (lf 16577880247))) (node (node (lf 999903581552459918) (lf 918829986596020270) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548467) (lf 9297942726354516951070) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 891797947900542990) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 8781478922788425629716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 8560118009296671146032) (lf 4764917767)) (node (lf 59926672416805) (lf 918817896531591192) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023044231) (lf 9298113870836938735660) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 127553751547972) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559503) (lf 3506557) (lf 140751447654468) (lf 114910844559503)) (node (lf 12953460911) (lf 109960827093064) (lf 12953460911) (lf 12953460911)) (node (lf 1062970472298815628) (lf 8265105214304626065460) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7449944145) (lf 936838887815544840) (lf 7449944145) (lf 7449944145))) (node (node (lf 118209782145171) (lf 1135014318682636312) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 819738700300075032) (lf 105015777091751) (lf 105015777091751)) (node (lf 7986667591) (lf 9298122900026426048596) (lf 7986667591) (lf 7986667591)) (node (lf 1024123) (lf 9002803818478277361676) (lf 1024123) (lf 1024123))) (node (node (lf 1400995) (lf 864791194952532022) (lf 1400995) (lf 1400995)) (node (lf 499765) (lf 7527136360068471586846) (lf 499765) (lf 499765)) (node (lf 1024093) (lf 936833944576983060) (lf 1024093) (lf 1024093)) (node (lf 3162391) (lf 7674584207470803320854) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9814001136676590682123) (lf 3539277) (lf 8707755012281399296048) (lf 9814001136676590682123)) (node (lf 130304007577741) (lf 1008893187614048286) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 7527136368864564609070) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1071971070926241872) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161436819) (lf 105564056191040) (lf 9076861042636729712710) (lf 14161436819)) (node (lf 16308920467) (lf 1135023663994601556) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644899552838074382) (lf 8265096208204882935862) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662515) (lf 1098975073886666760) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910025) (lf 89620801503262) (lf 1677910025) (lf 1677910025)) (node (lf 1515577) (lf 918817892102406168) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 10402430984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609204256956) (lf 6493992582353198022670) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 8412526040113556504708) (lf 1008911876090232867) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 954849988058923038) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 1098963531296833558) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 6789194542823244169252) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 8707655926492527198244) (lf 90117)) (node (lf 10847144912193109418018) (lf 1135012667535679552) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575583) (lf 8265096195010743402526) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 90170355908644) (lf 1843297) (lf 1843297))) (node (node (lf 13624500363) (lf 3490127) (lf 8781587024572645507120) (lf 13624500363)) (node (lf 6936768500368374268044) (lf 864785696119324716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 4899512329) (lf 9298023799943902789678) (lf 4899512329) (lf 4899512329)) (node (lf 1908841) (lf 1099005862830047336) (lf 1908841) (lf 1908841))) (node (node (lf 3556974613) (lf 112159850332227) (lf 8781713142954398154832) (lf 3556974613)) (node (lf 64325255864371) (lf 6420178589958019465240) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412361) (lf 7527172407557188288576) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 936849882931986440) (lf 2007157) (lf 2007157))) (node (node (lf 204821) (lf 1008893184392323102) (lf 204821) (lf 204821)) (node (lf 4362543159) (lf 963853888912998424) (lf 4362543159) (lf 4362543159)) (node (lf 794711) (lf 130852286480392) (lf 794711) (lf 794711)) (node (lf 17249001695) (lf 792711604306575374) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 1335435) (lf 3211569) (lf 8707800041680603316260) (lf 1335435)) (node (lf 15637880999) (lf 1135019269370642508) (lf 15637880999) (lf 15637880999)) (node (lf 141300197728441) (lf 810742496161595436) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925349) (lf 1071947981182058534) (lf 1925349) (lf 1925349))) (node (node (lf 918813498284261508) (lf 3318163) (lf 140749836943416) (lf 918813498284261508)) (node (lf 91276186993368266130636814) (lf 1008901983707070510) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772262603) (lf 8265105211006091182126) (lf 15772262603) (lf 15772262603)) (node (lf 7315742765) (lf 936825693675814920) (lf 7315742765) (lf 7315742765))) (node (node (lf 954862087250813074) (lf 711652308504789016) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322573477) (lf 774702704026288152) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 9298113881832055013440) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980628) (lf 1098987168514752520) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 172045) (lf 918828892922937388) (lf 172045) (lf 172045)) (node (lf 864792845495992472) (lf 7822194193255813709854) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007709) (lf 1071941932861472780) (lf 1007709) (lf 1007709)) (node (lf 3162371) (lf 7674584206371291693076) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3440955) (lf 1062940778772856870) (lf 11074183301)) (node (lf 15772000427) (lf 1135030259721961507) (lf 15772000427) (lf 15772000427)) (node (lf 46734412161093) (lf 7822320301741961707564) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1098975076504469552) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938927759) (lf 3408249) (lf 936857579513495620) (lf 96217938927759)) (node (lf 8781505959783715651726) (lf 963870385479794742) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082829) (lf 9298059832039456702516) (lf 114912724082829) (lf 114912724082829)) (node (lf 1067481769849749676) (lf 738672804676943880) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87421443301523) (lf 83568118751256) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772698647) (lf 7084360455804573614104) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 7896161338824648720460) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913385) (lf 140753863868424) (lf 7986913385) (lf 7986913385))) (node (node (lf 4362330137) (lf 1008913530592428078) (lf 4362330137) (lf 4362330137)) (node (lf 1564827) (lf 7822230222052832739358) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1071934784895041550) (lf 1663131) (lf 1663131)) (node (lf 3260681) (lf 1098959680724041748) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 1153022671488221232) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 1134990678645768216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575395639430) (lf 7822230230848925761582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 17181139012) (lf 7047274535) (lf 7047274535))) (node (node (lf 936845489248256140) (lf 107212585435160) (lf 1099008059235991620) (lf 936845489248256140)) (node (lf 106114751766673) (lf 112159850348620) (lf 106114751766673) (lf 106114751766673)) (node (lf 61028331806735) (lf 7896071254737473241142) (lf 61028331806735) (lf 61028331806735)) (node (lf 7047094321) (lf 91264028819464) (lf 7047094321) (lf 7047094321))) (node (node (lf 6715326495144419672198) (lf 783713201077731358) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418983) (lf 864774696573861912) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038389123694614) (lf 129752774959212) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088513050675347516) (lf 7674737324360576057356) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10773132750418740527108) (lf 900825489529700416) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559221) (lf 9298023791147809767454) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 1107970730417373204) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 7674674279463350894614) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 1153018272636338212) (lf 155659)) (node (lf 11745419399) (lf 109956397858883) (lf 11745419399) (lf 11745419399)) (node (lf 1564855) (lf 9298167906335885885470) (lf 1564855) (lf 1564855)) (node (lf 1153045214564942032) (lf 1062939682415673380) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3020005381) (lf 3539285) (lf 9076843016143592292400) (lf 3020005381)) (node (lf 8707709974640019669132) (lf 954857688666898476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 9298059828740921819182) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 1071986464089030764) (lf 15638241481) (lf 15638241481))) (node (node (lf 5704425477) (lf 116557896908867) (lf 9076897076931306881104) (lf 5704425477)) (node (lf 31339638464533) (lf 7379409281792660979736) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 8265042170506912530496) (lf 5436448841) (lf 5436448841)) (node (lf 8389566549) (lf 108856349327368) (lf 8389566549) (lf 8389566549))) (node (node (lf 204809) (lf 1134996726899245086) (lf 204809) (lf 204809)) (node (lf 3825639449) (lf 8265096191712208519192) (lf 3825639449) (lf 3825639449)) (node (lf 6510256201) (lf 698136016963354636) (lf 6510256201) (lf 6510256201)) (node (lf 16577847519) (lf 1062927584633323534) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 1153035864822644772) (lf 7158066364012550996100)) (node (lf 15637881009) (lf 123151745400899) (lf 15637881009) (lf 15637881009)) (node (lf 9445602264933595545776) (lf 9297969755648862617644) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925351) (lf 828759098861748272) (lf 1925351) (lf 1925351))) (node (node (lf 918828891648401540) (lf 3309923) (lf 8707800052675719594040) (lf 918828891648401540)) (node (lf 91277957943850287122137102) (lf 900818891184865332) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 7896026217641687826484) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 792711602964119560) (lf 8389500973) (lf 8389500973))) (node (node (lf 1237015) (lf 783715955561054232) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 9297933715856727310360) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 7822338331533634011208) (lf 16309199059) (lf 16309199059)) (node (lf 9298262528114529304756) (lf 1071971067906097160) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 2080563215) (lf 1008900880973979692) (lf 2080563215) (lf 2080563215)) (node (lf 516139) (lf 6641611579735509680158) (lf 516139) (lf 516139)) (node (lf 1007699) (lf 698139315632504846) (lf 1007699) (lf 1007699)) (node (lf 3293443) (lf 9002758786880050085908) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 9076734924254977064998) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 711652313672171544) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943859833552900) (lf 7822338316140471222316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 891813891691561016) (lf 7852564549) (lf 7852564549))) (node (node (lf 711647915559436422) (lf 3187075) (lf 1098987168514752580) (lf 711647915559436422)) (node (lf 3288719405) (lf 918839886764146752) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323533) (lf 954862082686828596) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1062931982679457800) (lf 1957999) (lf 1957999))) (node (node (lf 100615985504407) (lf 954870333587488792) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633159703) (lf 7822230218754297856024) (lf 65424633159703) (lf 65424633159703)) (node (lf 120960574963860) (lf 963886874261880910) (lf 120960574963860) (lf 120960574963860)) (node (lf 7986815033) (lf 7674584201973245181964) (lf 7986815033) (lf 7986815033))) (node (node (lf 794649) (lf 918833290969448500) (lf 794649) (lf 794649)) (node (lf 855787295240175770) (lf 7084369466302363254814) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8389402717) (lf 698140415546802196) (lf 8389402717) (lf 8389402717)) (node (lf 3195149) (lf 9003074038853966594068) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205143286557491204) (lf 3260743) (lf 1062946276330995760) (lf 9740205143286557491204)) (node (lf 90673421238059478307602444) (lf 819742003264143390) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 7379517380278345973806) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1071965573368102982) (lf 7986798631) (lf 7986798631))) (node (node (lf 1543675923) (lf 94568939913260) (lf 140753863868484) (lf 1543675923)) (node (lf 3691421747) (lf 1135019265948090444) (lf 3691421747) (lf 3691421747)) (node (lf 52232104501263) (lf 8265042165009354391606) (lf 52232104501263) (lf 52232104501263)) (node (lf 1657385142991847472) (lf 828759092217905160) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7896026205551489900678) (lf 819741998096760862) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 9298023787849274884120) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 85222083428360) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224719085) (lf 8781587004781436207116) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11611185285) (lf 918839882200670272) (lf 11611185285) (lf 11611185285)) (node (lf 16980091061) (lf 8265042151815214858270) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 828747553654112278) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 9076734915458884042774) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 891802890871013412) (lf 1204357)) (node (lf 100617059360903) (lf 1008916280780783688) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 7527055302971760164908) (lf 1581121) (lf 1581121)) (node (lf 140752589668560) (lf 792724804284579878) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 95117487743115) (lf 3211609) (lf 9076861030542101807152) (lf 95117487743115)) (node (lf 34637904994343) (lf 810743600102408238) (lf 34637904994343) (lf 34637904994343)) (node (lf 13960290502) (lf 9298077843139431333934) (lf 13960290502) (lf 13960290502)) (node (lf 16040960235) (lf 140753327317100) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235091) (lf 117660831580246) (lf 1153055660595642472) (lf 117108257235091)) (node (lf 93089501971846011145191444) (lf 7895918115857467949080) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085556937) (lf 7896125303430559924288) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329169461) (lf 130849266237448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101165338640532) (lf 878297596391964716) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717107974297) (lf 9298167903037351002136) (lf 101717107974297) (lf 101717107974297)) (node (lf 696345) (lf 792718755963994124) (lf 696345) (lf 696345)) (node (lf 140753998954686) (lf 1153035863346249742) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 1153051257985663012) (lf 2483101701)) (node (lf 127555698294950) (lf 1008922875703066708) (lf 127555698294950) (lf 127555698294950)) (node (lf 1153027620096901296) (lf 9297978762848117375020) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990891) (lf 891809493645049904) (lf 1990891) (lf 1990891))) (node (node (lf 43433863536647) (lf 3408241) (lf 9003056044246666379320) (lf 43433863536647)) (node (lf 131403519221903) (lf 963869285968166964) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551661581) (lf 7822284277342989189172) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 675621309442588680) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 30238650327059) (lf 864780748853870616) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759972) (lf 7379481339386699038744) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 1008916274136858696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 1062977062656868360) (lf 7986667575) (lf 7986667575))) (node (node (lf 855771350710796430) (lf 819750800632234030) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1007659) (lf 7822203200455068467230) (lf 1007659) (lf 1007659)) (node (lf 1810643) (lf 792718756098211854) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 7674674278363839266836) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 1153051258119880742) (lf 2617368583)) (node (lf 24741897609229) (lf 819738704729260056) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821732469624815622) (lf 1008900880974069804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 1071957876786708536) (lf 16443580645) (lf 16443580645))) (node (node (lf 783713206178758790) (lf 3416479) (lf 1071971067906097220) (lf 783713206178758790)) (node (lf 11879702701) (lf 1008911879311720512) (lf 11879702701) (lf 11879702701)) (node (lf 1062963875027697804) (lf 7896161325630509187124) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 131407344877742) (lf 792723697592205320) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782161559) (lf 1008913529116033048) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104703966975552176150) (lf 7084369463003828371480) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134155184283796) (lf 1135024762163740750) (lf 134155184283796) (lf 134155184283796)) (node (lf 958521) (lf 6789194529629104635916) (lf 958521) (lf 958521))) (node (node (lf 319523) (lf 1008905279020490804) (lf 319523) (lf 319523)) (node (lf 532541) (lf 8264961087021922041886) (lf 532541) (lf 532541)) (node (lf 761941) (lf 828747553519894548) (lf 761941) (lf 761941)) (node (lf 3424531) (lf 1153055654958497812) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1188989885655097348) (lf 3391821) (lf 140749300072496) (lf 1188989885655097348)) (node (lf 130303739125925) (lf 86871082909726) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453641) (lf 8264961095818015064110) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 1044949473161969744) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161191059) (lf 107214061830190) (lf 9002947965552190685254) (lf 14161191059)) (node (lf 16308936883) (lf 138548129792078) (lf 16308936883) (lf 16308936883)) (node (lf 100949364581849158054887438) (lf 963870381587415094) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 111830139851395719213236274) (lf 1044931877552914440) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13745439023113) (lf 900806791725080606) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 7896107267041817853976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951382) (lf 96767425511432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224653501) (lf 1153051256375050252) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 99517413499013) (lf 954868679756505152) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 7896125284738862252062) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1044920335768289302) (lf 6376054815) (lf 6376054815)) (node (lf 3211553) (lf 6494001601647080685604) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 140748494766116) (lf 1204359)) (node (lf 12416508069) (lf 112163272900684) (lf 12416508069) (lf 12416508069)) (node (lf 106115691389105) (lf 8264925065921484406828) (lf 106115691389105) (lf 106115691389105)) (node (lf 827427) (lf 891803996086911014) (lf 827427) (lf 827427))) (node (node (lf 112709673787525) (lf 3440987) (lf 891813885987291192) (lf 112709673787525)) (node (lf 25841409253391) (lf 918829991159496750) (lf 25841409253391) (lf 25841409253391)) (node (lf 15570960585) (lf 1135002771931119662) (lf 15570960585) (lf 15570960585)) (node (lf 16040943787) (lf 140753461534830) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136316053) (lf 138549405024380) (lf 1153055660864077932) (lf 117110136316053)) (node (lf 93091568025198314593222676) (lf 6641602569237720039448) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159329734856) (lf 1008911876090347584) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664461525) (lf 936857579513495560) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12349284500) (lf 878301994438541356) (lf 12349284500) (lf 12349284500)) (node (lf 12953526453) (lf 7084324430306089467934) (lf 12953526453) (lf 12953526453)) (node (lf 12691792315561036808216) (lf 936833944040112140) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 17249050817) (lf 1153051256509267982) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 7674674288259443916838) (lf 4630683653)) (node (lf 3154468875) (lf 1135023662652096579) (lf 3154468875) (lf 3154468875)) (node (lf 680003) (lf 7896071249239915102252) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1062946279485440048) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365067) (lf 3539313) (lf 9076861034940148318264) (lf 87420906365067)) (node (lf 131403384938639) (lf 900819990696493110) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 7527172400960118521908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 891794094777597960) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836371463) (lf 900827138058944536) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857885867424645268) (lf 7895990173451506008088) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158341) (lf 8265105225299742343240) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 1071986461069115400) (lf 16577781975) (lf 16577781975))) (node (node (lf 8191210140077751713934) (lf 918841538044854318) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548459) (lf 7084360459103108497438) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 936833944174329870) (lf 1827019) (lf 1827019)) (node (lf 3383707) (lf 9002839851673342902292) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 8707691961886615994416) (lf 4765048839)) (node (lf 59926672416781) (lf 83572548026392) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575462789314) (lf 8265105209906579554348) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547813) (lf 129752774836292) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844559501) (lf 3539325) (lf 1062977062656868420) (lf 114910844559501)) (node (lf 11879702673) (lf 954873081829687368) (lf 11879702673) (lf 11879702673)) (node (lf 44535523139599) (lf 9298122882434240004148) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449944113) (lf 1062939679260966920) (lf 7449944113) (lf 7449944113))) (node (node (lf 100615985488007) (lf 774708756708950046) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 8264961083723387158552) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839052823) (lf 9298167936022699835476) (lf 5839052823) (lf 5839052823)) (node (lf 1007731) (lf 1153018271025725452) (lf 1007731) (lf 1007731))) (node (node (lf 1466531) (lf 1008906378532012067) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 864777995108745246) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 1044920335634071572) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 1153011674626949142) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597722763) (lf 3359055) (lf 8781541988576371720240) (lf 9597722763)) (node (lf 103915460010125) (lf 1134993977180651550) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416069) (lf 864786791201767470) (lf 5436416069) (lf 5436416069)) (node (lf 16040911015) (lf 1107999867945271376) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 105562780491840) (lf 1153051260267364422) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 1008923973939626070) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 9298113876334496874550) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 1107982273275625480) (lf 16577880275) (lf 16577880275))) (node (node (lf 204823) (lf 86866653634590) (lf 204823) (lf 204823)) (node (lf 35737953558581) (lf 7822338305145354944536) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510272597) (lf 108862053597192) (lf 6510272597) (lf 6510272597)) (node (lf 1153060609204125884) (lf 738668408778031118) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1368103) (lf 1008911880586788928) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 963857187447881758) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 1107970730551590934) (lf 15101321375) (lf 15101321375)) (node (lf 3227941) (lf 792723698934480932) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 8781442902787499622436) (lf 286725)) (node (lf 10847144907794593103878) (lf 918844280247222307) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1581247) (lf 9298113863140357341214) (lf 1581247) (lf 1581247)) (node (lf 794705) (lf 891802896575283236) (lf 794705) (lf 794705))) (node (node (lf 7453250302387237781643) (lf 3539279) (lf 9002947953457562779696) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 900814493138354220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 7822320302841473335342) (lf 57729259970569) (lf 57729259970569)) (node (lf 860261) (lf 1108013062084804712) (lf 860261) (lf 860261))) (node (node (lf 5704458261) (lf 112163273441356) (lf 9003074071839315427408) (lf 5704458261)) (node (lf 29140480991253) (lf 6641539518842936737816) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465225) (lf 900825483825446976) (lf 5436465225) (lf 5436465225)) (node (lf 7852679253) (lf 1044936275599491080) (lf 7852679253) (lf 7852679253))) (node (node (lf 31337759285257) (lf 1008895937332641822) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655833) (lf 1008889885857792024) (lf 3825655833) (lf 3825655833)) (node (lf 712777) (lf 134150821412872) (lf 712777) (lf 712777)) (node (lf 17249001663) (lf 1153018271159943182) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1597579) (lf 3244337) (lf 8781587017975575740452) (lf 1597579)) (node (lf 12416589989) (lf 116553870327875) (lf 12416589989) (lf 12416589989)) (node (lf 141300197728433) (lf 7822230229749414133804) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990885) (lf 1098969578946330662) (lf 1990885) (lf 1990885))) (node (node (lf 7527046280383705464964) (lf 3514795) (lf 7674737348549831868472) (lf 7527046280383705464964)) (node (lf 91277957943850287122169894) (lf 1135002773273673774) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 9298122879135705120814) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 1044912086343319560) (lf 8389501029) (lf 8389501029))) (node (node (lf 7822230218758660702340) (lf 878288798956634136) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573461) (lf 7822194189957278826520) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 8265105220901695832128) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980596) (lf 140750776483848) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 499725) (lf 918841537910636588) (lf 499725) (lf 499725)) (node (lf 499763) (lf 7895981169550786134046) (lf 499763) (lf 499763)) (node (lf 778323) (lf 1098963530625744908) (lf 778323) (lf 778323)) (node (lf 3187075) (lf 8707601874500905631764) (lf 3187075) (lf 3187075)))) (node (node (node (lf 90169886736517) (lf 3473723) (lf 7674737338654227218470) (lf 90169886736517)) (node (lf 11745452171) (lf 1135030262339436640) (lf 11745452171) (lf 11745452171)) (node (lf 97926090784102505085681668) (lf 8265042159511796252716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 1107982275759226928) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911371) (lf 3424633) (lf 1044943972181000260) (lf 96217938911371)) (node (lf 8781505959783715618958) (lf 1008906381753581622) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871693) (lf 7822338320538517733428) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930401964) (lf 828744798566531080) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 100615582834835) (lf 107212584894488) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508519) (lf 7379508360984463310872) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726246480931749908) (lf 8265105227498765598796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974965) (lf 8707529812508821061644) (lf 974965) (lf 974965))) (node (node (lf 6509813785) (lf 1135002771931029550) (lf 6509813785) (lf 6509813785)) (node (lf 1466539) (lf 7896017198347805163550) (lf 1466539) (lf 1466539)) (node (lf 999920077649821850) (lf 1098963530759962638) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3293449) (lf 7674737328758622568468) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 891809487940780080) (lf 13355901063)) (node (lf 90673421184014633310388236) (lf 774706006990356510) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 7896017207143898185774) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 936857584546742342) (lf 7449927751) (lf 7449927751))) (node (node (lf 114361021636750) (lf 89620802043934) (lf 1108015258624950340) (lf 114361021636750)) (node (lf 12953460881) (lf 954875280852942924) (lf 12953460881) (lf 12953460881)) (node (lf 61028197556295) (lf 8265006136212335362102) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657385143260479568) (lf 936839987327189000) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7895918115861830975622) (lf 810737553727979550) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418967) (lf 7822284261949826400280) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 130852286586990) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088513050675216444) (lf 8560181039900245147660) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10773348923200854310916) (lf 900825483422752832) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559213) (lf 7527172388865490616350) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 738675561106538518) (lf 16980353229) (lf 16980353229)) (node (lf 3522845) (lf 9076626829067826954262) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 7674674287159932289060) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 109964249645128) (lf 15503581351) (lf 15503581351)) (node (lf 12819226783) (lf 6641611587432091074604) (lf 12819226783) (lf 12819226783)) (node (lf 123709958095056) (lf 1071946881670430756) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5167489029) (lf 3359063) (lf 1153049059767681072) (lf 5167489029)) (node (lf 8707709976289488437388) (lf 963864887921655852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047028745) (lf 7822338317239982850094) (lf 7047028745) (lf 7047028745)) (node (lf 128108541542600) (lf 1099008061853302892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5704687637) (lf 116561319952468) (lf 9003074085033454960744) (lf 5704687637)) (node (lf 64325255864357) (lf 7526983234382605828120) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 9298059838636526469184) (lf 6510223437) (lf 6510223437)) (node (lf 8389566517) (lf 114354578554888) (lf 8389566517) (lf 8389566517))) (node (node (lf 466969) (lf 1134993975838007326) (lf 466969) (lf 466969)) (node (lf 4362543129) (lf 9298113859841822457880) (lf 4362543129) (lf 4362543129)) (node (lf 794709) (lf 698140415009931276) (lf 794709) (lf 794709)) (node (lf 16577847487) (lf 140747018371086) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1089541) (lf 3424565) (lf 1153049058962374692) (lf 1089541)) (node (lf 101166882275492) (lf 123158389325902) (lf 101166882275492) (lf 101166882275492)) (node (lf 1153027620231151800) (lf 7084369473998944649260) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 828759096714264624) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 3342691) (lf 9002947957855609290808) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 918833289694380084) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928820162629) (lf 8264961099116549947444) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 78069889089544) (lf 7315497005) (lf 7315497005))) (node (node (lf 30238650343447) (lf 783709902542848024) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996881045) (lf 6641611576436974796824) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 9298077857433082495048) (lf 14295916691) (lf 14295916691)) (node (lf 1135041811574325428) (lf 1098992666072973320) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10551960982613777367054) (lf 1008913530458210348) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1007679) (lf 6715398556030482104350) (lf 1007679) (lf 1007679)) (node (lf 1007691) (lf 698140415144149006) (lf 1007691) (lf 1007691)) (node (lf 3326211) (lf 8707655917696434176020) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 8781713119864653971494) (lf 2617319431)) (node (lf 1417261) (lf 774702708455473176) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 7896125292435443646508) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 936849887965347896) (lf 7852564517) (lf 7852564517))) (node (node (lf 783705509597364358) (lf 3219847) (lf 140750776483908) (lf 783705509597364358)) (node (lf 4362477615) (lf 105562780581952) (lf 4362477615) (lf 4362477615)) (node (lf 130306960629901) (lf 963869282075787316) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449731119) (lf 1071939182068416520) (lf 7449731119) (lf 7449731119))) (node (node (lf 118208171548823) (lf 963859940656201752) (lf 118208171548823) (lf 118208171548823)) (node (lf 93694038668630720082395158) (lf 7896017195049270280216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364884) (lf 1008922871206674510) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 974905) (lf 8707601870102859120652) (lf 974905) (lf 974905))) (node (node (lf 794689) (lf 918841538447507508) (lf 794689) (lf 794689)) (node (lf 1548349) (lf 7379517371482252951582) (lf 1548349) (lf 1548349)) (node (lf 794717) (lf 738675560972320788) (lf 794717) (lf 794717)) (node (lf 3244301) (lf 9076861015148939018260) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188989884648439812) (lf 3293511) (lf 1071953475719954480) (lf 1188989884648439812)) (node (lf 97318390292645) (lf 864777999537930270) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 819750794927980590) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1098987171132375110) (lf 6912794663) (lf 6912794663))) (node (node (lf 10109185075051545919507) (lf 94567664214060) (lf 8560226107782356140102) (lf 10109185075051545919507)) (node (lf 3557187603) (lf 116557896908878) (lf 3557187603) (lf 3557187603)) (node (lf 61028197523471) (lf 9298059833138968330294) (lf 61028197523471) (lf 61028197523471)) (node (lf 1657384043480219696) (lf 96761587040264) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 7896026205551422750854) (lf 864780749256523806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 7527172385566955733016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 85222217662472) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719069) (lf 8781713105571002810380) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15369347237) (lf 105564055650368) (lf 15369347237) (lf 15369347237)) (node (lf 16980091053) (lf 9298059819944828796958) (lf 16980091053) (lf 16980091053)) (node (lf 6510338127) (lf 85222218039318) (lf 6510338127) (lf 6510338127)) (node (lf 3473695) (lf 1153035863883120662) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 936838887815807012) (lf 1335429)) (node (lf 127005875364007) (lf 1135017065582231619) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592313) (lf 783720898397323308) (lf 4362592313) (lf 4362592313)) (node (lf 140752589652176) (lf 792724802137096230) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 112709673787531) (lf 3277145) (lf 1153051258790969392) (lf 112709673787531)) (node (lf 26941189316623) (lf 819750799357165614) (lf 26941189316623) (lf 26941189316623)) (node (lf 127557309112518) (lf 954858784151945262) (lf 127557309112518) (lf 127557309112518)) (node (lf 15906726091) (lf 140753327054956) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136283283) (lf 123156242235488) (lf 1153056760107286632) (lf 117110136283283)) (node (lf 93091568025198314593337380) (lf 8264852997332330070040) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724066449) (lf 8265060184905422045248) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664576213) (lf 134148203773960) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268885140) (lf 810742501865848876) (lf 10268885140) (lf 10268885140)) (node (lf 12953526455) (lf 6420241643651337650206) (lf 12953526455) (lf 12953526455)) (node (lf 794697) (lf 828747552983023628) (lf 794697) (lf 794697)) (node (lf 140753462083774) (lf 1153049057485979662) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 1153055656032239652) (lf 4630585349)) (node (lf 127555698294948) (lf 1008922871206674499) (lf 127555698294948) (lf 127555698294948)) (node (lf 565315) (lf 7379562415175108132908) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 936845489918836784) (lf 1925315) (lf 1925315))) (node (node (lf 43433863667727) (lf 3457393) (lf 9076843020541638803512) (lf 43433863667727)) (node (lf 96218744414351) (lf 1008905282241953844) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 7896071253637961613364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 792714901499052040) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830836371475) (lf 864774695835664408) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759956) (lf 7527055291976643887128) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 1135017065582280776) (lf 1744981) (lf 1744981)) (node (lf 13798700558169410289718) (lf 1071984262045827080) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 999886538786652302) (lf 864786796906020910) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11585104751533025017898) (lf 7895990176750040891422) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810635) (lf 828747553117241358) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 8560117993903508357140) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 9003083055948826001446) (lf 4764852231)) (node (lf 33538393350181) (lf 864774701003046936) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023060679) (lf 7896161321232462676012) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 108862053597252) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316511015053) (lf 3441021) (lf 1098992666072973380) (lf 97316511015053)) (node (lf 106114751783085) (lf 1135012668878323776) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132620) (lf 8265096207105371308084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976937) (lf 90164517175304) (lf 7449976937) (lf 7449976937))) (node (node (lf 100615985488019) (lf 1134996726496591896) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407757334) (lf 7379517368183718068248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 1135030259721961550) (lf 1761367) (lf 1761367)) (node (lf 860217) (lf 792710504794947596) (lf 860217) (lf 860217))) (node (node (lf 1351843) (lf 1008913530995081268) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 9297978755151535980574) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 85222083821588) (lf 8389369933) (lf 8389369933)) (node (lf 3490067) (lf 6493992586751244533782) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1138699) (lf 3457357) (lf 7674737344151785357360) (lf 1138699)) (node (lf 103915728511141) (lf 954849992085504030) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028807) (lf 9297978763947629002798) (lf 7047028807) (lf 7047028807)) (node (lf 15638257831) (lf 1062963871671484496) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 98966986424372) (lf 9076734941847163109446) (lf 12013723795)) (node (lf 12282388627) (lf 963886878154211412) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465358) (lf 1008906378532208694) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 1062946276330831880) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301653) (lf 918823944785068062) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 8265042148516679974936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 96765278027784) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664527037) (lf 675618013994729486) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125906229502117) (lf 963875884313002048) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 8265060166213724373022) (lf 4362592303) (lf 4362592303)) (node (lf 6375989279) (lf 1062934734277804054) (lf 6375989279) (lf 6375989279)) (node (lf 3244321) (lf 7674593222366639472676) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 7674737337554715590692) (lf 1335431)) (node (lf 15637733541) (lf 954875276826345539) (lf 15637733541) (lf 15637733541)) (node (lf 141300197744825) (lf 9297942734051098345516) (lf 141300197744825) (lf 141300197744825)) (node (lf 843843) (lf 936839992360697894) (lf 843843) (lf 843843))) (node (node (lf 112711552868493) (lf 3473755) (lf 936849882932084792) (lf 112711552868493)) (node (lf 61026049810471) (lf 95667175931950) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 7896161322331974303790) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1108019659154571380) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283269) (lf 138548129792067) (lf 1153056760375722092) (lf 117110136283269)) (node (lf 101716973740197) (lf 7084324427007554584600) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912656949392) (lf 1135012667535769664) (lf 114912656949392) (lf 114912656949392)) (node (lf 139104664461493) (lf 1044943972181000200) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302683) (lf 864785697394393132) (lf 1302683) (lf 1302683)) (node (lf 106115288703129) (lf 7379472335485979164702) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 936825696562053132) (lf 778333) (lf 778333)) (node (lf 17248821441) (lf 7674521155976508391444) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 1153022670817132582) (lf 4630814725)) (node (lf 7181033515) (lf 1008923970718318659) (lf 7181033515) (lf 7181033515)) (node (lf 1630403) (lf 8265006130714777223212) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1062946277337956400) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96216999387275) (lf 3391859) (lf 1153051259327840312) (lf 96216999387275)) (node (lf 7010555477762724118670) (lf 918834389206007862) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939107644646129676) (lf 900818886755680308) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 936830091722391560) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447049751) (lf 918817891968114712) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 8264925054926368129048) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 9298122893429356281928) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 1099008059235991560) (lf 16577781943) (lf 16577781943))) (node (node (lf 253977) (lf 107214061289518) (lf 253977) (lf 253977)) (node (lf 1548443) (lf 7379508364282998194206) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 1044920335231418382) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 9076626827968315326484) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 8781478938181588418608) (lf 10134610055)) (node (lf 33538124849165) (lf 954846693550620696) (lf 33538124849165) (lf 33538124849165)) (node (lf 963880284776317062) (lf 9298122878036193493036) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892455) (lf 130852286480452) (lf 1892455) (lf 1892455))) (node (node (lf 96766755192972) (lf 3383707) (lf 1071984262045827140) (lf 96766755192972)) (node (lf 106114751783057) (lf 963880281084444744) (lf 106114751783057) (lf 106114751783057)) (node (lf 61028331806791) (lf 9298167918430513791028) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449747505) (lf 1098968476816801800) (lf 7449747505) (lf 7449747505))) (node (node (lf 118208171532423) (lf 774706001822973982) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 9297978751853001097240) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986667543) (lf 9298167937122211463254) (lf 7986667543) (lf 7986667543)) (node (lf 1007723) (lf 8707691942095406694412) (lf 1007723) (lf 1007723))) (node (node (lf 1351717) (lf 1008906383028650038) (lf 1351717) (lf 1351717)) (node (lf 499757) (lf 7822284265248361283614) (lf 499757) (lf 499757)) (node (lf 15101305037) (lf 1062934734143586324) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 8781442895090918227990) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624254603) (lf 3408207) (lf 1153030368069730352) (lf 13624254603)) (node (lf 130304812884133) (lf 783720902826508332) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874309) (lf 7822284274044454305838) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 140751448268880) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 107215269789760) (lf 1153055658313941062) (lf 1220629)) (node (lf 1482805) (lf 1135024763506229334) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 8265105215404137693238) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880243) (lf 140749299908616) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759301641) (lf 954852741804097566) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 7896125281440327368728) (lf 31339772813337) (lf 31339772813337)) (node (lf 712789) (lf 114359611817992) (lf 712789) (lf 712789)) (node (lf 1153060608667254972) (lf 7674584203072756809742) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 30239724199943) (lf 1008911876090257472) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228243487) (lf 1008893184392675358) (lf 4228243487) (lf 4228243487)) (node (lf 1827031) (lf 747687708499165220) (lf 1827031) (lf 1827031)) (node (lf 3309861) (lf 7305703376888051138596) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 9002803831672416895012) (lf 548869)) (node (lf 10847144912192639614982) (lf 918844280247222339) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819292335) (lf 8265105202209998159902) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490641) (lf 936838892849070116) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1155085) (lf 3244369) (lf 9076734929752535203888) (lf 1155085)) (node (lf 8707655931444491223180) (lf 918828891647868972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047094345) (lf 7896107279136445759534) (lf 7047094345) (lf 7047094345)) (node (lf 860233) (lf 1108013059937321064) (lf 860233) (lf 860233))) (node (node (lf 46732801155093) (lf 9664315459) (lf 9076861048134287851600) (lf 46732801155093)) (node (lf 64324987412517) (lf 6715326495137909162008) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223439) (lf 7822320312737077985344) (lf 6510223439) (lf 6510223439)) (node (lf 7852679221) (lf 1062950674377408520) (lf 7852679221) (lf 7852679221))) (node (node (lf 1677893641) (lf 1008893184392585246) (lf 1677893641) (lf 1677893641)) (node (lf 35737953542169) (lf 1134990677303214104) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839069209) (lf 135250333057032) (lf 5839069209) (lf 5839069209)) (node (lf 17248936159) (lf 7674674275065304383502) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 1335443) (lf 3309873) (lf 9002947946860493013028) (lf 1335443)) (node (lf 15637815461) (lf 117653516173379) (lf 15637815461) (lf 15637815461)) (node (lf 141300197695665) (lf 7896017206044386557996) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876163) (lf 1107976778201088038) (lf 1876163) (lf 1876163))) (node (node (lf 918828891648401546) (lf 3162467) (lf 8560181064089500958776) (lf 918828891648401546)) (node (lf 91277957880799342247591950) (lf 819754097892048948) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15772246155) (lf 9298167915131978907694) (lf 15772246155) (lf 15772246155)) (node (lf 7315693613) (lf 1062926485121237000) (lf 7315693613) (lf 7315693613))) (node (node (lf 954862087049461892) (lf 774708756306296856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 7895981166252251250712) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718215763) (lf 9298122889031309770816) (lf 7718215763) (lf 7718215763)) (node (lf 1135041812513849524) (lf 1044949469739221000) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1279072875734794252) (lf 107213927071788) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 499755) (lf 8264916051025648255006) (lf 499755) (lf 499755)) (node (lf 1007711) (lf 1107970729880502284) (lf 1007711) (lf 1007711)) (node (lf 3195139) (lf 9002749779680795328532) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3506491) (lf 8560181054193896308774) (lf 1105927)) (node (lf 15772016811) (lf 1135030259721961539) (lf 15772016811) (lf 15772016811)) (node (lf 97926681079912863791333380) (lf 9298059827641410191404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 140749300785200) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911367) (lf 3449251) (lf 1062958370958917700) (lf 96217938911367)) (node (lf 1450033) (lf 1135007171320184886) (lf 1450033) (lf 1450033)) (node (lf 130306960662733) (lf 8265060178308352278580) (lf 130306960662733) (lf 130306960662733)) (node (lf 9298226494919463764140) (lf 82467935666184) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118207768879251) (lf 954852741401444376) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239992635415) (lf 7527082313574408159256) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206549) (lf 9298122895628379537484) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986913337) (lf 6493992581253686394892) (lf 7986913337) (lf 7986913337))) (node (node (lf 6510092319) (lf 819754099167117364) (lf 6510092319) (lf 6510092319)) (node (lf 1466523) (lf 8264952079822667284510) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 1107970730014720014) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 1153035863748902932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 936845484885573680) (lf 13356032135)) (node (lf 90673421238059478307651596) (lf 783713206245113886) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453701) (lf 8264952088618760306734) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 1044943975603830854) (lf 7449927719) (lf 7449927719))) (node (node (lf 114361021636748) (lf 86871082819614) (lf 140753326932036) (lf 114361021636748)) (node (lf 864788446912544912) (lf 963882480107700300) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 43435743043599) (lf 9298023804341949300790) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657385143260479536) (lf 1062940778772611080) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 7896026205551489900690) (lf 810734798842003486) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015642742935) (lf 7896071238244798824472) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 85221546491912) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050138345532) (lf 8707754992490189996044) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10773348927598900822020) (lf 900827140743299136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980123837) (lf 900806792127774750) (lf 16980123837) (lf 16980123837)) (node (lf 1135030266232471756) (lf 747682760361295894) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3359007) (lf 936831191234412566) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 8707691955289546227748) (lf 1106053)) (node (lf 12282290311) (lf 954873085252239432) (lf 12282290311) (lf 12282290311)) (node (lf 1564847) (lf 6715398563727063498796) (lf 1564847) (lf 1564847)) (node (lf 140752589668572) (lf 1098968479434702884) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 5167751181) (lf 3424599) (lf 8781713125362212110384) (lf 5167751181)) (node (lf 1433647) (lf 1008900884195442732) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 7896125293534955274286) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 1108015261108060268) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840614172431630340) (lf 117658684096598) (lf 9076861061328427384936) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 711652309242986520) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 918839882334961728) (lf 6510223433) (lf 6510223433)) (node (lf 7852564533) (lf 127550328700936) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410057) (lf 1135014319085289502) (lf 3825410057) (lf 3825410057)) (node (lf 106115288719541) (lf 8265105198911463276568) (lf 106115288719541) (lf 106115288719541)) (node (lf 696393) (lf 738675560435449868) (lf 696393) (lf 696393)) (node (lf 140753999085790) (lf 8781587005880947834894) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 872488965) (lf 3473717) (lf 9003074047650059616292) (lf 872488965)) (node (lf 127555161342116) (lf 138546787237955) (lf 127555161342116) (lf 127555161342116)) (node (lf 1153027620231151792) (lf 7896026213243641315372) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892547) (lf 96767425675312) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750411) (lf 3285391) (lf 9076734934150581715000) (lf 25840603750411)) (node (lf 97318524510351) (lf 98965710815284) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388872717) (lf 9297978767246163886132) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 1062927584632881160) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836387863) (lf 810737553325326360) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 6715398552731947221016) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 954873077803106376) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 1107999865461932040) (lf 2023543) (lf 2023543))) (node (node (lf 105014031999119) (lf 1135001675037114412) (lf 105014031999119) (lf 105014031999119)) (node (lf 417835) (lf 7084333437505344225310) (lf 417835) (lf 417835)) (node (lf 12765696389844770111562) (lf 738675560569667598) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3350935) (lf 9002803822876323872788) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 9003074048749571244070) (lf 4764803079)) (node (lf 26941055131685) (lf 783709907710230552) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834058006599) (lf 8265060173910305767468) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 1044936279022436408) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206245908618) (lf 3375485) (lf 1044949469739221060) (lf 783713206245908618)) (node (lf 4362477613) (lf 954868683783176256) (lf 4362477613) (lf 4362477613)) (node (lf 1062970472298815690) (lf 1008905279020580916) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040943791) (lf 1098960780235292680) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834823) (lf 1008895936929988632) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855654) (lf 8264952076524132401176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134154714497172) (lf 1135023662652096590) (lf 134154714497172) (lf 134154714497172)) (node (lf 958569) (lf 9002749775282748817420) (lf 958569) (lf 958569))) (node (node (lf 1297089473536049176) (lf 954862087988478004) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4362575925) (lf 7822239229252087496734) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 747682760227078164) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 1153051256911921172) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205143286557491204) (lf 3342663) (lf 1098975073886830640) (lf 9740205143286557491204)) (node (lf 130304007577771) (lf 900806796556959774) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436416071) (lf 7822239238048180518958) (lf 5436416071) (lf 5436416071)) (node (lf 16040927463) (lf 1107994370387132486) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 107213927612460) (lf 8707800060372300988486) (lf 10134659219)) (node (lf 12282405043) (lf 117657408553038) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465414) (lf 7896125297933001785398) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1990771) (lf 891809487940616200) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 864777994370547742) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 900803493592891416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 90170355646472) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224719037) (lf 9003074034455920082956) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12148056197) (lf 105558351306816) (lf 12148056197) (lf 12148056197)) (node (lf 1135012671898681516) (lf 918821190637289502) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510338079) (lf 891797948437413910) (lf 6510338079) (lf 6510338079)) (node (lf 3490079) (lf 9076861016248450646038) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 1062939679261229092) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1135017070347386952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 7822203208151649861676) (lf 4362543153) (lf 4362543153)) (node (lf 843877) (lf 828753601303609382) (lf 843877) (lf 843877))) (node (node (lf 112711552835723) (lf 3359067) (lf 1153055656837546032) (lf 112711552835723)) (node (lf 61026184060967) (lf 864786795630952494) (lf 61026184060967) (lf 61026184060967)) (node (lf 15570903238) (lf 963865983540903982) (lf 15570903238) (lf 15570903238)) (node (lf 15906726059) (lf 1099009161364930670) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516071190661) (lf 123154966773827) (lf 9076870070726705397868) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 9297870665461944008728) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556881) (lf 9298077853035035983936) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664576181) (lf 135247849619464) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101165338640532) (lf 878300894926897196) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288719513) (lf 6641602572536254922782) (lf 106115288719513) (lf 106115288719513)) (node (lf 794649) (lf 85221546950668) (lf 794649) (lf 794649)) (node (lf 135255903944894) (lf 8781713106670514438158) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 792724798446108710) (lf 2483134469)) (node (lf 1400875) (lf 1008922877850550356) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 7527136367765052981292) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 936845487771353136) (lf 1925283) (lf 1925283))) (node (node (lf 9961448981879698046982) (lf 3482023) (lf 8781713129760258621496) (lf 9961448981879698046982)) (node (lf 131403384971431) (lf 1135006071808557108) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 8265006135112823734324) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 828743699054886920) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832446984211) (lf 878307490654584856) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002839869819446395028) (lf 783709903281045528) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933445) (lf 8265096218100487585864) (lf 5704933445) (lf 5704933445)) (node (lf 16577880279) (lf 1099005860212703240) (lf 16577880279) (lf 16577880279))) (node (node (lf 999903581552459926) (lf 900827139535339566) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564861) (lf 8264925058224903012382) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 85221681168398) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 8707691946493453205524) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617434119) (lf 3522881) (lf 828759093023277104) (lf 2617434119)) (node (lf 26941055082509) (lf 900803498022076440) (lf 26941055082509) (lf 26941055082509)) (node (lf 118210990497927) (lf 8265096202707324796972) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 114359611818052) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697059469) (lf 3473789) (lf 1107999865461932100) (lf 114908697059469)) (node (lf 97318524526737) (lf 918844284810657864) (lf 97318524526737) (lf 97318524526737)) (node (lf 1062970472097464460) (lf 9298113875234985246772) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449976881) (lf 891802890870751240) (lf 7449976881) (lf 7449976881))) (node (node (lf 118208171532435) (lf 1134990677303123992) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957911) (lf 7527091320773662916632) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839151175) (lf 8265105231896812109908) (lf 5839151175) (lf 5839151175)) (node (lf 1693418338862825528) (lf 7674638245168773726220) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1368227) (lf 1135006073083625524) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 7379562407478526738462) (lf 4094074925) (lf 4094074925)) (node (lf 761933) (lf 891797948303196180) (lf 761933) (lf 761933)) (node (lf 3195157) (lf 738672806824542230) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1006739467) (lf 3490125) (lf 8560181059691454447664) (lf 1006739467)) (node (lf 97318390243469) (lf 963857191340261406) (lf 97318390243469) (lf 97318390243469)) (node (lf 4899528713) (lf 7379562416274619760686) (lf 4899528713) (lf 4899528713)) (node (lf 16577847527) (lf 1062963869524000848) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161207443) (lf 100066498052150) (lf 8707908146763358076998) (lf 14161207443)) (node (lf 16308953267) (lf 1008922874427998292) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929432590) (lf 7896161326730020814902) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 1071953475719790600) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677910037) (lf 918821190502998046) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 9298059816646293913624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 101165472088072) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153060609204256988) (lf 7674521152677973508110) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 125905692565637) (lf 963875879145463872) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592287) (lf 9298077834343338311710) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 1071941933532561430) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 8707610890496253411364) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3506479) (lf 1153030367264423972) (lf 1597575)) (node (lf 12416589991) (lf 1008918473160097859) (lf 12416589991) (lf 12416589991)) (node (lf 141300197744817) (lf 7379508371979579588652) (lf 141300197744817) (lf 141300197744817)) (node (lf 106994141370981130044981282) (lf 1044926383417786406) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835717) (lf 3490139) (lf 1044936275599589432) (lf 112711552835717)) (node (lf 34637770711055) (lf 954858788178526254) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302231115) (lf 8265096203806836424750) (lf 5302231115) (lf 5302231115)) (node (lf 1071986469458493610) (lf 140753864188020) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 810731505810817156) (lf 138551552508028) (lf 1153056760912593012) (lf 810731505810817156)) (node (lf 134702591025331) (lf 7379472332187444281368) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329734800) (lf 7896161332227578953792) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104664330421) (lf 1062958370958917640) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269907) (lf 878307491996762156) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 7527046288075924013086) (lf 12416622745) (lf 12416622745)) (node (lf 761939) (lf 1044920335097200652) (lf 761939) (lf 761939)) (node (lf 141304224555201) (lf 8707538824106122330132) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 891803990382641190) (lf 10000375941)) (node (lf 11745468587) (lf 1008923977362178134) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 9298023798844391161900) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1071953478740197424) (lf 1876069) (lf 1876069))) (node (node (lf 87420906365063) (lf 3252619) (lf 1153052358839484472) (lf 87420906365063)) (node (lf 8781505959783715651750) (lf 100065222443062) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114897932) (lf 7822320306140008218676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598604) (lf 1062930883167813640) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 84023517438318590189256710) (lf 918841536568459288) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772796967) (lf 9297942723055982067736) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433477) (lf 9298167929425630068808) (lf 7852433477) (lf 7852433477)) (node (lf 16577650871) (lf 1108015258624950280) (lf 16577650871) (lf 16577650871))) (node (node (lf 532511) (lf 1008901984982138926) (lf 532511) (lf 532511)) (node (lf 1564851) (lf 7527082316872943042590) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 1062934733740933134) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 891794094777991188) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 9002839867066505691184) (lf 11208351879)) (node (lf 59926403915789) (lf 963853892805378072) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 9298167914032467279916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449944167) (lf 134150821412932) (lf 7449944167) (lf 7449944167))) (node (node (lf 114358941237388) (lf 89620399390744) (lf 140753058463812) (lf 114358941237388)) (node (lf 12953460909) (lf 1008916277358231624) (lf 12953460909) (lf 12953460909)) (node (lf 44535523106831) (lf 7379562420672666271798) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315726385) (lf 140748494503944) (lf 7315726385) (lf 7315726385))) (node (node (lf 118209782210711) (lf 878296495940796446) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 7379562404179991855128) (lf 135802102669463) (lf 135802102669463)) (node (lf 47834326425623) (lf 90170356359204) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 1044912086343778316) (lf 2072701) (lf 2072701))) (node (node (lf 29140078338053) (lf 1008906378532118582) (lf 29140078338053) (lf 29140078338053)) (node (lf 8389107757) (lf 7896071241543333707806) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 1071941933398343700) (lf 16980386013) (lf 16980386013)) (node (lf 3440925) (lf 9076590800270807924758) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11476787339) (lf 3440975) (lf 8560226095687728234544) (lf 11476787339)) (node (lf 130303739076749) (lf 810742500590780460) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 7896071250339426730030) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1062977065811017832) (lf 16577781927) (lf 16577781927))) (node (node (lf 3556941843) (lf 109964250185800) (lf 8707908152260916215888) (lf 3556941843)) (node (lf 31339638579237) (lf 1135030261064368224) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412365) (lf 9298122883533751631926) (lf 53331750412365) (lf 53331750412365)) (node (lf 16309182643) (lf 101159633616904) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910025) (lf 954849988058832926) (lf 1677910025) (lf 1677910025)) (node (lf 3825655861) (lf 8265060162915189489688) (lf 3825655861) (lf 3825655861)) (node (lf 5839167513) (lf 127553751547912) (lf 5839167513) (lf 5839167513)) (node (lf 1139544861982818492) (lf 747675608032788494) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 56628540203047) (lf 1008913531800387648) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575607) (lf 1134993975838097438) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 792723704772952100) (lf 14967038111) (lf 14967038111)) (node (lf 3326245) (lf 7674638258362913259556) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p39679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bd439241b9877a0edc2fd81b8a4f7499c84552798bf2183293bc40706d949d631d802aa4e703bc0b241e583a200dc12f81e4a4e303bc092526f80f600aa841c6f50e5141fe84090830daa41fa917c3b5245e233a8b8c19d22e21712936c67f042d49ae3ce8612a4d30b7c30ac3e5080a10ba309c6150b62184a424c3b510b2212241bc8c7106d499e2fd860ca4cb01ec05152638342028a845c07b01954216842907ea0c34184845526183b20904015525f8f021c0292ed24d24b748d40385239809e48e292cd12b2425495e1a28206a4ab10042145253851e1b4a928c01d0c79493e336924d886e1142860c74f0eaa4302925c7bf00d9492621b805b08a5491e1de83c9050549160eb867b0c79411e026804f208d490e103924181a21ef291fd23f156e1c2c558523f8e1a1c4457c523d80da1fe63fc923b919a1efa412c8bf104948e621b8451246f01b491ac86511961ef2899c01b0042032a444c8c71111421e3ac9132a10b42143a19086a46718f437d85c4a4630e141c68cdea45f237441f48c587ea10623d9c7b3118948b61ea8762a45710d4223522991962192913c1c1160548962db85c309a1488e0e881e4a44329b40de8a548ec71d643b1521f949606fc52a521d857a1b4a3b0c7590ec1486e52f8a53027a292a90cc20b0da5372e6e58d6d02e235aa6e5c18102f2372a90bc75907b61d8a90ac66f0d19484e1d0811ea42310d4321847d088d483e3e687faa41b1b4c11f83caa4171bdc2e252098e3e1dea903c411036d02ae30084110f29029e05380110155451e2049146a40b178426852038bfa1cfc3c952018e361c5431e51fd87be1abc3b341b7833a06da2d0c4050bf21e743c9867707ce177c3be8693025112fe2fc91fc897312e42d084bea3ff17543549132a3fb1e743d4c4050f2910ce2f2877c82531dec3be86f50cae18f2091c123002604a2218c433076e10c23d3c00d0f521e9a8fdc6990951118e0328462a3f30b548bf4463887a15b433e8462a3db15b48f6508ba0b21d3484550618eaa1d2483051f7881e1e5a8fac8950f8547ce32281e4a3e3102c3c851ef8a52049a8f6c36b23b147ae33e91e98dea0d7c3a051e785ee0f2a8f2c2ef06dd478e0108164a3c303bc0b451df8a5217123ebc8cd0fad47766e085c490c3228c43051db919a1fe28ecc6f50e81475e24791d58ce6474a3ffc043065e04923d7c7af0ffd02160d08084912b22bc44a445d887a11728e9c43d08bd474633c91cf8d020afa8e1c43d238547360f5802aa39717642e68c5ea39300840b647ed8f6a1fb28e3c87b119d471610b867b0cfe1e5a8e1c68108bd47060eb8216a37f03d40b151bd81de058a8ddc5130c1946e611f82d3058546de0898119005546d63198724a36708fc16151b18bc2152a8d7c67d235b10f423151a9874246a28d5c3a107ca46a616f8428a34f10f43408462a34b075c3408216a347177428984d090bf217c3e6c8bf0f994686406887b91ba21ea418c6f50e451ee63dc8830911b233442e488191ba22323dac7b51101203e469880ea33f467c2b14891914a22428cfc891114a20ea43fc837118e21fa8cec86111461ff28cdc3e52259224e42e88cd1125466641688c70fbd465e0a68198a32b06740d080caa3271c341ed8764a3231a4c360518f85b245da8c6c82d118e23528c5c7b3106e0d428c4c23f057d461e338868ca30b08fc35d81ed0509460e32987250c5a1a323d8c8d10d561ec445986eca303459c35588d70dd222d63da88b4a2cf0f748b3517f87ca10a28bec3d922f945de1d08428a2530e74894514d83b2076c1e5512d847e0a2256cc4a50b89229e1f686bd0efd1eee45385170a26181c3cc879d15b244b456487bb22ed2b763ac914c8f770f4c1c48ae115761d642ec870d0eca233c3dd883322b645740ce81b7025605348bd873315b945f63ac85d90e1a1d928bdc3f322a145de289851722f6145c2899177155545ee8bd8ae10d562a123eec8d30fb945ee1e98ae115762a143ac85d907e60e0c167876722f3457c20c517787d208fc16981e922ea132c142517583d20fa41415173818e06e28b8c0f7036d20ae469882aa2df10fc22085c4a2db0bac18b516ba2621bb28b4c6ab04cd459e2ec86ab0ecd45961779163847e0fa41e551618eb20e2438684190ec6457e897884e95b32b64896d15f159116763ac83df0d561ba445888b30f761ec443d88d10ece1674896515fa2ba451c8ad4ad995b22b248aec1bf14dd2b660ce81b7037202b45648ad922b7072452b4ad9a2b2053456c515987ea0fcc6354ad995760e0c0958ad915c22a6456e86cd07aa0b348abc73322ab106440bc84d0f76205c419915385520ebc1a8515185d60d428a7c399033145362ec8764a2970e7c8a4c11b0335451e0ce814b036d45161cf8724a287194c34651418fee03464658800819f033c00c80d0914f145c289879d2281215e3dc885690431ee441047a58f4a229c30f5141959206fc2088a6ea27f0e640a78198903b22dc40e513d855222c489dc8dd102d44e6077802aa26f06740dc51358a521532899c6e90ece44c6459912f91a623423f3c8dd0fcd1fbe45287eea25b168427a512b873644a61f18428a24f0fa414247e38756099a3dbc7b70fc54496319862b033a06dc0a6814b0e81448e16686cd0dd5448634f83c90b89) (ReplayFast.packedGroup 6 0x212c43792c5258d4bee80e92f91fea19b476c8437008e3f642ad845310ca232c3de816f00014be611192cfa59e4072963d2f5258e40a297bc65100e54bd633284ed24994bce31986d2a59f3b64967900ca5e30d0c96b4553880a44aa10bc2171db1153e2a785b30aa54af602d92bc90d302e43e88868a5df188c36952ed8b7e16ec2b752e387760af296dc55b08a503ae01d854101d611240a0885b0fb3232c3ec461b8c36185c1a18206a57b4b1430c925783a6495a959c6fd07954a6e31786310055381e14780cc8eeb10dc1a592a325ae186694d886c8a8f15942e24363831201ba10bd02106c6085a137c2af04de01fc1254447809e4b121b1c61b0c2e4bc422383632052151c7fa804d25c61f144518809040e08141a292ed2019151e1b1902904461d3480643698df20f2a1b1c61725e2111c30d83631fea013497187bf0f8a2334451885d1012081c102833d25da4b6c806856d24863f621b1c2211ffe151c0c780010f8a228c41387bf119a21740eb863f25e2111c339843d1c0e405401a864b204e1bd431e86930d2a1a5c812861906c6469496d828f0aca15ac20792b30f2a171420986ef0ed6176c3d0436386c60da41e546198c7e18643ba87250e460fa429a86c509561112223d2ef257a407480a804f006a192c0368447204d4bc6811864720294bbe33892bc888f1bd422352e983160002223c6190c2e1f1c3e2884b114621bc4048453259a15542ad84471fe94b9e03d80d5019949c601080a8842f408410b927125ce40a4974900d04463fd40e9804d0cd64b8c3e288a310120814976c28f0ce608ac7ff829725be4092975c1d3009a495e3359256a5d34b9c3a6902880e71a4c3614071881e0f2a000c071000201ca973d2e91fea013497187bf119a2174973900d2107420c80a52e98a8e063c9748001009601cc7ec87bf0ada0dac466885d25b54ba697187bf119a2174973c6510ea640ac81386ef0a6a4054972c435006a112296fc6930da547860c891e0a4e349c481052dd89261a3295cd2b90ed608fc8ba86c8a56b021c0735271a03a013c967900d04463fd40e9866d24e2081495e902b0f024b92938c04f086e202c400884b119621bc3de84530b1201c27a5d2b50d7d1bbe37a876b0e45111e3a0836b1fb1085e81090230dde085c7fa804d25ba403497187bf119a217496f9015086a00d422484472562150484185350966409c7d190291e960cac1a5803f1fb2064493852e5a04a08ac14b8ffea10710d484152e380da4b8601a9014a5bf01340e987bf0f8a2334451885d1012081c30e866b20524054841c03508924ac42a09083204e0cac7d152dd809a063c03887bf119a21743e288a3101201343a6902b20524b4419e834325b615b47ec52d183a6081c33392d0842f085c2a3c2232019085e811854704423ffc0c79015006a01cc3df87c5119a228c413885d086a085a96dc6730e821bd480a92d5204d48ee91d885ca5ab00d49585083806a11249588535204e194c8414547867a063c0eb8673087a1d343a99029204e0dac32986f51fb2088431e804b1ffe01c43de88cb0fb240a481386f50ca640ac3398e07235a15542b2856b028203ac7d185470b8a1a6496a45478a8e1db439152d983a619ac1a582068ddf1bbc81052d783a619b41034217882e19d40eb82211ffe085c14782d10d5a111c80a52d58dae4092965c4110c021e4a921c1d302fa0d0c92180708ddf407481192cf201a1bbc1118ff48ddf407402784370cda4af496592cf201a0d7c338804f03161bbc03852d3852a0812967c04f086e063c3a6875300e240ac81490270f8e1f1433886f51096228c4378809259a3fd4967836b1fb2156c229866525a31e0481252cf886e1d043c08555204a199422952cd886e074c336820708a60cf42aa8740a5973f642ad817f24b7496c22948a9851e034a377c66d03a610dc3df87c70f8a233442588a3115221bc4048453040a155414786eea57b40740279029258a219446587bd25794b26436929b04091bbe3a086330dde1b4c30f869120494b1e812878120554b1621b86690ab2114a961c411258318040db400582fe01bc81587c51146202436a800520494afe3a08677097d4a6e4518808800f16ec2674005a54e1e04814400380c63fd4032901d0cda01747be8003000200140038295253608140d4880b109621bc22985550ab2059c1af9028a57b062c03852bb852e081295cc76b256f1b0495ac6330e454ace21a82d10dae0934811902b0ed61b04362863309561c8c29a8444a56310d4325853f089115de17e87288aeb15d42dc8576a55f019c8e152ad8a5215ca955c54108914aa60bc806ea54f0d2c22f52a58eaa1d3c806832b204d4a8e334856108a54a86037837591461f121b9c373077e0dd294fc051035604fa22fc1d308bd4a762029128a537074c14a8205016e4a6640287d1917e1f4294bc013001e058a94ac1d3040a4904037445f8cc6015c103445b887a116a19dc06108bd0cde19d83b9066d4a4e2ed92918bee1832947c14d0bfe15ca0b5c5130e4d059e0b5801b02cd1cb6077811e8e4f176c30646c98e5a189439346c58d92188c362528d876e4a2e3cc8794a513144c943c5dd09b14a1646b8811916e2042941c70d0e22348a40ac85910294a0611c82a891a30aa446888d3103149fe03d80a0a4fb)) (q (ReplayFast.packedGroup 6 0x4cf63719106a6770f94214933987820a2299bc42722394cd60f39030a66700f40f353318442443a997d1db03cd4cb63aa910ea6570acc066532985664b9a993c7552175202e01e92ff03ce14d440553258db2441a991c7bf0f7a476c06881e72446081410383d7060a08e41fc87c9106a0d4226cc04d257510763d0841d0f2d134e26985b509b14c46336805b052e137481352db80764c42703c66d00b603447038204a4e70aec33d91c09efb03bc7be927280b3016496d5321872e10a298fc3ff085521a640887d280ab0154815829910d14c761778330a63722349155319848e18f298bc29915394c5631586bea62719bc96f485f8c8e01dc01c825b0122217c91553118a821112987c40b07954c262ef877686af0d5c0b452f586561522978c67923594b862ed854aa327014c8c952d78b2e160c52f52cd88224b263009136a2e700e48b952c78c964bfa2aec55d20114ae61db8376a56f0a548bd52ab83562c1a952c61724554a8e2a592998b7e134294ac60103694a362dd860ca49f17ec0da520b894a0212901ce050b8947fe257922aa3fb014c98451fb8cc608128f9c61920514716328868ca2e712bc9085027a2e6409a8c9d1a50cda0a548b951858bf644da8c0c79d086145ee05c9299040945ce4378451040945a65b481bf162911863408460a2cf016c9664ed98cae4ae2075c17701d523768b7920a91a7013494a48cd8eb247fa465c7592301231e33292c89183075c8e248bf87be45a245ec049261122de02692d28c37015c30d477580b61dd2457c437254522b602d92f0915707448f948a58eb247f22d0c5a1097d1da63ac876883c707440f141e783a2079a222c4350889112e21a844a91470dec8bd420183a60802229c43708a508160e982048407074c10148a1881a45ca44fc2d3230922763ac916691071d648c947658eb21d923b3c7590ecd21662408ed8907b216441e47f190b21fc23f2c8590fc9210e452884281db22940764877914a220a425c8a510ed1eb642587ac8f8f212c3e347ab91461eaa436c8a310d901e645b807890eb22dc43a47a3918e1e8a416c8c710591bce46986f29083234c42047c991a61f22439c8d310e5211646e8844906723744194899915e2302443c8bf110d1fd645f87f48f9723343e5400d91960032379c8bd0de5187e456861e912f22ac30f45af914216ba423c89d0b5d211644b85ae9087227c2d74841913216ba1dac84707691f5642183b48fa721141da47c990820ed2076c7d501d91e8e3e980ec80f31f2403c400d8f4600323d5c7ab00191eb63d6800ca3f31dac32b92b6a3d718cc36051a58cda016c26f924ca2cb19e422d502b80aa4bd2814c05b25ad111e23b8446867710f419d41e58c920792813c05b249d40962fc928ca04710fc8fd501d880247e207dc19f01f5092e0ec824a895310fc25441f983aa07e2230c43d08c10bee0ed82fa8a67110429941b5833a06d20ddc19d037506ce0ce81b295bb0f8456e50158cfa4b1a137c1d904dd403620592029fff019c8d248a78bca229a7fac3c507820dba7ecc5290add3e8e0a1802a9efb02ec015428d8ada47aa143c28707760a323e2c4810f893b6601d87c490cf19e48e948658d261afa42ec40722c9202e17e812488a3212c40544498cee1a4c31e40039db2000c24680059db221947fa804d10ca3fd422484511db2000c3a4874f2052409c815856d0dea3f6442e8fa3254a405401a80052046195c3b5872490cb3ffc806485d800600c495d87bf119a217480a87c5886a190c955444988a2155476c8003203a10dc330804f08a6219c43288cd119621743de8003202a190c01a806f0b261122228d00d1db2000c3a4874f2052409c815835d1fea074c331804d25c23f641af91d90f0219f4812901d259210dc7be805d23c23e8c95d87c70f8a212c451886f101211443668204a5c3000c3a490290e9e409c1ae8ff5009a05fc98792e100dd4c3e001835d1fea198c3e387c51096228c437880908be0cf48ec867d203a4b6e21b92da86bb19fc1ae91d8a417482c2e280f70a654c3603391a6a617074c1508204a5ff10d4224420783a6081a137c69704dd3ffe97f821f1ffd4b260e992f505424b22981c67725bd49b603181d706d649b2377c6570ddd4bfe00192ff260540368068002a6071d2481452bb80624c0a806c7552019226e0e992ba911f16bc44788c711354c2633192d2a60f01848d652ffa5fe000a982c6950b894c0e0c0806ea6031a4c3b586bea5ff40ac3c086db20494bf691d806ea5f7490403445478ad6151a97cc67325a311948e952cf8ce61a32963c43d00ca15b423040039db2000c24190148f9f232c3e7525b8042034a841c4650d1940862fc8610907f19d4346421791ba20fc1da4003a042085c001925b00c23df476c80651fb2019c7fa804725f605fc400800106961efc3e29029119a228c42e880925a6185c841525b80ca019c76c80471fea40347ec817d0686490c3359029202a00d403787c511462024968902a9003074c14a800124820802001d021042e4b3c76c92f91fea407433692c724b64bec02e8f7d008e4b4c40088cb0f7a000c03652fb84563ffa969c1d325a5496e76c8fd902f24be47ec901d1fea19b476c80470ab610dc92d52c782de407476c92cf008e4bec02e81911efa3e8c018806b0f8e) (q (ReplayFast.packedGroup 6 0x4eee01f90e51017193c40553b98bfe44da9d5c7ff043a443a9b4d0e50ffe443c79f8f9900924eac88c84e91e7e00d40d887bf23b64dfc9b453ab82de1ffc8878f99043a40c49d88f3f006a3e640249117212605bc05c867b0ffe443c9dc806b0f7e476c10e90310c9e4d847b887ff221e4eac17e8f3f006a3e64024816f017219ec3ff910f277201ac3df91db111a4bfc915853509564d1c7e6803f043a40c4911824d24e349c409353b98ca6420a9dbcf3f006a14d424192fea76b0f2c9d9c6f905f54ec679f8049006601a43df91db275f079c9d6c64f21c94eae3279368a74f00fc09347ff9e7e445c8498f99017219ec02493a721f2019c96890e5006a01b43df87bd111a476c3ec91ad0aaa1f149588fcd22324eac3ff80e901de3fbc0bf929e8fff190c79f803525fe14d43ff90312686202c01f8f70a757439432180b90cf64e9c87c806725a23cfc01a8f990092445c849806d0f7e223497f87c51f9a16340b78f3f009201b43e087f50f7e476c3aa90bb043606448188fef115606ac16781cea74f198479f84791f3201249d387bf0f7a2234914845321ca00d4321857d25fd4e9e79f806d000200cc0c793a720614d0e3229360a6630ffc894532580fa408a8d3c69b0495445e9d0933089cb00d4037413f8c66188c39440b98172443c88b86db21264e8c79f9117009a469c09f8f7126f23e6405c910f268640c432286d9220e0364017911d09ca1efc3de91db01a222ac0f3824d26494ea6017804900d913968d38f3f027e13929d2c02f00d94d0e05c910f222e1b6c8498755044a42ea973c7bd245201628d3cf3f01721234887413f8172443c79f848d0172443c88b93431e7e04fc0248f99009a414402382b125cd04fe8d380b9221e04fc8188645273a445c79f806f0f7e1ef48ed80d11156079c12686db0db2424c883911d01b64c949d1d0512743087c9935345895648aa992d1170172443c32f91fb040e0a3c1bf82e7084e42ea8d3c18b1e7d04fe9ce8f3f027e3e64024806d027e3e6488b80b9221e4e8c9a1413fa68a3f3402081d5273a4e8487c843d0172443c79f807b00c200ac0749325211606a49b991a700de1ef406887d9274a15540ab813f1fdd469e79f804b009a3fbc8288157234d4c9688b80b9264a443a9a2d1170172443c9a28f9927524c9606b9324a7533cfc02093a121f210f40ea93451f32018403d802b01de3fbc025939d00da1ef43ec80d101d202e4887908b019a4e940d4828f0aaa04fc8fd817d20a24e9e10d90baa74b018406691ad051e1a049d25345a68a4e9c8495345a22e02e49a253a79e7e01249ce806d27473cfc02480b9221e445c3de80d10432414415091faa743445c05c910f0cbe3cfc9d093a309da13747cc80d7220d4e968fd9050a7433cfc88b80b9221e197c9d08f9909da4e8e9ce9238a7433cfc9bd93a100f63cfc02791170172443c32f818b00b201bc7f787bd00ba0334703905105624d0a9d0cf3f009e21bc3e3939fa7224e769bd8f3e8fa3193c9a340b99e7e1f4487c8477017113a611190ba817302e487244e580da00bc7b840b9a22e1f4487c86651e7e013c05c90931d2200d491c806d09ca13a426e87bf0f7a22348ed80d12452226c2299051043a40c4327936127374bfc91585cf0a4a4e5e25d8875108d4da610e90309137199c44d47d18172424c88b936927061f429b4c0b92126445c79f8f9926d242ec9cb80d12726088c8285397a6d242ec9cb8f3f00921ef40369399a1ca120c79f53979e7e00cc1149030a6d33cfc9b4937b806a43929b4cf3f0172424c88b804903621efc3de91db01a248a49c990510cea4da487c937b043a40c48a1937f22314da69b4902aa727199c45b537f861a4e4a9bdc0b92126445c24787d18dba441a0d8cf3f031e01a205cd1171e7e4e049bf8f71005e08ac11090bb20a2199c0d8846526f63e6403b82a1040a201440487d106ea02e403484ed02fa43e47f7939580ca47529bdcf3f26d243e49c18489220d06c688b822120a208ac85d8f3f26fe3dc4017938126f6441c9bc8f9901b206c29c7c4ab2713193c91541b1a22e199c79f806d24861ef47f780d1040a0a3c06781b1035e1e5a9c1c67326e94de6333802f26f14dee88b822120a2199c11390311e7e4dfc7b8802f271e4dec9c49382a72719340f35391831601ba9c7c4651e7e4dfc7b8802f270201b43df888d21ca4e3632791fea71719949c4c02f09ba48e29c3c4a30d3d4e161778370a70743e47cc867306754e0679f804d044241429bfc22b21764df488b822120a2199c79f804d044e40c411590bb270208149af828f05423fbc9bf8f98a7033cfc01992faa6ff0174973537d83123cfa813c28f204d4dee333804d26f30a849bbc06d248208129bac48f06754dce0c38f3ea6e3475c883936f895e4b6a9b6cf3f0446063c85d536b805e4d929b4cf3f08da43929b2c04926c94d9e0bc8f3ea6cb40ac91a806aa6c70ffc8955361806e095c911403b80760c2c0f3535f80ae0d0c103535d8b6215ca9adc3e922594d6604e84d2a6af046c89a5355828e03ea9a9c5b90c194d4627d90e503ba424c7b8828709a6095c2578b20a69f00f4327934706164d3643187af03cd4d2e12b933ea693016c336889aa68f150497f53458db6443a9a1c6db21254d060d18fcca67f193c911919d25fd) (ReplayFast.packedGroup 6 0x3cfc88784790cc24e8c3de922900b206ba3a8c05f24e506be0d8910f0cc23cfc23c93a30f7a48a422985551fde0344991905120520cf402e81af217647847e682758f8a4392136c05d24b605b20d7c0d120a240a419e81b100ba443c12e903101723a3c1bc875104664464994865b1ee24d040b681af03463f34021832f03f209b413a93b4a68303bc9a0532384ba40c4887835984364c9a12ed10f036202b405c86cb1e7e3a440ee803306b243e4027847904ba017c828822f058e4bf4991806ea5fb191401987bf0f7a476c06888ab03ce47ec1eb823925f94c8e0d8805d26ce3fba12ecf3f221e0d6487c8479009e00cc9918f71267a4e84828923d04b94e8679f804f08f24cf49d09092a67b00cc91e9342a647077488781b1017201ec9949093045e0aec06680d726790d660ee81b1017219e403091ad26463dc403d9329046a08bc93982bb276e0d6406985ff036d4ede93982bb02be034a9d1d3911e7d4cde79f804b25514c8e88780b90cf206c403092d11e7e00cc0ee9323058e4d0c11a822f0ffa49cc1ba835b00da012c7f75323817219e40d8806125a23cfc019909326461ff41ba800126fa42ec10f9051266b01340365323817206c4849910f0cf2018496893a304bb443c79f80331156094c12e864503ce02e40d880ad0d963a4402692fd263720241ba806ca5fb198c02691fb040e0bac1fc92c7855220743e952aba6361efa7ccc5f90f25200603088668fff4bf495847c580624aec91d87c489b30104073429f8a864b1a14dc88d009a074c01a86430f4e4bfc91584a10b9e13d4112c7b5108d06c614d93991e7e3e6402490e5006a01b43de80d10362414414f90310452089488788bd21250a7e79f90e5006a4e647cc804900da1efc446829b09b20a7c95893c1245606447f7816f06f2476c07e81b120a23a4491181e707ae1ffc887822b2126093c40083470692085c41483168fff023c9d7429f85364e6479f8f990092439401a806d0f7a03440d89051053e4b4c1039093067a1ffc887864325564cdc1d152ab85364e6479f8f990092439401a806d0f7e476c26c82fd064e4cd23ffc1b120a23cfc7cc80492732439401a806d0f7a034414f92d3212608ac14d430985fa079a14fc29b27323cfc7cc804921ca00d403687bf23b6223426c81b120a2185c3368663245643e488784ab045240c4911824d0456424c9b08f71007e202c010801b014a475c072429ba7323cfc7cc804921ca00d403687bd01a21efc8ed888d086a136407e81b120a2074c74890bb277a4aac19e837306de0bd410382010ffe04ac17482ef0c2e0a6c14f92ff0a6a04949d380430a6e3dc4818807703ce0c249df52aba5564e6479f8f990092439401a806d0f7e223495891192782136407793b727764f0a3ffc4d927323cfc7cc804921ca00d403687bf111a4ac488c93c1276e4eec0b780ef264642ec3de80d123b606c48289029040220043aa90f9051e424c88780650ffe4e9c8eb80dea557066485d81b120a23fbc1a18f3f02fa4ef47cc81b325554f0e26c93c3024d4ef605c878922394c8e2029322a7774f049cc8f3f1f320124872803500da1efc8ed93bd09b14c8e79f93991f320124872803500da1efc8ed888d09b24c8c9dd80ef256244649e093b72786049c9dec2fd27794f0e79f90e5006a4e647cc804900da1efc446922b23b61364021803f20623dc40479222a64742ec9cc8f3f1f320124872803500da1ef406881b120a20b9484980e5052a47f4991910ea7834e6479f8f990092439401a806d0f7a03440d890510c2e193c32192d32062443c1139092a77f1f543d187a6a77b079c1979030a77742ec0d890511f323fbc1b981b3068606ac53553b182661e9a9d7c6450066198c02487bf0f7a476c06888ab03ce22f48fd820705d60f5c14d829f275b085c4068266a7574ba479f5253a4a608129b4c62d25e54cb626f923889d300c4241934689b33f3479f84d9217606140d8905100623e6402480690f7a034427492d321264cb49b4910ea65b3cfc0188049030a01a43df91db044e4eac81844e99f323cfc0248fcd0062136485d8185265a441c03487bf111a185c24484e8a6d31364993532da6d2424c7e68f3f09b242ec0c280311f32012403493ad2062089c99653ad8f7e476c79f803127570c2c9d753738616078a991c1b120a23cfc7cc8049264608129b4cfcd1e7e136485d8185036241440188f9900920a549b48069221e1ef406892d326470804336834321f23fbc24793948fff0b9c113824d244640c226ccf3f1f9a00c43ff910f26d2424c0d89051091a13643df91db1f3201243de80d10cc6081c19e83791d224dcc11290310c8a079c99182fd025606541d153738ffe443c9b4933721254da60d890511e7e00c47cc804923fa20241ba818700d11ffe9b98f3f00623e6402480690362414479f8229206202e433780311f3201243df87bd111a0344115909325a6445c30b91190ca6420c79f803109d34d1c87241b18ffe443c0d884e8a22f193418880690ff2079a0d8d3691e7e3e6402493ab206200cc0d887bf111a445c7f7817d2762439417e830b0c9e3f349db8122a22f3cfc0c487ff221e3cfc88b9093275640c40198f99009206c43df91db26fe4464329888d26d202e433d93b106163f34077868d08ca4eec7b893ad26c1)))) (q (q (ReplayFast.packedGroup 6 0x12d29fad3f50e061c2c2ec83e10ece341c08d854d0b72183428b9380a7eb176c2ef8d070e1634329f9c5f51a094fc62fc87990c1d4fbe46787590bb24f8c2a553ed8d5212d29f5c2eb27ab0f6c9ea47eb87f617cc09e8733035a0d4441b87eaa3df003c00d85f70ae247bc0ca53e989f649e29f3c50122454f963cc8612a7c7341429185b9108a183424f852d8a2e340a07dc52d01f54f8606082bca7bf106442b88c8a7bb0d340d582a2a7b74f3c0f48235045a19d48a153d98bea02d40d653bda3524ef29ebc2df24dd4f5618b882d11aa1d928d4c3e5080a46a23b0d16b0ec14f4e0e08adea7a307a49e7876b05094f3e0f48332a21f0f9416a910ea79b14a42b853cb838233aa9e4c49f09e94f1e94684d4a78b046c19a53c380be00aa9e0c51d0c254efe385870d197d4ef60de93bd05c6295a9dec1bd276e4eee0e08b74a76f0f9493753b5813a0a229d5c5d111054e8e19586c8a73f4e7c9d0c1c9037e2c2a9cfcb5f037a2f5a9cec5fb228d4e660e081bf1a154e063548d02a6fb1aa45f2537b8d5622749428262a6e30f9c88c5051881a41429b6c67d08b54d9e1f282e324dd4d46315868ca6830bac1ed870d1106040c99bd18d062d4ca614480830d3a12a2993c33926470f1414252f388524afe1e08284a553021c0d3526f880a1e74217525b8ba21c2c3b2524d8e162b7289cd2bf0cee4bca88ec40508593a460478e90a2330b74887c401085d441e0988350a1f30bac10b50e58bee183a748c44321763a4425c50bb87ae173c0479093821a069a828c0c3230940c62ed860e9fdf0e8417284309f9b12ec74881a69ee320844424f3f8eae1ecc46a4e9190ea1f82703c84b11b1202e25485c48def235c43a84ba8c370a0c250c2430d7d0d2632b87250c661afa1a0cf5d0ea63dba136c20905790976032845c84ab0ffc1cb842c8363013423b866d00de48d422941af8c9e4d820d2ca5b149e02d452540b9809201a203cc18500761fe40004075817206c40d78075100243e403c866d20a20884111909304da069203cce072732186c9ce80b9036201d440090f904ba06bc0568f3f1d220d047f780eb212605040d2822320a24aa40e884370f7e1ef48ed80d12452488c814924d08a609541278349068e04dc3e987a7094201e20d2c1b11e7e09749cc939d1c0e186c7f780eb212605047b8807b03ba02e4116805f034903ae05c81b100ea200487c81af044208ac075905121761ef406888ac8683381c30d939d017206c403a880121f209740d780ad0d963a4402e90310f7e1ef48ed80d12446079c13683d721260884115932920a242ec7b89029040a0bfc1298341258d09b605c81b100ea200487c90310f7a034413687bf23b6223437b8fcd01de017470393990c3607749ce825d1e7e0b1c0a08f7100f600fc06990e5101606440a58751045940c69cc93aa81d74e649ce81af045603ac85d4e0780ea02e40d7866f0c7e1a3237bcf3f030e02e40d88075100243e40d79399273a09743378f3f00de1ef4068826d0da6188c346461ba06202e403a81af0aef195490a435980ba44e213ac18f000109b612e81b101720a3c15d905101db19b41024075835e1a2c23280b90cde06c479f90e5006a01d484982b30456089c85d90310c9e1b4c31980eb0f7e22348ed92ff26fe079c29a8577223103ae12e8f3f26fa01ba03acf3f21ca00d423281b101d643e403a805f00ba41447f7866d25ce03b20d2c2bb0ea2034c20592c081db119499b40759e7e097423290e5006a01d4818864f028203b47b84141a47a4d82076d0e501d643e479f803508ca09740d880b900f6124c9d180d70f7a381c06682bb20a101d687280eb21f23cfc01a81af08ca097405c866f0362087411493a320a242ec3de87c10cda034491487f526be0814103924d08a63fbc147829105260cf42aa86d304da18d40d48189082e073c03a8f7100f6381c06b8507220d01d60d7821d20a208a485d80d104ba19b4103833f26be3fbc0e981d51e7e00d421a8e91034606947e683b5008603bc0158075001a155c07640eb9e7e00d40d7846504ba02e433781b1087a018424793a3235a441c3df87bd0aaa22348ed80d10fb24ac488c8275206208a485d937d01d63fbc0a08f71095e4dc42228fcd0a6a010c19780ef024d05060d7821d20a2075479f803504ba06c4020807b005603bc0ab8fcd01a64d1c1478617040903ae0d782292176087482881d51e7e00d421a825d0362186c1a180eb245605047e684af01d2010c9378f7084eb3cfc01a8465256244640d7868b0362193c9c681e7268e4bfc7b882fd1f9a14d403d8729007e18ec37b802b0bfa03bc2b9425d817206bc33781b11e7e011c025804d009e4e047f7905121f24db415d821d1ffe20042479031235a4edc883815300f64d420d7cf3f221e097481881af009a0d6482841af835e43e4887911d1f9a02e433c81b100c24b4413a8f3ea23b443c99381af21f202e433c81b100c24b4479f911d06ea4e7a88ed10f04ba40c410d90510cc60c9c92d81af21f220248fd8207051e0cf41d180b90cf23a3c369911d0f1218cc34d8423079649ce07882faa4b7443c0d790f9017219e40d8806125a246b412e90311e7e05bc87280350c8601bc3df888d25624bfc88c85350cb60cbc3aa87292176447437b81910f0e15ca0d7cf3f26f6) (q (ReplayFast.packedGroup 6 0x5016a028766a84f1cfca13543f84123fd415f543d82a20662a1dc65503f150e62078794a86f0f441678418a7e71cbc8fb4cdf873e4fc41cc893914de12d466f53ef85b6035c1614cdf86f250d4a1b81bf1962343466f85d905d61c3444193d501fa043468393f327dd50de2ee85db037e30d46588d0d1a064f6c6835435837e2b2269cc70d0e2234e2a10c4050f3a10b29e9c5df28414f2e2e58882a31f0f9c202879b085d2b5e3898316927329bc9e5893927a52a16200918e92734f2c49c84b5150a1e7425f86cb27e22b841ee86ab113a235c40883a108620b1c16c88cb153213ec8ae9021011e177456b54338d8a446a9e5c93914de12d49e5442d87c60e74216542d859608e4356808f04cd50a611c80b505514f2e9e583a105ca4602a13c15306e150962fc860ea79750a4a1283a107c650b41f383cd038234fc3ac86ab113a176438688cf11aa235c46c882d10221edc172843128660dfc9e59411284e0ff4165823904c60bfc10b5433879a225c0d3831b03ba095c11a822d20b619d48e25431905a0c52a17c4050f3610b2a16c1c1198150ae1729128a8530e84172853aa84f0704644542583823112a11c0b51ee30aa47b884f4a7c710049f153db87ba42ec38987e511b64f6aa10c79f0ef9507e2ea8766a83b0cac39253ad84724eb2a0dc6fb0a6543961ad80632379295e37e9272927329bc8728a57096a06f449c540787c610b249ccb1f127224ec2d0879d0bf22ddc2ec86ab113a235c46c881110ea1edca03861116de13ec28b8b6d282b023c9d0540787ba17742ed8b6d16e2023c85d915d168a2ccc1f19118a7bb1b2c25f50218f3a40829ddc0b50fd5463610b880d04c543960de93ba94af06f452b47d387f61f543e98837103a4f725f3c1ad17cb1fbc40f4bd7860a069a5e6d18d06292ec62ed90e494df2f945eb940717da29bc1ca8bcd06f20e841cd8b0b282a2ef2537cbe517ae29bc29d8be517ae29bc21884b5173a501c5f6889d11aa20b41f18bbd07be1e745f581cb0e1a2c2c5f382cb176250445e6941985d60dfc44b8316a8230eec1db83b904120afc3c0836ea8170bac1bf831497cf2f945eb8a6f08621e745f584b5173a0f8c5de940717da1c3444e88d71022235441686ab07be2f9c341823503ba098c13583af03460c625f3d40717da12d45ce889d11ae22d43558be70dd929be5f28bd705ca29baa03cbe517ae0f9c53784050f364fa6172842ea7c70b74894515d84720b2c1334be597ca45729edc6af0baa1da2452c5d511492f965f2941ca77b0e64116424f875e093c18a4be78a0e2f9a9d0c49f09752f9625a8b9d07a24ef42ee8be5011e171c2ef8bed114a23643db81a701fa176c5f490bb177a4e849e3c39f03354ef625a8b9d07a24ef493c84fb0a2e2f945f3849f0d5a1e645f685d50ece235c43a808f09754ef625a8b9d20422f9c27d851717ca023c2eb849f059e1ab425d8873116617e4a0d86e8a6fb195c296c7290c661b0a25ad3bd08264e7c9de915d277a14b4a0e82e10a5a12d41cc839f179a4f8c5de82eb27e214b45f285d7277a0f4c25a8379049a2fb49e3937d0e1a235446b93d5105a21d40d1810d02120c545f4933f0bb64fa425c53c78bb2506225ac52d277a12d45f681cd27e22faa44bc0fd0335217610992768f571eac44b44b5a77a45749de83d50a5a12d48a48be9249a236c42b83e9278e217416382cd176207a4a0853c787064f6c5e6485d883223141f98bb1179a0b5c715885c896b14b4a0f85d9277a0f541268bbd071245f438688d511ae20b443a94070a6a176c93c93c709f6145c5f38be5093e12ec25a81a3011a502aa03cbbd05c21c341c485d90ebe2fa4364810d20be4f5416682eb1762501c5e6541fa77a14b4a0ec1cd17d5506e36586cd0f2a103c5d854198ece4f1e35093c726f94c861ff9320a82f145c40554158bb24d029ebc70d27d54ef62968bd707ca4ef49eb8beaa77b14b45eb840507ca072c5858a6f05c645da4f3c3950851278e175837f27a916a60f482f1066114ee20284288a5b06f49de81bf16be2b249cc852d27e234341f085d90eca233c3ac853b1a0a17d4422849f0bf2340c2d2c5170bba183229dc52d27e234341f085d90eca233c43d87e70a76279c4f185230b4a505c68485f71a0a16a4226856f0ae21cfc095814702a2337ca0983fb035a02b427684df210e0b1c06e54138132504a2d4c5a909f6140430685dd1a0516a62d285a92829505e2d285a91a1a0f842ec8765119e21ec2928d070bb649e468284fb0aae505627884ef015a02d43658c770b7308fc16b840f058514b69f88d0d07c2176429d852d1a0914ee35086a9278e340a296c5f50eb21d9c46788d710ea17e429685dd0bb6340c6838501093e211429d84b48a5b1d9c46b8875119e1d642dc860d0a5a1c0c280849f108a12d429d85491a0d4f1e28b85dd013a4f1aa08c235282208b29edc2ef05c24f6aa09c0930055504633a823f0d1a1944142540f85c207a4116540d85de0cd2a05d33f063550261668418a80f08fc2038209045a08cc15f81ed2429501642188d8a2f31ccc451488ba2f21d923dcc3170f72222aa01c2eb28031c4c9ea53ff8d524ff620c915f0ecd4fc62ef93f0a7f71d9c9fcce0709694f8e28b9381813a039a2dcc7590b724f8c30688cf0a2e4e043b353f7893e) (ReplayFast.packedGroup 6 0x36f294bc009252e12c436f8e72a52f170c2db84d504b60ef41e48289095926ee026866328ed268e232848b1002399a256c0e7150d0026057874b005a268c32489bb0012013c0a0846d08e6395a004c5c30b6e135412d802d077a0f24144800908ca12b40708801252d12b62568a86801319249b087fb0f9a096c0a08009095a02424ddc9a30c924d843fe8375015e1d2c01681a1033a475ca4181412752013c0268db91376386aa41c477252d31463858c50a52f120c72a49a3815e096c3a5802d077a0f2414485c30b6e17044d19297008619540f7822909ae520ca4384b31c9238646ea8185009a01a43de80d124ae398437a854b0e51521e3378c2122861194a428dcf1baa374c026864707164aae9558068a90b16dc2e0810d0a96312aa41c5b70b86135c1de85c10efe1544a418c2118a2312c389810d1bc1520e2598e491cbe375418786a918554a5e12d802d077a0f2414485b71bfa0134a41877f1c1e4a5c2e185b709ae3144386870b008a308408e8c4aa907194c94b866f0d1a380c2328647290348aca38d23b00d9268e057821d134651b60d0819d13770aec06949a39346096c3a5802d1b5e01dc4dd87bf0f96024494bc4b31c0526ee01689a9831e02e24d1c21d0446380242fc4b310bd02be057895f8dae360a411d1db104502be1e483c3015e0b0c3a5802d12be268c32486df0dae1b847408da31cf24e0c735804f08ee05024d3c35b252d268e36b8e0c815f1d2c1de83c90512257c36b80ae933f51e406e40afa8d238343248da303ca1fec3fe87cd10c202ba4c9c0d323b902be6d1802d0b8616dc0ce84d71cba12cc6098b9f2456360c2e185bd0b6e1704236847f090a02447358e791d0202bc9c191dc92bf1d2c02186d71b46068c6ef474b833e06843a5899303aa26a4015895f133e096ca40499f8b6e170c26b83c907863684745899f057e388414b808f1375267e10e86db1cfd257e1de83c90512264c0d0819f03aa00ac31381f9078606744cf895e93271d2c1de83c90512067c1e181a128da520ca3489a313260afc0eb802b134e51c4a40c6d71b4551c62599484934f3684a388e0a932751a40cf81a1132652044d38e8b1c160a5c71081d728e200aa4d3c99303420674069819f034251fc0eb89a70055521636b8e5ca903264c0d0819d1b460a640698d8aa8d35204a348da0a907170c2db84d6a903095c12d8e0aa8ff51fc14c82951c4551fe2e185bd0b6e17046d8829723b951e60d0819d01a551b61de83c90512170c2db8e3b28da364aa39c0d31b651d2e1de83c90512170c2db874b1c76364c4d4946d89ae37fc12f89a3096638ba4d4cd931c76067c0d081d5005638bc21e84b30c8e00e471989a92456218c6b987c728e526a62368d728e9751b41de83c905121d2c0cf81a11352096412d8d8f03aa51e4015547d8dc2366aa3cc25b087a36646cb8d9128f251ee02d866d1ace00d42369476a8f318d431783c907864872a3bc1a1033a034c147937693530ef41e4828928da16dc2e184d71352268a4cfd12b037e267a4d4c19f077a16dc0d089a900561aa44d8877d0f361e644cf81cd135926a61de85b70d5226bc3be879b0f3226740e689a89347067c0d089a3134a00aa256d477096212b46cb54779b3612cc72b5475837a249a4d3c19d134e26944af80b51b6e12cc6c5546d877a0f24144874b033e0684a3a802b1cb60ef41e482891c4207547058da104ae170c2db81af09ae1fdc4d180d1095e39d4a368e6923ae08baa36c1a1033a19b402d946ca8eb0ef41e482890e963684710843d1cd2016c3368e5b007206840ce8d8108da01b43de80d128db4b4c454c205115236fa3a5c19f0342075c015946d1b4251c4705821b043a394473f874b1d261e0474754719cb6193c01c843d1cd236042369470a8e7013c036546d8b6e170c26b946d04b22694a39946b0b6e170c26b8259134a51cc6cb803d087a3664324867b077a1aa44d8877f0446450c6ca84652446359c3fe804f031e4a82a39c2590c9210f433d83bd0b6e00dc2598e550dbe396435489b10efe450c2328d7928e3013c0a0546da8da096c4d284b31c060874a37c6df1cb151b66c7821d28d71b7c6cf4993833e06844c98991005551a612c8d8ea413178c1f59208a8cf08241cc8232a8cb046c1cf8196a8c7195c2a45461906e2142a2fc6990b8951760ab815d0055516e294854a9a0f0cbc6835459848a0b0aa2bc5c92741515638b871d0c79514e20485ff02be06daa28c62d0c421ca2a27c49b092619cc8d6544d8812052c0d9544b8bfe05340da54058bfe05340db539f8812056c0d9426b8b7e16ec2b9426584d60e9c1325399838229b2876d0cf1e4e11b487649398eb2501225ac939096a4e7a537c2db01c912d649c8a6f096a4e62a24c84f0831511e1e882c9289150d61dd83b704164f82683c65b03f1337e105822c99630e64107822c858b17f43c942c1858a0f0416044b5927229bc25a8cdf037e30d4a1a85c70bba340c2ef8d0d0bb6341c3578759011e0f7465888cf11ae236443a87b7034e511c68254498472099aa23c5f5093e211429e84bca86b06fc61a94351a0a127c04785d707ba1ab428084bb10f21f9444b81a6a86b06fc681943527eb145c93c4cb18bb20f74a1a81bf0eca220c9fa8cb0a88b1494422544384120dcaa20c7bb0a39))) (q (ReplayFast.packedGroup 6 0x35ec1148d77257a529e74f8d86a8fb1194433947d242a35faa3ec46528fa11b490a8e66a8fb119490a8e589b933724a3e94a588ca219c24694a39af611ac6bc54a1a94212142458e56a94335f423e8d78a8fb3724246947ca93f023c53e549d8db639728e7c3c9078606840ce80d3239e0ceaa4dc7bf00d1526606980dca92f1b6c7355495805e4ea40368db9009a0aec70d5493a38608baa48c4950969523e1479478a91b1b8c36d8e78a8fb360c36d83629d3b1b6c6c1405580ee13b402a4dc99b923a72a0ec16f031e061c7248dd500864bd274ec0af0eaa1d3c3a485b70b82392472f8e631d3a39826e4c0af0eaa1d3c3a48dc90b6e17046bb8d851b12361c74ec6570dde1bd43b5941d0a95372605783631b924ba274cce990cf619dc7134e999d3219fc7114dc9806a1d243a786430f7e223497f86db0afa37243308663006a190c97f853528fa10f474e4dc98db600d432187bf111a4bfc29a948d0f7a48a49808dc928f9523674c8e9b0dde3a5a6e4c43d0db61ef406887bf111a190c74e88bd009a081414794791b8f37243c08dc6a603013c2294ea1865e049a74fc7811b113a7601a92d524564bfc25585351d423a5c74e87811d3d3a8632b948d1d324c04750548d8cae1bd43778e9b1c5252263499244a8fb39bc73886ef1cd951ee0ce8925037e24da1b1c3631c7251eca3e819d096a067c0d0948b291200aaa45c43d092d52261b1948583ae075411752f5833e16dc2e0812125ea047aa3ec4811c5d51ee1b18e39015e16dc2e087491c8a1d3c7218e470cae1bd43b586ef0e4a51ce08e854aa8d718ac361529b8c8638ba93ac76b07920ef48fc86c9238b07cc141452d833e068431c927486c7364c0d0819f0a5a47140158e2f007210f471986350c72234c057865107920ef4234929b050637fc361864f095648ac42d886301a248a43e38d73088e0d8c7228e2b0446459c7094363809e0d8a94dc43d1c6638bc23480390c7235cc0278229043a38ac7098363257a1ef472280d12452459a8e2cd9303aa37fc01b83bd07920a0c31b852d11a602bc32891c50d8612ac94d9224a6eb1ef4036529b88ca07546ff848f1c5e38cc327929b10b648aa955c985037e27ea94dc1d71c26016c336819f033a0344914805908a637a42aa816d067a40a2469c19f03424a6a296cd730a5a19bc0578651002a005c349863d1c5e120c46991d71c664ba48eac04f09061efc3de888d24524b549628e430dea3912469ce2f1b2638d491288d323a914b67178d931ae6120c2968e35095e234c6e890e5830e12c496d48d3890600b40ce80431bfe4e3443187c7000201b40b7818f02fe01347158de921ca384a296ce2f1ae6120c01680af0ca20f241de88d300860a0c6ff864f25d21efc44691db25aa48ac97f81e71c8612ac29a82fd0a59234e0578e2f1ae6120c71f802d0ca2364c1e483c31ba201140c380010f7e223427492db0c2e12ac10e81eb1c260afc36188d3255618ac1508e3326ea36ca955c05b03420674236937928e547560228c5183d61b0a057c009015e38ba3a5c7f900d102be0048d931c761d2c32380af04be37fc0218d731ba2120c4ddc1870f5f13a4258c8630f8e0002057c5b70b86135c0048d931c7612cc3a583bd07920a240578043096207bc61044b1a90a3742057c5b70b86135c0048d931c7612cc3a5802d077a0f241448dff1ae6011425880af023a0cac625877f18a2390a258cd731bfe12cc32381e50ffa08d4430922b08ca11b48ea8e32815f12cc32380af02de06446f4848300964aaa057c4b30c8e048c29a844b10c61ebc0f24009801202bc6c044ad833a12d2057c009077a0f24144874b1cb6368401684ad1c16010c0578e7f090a12c44dd86db1d1526eea3c82bb13763882258c009077a0f24144874b1cb600b46d084ad1c16010c0578e7f090a37746df80490f8902be72d80af08ca11b48ea8e68815f396c2568e0b1bba02bc3df87bd111a0344a35947b1cd212c4454c1a1033a19b445b88a8a8f7377472d85b70b82152c96d8541095e39d4247808f188551ae02684b1843a3882256c1af0ffa0dd42588e7f095a39a4027846d00d912c60d787fd06ea12149d4806d0db636fc0268e8b28f20aec71044ad835e1ff4430837525f24ea49c68dbf270639d2057c187000202e423b8489091a36fc7348e75270639fa004c0091ace02bc2598d78815f002405783bd07920a246b384ad10ce35ec12d84b11af151a60d18d6a90bf01dc04844b18b8616dc23484d7188112b60048d670b8616dc6bc84b309ae00241de83c90512359c256825b0962037454344b1833a2e7c0d080cb0a32522a256c25b077a0f2414485c30b6e13546be84b109590026004946b0012217c6cc91d728f9217e00480af0e96217c6c58477005a1b7c6cf804f00da1efc3de91db01a251a410e8d910cda4b4aa34cd8f0c9251a49118d8ea8df013c0d0819d01a60aec6c892978cda51da42fd47905763644a3d8d96801302bc3a5802d077a0f241448009252e51bc027885f0dbe36f4a3c82bb1c3e19b4a3b846d1cb1217e36f8e5908da217aa37c02d28de1b7c733548789661214915546f84b6170c2db81a1033a19e48e9846509ae51bca4380d3232a0aec28c948909662e7ca45c1c1189d522672c89bb1c3151be42f946e904f0dd441354878dbe) (q (ReplayFast.packedGroup 6 0x476c1ba806d08ca473c6de8d8f11a6010c72c81af1c11371621e819f0342075c340802b0086396470481af0ffa0dd46c78dbd239e11949744d8fa5a24ea2606cdc9007235fc2968037181a473c6cf8dbd1d0239646c791c31c3d363e024848326f130366ed85b70b82152c1b18d9f08ca39642a08c0d1c12061c01780010f7e223414f8e830342067c21e81d5005602bc93a8e88981b00bc9a5452d9b9200e41b18d9f006e02bc1e483c31cce303414782bf0586075c7338d7f009e00bc0cf81a11cb211b42568b9500da1efc44691db035e382432c8e890436393c0c484170a5a093436286c30ed618d4741802b053e010c6ed4c0d9b9200e46bf80371d020d8c6cf81a1033a11dc02a80d31b7923ce33887968e1336447118e1b00aa36c201cc3bd079200e4141803706c61c2410e947f07860b0c0ea819f034207ac01580dd11e52a6615f9478904f00bc01a8d968e130ef41e48039050600dc0d083c907860674069821d057d14b6000882705a100e601b80af0a5a1c2432883c9078600e441f82be933f30f40e08b9a807300dc05780390a5a1c2432883631b1e267ca3c83bd0786303454c92cf2905363ea3c836301ba1a3a384c3630b860f241e191a30a2a2e5416187090d1f1a3c16682cb15051c261b183c907860b0c1de8709181b51fc11184288ff746d43604709833a2a8c2a1c1c114cd14b60578651006e0d8c1e4819f078616dc2e081a10d8618d431b802b0a8614b42a4822304520afc022947928fe1c241cd83a102451c26a3c836301ba1a3e53e82cf152d14b605785430342067c32886c30c6a18dc015802d0c5600e401b83c9078614b410e82bf0d1a119424794790d1e1c243df87bd111a48a43fd92d528391fee7368e9720563712384c06d04ea013c725468f80021efc446868f1b2e4b546d2468f8d1e4b5472e8e5526d636da347ce6d1d2e4dac6e2452d815e16dc1de85430342067c32886c30c6a18dc015802d00720d8c1e385c1008a0ccc2968549024605bc232868f1c06383c000923b25a91a3e247868f04ea1efc8ed937f1cbe06bc6d245438342067c05786510d8618d431b802b005a1b1401c803706c60f241e1876b0a5a1194247854328f20afc10e82230d1e119413a8e111b521efc8ed81af1cc51a3e6ca8e4b1c923804027864f0281150e06e85bd015e1b143b585b70c1e147a296c0af0ca24d443614039806e360c6b3836307920f0c01c8d71057e199ca3c8d6900ee014c95b809189da475c6bd403986c600dc05786511ace14b436286c10d1e06840cf86370c6a00ac2a18d79007206840cf80af0ca21b0431b8635005618cc10e80451b123b6408e8724807312ac01c9479043a35a46b7807704ae193c9b0920f0121150e6bc8d8307920f0c2a187091ad20b0c14c87fa8e1312ac9c18d7b0cca088c3844b958a2a4652384c21d1aee36143258039086a0ef41e38d6f0666074412b830d26c230ac3fb87fd0f4a2184384844a8ff736141de83c7043a088c6b78d770666095c1868c0c8a8735e46c2864b1b060f241de83c30b6e0f1c2e08d71057e0a5ca3c8d6900a6150c02182291ad6154419a830f1aed150e6b88d6f26c2450444d452d9af2360c1e483c30a5a087415f8229043a35c414b8d771b121dac6c285430ce21d1c6c345439aee07546bc85b70b8236143fd804303de35ac2a8830f8a860c3c63147fb8ca2067c0d0802b0c6a1b0c47987cd8a2a1a32296c52d044636246bb876b0ea63612296cd6f04ae360c1e483c3033a35c415f8297035e2e543fd8825037e0b4201bc363015e1a4c29690470ca201cc2559495043a363c6b38d6f1af2095c0d780370ff61f3442f946d1ad1363e05786930ca201cca4a821d0cde363c841947c9b1f00cc0178d8ea8fb06840ce80af0ca201cc349949529561454065821d09560d8ca3e804f295a380c6cb825700da36dc3df87cb10bd52b6a3e804f015e194403984ab00da1efc3de888d245248ac22286170afa4c02a55c0af2953194490a54958cde52a4346547d815e194403984ab0d26475c3378e551b3251f4431922b0c96193c7368e05043a52a48a1547d8f8e52549d494791b71411e057852d1b920d8c6cf8d7f1cb200bc8238e09035e193c3fe837528fa05049d4804d1b7a51b470f547d88ca11b44338e66a08f35fc32c947d2956197433c867b208e387c03687bd28ee4af2a55c6930cb201cca5594ad009251b46de54ad8cb201cc2558e5900da1efc446922b0c963a0c68392db1bb5341e0218d06a9570674a5484b4a57b034445b8dbca4bf497c3bd452d815e37241e483bd05064af42968d9f0d261964a3e802f03aa0674a5594ad295f125c25a54ad8cee10f48d687370c7952ae0d0819f03aa3a14a3d8e67087a4732a3dc04f246e111a738c7811d1114b695e80af077a0f24141852d1ce1244e489857b121939c68eb85c10b7a15bc33781a1033e19640ea8693078616dc1e3819d0d1a08a410e81eb03d20dbca54802b02da1afc3c9876b0f3615240938197031651ea296d2bd1b9202bc1de83c905061964a3e821d03d607a4349866f0d1a52a435f852d23ae067c1de85b70b821e043bd87290a96047c0b780010f7a03449148e7122ce38a2a54c3c9078606840ce85150da6032c15e52bd9b9202bc1de83c905061964a3e8d7f23ae4af410e8d70a57b) (ReplayFast.packedGroup 6 0x51a254ccd6900be35c402380611af619b41028805104a01746b6819d05a2104c54c81e9037e07340e48a79149647bc6244c41806e31046bd80651ada35cc0338d71052a0f0c05683c9057a32ea6c4c67925bd32ee056819d01ba06ac5334c41815a00dc06e8cbb00c631046b84cbb889a16f42e0819d1ada15c40d58c498ab629da620c0371ae619b46b38077008e4b4c95b880909da21b46c18c41258a529a620c4691af106c60bf855b03612a660ce8a83145b06fc5324a21a7322b4a4e6c6db1b4524266fe82951b5d19761e483c315310d8e26f8295137909d64a981bd131100e60ce947512b500de1b183c9078606840ce80370072197473289091cf209d415f8e1d01a60a5c0708dbb09da2a7213ac0370cba35f401c8e65009e209c1b18d9b04ea000c4e6846d1cad27360a0864f1cad09d61b180371b9200e410e827492132424057869306c6372401b803904ea19bc369865d1afa3994027882707920f0c4e682bd252e38724e6c0af06c6372401b803904ea0f241de8dc5043a0a0a484c03700720d8c6e48275015e1194a5447cb9caa013c26e84df1cba36dc349866f0da60aec94b8e188cbb1f2c4e688270a02273401c8a211b3211cc1b180370f9612ac0578dc904ea19441de85b724721974332866d0cd2368c6c88da70d2651bc0eb87810d7e0384484812894430d8c6e48037007209d43e584af095602bc32883630792067c1de81a10dba143472e8e630d264bdc35f82830f32075451691cc939b1f2c6b384af1af11f2e05783631b9200dc01c82750b8616dc3e589cd1ade13446c7866f03aa194462086930d7e0f1c2e085071b121dac3c087990e02288431e4c41a5ee06840cf81d5143647324e6c3bd0792077414187cb1ace0d8c12b80af1b9200dc01c82751b8a2732502c39f045927366bd8d8309ba4894624485f9b121dac6c247cb815e0d8c6e48037007209d432887cb08ca11cc36e92151cd51f2e01c87cb1b32013c1b188271b2e01b43df888d24561b7430b8da32472137ca378d8a8f970d8c6e48037007209d405785c307920ef42db802f0f960774469828309a2395497b938b1cb91f2e1b180371b9200e413a80af0b860f241de85bd0b6e17043e5828324064e2c72647cb940a00bc1b18037015e372401c82750b8616dc2688c41043a08a470d8e4b009a01b43df87bd0f821f2c068882510be226c4e64c41805e013c91b804f0b8600dc2db84d1140a00bc1b18dc9007209d40578c4100da4e2c3df87c10f96209442f89cd843a07540cf81a113261a4c33792f70da607ac0f4828f005627341c482d0988300bc62049938b860f242de83c30b6e17040d0819d057e264a620c04f043a08a470b91a50cda51dc6da4a0598821ef406887bf06c6095c1268037015e372401c8275140a32ec9c58da51c9b38346e2d22525ed36969c5888d049a00bc2e185bd0b6e170426892f71cba48ac30b923909be4774a3b821d1c4532ee12b824d0b8616dc70284d125ee39ac44d8c51843a386a502c363006e372401c8a0504e931061b18257006e372401c8275274a2816027804d1c36087470242758b86067c2db81a11b3e35fc7398e67005e11cc21b804f04ea310412b8e0903aa134424a8e59140a2824044802b0086376c925888d0f4e04042224c419b3e35fc7398e6704ea013c239802f0b86067c2db81a118a238240ea84d1092a39646208a090056010c0f98ddb1976040c086806b24761112628c275009e11cc01781a1033a4e2c03681411d021efc30b87cb10be36f4a3b80d30576387a13ac4af1cb100e601b8dc906c609d473980390dba3a0201cc363006e372413a8d7f1ce6367c0d0819f087a00e40eb802b005a02bc2e185b709a239644698e090d26196462848d388fe234a13ac039006e02bc1e483bd0ca209d4349821d0506489436142758072088c97c8274981b120c2448e5684eb0d8c01b82751cfa1b7474d4275981a170c01b85b709a206840cf843d0072075c015802d015e17046e28d951b2e09d43df888d256236943b5927528e60d226e2cc0d007200dc1b18dc51cae393413a87bf23b606bc10e80029b8b0d8c60681a1033e10f401c81d70056371436e8e5c9b8b12bc01683630dba394c13a87bf111a4e3496d8e0d0086377a606c5c3006e16dc26880af00720f241de8d771b121d4c6c2821d0ed60a0c3624039806e00e421e85c30b6e30342688dc4981b303401b8d7d06c6363e36e8d82981b0d8c01b8039015e194421e85c30792067c1de85b7034230346c8804d1d2e1344413806d0f7a034444d8d8f1b453b66036924111353a5e60680371b3611fc6cb4c0d80724be46064e89809a4bec44d4dc5815e19441e4819f077a06846c74c0d86c600dc01c80af0ca210f42e183c9033e0ef42db81a109a230346c7c6930d860a0c0ea91cc981b00bc21e819f034214b40ea802b00863034026806d0f7e1ef444680d1113639e472e936f1bbd303629681a1033e10f40ea802b0086387470c8dcf095e4392296c02f0a5a387470c8dfd11a706bc8ce938c8a5b00bc026806d0f7e1ef48ed80d1113638340d78e5c807300dc6e483631b3e35fc7398e1f1cb2013401784af08fe01b43df87bd111a03449158617116e0814a478dbc806f37241b180370072367c7408d7f005e14b46068dc51c3e013444d88031012))))) (q (q (q (ReplayFast.packedGroup 6 0x8740c7806f1c7638843de81b101a222a2004cd811cb6190c0ea836308ca067c0d08035001239a421e802b008e01943e28df51bba05fc03787bf111a4bfc96a85351d423a32004c04f0cc2396c01a864306c6119405b8d630af2021c14d93a924721efc3de84eb09ce13b444680d124523a2c97f922b2602173c29288451162117c710855f058e00240318e931bea1e0445780748abf02dc374445f916e1ba214dc08706c6013c3308e5b006a10d423280b71cea358c6df861901b201b491c80371c761efc3de805d00be03449148df51c424c0436d845f0abe17c409b829a8c33013c72d803506c611949ba804f033a03448ca80cf00be0a3c1028e208af3013c72d803506c6119405b8e75034206746d085791b7e035c0518b950956017c91580cf1c42216c26ec28f09b915e672d836308ca02dc6b1804f006a01b491c87bf0f7a13ac273888d24524e6c980436386c6396a26ec0d10409135600687bc8363011c33681b11bea01746df931b116d0d8e0ce84b509063602158c29502fa0d0c05c9241040108668a0922281d7067c0d081d700ce00aa05bc0eb1c16396c327803d09f616dc2e184cf043236fc05b8da10342360423f804900da09dc3df824d111a476c05492ff03ce00fc0868ddc84ef193c01e923d2445086610c80b71b4209dc71d80d5232a017c71082771c7602dc6d080d5033a0ac415980ce856339a4336805b04ee38ec05b8da101aa3604239819d1d16137481380ce843302dc6d084fb04ee38ec06a82190342067403082d3019109de07580b71b4213ec2e183c9077a16dc0d082c7050a09dc0758e0b016e36846c0803f1cb6377423f864f137509de26780a88433170c2db84cf014d03ae05b8da1033e06840ea804101d6388410c82b10056396c21e8e6900b619b413b8d81006a51da13bc0b71b42068402084fb0b6e170c0cf82b1099e02a413b8e3b03aa00ac21e8e6901d638841e483c31b7e0af41b142b18562011c10c80eb016e368402084fb0b8616dc0d0819d099e02a413b8e3b09aa36042bc84b50452125226ac2b11cd208640758e2100ba464c6df42b1808e08640758e21016e368402084fb0b8616dc0d0806100ca36046df8df51cb6133c01a80a904ee38ec14a86e300da39fc3de80d104020d0c1148e5081d73604075847f1cb503ae075804700be019c0318dbf1b0239a46fa84df043608747288e7f02fa198492e40eb816e36840d0804109f6067c0ea802b087a067425a821d092902de04380b71b7e086407582b11c4103ae0758d81016e36fc27d808709aa39fc30c8227015d186602681fb00c20174114857889ab3604017804d00da1efc44691731cb503ae6c0802f016e358c70580eb1cfe122c26a8e21009a1b64036933d25f9135605b8dbf010e0ac602f80af05623722075ce0b01d6396a10cc4891b0103ae6c0802f08fe234c9c68e3b10c608843e393351c4102de6c080ad09f6170c2db808709aa0f241de80b701d600dc14480e100ce2a2473440eb816e00bc24482192752382c3df888d0c3902de24493a9248201dc0248e21016e3a2c30c8df5005e4ea43df87bd111a003414a8e3b01d6117c73f861d044e382a30ed38d1cb503ae1a580eb0f023a4a30cce21005e012424493a90f7e1ef4446861d01a2081c19e86188c3b185c8ff8e5a8c331ef49148049015a021c27d819f0b7a16dc0ce91a51cd201940b681630ada01d492b8e5101be18341d08618816f0a8433384e322f500360e987cf01a2081410080b70c3a04cc0064e9f9d3e2f6c0de8b629d3f07240df8b0e9d370a5454d4a8989be2a2274bc06128f1268e23989a29c9b003c0694e1783822f626e4c1a1033a288602f80d28c33067430c819d144137160de8a789b4b38d473c889b1c39365e7358d679bee06c47114cbb8bb20f843b34c499c6a13747194c419c7211e47194805900a138c26f8e6a945325e44f681c7145130b649981bd12d9303e40888529533138c6d14a899512023c571495f878616f43ca48058b8616f42db85c11b76477426e8db88c3307340df8a788af338846fa8e691ca239d433684732485158601b8c411ad2017c6b8805d1ada15e430c82291aee0d0c6b38d730ac2360412d83bd07920a241e383c306da2a040608c0f059a10a46164619806e31046b4805f0ac236046b3861900c235ec6b8805d1ada35bc0f287f701a240a41a594a68c33257c6b945618af200dc6208d6900c235ec02f8d710cda01746b68d73008e0f241e18651100a360c15f82970ac219c434684651136186402c48058d2615e43378651006e31046b4805d1ada017c6b880611af6007400f83c9077a16dc402822905061b0434684650eea361c456c78102512016349866f0ca2017c6b986d3045a2a64126805d1ada01846bd805f1ae235dc4568805104a0d0c1e383c306da067414780c105a206fc5354a99803e0074349863d001e0ef42db83c70b821b040fc945524bd15e601b8c411ad2017c6b88d731ace15e414b8d83051e35fc02e8d6d00c22a6436f8d80953335eca5186930eea1b4c33b8d868af335a402f8d731afe018402e8233153203042b086db1d3e360a2b0cd6d1ae235ec2de83c3078e17046c383770af215841a58c70953335a402f8d71008e01846bd866d040a1b7c6c0880323b64d0c6b78659001e2a6412681f9064e) (q (ReplayFast.packedGroup 6 0x9fc70140c98dc603240048645009e01b43df888d0cc212ac6df87088cc3013c03687bf23b622340048087034202a4126827f11561982322c0090342399426584b101ae02a46dc824d04fe0124702806d0ff222aa064c0090d26003c3d286450956026c064888d1b7e1b8c38447a58082003c04385c30b7a16dc2e0824d0132032444691db1156480c330c6611c05032692581a1033a013c02680491c3636e415d80c88c8b010401f8087033a19143df806d0002013c026804b02de39546eb8e051c3637bc3218079134e392a322c00923b61e946ea8e030c8a079c36183110cae397a3d2c88d001219846eb829f1cda195c36146618c8610d4027866100da48e43de922908a6264c3ad875d1abe07443d2465f80120684719804f11a601b43df888d23b6197c4e680a9007e4a6c7178dd125fe0a7c29a8e4323f20c224e6c4ab099638d49088e2e8cbf0024126827f115637fa02cc05500b2197ca4b8087009e198491c806d0f7e1ef4446922908a61b6c6b289931cb9268e12680a8932717c432186e32456127c9cd47098996395a32fc0352939016602c80551c6638fc330870911a6197a384ce3300be234c91c8c4909bb035c8ca405980aa0f241e182bf00b2013433184dd1c6638fc4638db30e1248e4469c0351c5d22a613f80a88e13067462480d7019d1876026800f005a51da26ec059009a015404386db1aca1374007802d008201b470693af1325137636d8d65009a021c00481a1291a132c25880a901ae09fc6e08e0d00664ebc036405991a6384a02ac03700aa017c02c84dd1312384a26ec03700aa017c02c88a91b02137430e802f139a364a30ec663006e011c03687bd01a247ec30e82971c661b3491c461d806e017c02e8d9689bb00dc0238e391b3e387c740802f1db101664548d8100aa0024349803700ba017c454804709ba01646cc8e1b1bde00bc03687bd01a247ec953828f015e39ba02cc037008e22a402a805f00ba0024349861d09ba016438487811b51016600486930b7a0f0c0ce802f00da1ef4068922900b237a46f3933d23f6379414780cf015e37ec3c9874324ae12d46fc8deb0a2a1dac1948348915b389c3c08e2889bb399c6cf8e1f1be600bc336877500da3a143de84dd015d18760048693006e015402e805f115222b430e89a31cce387c6f98775015e3a124d1c8a900aa22b401b805d008e268c404837510da01b40178d9900b236324d1c8a900aa22b430e80090d2600dc02e805f015e268c70d8def254e39ba4d1c03700aa017402f80470e1200bc03687bd2452268c3718e1d1be21dd473d49a39bd222bc722461d806e017402f8047051e268c7338e1b0c3a47ea4d1c037008e268c6cf8e1f005e19b49bb49a3806e011c4d1861d23f61b8c709461d806e011c404837500da0004017861c9347366c70e802f263647ea456c9a31ce611e473247099b3e36346c88da708f21dd202ac8a900aa1c2473347c5915a16f41e183c70b821c043b587928e1336e47198d990012358c9d487bd01a247f470d80371b92525a02ac8a9006e011c02a84790cc21c2403187c5005e01b491c87bd2452377403180591b59377601b8063001213b402c8df71b931a4c33d921880b3198402c4dc79cc21e0473147c58cc211e46c58d8d25ce1f12384c66108f200dc023800907920f0c15e8709005e364c6c58d91117a231c4048da310da1a4c22980af0ab2369a384c03708f2011c2e185bd0b6e170403687bd01a21c246d98db111364774a3d8dc68e1311e401b804700da1ef491480d107860f2415e800920561c2471f8693015e51ec722470988f200248fe87090d261b4ca3d8e989b7f190c9154055806e011c71c8d9f1b7a00bc23b806d0f7a034402a8df300c6387c33688b680ab38e46de8d9f006e11dc02a8e81008e00bc03687bd245222bc7388e849b43082c15e4d8188ee399c6b1c4851ca931066d7902b1c19197e6208e331b6638e471f865f172b13b491c4a899c72121471749bb8cce226c10282a11b6522a61e1803700c20f2403382bd00ca011c0048d89115238fc7178e131b6638e46c9848526f122a645489bb1b821b6c6de49bb8f8a1ef40688989117a4e4c74049899c3e234e36d8e22915312343e7c4831cb113566dd8df11b3638743e2802f00ee0a5426a47c580024ea430e46d98e12384a30ec1791b19186633d92de8abf157c2bcc1bf038227fa2afc19d09d725c40e6898889cf37442a08e2e8963132c93143638ca21b0a184c3bd0b6e1b1436186570ef502de0cf81a10c6a18dc01540af8cee1b4a004cd811cb60024705864f007a0d8c23280b70f7e223497f85350f7a48a48ed80af1cd2125c96a84471d1a3a3c32986f506121ca205bc0af1cd2013c72d80091c1600f414d8362815f396c0048e0b007a0d8c23280af272212c46ee80091c1602dc73a8363091e39fc72d864f007a11940cf87bf111a476c97f922b03ce22ac29a82fd274e023c6d040af8962377421e80b71cea011c02680491c4236fc0759195007e036405744b18012382c1b18e5b0c9e00f423281b1830e12c49a340099cb60d8c23280b71cea00240218d811bba06c4734848f1cfe117e0c384b110b10a6e232806c836300240078041015e0d8c2268227092d002672d836308ca02dc73a80091cfe123c6c08e69006a013c1148e51044e) (ReplayFast.packedGroup 6 0x1bc02a834900f2018c25686170cca368c0a0821d188112b6027806d0f7a48a491c8453095a156c6fb44ad89da156c6d64349809e01b43de922901a200dc02f805d0692114c256889b0ab6379a256c03700be01746b343498cca19b47114079889a1b64a3f80ec80df0d2403c806f092501e6004803b00de38cc03c804f00aa068471784ad099602a4126827f0cc112b601a8e33009e16f42e0803700da51ec3de91d51c8a0344914867122ce384c10780630ae21d021a4c06f1c6612b403cc46d1c5d01be03784831c5d01be03c80651bd205fc1e1843d007603ac1e48061057a384c02680550ce60024469806f0f7a03444dd92df1c7d01e621e803b01d6384c02680550ce600240cf81a1006e00ac46981d51c5e37fc327807913120d246f4817f00de1efc44691db2712488c273c4ab13450d260ea822d1c6a16f42db85c1069206442a584e70c1a18145194349833e16dc0ce816525ea516c6e884e7030e251a184c055001219cc25680798ca2420a01dc03b1c5e120c0078037007e00ec6e880411bfe38bc02a807904464d3c71540798076003c01b8e2f008237fc327803f1ba200b4709804d06110166339800f0c3a00da01dc00f006e010401f802d00aa016427483492906198c1118079009e1f143d281850f9e01bc01d87bd245231023e7ce5d26ca36da3d2c00f006e00fc0168ddf0f4a36aa3e2ce531b6a1e963328b94807700ec0c292a10ff901e672a8dd71c0a392c32780788cc7003c01b80592906198c0ce908a8cc7067406b865d892612d21a4c05509d219d40078037002e0024328869306924912274c66300b2003c01b8015002e002402a865109d2003c70c8e1b08da00b4711865d0cca2e546d8466380b2003c02a800903f60134a4186630cba51fc3d287bd01a2226c102866d1cd51e96016806c8e1316f41e1928a8cc7003c01b8015002e1944274c6930cde18f41a4c3490d26005400b81b1877a16dc3e24059801e00dc02a800900b20ca40268673008200fc0168015001e005c0048651181a06c42748dcd00da09dc3df87bd049a22340689389113612ac97b8dde89d3303402692bb0f7e1ef444680d1113613a402080090c9e383430ec015002e19441de85b70d2618f43e283498d7e027c36041b1981a01340048dd51c06061c95d8e89222e1ef472e8e5f01a21a4c31e86f51cc219ac45b94771b6d016602a800f23ae01540078037008201640d8802d0c3a088c0c380010f7e22348ed83491c921f447004349801e00dc01f8041077a0f1c19885c10b6e152c01680090cc6380c14f92db1c1e12ac708876b0691198e004803b26e64dfc1268e5f23f2398a01dc64f0075197e086810514a1187602a800f006e01640d8803f0c3a088c6e9461d801e00dc020803f1b9a37543278dd9005a0154004818f00021efc44691db2712488c255824d25ee003c01b803f0dba377a0d8c059001e00dc020803f005a38646e78dfd0c9e06c2194c6730ca20326247868c80b3003c97c80558012015402c84651512032423c848b090a52843848e550652003c0209492865310f400481a101d612c40548e1901ae093413f86631b6e380c45b8033228222aa064c7cf00b3016471c8e59006a197c70f87a51cce0324336804d00da187495e87bc8193016432f8e1f009a015472c8035001203240368e090f7e196413f81f9111a08cc19383291bb60a7c74147a580b2197c70f804d00aa38e472c8035001206843d2800f00c203246de806d1c121efc3de827f111a034405492d3117b12ac95247a5887a016402a819f03421e9470487af83aa010401547a58cbe0774117465f80b2015472c819d0cbe10f4075803f0082376c704864f00f21e94727804b1be6269c0b787ae8f4b016402a8e590cbe10f407580411c12193c01f8ddb006a002403682770f7e093444691db24564bfc14f81e7095614d474182fd26f9197e00481a1033a399c32f8e0904fe010405484cb2921197e0278e59019200fc6ed864f009e117e01a830980da1efc446934681933964039c64f006a068403682770f7e093444693450151016602a800900b210f4064865f00b20154004830908be1e944c9845f00121c2421e80eb28da00fc0208db71baa380c024806d030e1efc88b91db00e6397a3d2c309293a38ba22fc0090e12021c0d0800f008e019c03080a904fe380c0368d611c324ebc6db43098cbe016402a800907920f0c0d0830908be003c0238061057a22f42658d890152093413f806d04ee37fc48487a4917b38d445e8e1c88bf0c2432f805900aa002422f899389ba3874026899289bb0f241e18d8909ba0af24c9c663132522f66dd931b1179264e00483c907863624a3b82bc88bf0c2432f8059087a015422f8e131c6a01344c48041045d262600484cb033e068401580a903aa0934330c2771bfd117e330947f08be012403687a58f7a03448fd89888cc302b422fc6db0cc10c2602a8059087a03ac020803f00ce197c004845f1ba237346ec86db0996377c349946d1b5601243a482771bc609343c0830880e722ac32b824d00e519862e185bd0b6e17048ee84dd1cf1197e27d819d093612d2322c27f045d03260168035006600c40758e031baa196413f81f9064e08ca02cc0550012067402c86930cbe032401680350066191427d94908c8b00240d087090152))) (q (ReplayFast.packedGroup 6 0x219c016803f008235e4a52806d1ad635bc0538541049a4cfa0a0c005019235fc0ce844d08ea52ba064c00900b20f241e1809105861a4c15e80b7000a15842658651043a475c97b86bf1ade35e46bd824d007a11a499f853f10bd024605b8059000a002406481410cea087496f82231aee15846bc8d6f03ae35a46b9819f0342360c14c8091036235ec23489bd269e00ac01f8d6a836335dc6bc8675077a16dc1e385c1087a03ac247803f228635ac2a58331061e36120a0c0051ae635fc74e80c90c320022064c0b7000a01646b48d73001235c414a8053019235ec076880910da05046bf8475118e4b146c193031b0d05060028009016e01646b48d7100a603246bd8d7908d2231c9898d82819315846b984dd1b061b6c1948d7e816f00142b08009099601646b983c90786068400f800f008e02a4126827f1ade02dc6bc8469090200ec6bd8d7f0fee03ac0688d71057a226c26a8d82816f00142b08009001e068426580a904fe007c0ce84b5016e35ec075848f045d02de02c83c90786368400480051ae601646b480b7008e03240318d71118e03b46c188090d2621b405792c51b0d032622685bd0b8206746b685710ab606ac5da40b7851e0a6414a8d830c3235c202cc0050ac2002402c800f016e035c25840b7800a01640308d7b00ba35b402f8d711ae635f423793110eea529c6c14059800a15840ce908b000a158400485bd0b6e067406b8d7d0c1a35e423d84b50926126c21e805900f303ac10e8223007e35bc6bb934f1ad5016621e819d0c0a067c0d08059005626140de81bf00f2253a02ccd7300b2363a03cc1d513f601de1d0822c80e7027435f406f8dc635fa036c0050ac2190c00484cb08ca00b401f8041013235ac6b786c510be0a7c188934c80ab19b402d80d124a500ee01e864f244500160029483000a11941844005801201543288077000a19cc06440058012015401d807700f2001403786511caa01cc01b801f003a011c03687bf0f7a223406880b700be386c44d8e6b0d2619bc31e86d306920a3c35f88bd040902de2de80050b6e170c2e0800900aa00ec03b8e5500e636640378079006e011c03687bf23b606bc90187bd01a2050473589bb18a101ce00481a1099612c406b80a91b7209fc02480731c0901de0d8807700de00ec0cf85bd0b6e06840ce843d01d613a401581d5016e139c13b84af1cad09de21e80eb0342067c01581d5056216f42db819d006a01b43df87c1111a2094a3b8e970c2e0a3c306922b095602a4126827705a2000c209850114510ac61588e1889cf07542de85b7033a013470e84af8c1a062c302894f130a08b40df83a113f502de21e803b01d602dc02680491b6102de1e1843d007603ac1e482bd00de06840cf84e90056075405b807700aa19cc36984ae856306846fe82b109ce09da274c07700aa002421e803b01d601bc1e483c30342011c0328061057a1354a3f84af04fe08a405484ab0a5a00d403687bf0f7a22340688445245613a429a861723f20814714452d9bda386472e8e490cce490a274c0352456185c32582051c49135633992de895f12bc36e8e571b4a00d498d44af8342383472e803304ee01b412687bf015222349c742b19bfa38640199471271101de002806f0076002402a83c9078600dc00f84d5244a0ac4075806100ee0af4070924725ee51fc2968a9d1532362a158c03b00de001401b84d5244a011c00e801f001201543288d99005e01b43de80d10562017c70d889b1cd61a4c33784e885630f241e18db901c20504735880505864c5a03bc03b00de001401b84d5244a011c00f805507920f0c075806500c20af4070882700da1efc11480771b2236346c582b11b2901de1e383c306da06742af8e191bce36c421a84af00ee240453893b11579157e32e855f1bda18746d6465d9c9236d430ec4af1d35157e1e183c706f20d0c158836d1b6e12bc55e44d5808e007c73280eb00ca018426a44e98d7e0d2431e4005801200ec00284ad00f300cc01a81a1104e380c26588a8800b013c01d8009034201e400284ad099612c406b80a9049a09fc03687bd2452310413b8db720563972256c44d0363067432e400580f2002402a86510d2619bc0d886bf0d8212ac265824d04fe001400484cb0cde1a4c369828f095a082c33044ad809e01b413b87bd1c3203440764005809e0014701806d0f7e1ef444680d12456185c91c84df0da636bc14782bb01da37f20d8c0550cde00243498079009e00ec32883c9078606840d8806d0f7e1ef444691db01a21b4c14780ed0c3a0af492284e90152087425584cb095a4e249158daf000a185c99644ad80121944349866f095a113472b87cb247219a46e344e9809e002401d807909d201b43e0882500de0934168841301ca067425a85190abd1986027806d0f7e476c2268009244609dc30b8e570f9648e230ec009007613a402a80d705764f9430e824d04fe37f49118e290c9a1dac712461d8ca21a4c33781b1095a067c1e181a1015212ac70c93891bfa07540fc802b2256157a274c1a101461af405044ad803e49420d8c66f0d2618e431d81b086931a4c0d84079806e002402a80790282017402f866f0d26013c03687bd24520344369828f01da379c45788ac828319bc34983c9078648743378693243200da03cc04f00da1ef491480d1006e) (q (ReplayFast.packedGroup 6 0x39ce1fc90f89ce31cfc9564e6f8dfe14c417d48699cde21a465b4e6f87120dfc6724e6d85ee0dba735c2eb062939a61698209080e4622733c2f90795399631c802905f51c4e01080130145041e38985d1020e4f52731c37d062539861ff89e69cbf0f6c4024e4f875e0ba47274e27821a389a72ec1eb013e0a1a72dc40322ed395e1f289e68fab50c43ea4d9f87120e2c5b4470f8816367a215c3ff072a10aa383c7070e1e187a72ac10d0e220c5a155c7030555377636684f490d30e0c656430b88123772180c30b060221a413047e187ae1f8215bc20904da0b041e282b69ca70bd41e34e4b85660b9a6f8c3cb05730ae46f847e18fb61f8410b88111c95394682f87fb20b5393e1b781fb0549392e1d782ff04c1392605592cb224a02ba722c0ff02121eb2721c84911b61d8a3fdc6570ff538fe17a83ca8557077418a42a785560eac1534e3b8caa0a1a56bc10d15ad38e62ec810d280138d631087249c6704ac9568d209c5703d417d47df8fbe20b41894e298ca61c92713d199062d389604883ca9c4717649ea4e21873a1812450c6cf1141099e1e88266866b0cd402183329c3f14ac2e240a58032003c0524e1d804a005c0504e1b87d61c7c2f1877e9c3304748d84e118bc2135c2df85509b6736cc7084e139c2616642c98d369c272e2c2c78b749b6735946d94e119aca3392098c455093104b6098812d180d383e319862b0e81383629491b09c17195c36048c9907a2322704d4390f2217f433f8740856f1e0415b4e0583b2075c15f4e03a50a1d8a700c5fd0f2d37fe82d8ff904be3d4a6fed28504d10ade15b836e9bf714a46fcc5e10a9137de31586c082b7056c0aa802a9beb17848ef4df3801e03326f8c07f234d355e2c98d569bdf1ccc88347cb83f61f2a6f6c8cf24b536460328168904b0bbc41247ab822e36420fec1ff03fa1eaa6f5c05d02c5379e33a91c09bcb1b342ce4de38e8222a26efc403226d36de6db82609bbb17fc0af81ba9bb70bbc3794dd9880644a26ebc60122dd23ce33788f29bab14c42b84dd3847e0b4c1424db783ba36da42ec14f10b937461e283230509364e96580ab0c0219dc6c94dcf87d21c7435c87789b9b11ac78d4dc985de0db26e3c3911abd370622b93cc9b7b06dc02e91369b771c8c1994db9878a0a0a6dbc0fd06611bae34386ea9b6b14cc2e2432186420f2a6d9c38516d109de0fa82769b630b7c8954daf85be10c26d6c403225536562078d949b5710348b14da9825606da6d3d453171d357e30084111abd369630080ab259606dc89b86cb0e5e04ac05691529b470f543b24d9f8e7e1e5a6b4c2ef08120f2c3008d689b3702b40fd82c09b33046c19b4d978da247da6cac6d10d9e26ea6c9d16f025136460f783369b1f1c7c2a74d8d815a0a8a6c5c6870dd9361e0a884570ae936160ed89bc9b07090c1e54d8182923e8a6bec6ab0472098a6bdc411015a4b226bbc2e9042d35ce0cf82f122c52a660638a989ae307cc08b83369adf20f446d4d6da26e01ec463485590ee21526b5c601228d35a689b807f118d359e39183369acb0e341c18b5a9ac70fd41fb8bb69ac31a4c1424d5f9182017c9644c518c424bba624c3cb04861b4a620c38317a5080e0688202934f0f141dd83c9134d30365c7813d16292e561e283bb06652a66062802a951306dc8b88168825f2d6c67e812f17a528ce1798700945322d442949cd8d56313a4dec2f1005526ee1f49163229a0bcc31e486d8e7a21b2125c4a3094a092a4d3d14d26320f2a4d1c3f707e62f4a4c4c3f51311264e0f4822e93130fcc6394985881e46ca484c6250c421d02480c3cb229a090c31e431d87d20c72469c0631181231e0db913700ba033245ec02102d122de05792ca915f0a7c8b148ad80fe092a455d2cb015e02aa18ec285063a0f2a454c60108221e5a450c6d10c7921b639c863c90bf090c9c348278d9e4e1a412c40907952016354941e8fa307c411a47cf847e449a3e5c6cb05491f1642588128f5f07a411a47a587c24dea26ec4d509b9093e1eb824e8eeb100c19446f38816509a36cc0c114dd19a627f94568cc70fa49e7466181b24caa32ec03d267d0d5e07a83568c97014c96944b18eb61bca076c2d30961016e02d80ec8c3b0b6ca1a460587ce50ba2b0c48325a9157e20191848a5b0f548b044e98e924302192c19d114103c632c80f081230c9404840eb887a03aa273c3e727a511860338460889310143d484490f25137630080ab2596451c33b874089ab100ca0244b1881e1b441069188895f17ec30744ad87d6046c38f8334878f082493b43558f4202aa1a9c3c1076e0b8414242b1896a10441584349859a2312194c2e3085d09b6203826c861f127c2e785ae8613052c204836c856344dc25a429f878a0ee40f4828485330afc161807b278509de1f49323066506c61ea925a82831af421940f1808209fc0fc40c986aa0ea41a940b7807e49c2048c0f1276501e62cc85970b1234ea037c19f03421eba036c6571e95016602e80d2805b06fc68a4005800a01bc6bd806d00120f0c02c83c900f20af46b9802d1afa13546c74079800a00b46be806d0ac201bc6bd8d7908f610f403c406f800a00b46be846f095901b6002802d1afa01bc6b9402d80b200142b0800907920f0c26580b701220af416180c91afe05046bd843d01d6) (ReplayFast.packedGroup 6 0x247c004936522de176c0148055271a4b344749373037a23f44718405265a08ac0cd4055a6aa18d431386bf123e00248b785db002e00940519365121a241402a92cd11d24dcc0de88fd11c60e841684055a6aa007c01280cb019a02ac15d8f5111de023c02a8ea69ea3189c31c935b0e564bfa02ac6350c5e10f47b38f611ea200d402a9334a71b007c01280cb0cc202aa8cdc2d5233522e643b88b8a60b3734507d355141e522c47f4a0f887a283c248c5190921283e9f89355142e12d40ce86350c5e189c31c916f262e176c2ee8a0d0156283c3918a090d7e14049b286a926094e2e3ce9424a7134d549c449a58d521aac4d253898a26145c47f490d941e1464486538785d638e29bec40327710b469b28430835f095c16881aea6e706fc474535f84b200ea13ac92504e9208e333935e85a3208c16842b788160ada9aac43d26e64d549bdc477091a120c86253798bfa17129bbc46908ea3c3a9b9c6270c5e119421e937708d24dca9bbc6270c5e119421e8f0b08ea1a34787537589023c729b9c4810d1a3c729b7c62f0c7205346f1536b881a44da9b2c43f0882181c9b0c6090b894d562328dcd8c5e189c3464485890a37329a8c5d927f232ea9a7c8b50dc94d3628c8492a6970b840f48286a68f10fc746858d12194b961f08804a2df17e48b7523b8c86121491d92e4a68b1884a3552f78e3e4bda99ec3df0d56172c3b346498cae1dac93e45798c924cf2275c57909d51eee3dd860e81c70274071523ba4764cd248fc91f0d5224126e2d2771b8a2982924d21914c2072456952318c8612149724b55a4622d541c18b5ea3e747cc9244641805e1904a4344e5890a13929a1d20f14f206fc5695169a48245a499fc1bd03922f8299ec25924454cb6090842d024d4cae35686ab15d54c9e337867b045d4a6694c8550a46f101c91b53238bf6100c0db4c4987d2458c624531ba6364c8c792456b8ad64db2991c48321994c6e23484771e31223e4478562a49319b49245319861a4352762c17b1d894c5e82886d2a6231774307530f9dda11a477745bf8b7e16d42a45305a20a14fc86852ffa5fe446a8cec03d26fe467422552ff8a7e439a97ec3e70ef144d62ed9134a5f7518c98286bea5f30f9c3cf842ea5ef0bbc1c993c4a5df0b7c1f29320a5d3103430092cd036e050c54c52e786f6106296dc67308b54b563589386a5a71adc38d877e9b1f046c6c752a187a64a828e7c3fb239d394e1cc8e528f570e7c3d54827848e209a968c5db095d1dd61f287749c0b0f2400286a1077a0a2214cc033000501467028298801b0144006493987aa24e2967c3e927a13df602e8f7c9ccf067c73349258382072c49242778ca609da964c1cb160d25c63018970a5430f749505247839a491a91cc1f324714b1600c800f01510bc608882f092e315e40e68970a57b092434f52bb8b7e16d42a652b787d61dfa958c3bf076e0cca953c0f302414a6e0ea929aa4ab0f8c92a52a580fe0f2a950c3e1187d20960ce8824a537076414252978d420012178c53105e14a2e12c82571ed149de0e081cb149549d62c1858d180137461f48dd0a4e30faca2a877e899f1794267524583aa491292fc5951a1149762ca8d3ca4af026c01552538c5218dc36342f185e24d528efc1c1039a477a928c5cb0b922baa925c8a9082240540db490187d22402923c1c112d949160eb822c9c2f073470b524387d24c9a920c1c1039a072c584523d88161ce47365239822e0112919c597246548de4368796a467160c2c68b88a44b0bbc987521d832a0c9c0cc5219839a072c52a52158b06163468f5211829a15c2907c1cd273126f68a689bd0795480e31686210e4536ee0ea81db1b7547fe2cb858d162147f60f48a049b7718ec3148dbaa3f70fcc1a751dd8b2e47728fccb9d0b1e2e8a8f7cd75042d477e2c18bdea3bb16345b248bd803222f28eac01b001e049a8e7c5f3027a06b26c5c50b1b150ca620283e50651470e0318570a36b2e9c0de8b28a367178c900877aa34f0bac711c70d1c453a6e3818e9a9ccb0bac76c412f94ae0f2a096c12d025d1be673286f8a34b1b4c3d451958ca24642872c40521c9015602a87bca107196c3924e79a10639e466e50838e1a420a3fcc7f92445464e1ca839b05f5059602e8164a2f719640fc4c0d9d2e0f2a096c12d1819454e1af83a29d2f0d948a94d9f9b3e3a5c65b4df3802237ca8bbd16f246545ce54c80aea2cf0e8430251618bfa50e28a9c0f5220d45061cf911783de08b2883c6fd05f5424e1ec85d3212536be1d08dae9ca7051472950f9a2be2312872c39b280d1f86467889c86031f8418081a6a183018c8df508b8bfe4ab2841c70b19a9390e1eb8253061a0bfc72147638d561d8a74bc4131d2d411e1e78316a0570774189502798ce0dec6394fa387aa1d9a7a9d3371d413d2e77984751ddd3b6611c83d70f911d8e38687629d430f6c3b44e9d874210c274dc0fd062d3a668978763060f203c3e4830704c527364e68d490d5a317a4e6c6a9139905061f681409d2f367c1c68b4e8df31be44504e9387da0f2a184c20907320c22747c3ed0f413a362f084d69d170a0c34986590d7d3a1635986b910d9364e208819d229a364c3be4e838042006c0664e818f3649a273fc37d06a1364e3598d929cf714ac3a04e798e22356a73ac6a1050d)))) (q (q (ReplayFast.packedGroup 6 0x5c54c4997802e36524c7c017137525c600b89a690db005c4364051802e01424acc0172911112600b84489297005ca2e4945802e46da49fc01728a924ee00b9412926f005c7be4929802e4982492c0172401168600b85a08253005c094463d802e18f2015c0170055244e025817d00d123fe8e9862b0951238e1fa881d10a610623e6d15b15911ea63d486ab0d5230823d4ccc90d5a30aa384c6510d811b0e00f91b48c7334e49df8cc28c6b14a42a4462f802e0a24142807b2399189e2028e008c2b0f141dd8330805300a44cf81bf174d140e00b809524ad13ae00b8659291101be00b806f006d015600b923d114100b670b802d17e900a60e081cd1735007e0e081cb1601005e014801700aa007c27544c7847e0b5c161448b8bc61e8221ec5ff1ecd09d62fc878e8053015413a8028868317f42b74275802e07340e58936802f10f400b83e506820b8c202861508521e6c13a92cd13fe375ca45849301ae131c114828684eb005c1a082e307ca101421483a1091609d2264c601087d131e31a8627098e1afa1a0c48b005213241a0438f871e4792264c48b0052007c26444cd88020b548c442d187ca2a1200bc48b0052005c1688340887f1e6c3d443418396238a168c017091600a426681cb125225141a08017091600a449282d1002e122c4a58028868300a40e585cd09f6140c44e86ab11ae21d49aa87090a2a505449f42d18bc627fa012c3570795007e16888a90c0224ea00bc01f002e122c01489c30991007e00f84cd002e387424586350c4e10fc360851f1d1a122c01484c909aa244a00fc3e71509005e1d082e5099a122c01482d10c4e005c47f801f08022a149f183bb03f20afc16193ef046a08240618683002e189c0fc86350d8213ec31786390d1a1c9428a89a5033603f401289b11336265c175837f1c4500964c7933d11ae0d0445a86ed04ae40bc3a9900e803f13343178627003e1f34012401f87420b943178627003e005c11a823303f24cc48e0402585ca007c00b802513aa1b0a47fc3a105ca13343178627003e005c01283e7150a4c8472d91c104661a3428a86c291d3233c6bb83ca8d8702a4a4c44cd9bde1332281c1cb12b113369aa84cd13fe12d2266d3551342140c361848b00520b442d884cd0bca28344b88a170a0e12d4355910308063d8436689b68d8710fc26888e909a5140e24580291bde140c6e686350c4e1b0c5048def05a210f4877910321a243fc23588ff05ca4202504cdef26aa28226e6cdef1b9928264d086ad1411420636d9080a28b097c12b908094370b94073448b85a212fa238c47109163c2a284c70b1edd140e2818a1b0a122832281c4ff0a062822509c3e314253d9e061936a9ec3030c89b4a238f363fba474c6350c4e23a4361498f8382263a4d2c9a513621ab45114f51a3260f2a6f8c79b028125c631a8627087e387426884d311d3179436042d180aa00a431a862f0c4e10f400b80251bae0b44474892512e237c424983e507c6145405481f90da60b6c1d080dd057608b26f8c6350c5e2a1436948e985a2015401484c9838223a2168c055005237c46eb92cd05a227fc6f784c9098e4d1a168c6350c5e0b426f8cdd700aa18d43178def0da6292428f4def887a124a6ebd355096a015438489d511fd292606192cc947f0f54402447988f23c3251bc44f09dd24ee8a3893a93ff06746eb494b8b2e16344a549e18d9613d24e1c4110c0200944634953881618040db92cb06be10c248cc40507951bde280849f0ded00a648c802913fd24664e189531232275631a862f0c0210449669147036e030c369936e9387104c27549ad8d9a421a4a9c1c912a5225e1c184188aa30bec6f84441810e0c5e28093a0805318bc31a89ad06f23d844e18f5113aa0f6444b802908820e841ca895313c20bac1fc8317105220b441988d51bde45f451f8a490f3617f48d240298052005c909444188821c0c38687111492154451b49ada28a26b4524879b086126b67a886270c721d7c39289d50e1a3d844e186351ece100c8a2842907ca26b436082cb0d5642428a2c2e512313d9e48c82e512323d444ea83d9112e176444188d90f6e069c0438f61003e0094a4c4f619ea227541ec88970c6a189c00b86391ec21e6c3928a490e1a45f42ec88d90f6e069c48c82dd1ece40744d681f90d821aac8488257205d3d867b084311ecf0e8413a92cd018624627b0c2dd12311e9611c82cb0f493d4648c8ea785ca154a44bc89712a6040c48c89d512a609d40e489ff1b5b0b946d64a13871e4c7a507c6d3115124ee3178639123f1d04486c4112809241640286a911ae21d425c45518bc61542477c70b1115225e44b84eb120a03f4313863911de0bf40868a370e4a153a477c9d5073a066a445c3d51115225e48288ef112d241607e8905146e243408689d4921b0e7c44b48ef81fa189c31c88ef146e45142a748ef887a110447785ff2421241622088fd8bc6152a477c57d147d1c2649d81cb14250b4606186d280ab0b4402a43638b7a183a168ca0f0c5e189c21e934d0d19015602a879911de4c142898055141e177c31a88fd078616f41de82d10efa0d8c3c9870905a602ba47ec5df22dd23be9f2805485a3007c00b9263006d0156507862f0c4e10f496e8a0f0c5e189c9c480550197146434640558c6a189c35f8017141e) (q (ReplayFast.packedGroup 6 0x23d4486898b0bb20fdc1f8840b081e25a44b082cd0706222c381870b099e3a344be43f791ea24346e581bf131618dc3188629003a0fdc44b84fb0a32145c4bc91d30d1a12d435f8975093e1a1c354935108d243da44bc98b0c6e18c4314863b03b64a4494985b70bba25f439189010d7e25d438589651f821aa40868fca87ef262c1e984130c6e18a40ec81db12b61b04167889d0d56236c004885707960fbc1fb8153139d0fde1fb889712d123d647a81bf124e36ec2fc86370c521b044a386310c764e743a089d111ee23ac48787330d5601d247ac1bf0bf223d44a3c981128e1c9c2be897c91eb249c6dd86310c762664208939d25820fa43a0812b13a223dc487926111ea1ccc56e8d6f1145251e0df8dcb13021464497c5850969249e6dd8921133207244a38389125e0fa44938417082a4b3446f80ad018624ac4a088d184721b34468889c928f07244a68921082217e431b8631003a009c50792cd11be05a406189d1125625041af857d128e4c5c16686cd20ba03643934921839206fc4904f4d858e0a0a7a2c9951f750d8e2db83629b9706fc4724dbb8c6218ec0e481bf12aa262c48d939d0e82274251cd297253525663668f708cc30e444ac43338cc2184a198c5d907a607640ed81d507d20ccc198870301fa1d9444588d9058e1edc9548282941f07240df89210bf606da4ebc6370046176c29494172525274631b863120a2283a4e7c1d703b607541c98dc9076e0cc408d8dba9397072449349c7839a27424a7d211039a253a4d9c3f307ea0fdc4d789b2820f0bac0834999833a26621fbc3f707e625a24d7c1d703b210347a94999882245324cac9952426251a4cac1050206273a4c8c8f9059e23aa1c0c381138e27641c389308ec31d844c882cf13691d8616582cd13391b1e35587608b8708e49174037880a00da267c70d12c900e628c8726806f00e400a8023003a07640ed83e7079600dc05485b7000a1a843bf92ab0b8618c4a4291430a2a133a284c38b02063eea03bc07704be096c80340779e9e09647ac40398a1200e44ca843107c618a400a80270c76075403b92590e4a1b1c8c9917313323ea412c8fb09333266412c81811dbd26660c08efc8d8f075484b90350d8e3f4a4cac039085d1b1e12c916e807314240ec81db0d8e0f2c3638429033a005400e802700ee0e5492c803902c6372c8ad476994721c348a84509800a453428486c788464912284c07707c626bc0138015023e10c41bc83cd003a0e547a6850913321b1c4aa9173126217643b482eb119e2354419882d15ae251c5d88169129a4c8c7b089208d8f18dc31486c1020618a431d8725002a008c7e58fad24c24b5412b8f448a1318a431d8725004e005408f8637003a008c47a89d7132a24bc0de896526463a140b486c70152272c89a808f0a12273a7a6c027002a047c31b862903aa008c92981bd1f4a259447a89951d0a1b1c05489cb011e3d32929c1d50c5218ec392917320693e96314863b0e4a07540818fa71f4a498496a92529ea7030c15e49af88620de41f183cd0c5218ec39283951ea626bc31b86290d82446a7a9c9d1129e498c52289dd020617641758f52935f072c8b94999935e45bc4cc85d905d61c347a94f4581523d1296ac1bd0396498c742870d13153d76807905b04ae3d7203bc1d703aa01da955c015003a008c0508036a4e307640ed83e525364a5c1e5526393a21c34522526192361c3447a52578d7a0fb494d523788060f9c8a65235a48e4aaa909c10d125d48460e581c913f53ade0c1818b031a3ada759c183031605ec759520191ae236c408885704ce0eac20c51cd839228028dbc9c91cbe27a27e0c015004e176c0934fbf94921b4c0554d858d9a361275dc3f307ea26ca75cceb91d763f1423f8fbe9d7711b42398fc09d733aec75c84671d7946ce2fa91b28c17144c30551b5837e23e28d9c49f272d0e061c0837d06f624ca1c0c92f070227228d2c5130c25464e4ca870d135d45ce497870d12a945be4ca8103124d456e35589549473275c3888a38a2a31c2c4e74e7f85d639fa85cc50127913ece0f5822c9f3b1c7c9ab4ec98ce64c1a4acc20923c906163a68745217105f69958a870d522a420bac5070a1a2de20b9c1731d923f8c0c28f9c82e705cc75e817d1f6505ce0ba81731e050b0e16189590579420628093509f2f4ddc7854f7d8032003c0514f61827a0dfc39983fb22a106d600c800f03693a3608d91349d0b17ec4ff44f7889e13da70ec24725a906ce20680c3036537be16488c4836b17ec4cf80bf0369375e32988309b9b100416c912a9b2b04a43c94d85816a3e5a00bc0bb002d14c629881570ae513ae39d87370c79131e11f84c705ae0af489684eb050536062fc879d080a1e4a3c7c5fd0f1d35de3cc83eb0ef534e62fc85df0f2604a43ca4cc38a32184a10cc033009a0864103427d84e609f41e5466d8cda4c0491a9334984300d423f804d29012a6603d803f002d04a633b877d0d2604a250bc23f23120edc142402f809200bc0344a0d882245c2504c5f71fb127fe2ee85170c2127560a2814f0a050d6634a807d0951005e00b83589387005c91b49bd802e4ba2480c017120126ee00b9270936f005c6c249b1802e45ca4d3c0171379269600b91b29343005c742415b802e056a4cfc0171b01228600b88a09337) (ReplayFast.packedGroup 6 0x71e00a81c7004600dc0eb81d503b60c269de892083b7008c30092c3228e24c44e8835f2489071e0118037038e076c4ec83fb12da292447c41db80460fcc4d988f6838f3aec46f4015802a008c1f8892a802b0c240118897049a0fc43188629002a009c31d81db14020fdc3b48921038e24cc48a819d0bf626d40db83f913b22744480872506be0e0408f870d0a111da601181d703aa4ef4126830907ee008c44b89d907f20fec4da896d20a224521fbc02313f624c41fb924507f20e644ec43098046225c2098331246a24c40e6830884bf0fac394402391d60b9447586370c6218a400e80231bc627b412f896d0ed2280417082db133a1b0436989b501a61aac6c24769a7e248d412fcde313da23ac31b863103aa266496687691492036406a86d3136a1b344f489fb0a0e000c7b582e1133a097c3d08773220527a66f188eb0ed21e645008637149227b44da86cd259a035406c80ad058e18a4170899d0d821674280928713d138263558e3e9bc7378c9f883309bc7382491a88eb0c6e18c431d92c3149224340a586d31bc538fe28385cb210d38264758931066237863cc87691241246e1f4922492330e241ea852d242e0ea499b48eb9232076447c842111d5076605081d89233028448a8de1084a23ae050891b0c6e18a416f86c111d61aac00489189bc337841f1911c9bc3028448d86370c520b7c36088eb0d5618a431d872524c2446a6e5c389111536ee2068e929b5707b46e94da5928a46f24dbc1f3136d0d9e1b38361079536563398d9380ca46b26bec08701b9359e95782329a731dac0364c2d80ce219a30cc2bb0c312b5e03e84c32045278605689e08fff00d424187fe9513004c007816894730b849c04a0f833e24ec70244c7880e08fc15e821307da131c49d819f1c7d131e1f68407047e38148f384c6939717f44e54a0da28a3d5a4eec6011419273e0ce8daa890b11dc9bb447d88fa12124e5c1531ce125e616589789137013444d45318bfe14c21c7c3ff071d271e1f592f6937f179496949718ca649f2262c3c112e10d66262835890bf1ad442f499587f23692183c3d7060d0c0612f8e4283fb0f7418041d383a607f24c8cdbd1511262e1d48e4e8df3076c37c4981881e38223b1c3d70ec525f61f08ad692f30f7c6be49758c02492a13bc65104ed25a61f68d9292c317f48fb8e1d09d5256e2fe84eb0f25253e2fe88f587ce1014478c79b1b2a10fa472c7a12019005e960801725991d863cc8d3885270fb435e93b480e70b1c3b0889700e5076619888e4838f248449889af12b501ce1498761058e076403981c711ea23c20e3c999038d076616386370c52075c0ec83b707ca0fa418282bd122a26bc4a7923505021afc28b80e6922b256c48a81cd11f1256e19888f8929f075414383810c5218ec04e89af01ae48d41988a0113d227b439286a90a021c348824305936a073419889be85271d840eb81d5058e253c4ad8961059a225c0398a01079a0fa43ac85d9070225a41438087013a27a48db86a9119e236482990330f6e0a4414981a7060a085a4b4c8970c6e18a435f89650ed248d24b2c5dd27e9225e1f68a39112d25864a7896092b7253c4ad8961859a23e20e3c1c7236a0cc44b6495b929e256c4909235058e258494d80730d42001444b4961858e07540eb83cd07da0fa41988381140245f42fc88d5248a20b41bc8399045e276406582eb0e4e2b5c4f8495b858e253c14786370c6218a40eb863b033a225c03983b7079a0fa41c086d312b60cc42fd8a0113da06dc39287590d9a45f438689d120aa233c1488293248a085c1af82eb13b1256e163819d112e01cc4a78e8e912f07640ed88971d252556201892a929f0f94163894da5361a84002891983b2076c48c4761858e00dc3b082c7006e26744a681bf12b5032e3188629019525361638037135e2642039c6370c5207640ea828300e64a6a4a3c51924cd2506318862903ae07544a348979282225c20887992469251e2fd822f01961832490c921185925062088897014218c431481d703aa48d41178cc30d1924c64a792111265225e3cd8896925749c401b489787ce028420293e88ed318dc3188fbe81431da444b88f91b9626641f683eb01421e64472c1cd1229028600a802301424b3447c80270156392c7ad81a3039a3ec448a92d1024d1da63b488e527e2070448a492786f60bac823490f85a60a0a47ac40105aa49c2184c1db07e60fd44ee8309137d225e00a8023058e225c4c892570145237e4ec83f91369225e0ec81d5058e225c4c883ed0505225e0ec81d507ce0a0c01b4769833a48da0e3c8e5122a071c47c4635816a1b342808f8e87030e044e443f7933a26d447c924705ae26ba1c0c9c706630fdc47a863506620e042fb81c91242237c0ce89d6870318a400a80270c7607540908d6686630cc431a83f711ea104c3148015004e18ec392811f07de243c89a83810ed226546f0914d08122482198c3f711ea104c19888970702514c490489787ee0fa44cc89208663225c31a83f711ea243c19883f107e607244908a0f02be24c2487c629002a009c31d8725023e44d43b48f44912f0fdc20991cd12a918d61fb88f5082618c4314863b03b60724490895511be0674a29843d074624c449592cd08220fcc4808761015a250446889ca899f176c31a43f7837e))) (q (ReplayFast.packedGroup 6 0x4812094c7810251134628a85bf09a1269694a891500c2020418480cc9293165c4a440178822005a4bdc5ed12f526862c1858d146125262c68948933f12e41bc838307120e344ef89d31bb625424cec1d92115266e45282c921f1266621b84390bda13c24bbc0bf017600aa4bac3970c0925ce1b492c292ab02fc9cf494d8bc61fca45cc6010fe9222609592c2897312e445c8889129a163c508494d8afa12e2481c4fb0c2512e625c88891206279445c858513ed240e48189118bb64e2a481c0a114761e742fc860f0c26177427d8955143923ee28b9266917322e425c888911f627944f5850b27e2255450148fb91722224050879d1762184c27d88fb12aa281c2c78a1c91f728ec2c78a1491c3177c3cf860e917317dc2ee860f0c1a145c25c879d11f512e647084b9120623844a684b9037e25dc9669051015a28644dc843708721a1c28286cd224622e427948e18bf225342ee85850c1a145c4708911121a06fc47348e1929a1664470496d91e61a324b0d2cd100225d24a7c5172525253644484b9140e12d42fd87bb8bba1eec306494183ae152a490c09d0d7a4d2a48ec571120f19f419d44b9837e12ac44484b91242253225cc4ab129e25044838955097224724a7d05127e2253a4adc50109dd253e0e485d7087610dc21c894f259a255405689c512ae28bc1fa82cd0d9a24342798a4110fa17c442083b31ee1253e444850b129d255621a8439123d253e2808a0a929b4fc44c6494587860ef431b492d8d9616e2495c6a12695248621a843912e625dc285891e92170b341ea88ed8a0224b2444c5f911da14644958921086a10ec21c93e50e4e242c4c6897f0ba206c438588d511ae24dc444887512ee151435481a30979242e2fc84111b7a242c476893d8a32513a496c6cd1199242e96680ad11da17e47b385190e4e4f9448689371256242c21b8439128a06c42c988cf125a24f44a1887b0d9a14042794945886a10e450e8a250d524202485c1c912ad23b64a6890b0a2613ec49584350872241c48184b9123a0f542ea8944897310d421b84390bbe1e644b480ab11da1b2c04786ad097221c443d8d7b09e5253649088e6929708ac24d49458d524fea15dc2bb06ed24fe17783930de5242e49088e70bf61c9c48585930afa23844868910925724ac49f89311296247421a8439128a13ec289891f1205252e28c8945a4d624aa49fc92b1242239c28c926a925723ec28c892b27ca280a495c8fb0a3224844b785fb0e4e27cc2e98435087624fc49a870b249a2354444854501fa06542be892a927f23ec28c892112de17ec393859313e524c63cf84af8bbe12ba495c14d13ed131e16b84c692434fc4490460b8bba182a490c931037e24842fc8936924324ac28c89210c2617e43ce872713e60f8449f49218a322484309492b928a24ac4a0c9070a02240a495c941125627aa4a2c5f5120d25063ac8435087610e42ea884510e24fb249fc759087610e42e8893b908a37b249bc5dd237524ce39f8574926306fc501879d0c26146448e492b8bb21d6421d8439108e1ed4483843708724f7427749258f3a2ec2490c5f50f3a27ba48fc6a926a124562ff93cc8c630cc431848f9880e50fa47bc383070a0dfc5a148f5a5162832478c2d304d923ae2fd815b036d1fd620283e70bca1fd246fc40f05ae4622450d34f11ad225e44b8103021a2dc244bcb45020a32fa00ac0151b49131e00a84c690db005450747f5802a23c23f9c01511e91f6e00a894e8ed300544ad4761802a258200bc015002d18f600a8a98836b00540da463b802a2752275c01509d504a600a81288c6f00543b0462f802a18ba281c0150a05015600a80548c6300544e14629802a26f22d0c0151375142600a89b0889300548bb43f7802a26921c0c0151341056e00a815a86d300544cf4331802a2282184c01513350c1600a886c83b7005422441d9802a252a0ebc0151289075600a893e839f005449d41c7802a24da065c0151249028600a85a080e7005431e402b802a00aa02bc05725b100de1b4877a804f2b2c0df8a7080471e8484a401d8a2a039a00ac023038e005444b8037003a009c91a8023112e00dc05088f8804f008c44b803711f249141cc89d9073e272417581d503ae08bc1bc85df0196039494880ad13ea1fac4a0896c803b008c44b803711f237844984015838e005400e88f8802b071c01181d70c76075400a801d140225b491a8921061208b4117839f13b20de471480cb1392039417580ad0fd627d42678e3913e10076011803707ca253200ac02312aa071c0ce8015003a009c0ec85fb00e624cc0ed92c302d2275c2c989f080e7180c500875907c2008c4d789b5035218a40eb863b03aa05bc922939d073e073c1bc822f13b2272439287f30fea032c175870d23b61f040738087060a0cc410b823900e50cc62ec83e10fb620a446781a7062a3a840848578860b008c0eb81d51df2401c81c8033009a01a20ecc02312620286922839f073202820e3c0150046104c0ec81c70662073491a8931148a26bc922839f0bb20c14931837911160b2403941c783b2104c0e381db0613008c0eb81d50611071e01181d90826075c0ea81c7246a08bc06593e4838f0764209899907d602863008411004626bc31b86310c76491436983a3123e1e5a00ac023002a00dc0e380a11229) (q (ReplayFast.packedGroup 6 0x40c53b870d0abe4c8c6de91e906be242454491e1232207e493f80771f9522063fd905e90832bec4208843839a2b42420d18f15fa101457d81cb14be44a455981c114ee35ac561837f05d6388c41ec0fd0fe70e840cd47c59c0e19a23dcc0a115a11eae1f686368f1b19dc0578c4905de383a3b2c545154218048a38ac30b5e2bf41c183d50692213c429912f116a201457387bb15de17a63438505224516be3009147082236f4966819d0142177c31b879915a2409496585450cee383c48480cd010211222a2c54515fa073425c4545a59a18a42f485450e061c343d58ab28a8b0f4c3009147158618a42a2876511aa20b42d7819a8bd34b0c300914715860e0c1e980c723c217a457a925b11aa20b41cf8ab305d625f22f4c601228e2b0c1c185e90e06153a2f4c6010ebe451c56183f30a8a1d9444588cf11aa0b1c419882d073e2b0c1f98413258604ac55982eb11460c541a6872f03ba07ec965822f0f42176c2a5854f0a5638a22d7c0fd022e249c55945458bb22bf42e684b9a7e22bea21dc5e10a064a8a21ac67d086910e618f8072885b17f421644378bfa14a42f187770efa1c6c216c3b7077a1da4a2f879481b710dc06d81c112f612e406d81c1039a10dc4b7840511ce072c49185cd087610e442385af1086204446c842d131a0f848be8add24b6259c381897f073a4f8c8948d9912c60b8c0ee897912b910b625c80db0382073421b896f080a239c0e589230f360f9c2169371085e09544b3896305c625ac1ec82eb12ba0fe411c88488973036c0e081cd086e25bc47381cb12461d64511898c886f036c0e581cd0b9a10ec21c8601259a02b421b8935128617b425c887d10821d644ab894d129110de06d81cd121a10dc2c189f6886f243496680ad0c02036c2e6843b087210dc51385ed097221f44208759148225344d044b981b6141c4cc44378b06036a21ad1ad08c6076e030929481b712e40ed8a3501b615f451e41db897217a452385e301b628f451585f103b627f41f387f30f361804904898713a610d44ef8255037a254221ac43b086e1ccc09e919f1ec1076e25c8a2b0bd2291c21a854513be12e406d8a3d0e66076c0df89870c021ee43c6884c8f730f4c25c83491382223c89b478d8972036c51e85f1087610dc44088890ac5151625c81c912a235ac4dd44bd8a2a126a21ac4b907120e0c1c689d313be271c4a841db897210444dd417388161ce43cb40db897217a452380db02e61e6c4fe81db115226ea219c08f22b90c7e2978a3283b712e42f48a4702e61e6c4fe81bf130e1e244e141738972036c2fe8793080a27f496589ba81b712e439f89df01b6076c4e985e9148e17f40b98a35129a27f44da84bc83b7036c2b485fd097217a452381db063e28d42f18e1b28c626d427589870d2a06742e241db897217a452383eb0e6e1cec2fe83d307ba27f44d587db080a1e6c2db8dcf03b624043bc8dd105c6245a18fc4b90bd2291c1f580db0ada1cec21a843309d6075418f87790f361512219c0db097217f42f48a4708661ee225ec987029a26f2219c88501b612e42f48a47086e10e436587810d2610cc5158a1f0a02164c27789510bea12f221ac4b90bd2291c1f580db02561cfc4ef872f107a10d43e2878d0f0204a4367869b0b6e27041e5891707f20ba41a88383070a27f47f789508f8b036c25c85fd0bd2291c3dcc43f0a8b27f40e48951037e12f60a68986886b20f442b84b90bd2291c1f580db0ada04ac39f89df0e761cbc27581d5063e1de43c0879b13fa267c1f98349019250dc4e0891703f6237c4d5431f886a10dc32890cb0e9e431206dc4b90e7e277c39b873b0bd2291c21a843913a228d42e989d50f02036c275817313a60fac6e781d5025226ac3bc85e507ba1a8450f808f122e12f443c881522ba27144e0937113f905ce2e983d905d61c441bf810d0f72151206dc781097228d42e985e9148e188c34980db0e524bf44e440db8972245c36789c114561a6c349878d0bd2291c21a843907d604a43bc84330b6e287c1e585010122036c4d583dd011e1ab425b87c522b9036e191831f09720a2c6e880db02e6064c4a849d5897217f42f48a47087e27224e2c4b91389274625c85e9148e17f44a689c993fa271696189bb837e261a4dac4b90bfa17a4523894d1369223e06189168bd312e42f489fd137610444478a3d138750144dec1c912a1223e25c8a2b111e26ee25c8987097217a44dac1bf13f926ce36683fd285117a625c89b3147a17a42c48950911f17c4444888e8bd312e44d98a3d136a277c4dd85e90be6451c4c349bb872e223c4dcc12b0331223e2ec843908761d6442288cf07c2223c3a28764936b12e439989b5130e17cc09e888e936b12e49618a2b025617c4447c5d90eb210ec21b8439111d26ce25c89b31455151621a843b021a15124d9c5fd080a12e44d98951037a261c48b8dbd1ece514c96189c113be055c1c283f90bb212e44da934113a526d696680bb005602b425c843708721b344da88cf10f613cc27d8501143e140c07382c705c623444d549b587c2176425c925b15ba1d9c44e8a350e061a844d5811d05c607cc92149b3880a17643ac84b9087610e426a89870bea245c42288cf110650ac4e949b182060e2c8b641bb8bfe07640dd49af8a5246c424981190226115c0158503094a) (ReplayFast.packedGroup 6 0x30ce35486ad17512e5635486ad18652d16172912a9253165c2ca8b3283ef073c4b18289050e090c49481f700e50bde17b8962943b28742b7469d8d3a0f2a1dac5970b2a16345b843298f360ca21a3c34707692a3621780d926f926c62808a8c89a31784268432d87b226c2190c32d06411c1620387048b530fa42d44b418232153a475c40911d50d861b090c091e308fc4784661880e19824cac4111329234616588d086031d641804afd87a2480222fc48308bd2bee04f8a868edf07343b785070a1a343a57ac6a91f4525a61208243095117be2f685ef17b51de69728b3e86474b2c39b873b015610440ce83ed13aa25a44b18779058a178c34d813f1b060c8c1454a8d8d9a2a324eac09901262752577c10519652b9e1708764951b1ab45464ad183b206da561c3d11bdd2ace386870b16951dbe0e6876e93370f544cd48cd87be0b2c4664aa1839e45d254cc1cf05111dbe3b7945324811dbe0e5876e951b0b2c374476fa4322d845b1876f151a2dac92085ed093e172405592cd25861b2c05680bb09ea076443e912f110622945a18b1d23ba04740f9809900892a3692085fd033a02ac96592cd2586264c2b485c50bc647723b7c6030f421dbc9204a7784720b2c7b8476f8bfa067420892cd0176477429485e30b8a12a4a2d85bf0d3a1dbc7124a5f87062cba523c3f307ea31d2522c4a7257927ce4f99378948319cc2b74a3d85be0f947304a35946a1b4a51dc035247528d61218d60858b02bc1624a33874208ca518c7710d66202a517c711180924ce0a9893291fb14a447e4a2b8ca238ea003c5b1000d26d696f89b48e1f17f438746158c2a45d2513c241010926d64da86d2944b090c0654a1f91e6270250ed26d0ae128567ff8a1494330a2432c86be942b27043398232938308cc4e0822c8aef15dc1164a1189061972507c1ed045d28362fe88c11ffe470a505c02100263a0c0dd4a078cae186a501d3950add28062d885bb09ad27f631093148b8317044f949fba0fe27ec87f86db220527ee36b86df2201186e30d828693ef07a45ca91748cb30a2432c828293eb479c35a49f39cde0f2a4f8cbcd1d4127be24684811e1927b62f18f9c93d717f435986b9132e13ac8fb49e985de0e441b749e587e60fd454a49df8cfa19c424c478f89d61e3a4e8c78113a11c863908df893b314a42b780652559275e1f983f518d927560ec92c293a717942d049d190be13aa4e4c0fd1c1927161988760938714a448ed2cd029a17fc48e928e9383195434649bd847e36ea32fc65f14ba040c55849bb8a0e143457149b584860a22038c23f00e126ae2f690b893431884312862305f648324cfc99700a1264e34c898d810212a247bc99311ee26324ccc0af0f29264e47b899282c305840ac802a93270e341c48b40931b2d4c1c58ca8930f4a0c65c870b196525fe57284ff15d925f62d9935c836329d453681b114f525ee2c6859714b91ad635d86b500e5243e11f890e88f343b423e8479218525be0f5828692d70e7c16981e919bd08ee0a8823a911305440ca473185ea3a4a250c3c11b7a24a2184c5ff081a44dc0db815706110c962c68bdc853b0fec0d6423da4da418204fc09f0c064d0c8d48dc48477051c01541c594b207145384109a87a00aa083c22f05060a1c32884a081ff0df4083409f8bfe03fc2068325280a44dc0db80c502ae076430192490396296c16a83e5047e373431781eb14a21a841418087013e2964334887511ae45f48c78a6281ff514c2ff888909aa0f949be840305be36f40db912b085204ac0ab837905be0f940e58a5114a6293c8c78a6305d6388c07f81090eb20fe41ec917d119e235c4198217116a0d441a68237047608f414e82910e6218bc0e986a10d0a1b9a444c90d24311eb69198d57171d1c1610483991cd9187e3cc8140895f1e6425745279112187a258c58d18a9078635381e104c9040608087ad0c3e1c1429387310961259e366928092c71ae4359807292bb1b3485c49578c4a47aa4a8c5dd0c0e17124a4c3e505be396a4a1c5dd271524d642b892387060d2248bc70d0e16334a3dcc3f50f710d3e0e9834e9207227445fd285117d240646a82eb28611c1e35486ab1899036e06d87069113036c72241d381b6074a3d6c0db0f59187e06d861e8f4f036c3d3442b872a10ac1dc83c6908719444b64307a25e1d64183922c8f730fcc63847658f5e371c4c945af8bda2e0a2a2c3df1c1112e624e84f480ef12e43b2854514be16bc57d8077108515163b281cb03921ee457d40779206072c52f84b9259a1d9403b884115a215141734841882206741f384c90f36137415c92b325951d9625c884115a21d944218841920612e44208ad1039a1d9657d8765111123be2e888ee911f1c346e54841951a2bf44478a8d15fa12e403b8afb259a210421289011ad62b0c5428aa1015a01dc16383f911a22bba480cafb0396297a420c4b915fa2a341ef86ab00ee0b1c05586cb1c7e2bba25cc8410972070453b484194ee2104480890385be01da480ca7710822bf45468a7703822bec447c4bf0f3a1b2c03b82c71206232a420c1bf15a101de447807715a221040df876514ed239e44e915f286d223e03b8ad11113072452f407790821e7421883a1108249bc1f18ab30f3a10c49db8a8d01422bf425f8d810cee10142fc8a5f037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127c28085f5062e4fdc42280870a462c3428c84b51606362c22186cb0d9a0b1c5b28b31000a176c4c291f70b8a02f425485bf25f6188c9ad927c961b1c9c29b8b6495eb10fc58685f907aa201446b88b510ea23543d986a90baa06fc587890b062e2bd4043823f05ae039c28c84b50d0e2c0c6c586cb082e47dc39791750eae1c345824b038a161a1c3724af5837e2c0a4d8c0f515ea2c6452a8a5913620f5440288d710ea1aa42ea8cdf062e296a58cc0f515ea41444d88b1916c22c745988b7f20a22cc49668cb316c52c6607a8af513622c645909051166a0fd49668b79164702b44684b1981ea2bd44d880f520a2303c58c890b1645303e07a905107aa201446b88750d5217546078b371bb7023c18b4c0f87aa201446b88110d52023ca2349b193624fc453149b19362303a6dbc383286d26c64d893f116d5369e2f8849f0a0225624d8d05127e22cac59f82cf07ea2e1c36689b11162359689d8d57a59a02b49404a37946e4572580c0a901bd2bd66b28d5715ea2c74047875f18da175444e8ddb11ad2bd66ab875f18da175457a88d710ea06fc580808f062e2c3a6b2cb61161b06fc5864d57887e03d2607d3f117012dfe16682cb163928de6078ac28c6f0fac31b443fa7e22dac0df8b16804b10fc01244fd8be2127c27e8a3695a317fc568484b9b6e069a07aca6101ea212c5bf8b8506522e4c20285d50d520b8c1f2842906f239848958b5b169e397c38688d727d621d40d183169097298442580f505ba2dfc59486ad231e2e4c2ea808f170a0c5c43a88d71139212e5948b3d16fe1ab42eb83dd011e4574409884b1aad32ce05685011bc92b9e28085f5196503d69248ded24922da459e82cd1bc62dfc07a8b9307aa23b45c240f596d245a459e8b850d9a140496680ad082218046de92c3033a0f4c1f683f5059a35943748ae70d422d3c17083890692213489d82a9046e3a4c07a862e9acb22c445d887b10ae25741a485f11b4e35926f1d2491bc637b652491689bc72cf45948b7f1bc62c545b483f5059e08e49668b85015a1b3489e89b09bc706a48b44dcf8baa4f5a3c6c41101564b2c0ce8dcf132e0c8c3c64ae7967a4f9c3418ae69bc30b5c896426d85b609b26edc875062e2d8a6e8c3ed0d72194c3bf40eb85ae21b400782d7047e0f0c43680eb27c1372e86784831e4d36ee1f68dba9b8f0cec0724dbb8d7236aa398c23f080e1cc26d2c50114b536669bd8f969b0b2d940868b429af72d641c18b6294bf297c5984d618be225726abc3171709337e0478a4c90ab21544ae4b5f94922c52248c49116bd1f2e5c79051167510f61f4843c86ef102c3cb87cb06ed334e426913b25012bee1c88dc893ef10440ce899f87da267a155c28505561dfa4cfc2ef133d246e17089f6917b231c120891b1179009630084111b7a4b0c966819d07ce132430282b9004927ae8ec88a88cd30bbc205866893cf0bbc38f89bb067122de1aa87a1116d26ee08e811502b625dc94a499f9b0619a61c8866303aa1cf410891e48b93073c43682f500e1133620589e6881b103460c443d83d2243a206c8a51949041e0e5840d020e172421e8a588867178ca318436881b13340e5866914b6041c4cf92190bfe103489b82b30866298a4cfc09f149910ce21988a485671324159918e8fb71a2c24b42479326091c2544669899a17fc7b38106899b49040e081cb149607040e581070c0613344cf8b16899b07040e584cd16021ab499e808f11ae21d43348596899b041c3ed81c10396041c58782dd162e1aa465d88d710ea19a404384cc935b023c334499f87ce1e6c88c8dc4899b40741f2823f0cb2466c30d86bf04361a4c26647db8f360712123c247057d1dbe05e80c10055071620785fd28721b3c3b487930e6e1b441f689631b5505d61f6840f05ae08fc6b981750b6e001470286a10132449c3bf805103ea1c5c1984175881e0b5c11f89eb26b6449c04c81f5133d041e3b78175020e071404f843f15362bec3ed8aeb07be05f416589bb135a2b8a53bc70d13c526ae36682cb0a89041e0ba876f0b92514c9be80ad17de041c0e58b3516ae2de45c0890596421f161fc88d08b93072c0e08b0c82eb1dbc0ba809f0c06371421f85c88ef3072c52745c9813e072c52685c914c510fe20285fd036e055c9be819d07ce1e6c302843f0f260ae439b8f508b9317241ef86af0ece235c43a808f0cd2296a0bac1750ede24145f7810703962cfc59b8779163210ce35487c482eb1dbc5f7876f120a514c9be80ad020e072c0ba843316ba2e1c53b8b2a88671aa44d583df267a235c408843293572c8c4d592e4997f143453bc3f90bda127c3668a7693571b344d588ce820f4df420285fd036e055c4bb94531b7a23041f282e313aa07ac0834905920a2c1e0e59226920b1dbc5f781cb0ede101465f81c1160e2c5c1fc875907c2143497288cf11aa20b4172912b160a0bac1bf870d062a38e47118217034608e448285950cb932fe2e484050c061c3c36581c1162e0f8428686a9210e23341638e570d85279e1f282e313cd32ce165823907fa127c36694229953070458247c5811e1f1263ac42307952fbe172918e868f0d1c15647db8b8e1f6c9284b0b8a0e2fba4d5c87b1355165e2cb8b0e940f16542cb8b0a8d3b1a7425449f783d2073c9a58a0713ed31b635486ad1655) (q (ReplayFast.packedGroup 6 0x8fc47041f7881e0b5c11f83ed098e0304436873123ce07dc10a86d111bd03d604880f512761d9463381bf0c2a2eda3b2c93b07a60fb40df8855121a1d945e3485590aa1d9430ac601259a4b0c2088dbd0176050c4b581cf0c291d961668bd317fa0e0c366876490ab333c5e3886919b24b341a485f1015a215249dc93b18e606fc5db8601121a4b3496184111b7a328c05d812b02860da40e78733114620d441588b3193e075c0f5804492770bf443481bf059a0f4c1f68985109e214c41588b5127617f44868bd317fa0bac45985010d9a4f9c1708c030dd21a0c2f186a10efe1c0c493831501fa0774444822f06a6230249dc2e11276180496692c30822357c6de80bb02860da40e78fb303d60644022493b87a62614426883310f62f4c5fe8c07093e140436685f10e6613bc2ad88a281eb02446b5893b132a0b340df8bc70726102c07a493b812224ec4cac1bf176d24ee0df82e107320b341c4906307a6261442988b517fa1b349f3905d0d061e0483048b3821a24ea3b2c2e103d20e7c8fe905d0cf628d21d5c5f504cf02d44ae40f585c2267c07a8e4684cb02444ca876504ca292401442658bae023c16786ad0a02127c25d8879102a099c1d5826503ba21cc45988570d5a0b3ca1b86ed06f21a0c16d823493770b6c06e4935871250da3b2c9bb0c0224349669147015a02ec1e987651836316c61885f112ba24d4442476587a6175c96680ad08222434300819d093e023c16786ad062e21c443c887510f620548ae826719460ecc2f88765108e42e464f85230d96178c2e288a9224a12a24ddc02913630f4c2eb808f0d5a0c5c0df8879176e20548ae4995936229244ca49b181222654300914718a6326467a8989011e1ab4a23880f109e36da4cac1bf17f926161c483488f4f1e9ca4d496b8222045c015493b8e22249a489c2d7047e103c2f8873323f607ec46f89e10579241616b823f10d235cc470c96b154103d617080f4886714a4219461585c21852334c4eb063d18560f4839f0c2918ce3d387bf12250b160478c3c81eb19a41778243259d024607a8091058a18cc52c48bb8bee2382319c0a10f3a298c35492690d8a029c66f8f7289fb193c99944918bbe1e7c308433381fa4aa2162c491012203d416286330abe02b4a29905106662de459a8b5717024d9c4824333a6ce18cc36286330abe02ec2fb84031b7a12fc3ce833309f918ce20185f707ce177c3cf8a8d0c210b169b386331642028425f84051b021e743628b810e6e2ec43558b7b0e16446c364872307c6188c88c82c48c670284362863305ba13f6636879d24de2ec41f186c911761b246368b87171a13f45a885010a321c448824633814218cc63686c5097e36043ce80af1762188c41882e524de0f8c45dcab3223518ce5c38b2b162e2b9c59f443f811e10fa248c09101ea4d9c04880f50a5a124227ec4fd16ed14b682884bf1b021e7433b93690e820b944a944fd970e2cac5c68b510a0231b47484491812203d42488b21014212fc3ce8b810d961aac44e88d7116a184c27d85190dca1a1c5b6449189221d7c3628d810f3a49ac28c8c6d096a4db487d8f4108da439a248c0a1097e17e45c88b2b170e1b2c63685d7011e0c5c438887b09fa2ddc2be85190e4e2e3221fc8a50baa1bda184c525127506e61fa888e812303d44d8843f01222d8452c9051166a2de436683f5059a17ec0ce92cd2586104405680bf01761eac5c085d9111e2d1c1f481b916ae0e0c445870306121c2c0ec8b7b023a44d2184c3e916fa2a240b489a701ee15f44b485c50bb62dea0dcc3f5059a17644478b4707a6209411b82a9103220748978853249a2b741a48b7b0e060de44dd940c8123024452a809101ea26c421f85d720a22cc49668411015a1eac5b18b6b093e140436686a907c21d9c46788d710f622d427986e516061134341849082bb46140dc924f078205740ab8a9883e72314426913b10662652048c0f5136214b421f92cd08221eac5318a5b1b4a07cc52e85db0bf60674184807728a614a4267945b0b8a02444b4808109520f2c319862307d21c92184c3d5100a233c43d86a9259a02b424f85d50be213c42ab893883e71aa42ea83d5100a235c43a8317010e236c42b88d5105a233c48587590e1622ec03b94530346293c5298927047e0c241f9838314a210641f481f31e99246e1c1888a9177127c3b247cb932622a23b2c5f1288914b607a89b1087e414420887ab259a4b0c02e876507aa1754354880511aa235c46d87b310ea22d442b852d1176140448593f71666110c3438d8b16062ce420b86cb11521cbc3ab85850e06133c3e548bb81ea26c421f85fb0a321c9c3b283d5100a236c42b88d710ea1aa42ea92cd20a210443d592c300ba14b448583171672021c385857d0f96514c5978a5f07e6222c16380e68a5b0f5459b82cd07ea0d2429683791af62d240aa83e912351d9682884110f562cfc5c383d30d9a14043b28b770d0e448c45888bb10f6215c27e834917220e0ca298b5c8ecb140482884110f562cfc36682cd259a0f4c05685fb08ca1464393898527ce1ba434186a105c227ec84487650f021b2484249858a02127c36682cd116222ec89d887b10ae0a9c4ae84f3069217c41c191f2887f487c2fc8af5161210fc5b086a90baa1d7c3ac8cbb119e235c43a88b516c6) (ReplayFast.packedGroup 6 0x2d7c52482cf178e0e2415b49979312265c651857d193d265e16789671aa215f46a64173a6d205ca4cac4fb0a2a448c3438bea9277021c43f86a109a521fe37486e70a0a1a0c24d8bea8ec31b346ab471794de132c4dd431f8ec21ac435b89c509d61c5c18f47618bca4adc41389d30e3a1b443b0471b8e3637e21b9c153078d08561cc837283ab02d436691cf17ca4a02094c71702520cc48f28e1d042a07521e3c399078d0ade16d8399056e418a2d0c5a103251e0e10482db247a08cc11686550662387418288f8878f0f1c1dc820905b6510c119822d0caa04a239cc5f30bea3542094c5e502523874182406b88ca01aa33fc0871375198642586608b43102c2f2811b02220e4c6e493850cfe1ce4094884b0a661df42d0878309464482439c389169d212e35886b706091f7e34385050dd91dfe1e88a368ecb04a43c946fd996209044b542f3877e0b0e1e282f3058516a685d810d0fbd131e426884f042e1f7440782e9109511060eb8194874f02ec4b5819286e3243c47042ab87aa0dec183944881eb03d468a809105562fd41b883d3121e324416683f5121a4b349618d6b1a8a02b40958d4119e21b341c1915686e3313c16783d114924b346b58c91015a35044c48cf105f308e436682a9103a214c49142ab81ea06a4016421b873e131c08885a883eb024c11d8198838b07ac09341758fca069a07ac0f51a360714048821b03ea05d411f8ce505c234a435485d51976235c43a8317010e068c8ba8cb710d2469a0bacd2903ea339468d8c8111c205d417c8be1073e17d465b826592ba471c72f41f59a3635ac42a839917c232042fa82f907fa0e9c4ae41c5812203d40e2821a80a30fb411f8285225a103c6b981f500a21b4436789970b6e16820e2c1c51a3614041328ce507da0b84155823f081e374c8968dbb03d2021c65b886905d60b1469085e30efe1c5419888df27de08744fd42ab85c2071468d8501093e099467283ed19021b340ba8379073e32dc1ec82eb0dfa0db4692890d0e762f842fa80b509ea21f441582f71a42178c3bf8a2505550be605680b5259a2f820e2c6a11a36140424f826519ca175c1f682e1000a0be41bc839f196e0bac1b886fd190208fc524840f00e203b45f089630dfe11040e28d2488830bac7b087eb106a02b4439844113751bf617583f90d9a0db469285fd121a2f842fa80b509ea21f4442882b0fe20bdc71981ac86db1ccc1b643718d721acc1f6872f09d634941b6837119010db62f883f90d9a4eec5f092cd258602b409584f510fe0d4217cc6a105c2001435c86b31a36140424f826519ca0fb41b68175047e2924207807101da0ba44b1898f05f21bfc43486fd038b17f40e291f70ee21d9499289f28dfb2f846728d250e6604f43f58fe5015a36840b641759a36140424f8c8102ea0fe43668be10bea02d427a83a7910a1fc41c0c9b903590db635082e1000a1ae435983ed09d634941b6837180e203b437e896286db17c464081750d9a2f8405a84f50fda473a17bc3d91ca90b161ec90930e22389a132c5d707da102c6b581f717c232041fe8d1b0d9a17d405a90b910fa22143ee87f1104206b4095826519022f8468d80b507fa0b841cc819301fa0b1404381a7074e0f641568cb703f62bea162c28901ba0f141208a2106d90996205838107320dcc1b8821105ed086e10d8d1b187a34a41ef85d50d5a1d9c46b8875058a0c5a10dc21b14922f841328c3d0d5a0b142eb83dd1a3617d418b887110f21f9c41987e5034e03f416d93c719ca0fec65b886905d63d848498d251a42178c29481950a9a04ac38d8715035a0d341988d9a84cb30f43568d1b058a175c1ee831710f2205420782db0412519c1cc822d03ba19541348055046e0afa10dcc3d190208e4165826519ca0fe410d8be1121a4b3469280ad1b4e346a10dcc3d04363202132cc3d190235ac5f0821b95ce346a07ac09101ea086c13286a912762924489493b8d522384489c1bf1815243e0d980c3028605240e789ba920b0dec735485585c22152470c7a10e610996132840f149208fc1708855120a06fc5e98c0b17fa175c97288d710ea0c5c04381a322ea469c5e3485581da0e6410494671cd22704345805484cb06fc132417585c24b349618d6b1abe02fc05d814302e909963d08731176e0b3460585d507aa09944c48c4127f909966b582648b8303f49f54417882e425210dc0f50b82086a20bc4172179201628093f68b8329243d089cd0d8a00a416782db2129086e07a89cd0d8a086c0484265976e302c4858bfc84371e8474a81bf0b82086c132839f217a3104398c6010822392210dc98905fa21a410d8c1b11ce329a2e0c1bf1ad600a44d88bfc84cb337461488691336319a10dc3cf059a2314427912f100a317c7328d0081eb03d413241759f6600aa07ac09101ea07dc524840f120a06fc3988c07149205d45e381f707da08fc20785c1038a17f45e9885503d61d9404380930476238460192ad03321e0410d88de91c322cc8cc90928ecb0b5c1f688e08e63103c3988765178d1cc65fe8501093e0f4c2eb81f717a60b5c11f83ed05d615f460185e30e6220a443882ab0d420c5c04381a320560a0a155c3ed055523868968e05146202f44dd485585ae0fb44878dd301261a840028a308ecb35cc263473190f620cc48944c785ae))) (q (ReplayFast.packedGroup 6 0x4cc094816f01ea32041fe8c3d059624fc2d087391a3604ac05a8be712cd04ce0b48a4901622f840b48cb7187a04a40b780f507ba27e42078d1b03b2339443483fb05d6077c36582531a4a17f40f087971a421cbc086871105ee0b14414882b0116022441988c306a21d5c09c81330db6092a129c2eb0bea04f43998f610fd615f441a883b015a13b469087dd1122158c2c285230b3e342c8d883330215077e0588cb703b233941758be107f605a4094816f01ea21a468d85f5187a0f740ef82c704a634940f08d2105ee0b14414808704a221ec4dd80e7042e02b427d85ad09e9094e17587eb015a0ddc07241df816232dc0ec8ce505d62f841fd8169025205bc07a88691a3617d461e83dd13f2077c05687eb1a4a0784690810d0e220bdc1628829011602243f381ad027204cc125c16f05b61e9c8f78eb51df2094c6838ed283bf02c465b81d919ca0bac0b4812902de03d443485e503be34940f08d210cfe0b120efcce517c205bc07a8555027a1ccc0ef85851a161454a2780650925077e0b780f505b626ec53787171fba37a47ef8ad7104e1b44484878b089107660b481df025105a60588c3d025232040b482cb196e24346b592cd2586346c6928ce5015a04ac43483f905d6259c399918b103505a60588c8117c20ff461e8239059632dc09483dd02d233941758d1b0bea075436680b51a4a4a0496385fd1032207c2d6882b0fde21dc27c81ad089a04ac0cc93cd06f20bdc6904169825205a40e9c153229d05a60588c8117c20ff461e82cb025234942f98d1b0d9a02d4940881f0fde06b4095914e82530cd40ce80b116d230f4300841114924b349618dbd190202b405d8d1b05961b340e9824b19ca0fe49408819101e05a40ec834d1a2a026c09485931a410d361ee942c82d30fac0568c81187a34940b48a890be203dc4d38373115a0ae468a869709461794890424b81620cd40e98d1b259a02b45248c81187a092ca298d151a4a17c41b941d39492320468d86cd187a08e416583dd258604ac96680ad16d232dc081836719ca0fe41be82eb25024b1c40c881b0b4616ac3ad875d0fba20ac41b87a3034e0cb4189834d0116022432681d286cf29246408d1b0d9a30f416592cd017602b420886011b7a4b0ca29815b1a4a17c41b98d1501360f1c269884b25961a843b98366878f34941bbc5150b0a342a1b3c0bb02b6026c65b8b690716040c208819d06ee0ae43c083cb06ce0d5c1e384d301b2416a1e3d3130ed60f1c7de8fb50e863eea1e3c04304610dde454884b22a642da1b9c3dd0d5a023c4ae91a122b90d3e16593ac866b02c499f8b688253386c6fa84c10251092e2f284110c020fac0ce882504964b0c0b985c502be05542998e1b137e1ac44258073115219ec4f442f990824b3215bc2e51cc10a9628a84d283c314a438d89c50e2a37ea0efc16f01ea0e643c141378a2a0382058c0b114920a92058c0b103be04dc15284110c0202c46188c1b059a0fd41e9890d259a4b0c6de8c5b18a602b405d812b0d9a1ccc15b8c2912d607848aa42b798b61ccc1bd88a3106e21441a442a5816207fe2098028826f02c409b81df83922ca209bc4131ad600a2094c5e50e3e047494c40b1839202c2085c51501bd02ce28284f6816306fc20980f50162292458a80b313463104a1b884f1056042c18f81df180d042e5248bd30bca2f1c4598c03021614a470680fd124e1c0c2a4410b980e16145f585150db2513a059c1bf0162292420980f5162a042c1b980b2821717941c9810b0cc24ada085c3eb081e1c7409441018a2a513a059c0b1149206fc6038b15082603d42f2857d180602cc05e80c1078e075c31d81450056011435b882709ae38442dd87150cb618c2059c1bf056e02c620980f5059e0f4c05892cd015a02cc4c4810b121a0402085c10b25864b3405d84110c0236f44c4812b015a04dc4b581e1286e213489d8d8f132d07861bc819a826f2624167841310d250dc426913b106604dc4b38ca318e645e463341379aa233d48bc8cce8217262496680ad059e040659e8b8505f22d6a059d2cd017602b49618601033a179416794531ad6056c59e8b8507ea259c40e885308320de443983eb05de07bc412833513ce092c46e40b1837e104c07a82cf07a62c544c18bb707ea08e409b834f17a607841f589ed18822ff460189230d9a174c426884f10a644ec3ee88b512ce0a944ca80ad016602c40ff839f01be021c3bf84c7034e1a8c35383b1021604020f0c1bf07a60b3c58a8bb7047204dc1a78bd3082603d45e382eb04720fd44c182cf1246213442788532276085c3ee880f116a168c3ad875d17fa1b344ca896712760a9405980b1034e07840ff8526869f17f41fa81530e7e24fc4e58bc718060e244c2884d109e44ec415837705d20bda09bc1bf162a301c09b81df9b1e266a09bc1bf0e0a2edc0df8bd3178e0bac1bd8c0704720fd420980f507a650dc42682170eb61d745fe82cf07ea2f1c1bd9437109a44ec4b380b10d9a214c45a884f101e20cc17582390e662654451887f026e24ec353826103be0d3a382c1bf180e2c5438289c7133715f460145a187260fac2d04705837e2f1c5db83f5126a06fc5db83f5162a104c07a82cf109a214c89d88b517fa259c05689950732037c31d81988d6f1adc425870505b60e6419888f8856f) (q (ReplayFast.packedGroup 6 0x151430080250fea168417183e505ea072c2c68b4b1cc20ab217ac09d05c64b3405d86010822514c5688d5f1cba07ac35d80e7045e14544b642ad8bc24b0c3008411055a26442cf84a305ea168e3168e348b4300942a286010fea072c2d08b488a1f308c65e82cb267a1aac287868722d516865a889ab1635167e30084110bc24aec4c84545804a07340e58b428a6300940e685450a62252455445318a8a00940e68aa914fe0be42988ab68ac71bfc17d4545804a121a298c9ab155d121e0e58a50804b00942988486886b10d497888a88a630e7c20892cd017618046de852792d6066a250d2cd0c02104445682b9224a22a2243c025074f243408ec58300ed009620881cd004a2d1408e848708222d141d3411d88222d1408e84878396160c5b3411d839610445a2810716c62dfc243811d23b90e9e301810712421e841d34025a4321804208819d004a027c2504025804a072c53184f9949a26ac52d448796d6121c58e44f78b06497a08ec5ff033a047470d84c11be913b69b489931b690e9e04e92cb015619dc39b86b52695052ea268393029625541d341398a2a02fc09c44d78bd616ba08ec601033a37d425284a30a521c84275899d13b214c408e843a89a3090490544c7809618ca250c8bd2585121e366854485ff0f5c1fe82fe866b067420880ab25964b3419a92c2869f17643ac83d7011e0d3c45288cf11b2085c3db8bd688930ff49ec43eb898a0afa1e3c5e112810e1e31d80fb0a050d3e357808f1bfa229207ac2e501e90c0e1fe88d083fb4b7c310919081eb0b8418181fd01ea30f41a780ad0186036406a80b11a360b1c6948c810d9a16742828d0b0d56227446b88b50dce1a0c26984951b120d521a7d2cd06070b8416d81fd058e2f8464083fd187a02c46948cb70d5608e418183db0eb23a62181c8190606346a180c301240907f6170834f149207f4614834f18ce0fd40588cdd259a2c8c667434f83fa0c1e0df8bc683fb0e241708307149202c40fe8c5f060e0f3c1638ca707ea2314426913b0ec23552183c0b103fa244a181c0b512cd0c0625184d31c1613420fec2e103fa29240fe82c706020dec1c38303165235ac6184303882a0e1c1e782ff060d0c06058830118360fd48e5888e86030f3c18183f5118a0c04427430391ce07241818988860f409c181cd6b167907f616382e105b607f217fc2390d561d6417f43018d5608e418341fd9ac60f3c01483c70d5606fc0fe42ff86060bfc180834e83fb1d645db82390bb207f41808302878f358c47343038eb2463418183c68613174418443c79c06098a1c0c307109d0dde1dc92b886db004c007816c86cf0364966433987de0f2a19ac2b9181903d617280f486670ccc4f78dca866711ec24384891e1d0ca602e91e300b103d617080f4827f4da4628872a81eb02c44e680f5027e1e840c58f408647062c79941e1802239320ecc2e10d8904fe17086c5016302c40ec8df10162076404e86bd269602c40ec88a7013a1af40f082870cb60a4c12183230c0210441f68de1027e05bc19480cb11e6397425092c302aa0e8c6af82328653514439489b50dea22a200bc11d002d0a1606a92cc83b3076414280b10f1a0ca2142c0b1027e05bc0ec832913ee104430082e103d20fb496692c31b7a0ccc9a5829f050a18f40e7896906721db44ee4333a59a02ec30082e103d21acc35c876b0ee212a44c8866909d6258c99388a886530c8c19480b0864704fc18fc16f22d10bde2db85bd0eca257a156ca890e59077e007811e83b302c419481d9027e292499f41d983b2077c6408d15027e02c4672816f267e067465b810305d60df41f692cd258610443008d1b0176127c280836d1a4a27541918157055a178c29481e10b8a28c499442ad9902346c36683a3196e048c6908fb90e224da44d087291f75094e4b485c483b304fc0ec81df17c2514c2c48d2483bf072409f41d9837a04fa0a7c14f028a073a09fc1df03b202c404e86bd02821e6c5b4934b01620fb435e809d1bc205043cd8c81027e33941fc8d1b0d9a229c3818869196e0bdc1ec82eb17c24eec2fa80b51a4a17f40f08293050e08dc1e0824303ba196c73587d509d620a42d687970fce44ec43d84f50da606b415482ad0dc623cc1a58e86827f02c41f686bd013a37840a0879b114e04fc69281e105260a1c121865b060a15f469080cb073208447fa41e185c202c20efc0b1065203d20ecc1df03c2076412982f7a59a4b0c0a189770c0202c42088dbd0d7a04e406c8e5c85eb1b4c4f5425387a602c420983ed0d7a02746f08b85167a36cc129834883bf07840ec80b107da027435e8de107a606fc5e98bfd176e077c49141e183c2076405886bd013a104c6b581f7167a0f4c17a83492696367a17ac0b11ad607dc59e86bd170a094e42988b50bd22dd4125c51526b104fe387893f139604fa0f0c1d901621af404e81f7037e2edc5fe81e126962f1a0f0c3d3130a077e42988b5132a4d6209fd451027e1b4a0ecc41301e905a6962894081f70bd408980fa8273140c269413387361812094c51501c902c65f78139026604a40b780f501620c7c0b44139826602c40948139121a05a6692857d1b1e348209cc0b117c204e46728c3d190204cc09483f9073e0b2c68d85f5016a259c40f87ef070104e609480b1027235ac5f041398162) (ReplayFast.packedGroup 6 0x1dbc0b6945914de17f43c08313a3ae3f620c2c145080a0b941d084290c3a16f40638fef0292151418986ab0336046408981d71a0e1dbc8bd94590f02061403a431383ba3fbc20282e5074210a4a08861d0f3617341eb8bd506fe0bac0cd8bff01fa046408981d706261dbc04a882f13762fdc43a8087069d1db611a822d0ed719d48e0867f80c60662020c2e507ce26fc0fc8011001e0104a4c4149828a16f406385450cfe2f24355933d11ae21d42e687150b2a160c25a8bc50ec205246ed8bbe8cff288c38a45bd8382031c33f85bc8ecb1aac5fb4729838229ea38ac1c114d11986330819a8cff0704394871507ae051406386570b1a301433f88d5105a1c341d081992832054c5e747298382031c93a4715818e15142c681c1178506ce08681b28caf459c0a2463181de05b22c5c6570e49143e3f1893482d30fcc97341458382031c3018029039a1cac0b48be3267a1aac46b8875028a26b470b4169839a031c2f781c10e56151421d920f0c0600a42e68169015a051470b808f0d5a0dcc18b8baf10f202f406087e50a1e075c3b54145818e07042c5920e81f7051407d458b8b161ca20b4c0c7241e070406381cd0a8a2eec1ec85cd17361c540b48baf0eca385c047834d0c62204c38b87b7034e03f43b5c8fd23bd1d9606387150b17477c2ca8761096905a606381cd0b9a2e6c38a858b1c2e1ab40478169062e1caa0b4ce170d5a21d446b933d0e2e0b6c4dd85e3000a477c294937900fa05a23b0c515135d10360d0840c8ebb1454706849308ae075a2c5c0c70b161d822bbc57705811c560e080c70e51162e28a8a6e8a1f424c39c443b839a07045dd42f983821c520a4c1c11781031e06382f90a1d031e06384110c020be40a4819d0a8a10ec966814d139614a42b88a0b1be6422c03089a5220e03349bc807f0bc60ce221dc2f90239031e21d814905f24b3406280c703ae23f408e443b8a8a0fbc30187a1066910362f085c5094a0f1a17cc583259a02b45248d6b029215ec17c8c7119e630bc2f689ab039a0dcc67f8ce3117233ba17cc1490b064b34056857b08760be42c58765039a1d7468942f9949205242bd85830876173460c8c8f192e023c35681cd062e31fc43a82f911ae103221dca49004a05242c192c3259a02ec1b484110c0236f40eb857b0286140c02281dd06fe10ec17c859f07b24974386890127951d960e68c3a8877073427b85150875162e96680bb082218046de81d70fe515eea2580bf0176075c258c14d03290d3e356831682930d3c2588a8b0292029c30181cd15ca25fc567808f05f2147c362817d1ed112c6486834f0af601da1a7c149149235ac4868025096207342c5858319ee315468f8c9d07f20be411c834f1ab1162e2c18d4289634b340568a49004a24346b58149039a15ec2c5876505f21dac9ed84b08ed7317467f808f05d60dfc1624765987631fc3aecd190bda0dca2c5cd6b1a2633bc17c82eb1a8e0dfc71c414982920e9a2c0c90d0a8715f403b41498b1613540a482f90b1a160c6ac8c551356352a0d9c37f280505260a484d5080618046de81b3193a16040808c84836704042a141498366030c16e81490286140c06e455191524da42a8458b839a243490a45458a8a162c90c82fd0b1618ec2a286031bd9162e3ae858b05fa292401247618b2a12d23aec54503821d6e8a587288e7307345ee472b839a2f6a394c1cd06491c761b692c5239202a238bc1cd17c51c560e68bde8e23045c0cd458b8a8a0bf42c58545241e1af6966839f0d79151617e8dcd0b061512383c2fd0c0a1e6c1ce863b26e249da136c2db073e0bbc1048e5310ba450401580bd048a09b2382c70718b912c62c184b08d7b031406385268cb3089c10e86bc8587103c6b983e905ae02741618e0500e10b0e1f4823f05ae027404a86b105121964161802a8b77041c2c185ba812b091405e84a5012a021236dc51501ca039c06085028da3145490242c381820b0a313c6d10e76189a36cc6a9062d12166cc937b090a4dd235ec2c1057a19bc262450d8a1a296235dc0e50996037235bc6011bbd1ac616b823f07d24712357c06508691a8e2948e188c77009431d92408cff4cf45d145ab838216ea2a2c67f0b560ab401281c100ee072c5898545174a388460489ab17f519fe0e085ab055a0094753867e8d2f1ec499e467f813e04cc33dca7b14ca26ac53946698336145400e80e50cc318f40cc464d83962c5a31dcea724ed18ce4d58b0e8c6308e416588bf267917ae0e58b7c8bcb3ffc50e45bd8b1a2e8a2ddc1cb162516be2868b0a8b5700940e681c12482452c19245a1813a0a1a0fac09903e9162e012920e855b0ab401281c11755150e2bd858b190d0ab601282ad1d4e150a2a2c2e325390ab601281c1039a2eba012c2ad0a8a073401285a118c213542c18c648b4336b4486858318fd15160e68025055a2a5c287c4d502390ab601281cd055a143c0e58b2c8a1f36b40e58b30855b1de4012c1cd004a0ab428785450e621e6c4a492cd015a35ac48685ab0b4233246578cbf185516ae48685831999151648685448a630b2c4b3450f855a14c44868025039a15144a48601121a4b0c0a1859f0fea143c2c18cda8a1f143c2d0c9ab0b06309a2cfc601082236f42818515143515162c18cb4855b009415681070396160c5a642ad8a62)))) (q (q (ReplayFast.packedGroup 6 0xf6427f85af0e1a0dfc4f840fb880a03ea00fc07100820b748c7854500e201045248037003e027e0e58ca8803f01c40208a49006e007c0e5804100e2292401b810109fe4cf446c87b705ba172c1eb8595096a145407380870b0616ac0e081a7212627245884071820e027c02082f707ca06740388601080a4b0c6de811d2039041e0638545090e010420282f7033a18049618dbd020e0f9404f901d00e204764a48356820f072c06382d5020e047216ac0c700820bdc1598a630e1a173496b897b28a6383452982d50b810bde020860305ee40741d08dc485ef031c93b40fb81da03ea16ac37f14a509be73481418412015207dc23f05aa0f948cd8e0513e9010602080fb006e16ea07dc041004a03ec3838714808303ec3cd840505ee0f9c17e814101f601040b7918f05ca49da020c0fb231e0b9407d879b0c060104137850d0a3e033c0d28f9284df031c74080fa8283132445c92cb020219dc302918f25864b3419a835f1d2e027c8ec8e9304de4bf2020c0fb0f36180c0a080411b8903ee0e58603060203ec01284f9093a04042c1809d259a02b417a8b3b1722135c5c193cb0a0e1b342ca88cf16e621ec3d684b90da112761808137813e047207dc4f9244e16b427c830101f649dc08082e3013a38149e588cf10f6160c2d585fd026e07048ff4137a4ee04046fa849d0382165c2f685070d9a13d450380ad026d16b627f84f9a3520c063198601080a36f496180c709f2293c08085831676055c49485030b1a14541808b3889f3031c31992cd015a16b41f08601080a36f4961802509f204042c1864d164e055c28185950b1a2c7c59286598a2a0c02326c5830eb24cf411c89ab0c9913e631992cd015a16b406384f88bdf17bc8be45ad804a031c5958b3f07ae08e4165858317222e1ca2985ed0a0e1b342d68b5c8c9b233c7398b8328a62d62319c0c7003e13fc0e08633160d17be73988ce8b5b0bac1fc8f710b5a4b1a0eac3fb03a916ee0e580fa8b5f070496444ff8382193227bc2670fda1122203cd8502062bba192c1cb1b090b4603080dc83ab0b2c0ea40fb838203ea080c1c102020b9416842f9839a2daa080c037020229242dd4101806e041c0e581010b062c4a080c037039603ec01b810703960b4426b918f259a02b40808583172216bc1328b82820300dc08042d1806e072c083858303ef07345b34145839a2cc2080c1070396160c59d40fb828a009458240e1880e08fc16b80fb05f2038201bc1c1018e040416880c70202243c01b81cd04362eea01bc0c70202243c0e6832509ee031c080890f039a2f6c01b8be322fa23643db88d710ea2354416870d07b20b5c2e681f717960dfc2c1940b27d62f7c0ee80fd03461d840ca888917b2051c0e784ff093e39d425d4441810e0a4e27d80e683ef03ec0638101121e0b5c2e691df02a6065407e8119034e1dbc6be4037839a0bf40638101121e16345ee85e3006e031c080890f05ae477c14985290cb2039c05e80c1013208ec220403783ee103c1f6823f05ee1df43bd8071006e1ae437c898111bd0a4e0638101121e0b5c11f829307da477c2fe85290cb202f406080d710da28c46f0436985ae027404a8185026d084e8b086cf0ed1038607082bd0426073a17cc0c1017a075ca27854f0936054ca2d897112f904060e080c723520be406381010eb610ea17cc1c1018e46a42c1836909ee031c0e682f9175e163439c82e10bfa031c3b085ef0132024c11d8dc1088117be70b8529039a17bc39580c701ba3814056895d10fa44bc8be871707da178c9bc896901020a2435984a886d313dc06392cd2586243405d80bf06d21abc04c8045039a4852022c1d70336125c11480448ebb1a0c24b472986d20162358c7810ae513de06391a90b2a12d40e6890d09ed1a5e2fe92ac8cf70b8407341b9859a06e232cc2d70bfa16e406e87810132024c11d85728caf0f549ff42f385c20e7c3d7405185ae103c2688d7300a21dbc35086b905e600148b1440d812608fc16b84d10476487489343c7881a0f1a31dc6550cb102ce2f880b28bd71c3448c45bd879e24120b4c3cf02d116be08385ea8ac70e7ca07452b879e2612159c2b3259914362868090876b0ed470944d181321ac217bc3bd05ed0d3e0ce89bc855b0ab4633414585fa18ea07cc0f90ac5025e04b84d08203243c01240c78382010432b81010b7a17340638545172e2ea45cf8ba125ca30cc46b8875062e068c3868583174a272c4f18b988083040406381c10a8a05142de8a65008216545ce41018382040211ec52b0e4901060208148830b1d742498ec90935052628a830105ca0e84330812880830f9c17283a1150a010415b876c822723d40014101828a031c0a483d702020e843028729267a235441681130cf6299a089c3a10c0a1ca43868a8505b210c4a08941914d50406089814505ca0e842de80c70292061411e81dd046a08b434186750b2a12d40cc80632382272c08085af0d2e160c1658bb4847b4cf446b881111aa20b41eb89790e1a502c5d689cb0b062ed20c2c113028a3fbc3cd83a105ca16f40638185046a08b433a819900c647044e58583181106160638bb9059605141d082e50b7a15142ca84b50336066408c81f90d1608f45194113828a3fbc20282e5074210a4a08861d0b7a031c0c282350336066408c811303ae) (q (ReplayFast.packedGroup 6 0x17d468b849f0a020c3c29b8539096e21c443c887b0fca099c84981a7190632e41e682d7081a44b2162c01f1a52146416a85c70bba176c6918d1d02ea021c33d40df803e34a428c82d50b8e17742ed8d231a3a05d42fa8d17093e14041d983ad058a021c06f80e7015a0b1c16b895919050b1600f8d290a320ec416a85c70bba176c691845d1a4e34740ba8d170a0216c42d98d9d0132024c11d81990ae206541bc845712d60b1465c430f803e34a428c82d50b8e17742ed8d2308ba349c68e81750bea345c24f830f108e1f943da826719060b5c0738087081a424c65c41759a2e140461f92a102021b140478e77062e46cc43c853902e9117600f8d2905aa10ee2ed857d1a45016607380df05b6016216ac01f05aa34a21f3c65110c90f3e82888aa874f07a41f491750dfa4c721b8c3b72671096e1638f5d04b2096c7a44225806a11b499a87bf111a19b42f88a3b1b7e173c292849f044a42e2059c01f008a0cd40598c3d17c232041fe80b11a52346c05a88d08167007c6408be1003e34942f980b11a5203d465b8d1b016a1b348be8265119e345443d809d0166007468543359492007c05888e0864b097422e91d503290bde2ee88fa85134e7482892c30942050c17b4045803e01141448325016233646ae838922fa236c42b81bf1586301c5248ca2864b0a24022824d064a4fc41b882f906690dc60df8bc48513007c022828901620c2400f80b1060e0be44894307803e0c1a144c045049a0a24192d39d20a24b0c250814305ee4fc41f742f7a59a10440ce83cb220e1542144c0450bf20a2417b8325126e24ba192c1bf0afa07365f881cd17f10be61c482cf0ec61aac2f581a315f90bde2fc82cf0e4e4fc427d85170a3206fc25a868705ee2fdc0e68bfe85ef1c342ec86c685130bdc2fc82cf049a1c9c9f885170a321ea40df8bc917822ef444e91310fbd073616783d10bae140404786ad093e12ec43c8857102a143a070c06125e1031e0eb81eb018d011600f81cb01c2011418481bf180d011607082f9079e072c19281b5273a41441448c5d19fe329496192cd1246354c21a8143017625dc42781cd039e20ac69e88b3008a3562144c1cb05f203841929051273a1ee42fd81b507121c342ec917d111e235416382cd105a0a2463885bd124e176c20888c103ba03f44a380c6864b0c9419ac1bf18110c961c4870d22fa235446b88db0f6622d442b852b037e2ed45d2840f0bf20cd460083250e4e1a1c28b875717e61cbc35487970d962c0a19ac8db10ae06fc2958bb511aa20b4459885517a1038600f81cb01c20cd41848912866b038417c81cb066a06d49ce85fb20a24b0c9668d5f086a04ac0a180bb12ee0dc42ed872703ae251c1b3819b018e07ac1148485188d0dc61b8852b0afa32821b8c84d106645e42be8cfa86d351841a8433581c2072c19a8519037e16145f643358bf21c9c0df857d1809038617c81cb066a0c2400f85d922fa233c46d887b10ae15f42c2852b037e2fac5d38bb717fa17c407084fb0a2a2fd4354849f1272155c27884ef015a24b2070c01f22fa236c42b81bf17fa14ac5db8ba717d6300c46a882d0e1a0f3c070836917a62fd4a0586a9093e140432e9350866b0be42fc917d119e236c41988570afa14ac2c28325273a4144961812b22f231bc01c8c6a864b45f446d8857037e14ac46b88750bb217e41928ba317662fa416b8519126e2fe40738bf1010e1b62192c7270a3212d2184ca4911c10be600f81cb05f2337466d83d3037e2f249ce905125864b346578a4718d2334409580ad0e660e0c49182cd0d9a205a17cc01f05f233642ec81bf178a4e7482892c3259a32ac3dc8c65028625dc1c182cd11161c0c5a0891685f3007c0e582f9185206fc1b88bc685f3072c17c81b520a20c2428b851908ba0c942be8ccb18c6242c66243258a3241449ce81b525864b346af8367028602ec4bb81d70336031c11481eb090a307a184c5fb036a1c9c9618143060215f46124301839e19ea17cc2f90a3206fc2c28bbc85f317e439382f7837e15f45e142d58a3249e215dc76f01c90a2664e8ca5270e31c20fbc517147107362f48a290a55072e00f93f1016107063c08a4509d506e60dc8bc30e162f220dcc70d145d0516207870f0e7e0aea09bc13709d242cc3a69110826f1c0c3a284e90ea642d2097c7850e7e04ba08ec5fd0d61041e1668aa4820330fc3568d1681f717cc065c7590611031e2a79183045d027e35586a9186d01c600f8ad2806f007c68d40259c1a3a6c6fd401f8a8a00dc00f8071004a29240e68aa880e300dc00f843a80832b1c51f8abc806f072c0e6801f013e00dc30191690082160c0fb81010b1a01c45b2409f803e180c9a183a7243101c6300819d0a5237d438d84a309d622a497685bf0cf2032a020c1cb008201c42e5801f0c0648648b4858314924b0c0fb814502be06e417e88f72432160c0fb81010b962d4c38693eb01fa38341924071806e04dc03840418082073400f803715a901c600f8603018e0104038809f1bda031c00f93cb11b6215c2958144813f01c4063801f0c0637b40638041003e2c7459889ab16c501c6063801f2431010617c801f808201c401b81011492007c161809f008201c4080801f013a03ec16e8e0507ca101411f83cb05d20a0c0ee82890d4237c452480370b9a) (ReplayFast.packedGroup 6 0x28455240af85b20b7c05782e514f902be3ce82e505be0b6416389110f16033c355875f0f06177425f84051f3217e436581fd015e00247cd945f0a461aac3ac8a9f153a299c2e885f51976232c46784db10891e2e3af85fb0abe100c6b68e831be64cb43c593110d891e2e3558f7303463f3a3c1c6ab0ebe1b140538f73293e2a6a3bdc6211bed1de635586a918251d966198765173d1dce0be84e70cbe1ab425c4771921236023b6c6ab22d622723b4c2eb119e2a1410b82390da11cf67d681811de91ce617581031cc5105635c80b50e0d053e0a783a685df1ce40c48545071213fc177831f0162135c20a9169033a102414887a1259a29244558355015a1ae43158c4911a21bf218fd249063e14466b59342863f01c41c186ea83130c7c0b78739071a0e2c27a851101621e84965873d01620d540ce801508160bbc0c48a4918924b7c20686ab1e81092688b8249005514461c6807089bf02c43d0443989be14420f8c1f1087110de1f483cb134e26dc04c84368ec709bc0df8538886f0ee46dc4433803e10b61ea93fc87ef120442c88930b3509d629485df0bee251421b84330b8a1a5421684eb07ee09d433c8fd8803f007c6b140f5803e03d2058c01f0161024600f8090825b007c0964761803e39e23adc01f13991cee00f88688e73007c6d9472b803e268a38dc01f13111c5e00f8cfc8e2b007c4ed4707803e2c5237ec01f16511be600f8a428dd7007c56246d1803e2a8a367c01f18351b1e00f8bb68d73007c59e46b3803e329a288c01f0a211ac600f8d488cbf007c574459b803e166a326c01f18e518ce00f8cac8c07007c67845ed803e33aa2f5c01f19c917a600f8d008b9b007c69b45cb803e2bda2e4c01f1805170600f8b8a8b7b007c67c45bb803e34822dcc01f193d16c600f8d5a8b5f007c62d45ad803e35422d5c01f1a75165e00f8d248b2b007c6ae458d803e2fd22c1c01f17a515c600f8bc68aaf007c5f04551803e29e22a2c01f16d114e600f8d288a6f007c68a4525803e342a287c01f1851143600f8cc68a0f007c55a44ff803e2d3a27cc01f19a913de00f8cd889eb007c65b44f1803e3372277c01f171d13a600f8b5a89af007c5c944bb803e2dd225cc01f151d12de00f8c30893b007c62f4487803e2e9a22ec01f18a510ee00f8c4e881b007c61e4407803e315a1dec01f1aa90ece00f8cf48763007c5784377803e29821a3c01f15fd0c3e00f8c90860b007c65142d7803e3262162c01f19010a4600f8b848503007c5fe427b803e333a137c01f1815086600f8d3e82cb007c6994161803e2b7a0a2c01f1981050600f8c88823f007c62240c387320b4c02a826f2822227a060d203228501560608e6905a6015451583e7050e08a40a0405585a60824117805511e239a406082d305220f9411f91751c0a0594a3381c70186147c0f681eb02c2030c899811f003e030c28f8091132608240a285f7092e3acc2b385c50bb618243648101a47e0402061c0c30a3245a20e3c4b501861f320b2c8f11cd21194400848480ab030473482d305220f94478816508ca0154400847882cb039ca33849b0f99058606288ea828b1b3c182913302ca0dda02ac01f02c207b40608e6905a60a441f288f104120514048839900a905160b78145018605620b0c2d3041208ba0acc01f012207240de8e9f0a022f620a2c1c90a162b2a080c65f1fa5030600f88f100f639a41698209058a0f9413d822f045a0e6404881010182035c04c81cf028a1a2c06086cf060a0ddc0ac944e828b030c1dc81c702c205120e3c80104321e041bb81c7096a060c75c42198c2645a2080c01f049a23c473482c507ca0fa4140827b05a60824117822d02020e640e48090820301c4932803f07320ef44c9820905ae0cf42fc86cf06620c1408085db1c3d040620389870d9204047d58fcb1d823e9c7e886470cd6086216bc01f24ca00fc1cc80910d16200428e8aa902063ae43e642d583920052162c2d31cd223c4104823f058a03042e442c59efa1c4c932862f03d62194328822e852308fc745912c81bf2b5400ac0df1a1a00542c28d268203048c4c386c91f85005606f8d0d002a163c6914015803e34a42fb85a51a2e037c2948d1d002a1cec0ba85731412320c095896117c617d427b4015803e34a42fb87270b4a345c2ed8d1d093e13ec29485d7002a30fc9508101011e12ec43c87e5034e099e07e854a802b007c6948bb10bee1c9c29485db0b4a037c1339051081e0b5c14880c1017a035c19d886d279a282497d873f0e6e4d6c1438015210644d2148c2d7047e16e415e8781185a2822133c01f1a522ec42fb87271a3a13ec29485a51a2e037c6868c830d9a0b145f185f5016a099c1fe81bd110a21ec43b8b6b0fe2208445889cb08921bac67385e502564f34a32811d067632e46e18f8107b20a441a342c581be3434294891d0b322daa0bac73b1b2d037e00f8d2902ea17dc28c872701bd0aee2fb893681bf037c5b585931a4505d622e8d2681bf007c69482d501be2f8c486843b1a4d037e00f8d2905aa177468b85c71a3a0b140ba83170d42037a0bac01f058a34a428c82d50b8e17742ed8d2308ba349c68e81750bea345c438887910f61f941339093190632e416b82f109a20aea06fc01f058a037c694851905aa171c2ee85db1a4611746938d1d02ea))) (q (ReplayFast.packedGroup 6 0x13dca0587168c23180c739850c8bdb4b94441850c8b3f228465d40138026167a2e9c2e122fd17365248403168a0ab42e694531ad60c142c486b88b9b292429886cf080602bc1f2842906f2193405886b305d6388c0818e5b0d7114c652480b10a621acc326889d0b9a2354175882d0e1a0dfc711832d01fa1fcc35c453188062d142e9840901620ef496680ad0bd20fe42988819101e0d3435885150d9a0b2c1268a491abe03d427882eb1db2385471b8e4103fa38f46ba86a7184238c22e9d2cd015a36b42d686cd01ea1aac1ef82cb0b3a13ec44e88d710224ad48ae45cd9b5a4b340568a490b5a18cc3e282ac8b5b17342d683b28b9b100c1f0875914920b5c3f082391ce62d1413d45ada8a616b46b58589052116d628c80e68b570a0436686c6887311cc21c457f837a072474f86cd175d11f608f84b488f316cc9a944718bbe37421e4c3c908f211f4238457b8d521bdc972455f837e09ba1e4c479079211fc2338f1c87933c3c23990c484a70f2412945278b6a4a32253c97d252109061208093010a129c50c44ed8bf20f0411f824313323e6225dc79d201912462ef8d76836b06d49c19295202a019443388a885130a2420682cd0d9d10fe2bf85ba8813047c05880c70b32135a1d2d2cd0176104456889d5087d0aa61d783a511c60aa219fc6b905961bf20ddc539059a1aca04bc33b23a6116c04b800f03750c0629c81c909ad0b8e16682b183921ae2144c2cb059e0b1210cc04f00d1031e06381b78c0210449668dbd01760cd40ab839d0a4d055e96680bb12e629246b58d5f01ea055c0cd80430459055e1d08334818f04fc0ab80c6836b4c3c241847720c9055e96680bb121a06d4022896b278d05167a58477091a41da063c2f7027e031c0e58015013e1b1408f814512c21e340db836702ad06de23b8f2882af04fc0e580c7259a02ec96190510e524e746af914107de0a22063c1f7018e06d49618143039e4b3405d9051121a17ec39881570c1219ea0abd2c302864b34208819d02ae13b44544157833a4494a0d880a828b14142858d0e818f17ec39381b5273a414496692c30396357c1b380bb0e52035c91c80c6823f047c17b811f027e05149f88d0d01b2341436692cd017602b42fd84111b7a4b0c8288d030a02127c4668c350922233c43d8ddd0be23424a29815715a2357c18081eb08220d9c06b87af045d05160e581450392047c06c83f5059a04fc15881b716aa2ddc4778b70836f047c0db851705620f4c0a281c901b20fd416692cd015a243417186cd067e33b410c8c4719a6248a19fc3f5059a0cfc2e8857d0e16246c674433f87ea234451c8c42836f0ac40e48091121a06dc171cd310afa34ba0dbc11f03920244486813f008a4b3405d92c320a21ca408b82b107a6036417182cd015a17ec306819b0b8e0de4462884d109e21ec89781b71216368c3858d2a85c70724048811f259a02ec96190510e5205146af836722810ac608f81c9027e0ac4048890d22960112158c2f7023d05160e4811f01b20fd496680ad273a2dbc5bb814511a22c7a10cc11f20a2357c09f855f16ed06de69a8d3d1ac234b20b2c5f12171051608f89550bf610240db8155039e4e740e480910a2e19ea08fc11f1492050208fc0b105c6086408f814502c9047e058821907c20b8c2f683f90eb2149416684bb023e08e4473889d119e44ec10b833f0c02363415844bb8a4a0b8c1478d5f039212ec2afc90d0ac60112171d4531ad601e425d4145a58604ac96680ad080617b41fc88d1023e0f94171842906f2157c5a281448abf176417588831c4638e446781030b9a20cc25d857b06a21ccc2d544919a1a4b94681413f8ba61a1c2af8403168a1244828879d097e1ee45d88731027e048c6618639112e3f4a2e9c403168a124499190510a5a13543ce84bf1b0222ac5d8813f0cee118c311812319861a3424288970c723f222afc2e5072a460221fc2e312dd035635682cb011e423c06a8f6c81b31e8c3ce843f0f46176c2af85fb1762184406c905112a61ee221fc7a320a2174c3d88e850eea1de435f8c95191a10fc60b46bf8f623a1435f859301211ee625f91391b011ec63ce87a28ba71e8c24886bf20a2328459f85d3020a1e7482887a30922326c742877519263074280849f07ba023c3568fcc8923100c2af85fb25f2036424847a38f4641443d881c90b1231fa3d8c6bf05ee02423d7c8f30d1a0b8451547ad8bf600e23d1c7a30d7e1eb40e490510d7e1e8c3d68c7d252614642cc8c768f5b4144048894f16711e8e3d186bf05ee1ea60e480908f47414435f859316611afe0da890d127a414435f87a30e621e7496192cd01761ca40e5890d273a17ec6358c8b190a31dc1c18727008a456406b923911ce30423d1c57d0d7e24340da9051127a321a35fc6bf121a1e8c82887a905ee323a3d4d05105ee15f464647a38d7e243482885fb0e4e145c2c28c8e8d7f072c48690510d7e161465246bf8b1e12ac96192cd0176414439481cb121a1abc0da939d0bf61aa4398879d0d7e1e343d1872703ae035c0cd83790f52113c63d89d7008a239c91c8c148f5331fc638804507e648e44738c188f4732742278c948d7f10444fe92df1152449448486be8f1b3c7c24190c68f17127405884b88f0722741a344dba2d632ea057c2d905ca1b4416c80af05ca) (q (ReplayFast.packedGroup 6 0xacc099834705663734159839b05660f8c0ce82c31ad21baa161c2b307c6100c21492cd015a1b441fc82df097223441d842b385660ddc283810307160b0c1a385d90e1a4fac96186eb02be162403b42c385660ddc28381030c0222e43cd894d0cbe048c1d8851f0a023f1a159c2c3068e0acc3cd84c926d21372161d2c3025618048a386eb09aa01dc20182c30a0e0f8c6ec80af07f2252414783e10eb2067425c84a1047223a444e42c387c21ccc175837f22fa1c3446788d5106620b43d98351019239ac3ab83f903f6077434180af045d090607e91b083fb14640fe405187d20b84268840f058608fc0288d730ede0af4120820b05e90c262ea86d91c0e28fa180c5d90af50bd6436843685c74b0c02e92cc85bb0f641e984f4856f19341bf82ac855704f42ca4293881e0cc41f541b7851e02bc0db42738e1a45f446a85850f6605843ae875681f30fb411f93b301f2229c51882d30c5d09c611a883f0459099666182dd080210bc1dd861d04b6414498d84b484b747448e942439d660242112c1791d7d07f62da866101c9056e0ad850e83e70e5416e81b79cc2504421841b58bbe02c20b9c1a70206055a0b2c25b1bfd056e35584f082af06f42b84155804609ba0a5c667261504e632781e682031b24091810081ab041427c40bf8a820fda04bcaab15b64eac5704023a59a004c0118037015a02fc0098a4900460b1404b840d01aa514c3e285ea817f008c0098037017e10d405680131492008c16286cd01aa025c20686ab0512167444e84fb0a0a235c29288b50dce1a0c24a402381aa008c1fa8139039206dc9668b23052104e604b801301620c2409c40239492025c36780d5004605540e488e70d72052c1c1864c82ab2924011871b02960ac2011c013012e055c01186fd03921032011c0130046292406a875907be1aac0aa82c509ea08e465d88cf1ce6514c2f541558392035435581570026008c52480970512151435c84ff28a60fd411c82ab09d105161fa823907022b0a011c0d5028a1aac0098a49012e0a24058835503fa008a0a2c013012e1034022813983921bf2011c0f50162008a04bc097002602c409c8309012104e60e48139002602c41aa8097016227f452492de8273004c09c8087012e14dc06a85d5002615ec01b4139a696004c52482c5028a151409c86cd006d051648680b28273035400984f507b60b8414381dd012e14dc09c85eb0e7220b446a92e48273035400980970a6e397c467887b00264b34a298037015a05942cb4097802602c41aa82e1013a180420880970026292496680bf017604e42a280b1116e0b8434c86931cba00ac56891710b2e178421f409785c2027409c8a4901aa0f5417192cd017617640e486b905221b3451c84fb0a2a421c08f89610d4210440a284ef089e41ec0aa8096828b397456840979492104404e82e125be092c269811f012e06d40a241558162004c524862b116d04e600e80c681ab292405880130f4202ac965867706120bbc300841101aa06740dd90630272481c36992df22a6090c18e4139802602c418482ef0f4206ec29c86b307ea02ac365849d02722b0a06ac013016214e416382e1093a0f4406a85e90f420c241778a4903e61aca09ccd65109903560588d6b00260c02046c5d9011e15ea009c4030162180452492c3259a17340098d5f06d6514c6b58173056e0e543cb8b4505ca0f9462886190e4a023406a85af0b121bf206ac6ab059601d482d87472121023600992cd080618049618a491abe0dac3cb8619056e0f940aa94530b9a02b405883bd0812165424e81390be20dcc358401381620234009853101aa12740ad840881ab0234009853108062d142e686011b7a4b0c524819d01aa0f948d585d305ea0d5c1e58237044a13fc2c484f6844b0f843ac917d119e39cc38b858909d1056e28a8a3881ab100c5a284b70a1e0bac8be870d11aa20b41bf832d1c4620f437e401385ca4b3405d92c30c02100c0ad83950026287c119408d88062d14961826511523a5c39782e50b9a4b34056812b0162067406a82250d8a09c4366808d24fa25c432d822e84e316b422e4225833a100c96692c30256173413288a90e5e2d1474b80d507c21d6417280ad07ca0adc1e5823704e24b944678225076639cc13d42258d9a0892138c5d907c21d6430888cf0bd908963ac86a925ca140424f88cf0b3e247c43d868309e608bc1398f3b044a413206acb45015a02c41de86b109e21b341ec80d507ca46ac15b83cb012217a411b83f905d639fc41a88390f921ed42d3895c81ab02c435886c501aa1272132c2e508062d142e692cd015a292405886cb18a24da4432872504e202341de849d0d6214c41b994530be21652046c0b10eb632ec46b881104ca0d34046845c84cb10ec28682cb0e1a4242046c49f0a02176465d88cd0af6167c467850f011a1a1c43d870d04ca13cc82785f10cda3cf2138c403016229246288865074a46ac04882710b121652138c3e10eb218042018a4907ca06740588c5110ca0e942e992c31b7a46ac1ab8d830da623cc9668993056e26442f38535079608dc2e391e101221dd43c0824d168a4da439286cb05ca173405685ed119e235446b887b105a21d445a86110d522c0c03a822f0c7209c414946398d520f842cf87430c723f2c081827a8c7325749fb85f10cba) (ReplayFast.packedGroup 6 0x44ec0a58036891b0b8416d82e50912008c0df810a8913008c0144485861e0c8c376448380f2110c2774481a7e201c223fc1bd012111f62ea865682e705cc53a447b88f610bc20190d488f7432c1d290f288ef1ab4382409f813e005221bc43720c911d68d4917d0a1d1196232859a888b1194222447388ca48aa229c46508a500062328000821b120c086446f89020432236c505021911ae2c7810c88d311fc086446789120432227c5870219110e2c2810c887f11dc086443788ea0432218c473021910be237810c883311b4086440988d60432201c46902190fde233810c87eb12340864305a3a20c12125c6b504950fb63508772874f0e7c1d343eb8baa1b6213ac79904e90116209804487b7026433d414b859626ca029c05302950f6617085a0827f04fc01143d789220c2a06cc0d9004505d62fe817487a318dc18543c9836a4ada17fc2cb05fd0f1e1ed89f087630f5c2d4415d85c20572123c081048d061628a818483bf006c0ef43a588f60432156c4f50bd64e1c2dd413382660ab21c0cbe5089107861f087590b862272090c1e1004204821bbd2ad0a52280a1b9c5910219097e3be825f0eed0cb629489d9078d05ce0df8ace82c306fc56640f58e0e121c1378071113a235441688d90f6e03d45a2857081eb09bc2ec848707be0bf4386838b020605cc07a831b065a021c12b81dd0b060e54440816086b71454289807086b308fc1f2840107950d5e34e85c486ab130c6fa434f833a0d1e0e481bd14d90cce0cd8eb7012103ce07980f704870654121433186b212a404080dc82f7062c0bd8ecc86471a1c086431f82fe28447f340218042006c06941879e0e061c7db431d8666126c086430f8a160432185c0b100e106d60da85df00e10c16986930705790b2609e8596856b113c08642b3892a093e1e4810c836f12140864165888604320b0c4870ae20e2c0b2410b8d8e0b2411c80b104de007c14085ab1216234446589030b1a02b428280870216043208fc599021b047c159810d0969057e0af830b122a241c845411f849e12d408f81b700ee162425a85fb02c21eec04841b7896a06dc25a811f096a17fc3ce82b485eb071c04842d78f3a43920b0c16109aa12d20b0c16105ae17e425a852d056905860b08fef05af12d43ce81b6858714a497d42b58f764f02159c47d08261f3425a811f049e12d448685fb00ee15f456d872728824b42139c27322261d2488f42738e9e1d1488a410d823e2b2206ac0d509fe04342e040d58206035210fc1bd17bd071e2ee8517204102163a88084836306fc0d841318b262b3a04bc09706b604c40e385fd00c6357c2f280f702c5071e159835b00c6087c207839b0262088c0e391bd02c635cc15a80e504e64f9493c85dd01221b140be873d06461b8c15bc18b1e510ad61ad81c7012e17f4111875123ee15b41e49490838f0acc1ad8097073604c411192cd0ea222a42b683c90932071c96642b38262025c2fe835b05661014469821f24d60ad47b38070856b0d6c20288d300c646fc0b1819f056e1d4415a8c750f290ade0728dc4856704c41ad83a282d3492401191688263025c2fe822306b6018c1bc890d0262087c1d0839f02d215b48fb875101ca09cc94993e5056206fc53a8a6b14d24e1c53d42b195722b3c56a9387155109ce072934282d30f2424c890d096904c648691c11ffe04c41e484b4812f4c34111849902d20d6c095824f096a4f942fc81fb023e01dc9358abb06f21ccc0648835225e1f34393839f012d093e25a81b7823e05820b4c223079102be05782c50046050e0df86c6826703e416282b101f20bf436882c5008a06fc48686c681f31b4407c86b902663fba07cc6d1002603e2099c071080a1e6c35985d9168a0ab438681330c9a0adc0a0c83d27d504ce20280af074210a41dc86f3060a15f42dc879b0d6646a436782d7011a0c3c0a48585028103e60de86c681c310142e9407180e24d0c6e280e122ce0d1a070c07101c21bac6e2934301f20f843ac83a11b5e10c425c80af047222744678e7321ca141a07cc0711b8a4d0c1d08071268610141f0855101c21bac1fd8dc5026610a416380af0286141c6d880f90971050e20283e10eb21bac1fd917d0ed246ac25c41338ebe1d641f283e3084a12e428387830d560bac1bf870d11aa236c424882d049e3942070c0711b8a4d0c1cb81b700e24d0c6e2855101c21b4425c8397026618141a34133859603e644e88cf227626cc1d840e180e24d0c9778dc480e304cc03880ab8a224922038c133249203e409986eb121a01dc39992c302564b3403883f3063e02ac45492cb0ea21e8415980710dd60fcc1e98419124650dc16386d109723ecc31440ab8dd6243403b87332586050c96684110c0201c41f9831f224a24240b483470f42239c05584b90cee038428487410dea09cc6b8850682d31bac48680770e664b0c0a1812b00e20fcc0b482b3909a20cc8bc83510a0e0ba4256857d0b9505a620880710dd60fcc1e9819d124650dc36884b9069e03b44c7910681f30acc375813300e2492448692c3259a0b8c1cf807723c204ac0a185070afa45e42e58835106e44bc42880f9259602ac33b874123b21bec2a685c70bc6220c1a340f9873e141c30086eb00e206748be8169068e0b3416786d10972031407c834e856704cc1cc92488267))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae422487e9225e24ac65d40e3865213bc07182908653250c04841f785ea296a071c44300e204ac048802305ca14540b3870703e60ca435c81f701c61bf219ed269243d0cd611c82cb12050cae237843686430edc971426584ca14da150cf3908de3c62146c44300ed097e9018136847b435c87a84191e5d081e111820682ff01f40bf42078452285a0f2c3990412519c4e086710cde23e20e8c321024d065e2ed81d70a9608f42a7417f898612a20bbc17708ce0e9477641779de20434833402f805e036e06d8eef08063bb206dc43f021a4192035cef1087e41d2017c6730096088c0178ee11dda0e9401e864f1de24e0c755868d0ca2194c77a8ef90e8a3bec77e806b0f023bda035c1d10cce014c348880308a2036c997402f8446043481b806b021a119c339811f0096074483393831f061a348a1865120de1d1483881771eaa1e0401741778ce6450c837874520e21a34328906b270638bc111846b023e110c0bb817f01220ed45c484c30aca25420bfcf83073e1e0483682c10cce014c150869108a2036c63141778ad619cc3468625228616fc0bb809107420e643a08547099e122a0bbc35525b501ae0869072805f00bc3df87bd23b603440f28053211d012e769804b021a3fea025c04b1da6062c035404b9da6012c026804f1faa3fcc7fe81771ff2088c8008749066905de769804d1fe6013c7fe868100963f543a9874d200e47b4804406b9ff605fc255817704be40243a290070e9a3fe47698035032e02c403587bf111a111429a86c9073609da0cbc17700e105fe0bb809100e23b4c7fd832b1faa00d40bb825f20121d14803874d1ff205fc058806b0f86225423281970a6a4e8c7d0417782ee400412f817f051a3ff4339848f1ff6081c048832b094e01dc98380e486573b4c01a825f20121d347fc817f03223e842a0846523ea01aa103ced302ee40047fd803504be40243a68ff90956088c0358ff30f7e1ef4335888d01a2111402b82070a823f5419e8fa1032203bc15d8d90851b097c8048ed3088e21bc3e380011da5097e769832b1ffa097c0488177200205fc7fd8493006a1ffc289806b200e1a2c1c087c30a6a0a32195c177200205fc769848f1ff600d43ff806b200e1f0c329889508ca14d41ae8dd6851b225423241778e9e401c3a490090eaa3fe43ae828d1faa402c0bf8ed306be3fec01a864302ee13947d087bf06562234324923108e6400c29a84ab0c821b247a3830b007e1464389812686bf1a0c18e435da7ca0e0219ac463201105de0bb80be832f15040bb846482c30584539417f866a0d74221855502fe12341af8fd50ab63ff42478ed3032e12147fc8753200e4f946eb811b12e10d7e1ea8ed282ff155422984430b1202442fc860b0f0205fa1aec3350b1215f42aa835d0b8202442f0848d0ce212447ea835f1ff21d4c803838d23b112461ae8589012212ac221857d1ff63b4c01a844510c61f1c025806a86bf47a41af8e7b0a9112362aa8453a01215742ac8fd51b2a3ff21aec3351da6155412f8ffd0ce60d742ae8d931fa90d7619a8ed30aaa0f542428198866b155480087490e9e1d5480490071ff20d74117417f9da619c42aa817f1ffa156c7ea818b1ff600d402787ff00d6401c3de86f501a20cd43a0417fa00a19c4247930d260e46b42318ffb00063fcc1168f790582011c7ea84e308a60a840bf8b36890b3fec1ea8fd50096097c7fe867308a5065e1ea8fd50096097c7fe8ffb0ce6065c229c16f07321ffc8ec900687ab097c2318ffc84bf10fc12f8ffa866b0cf41b5833487030c2c418425f889a05bc24983810a32097c8048559088e21ac3a688951ff201dc23285750a8206447d0425f889a125c3388381006a013c0b7868b0ffe01ac80387bd0f861bd4914889500e60f5422984650cca14d48028dd70d26177c3c0825e87ab15542ad87411faa0e641c6c36b04590e0601a804f02de0e0443187c700d50e062b09007089a125c2498035009e05bc03587bd2452111c8048381201612ac23984450c8e14d437790028703147c0588dd7229625c219ad0291fe5033606780cd00ba4c8a13bc0b10f42402a063c265018e104c0e48091066a009c17081e9073e07f411a827704e10cd60e480912296072404883350b022b9219ac1c9012218540634265882601c40e4802d066a0242063ca870392024421d81bf173e1044a0280c7189a1eb42be8c4a83ef0e040a541cd94ea05160fb8ba3071a2f0c2e481cd17660b2c13287990f3a30145ee86ab07120512132c5c90bf207dc5d1838d13fe2fc4356826517ba02840dc86c9286509960fb8ba30d5a07345d9838d17860e24047877e839b07dc5d1838d178617240e687990f3a301417c8bdc839b17242fc838d178607dc5d1826513fe07345ee41f7839617249b38bdd180a0e345e181b922fa072446a8b11105a01140fb81d317e22f3c4938bf903460c021c6c38d1d4e2f721c6c5c9071a0f540fb8ba287ab17241c681cb0bf2301435582cf126e0c8c26d846d17f10e360e58c0517e20e342468ba2871b072c6028a3f11b6215c46b88b50d520f542e482e100a22ecc16688c5090a0de41c681fd162112365f8808d17f112260e58c050b921aa42d28bf082ab02c40aa40af80460b9405880af0abe0052057c2db015e0b841728489004612342ab889d119e) (q (ReplayFast.packedGroup 6 0x2ee08684031e3d01e6255868b0742024403c83950ee100e61158dc6800f045c003868b0ca2002427d80bb01ca00e436e880108ce3cea08bc0070d1613ec37080bb801205da003c68b08da0c3c571807109f6194400385dd0c1a01c2057c799261100e601c83f708623c4201cd0c708d23c7a004c0bb001200e405782e50392087a057c00902de02ec17282e1015e076414882990bba1824362811702b20ada0e1c1c30ec90a6605785f70c1a146414c429d8e9242c214cc11f00110a46057879903b307640578613001202ec057851906e607920eccbb1015d06e67e2831121e5051620c846921e100e60ec80bb05ca02bc14881b901be15f42fc8145007202ec17282e117361aac163832309b611b45ed4291837a00220ecd3f1015d06e60e4800882731c7c1eb412f90ea201202cc087066900260578965001202bc04881d3227e24f40e9914f04ba0162041d0c9087e3c4a00cd16526da1e5a004c009015e024405d82e1003217dc041851900724a442ef86c5022e04bc09c822b073e1b248868181837e06e2097c09100120064041812f015e146494885df022e171c2fb803906f20b9400a818106be0f843b388d7116a0b1c37688d90f6e21d440888d50f66233c3f380bb05ca0b840ec81a701fa0654095829907d60a4416d8c7a8533343c5ec8ce109c2138c14e41d983b2343c68886cd0e1631e49f9875683b3023c2808c3883030b9405780190106146494885c70bbe045c00a83e10ece235c45a82c70dce04e605780830a320d7a097c0af0a324a442ef82e10c2616dc23c85f705ca1e2408e8781028e15bc22a82db26d21b4c1cf82fb0d360ce2041c0af27e2002417086c50456045c15a40198012024400c80af05c208ac1cf80450106116c9a282b527e20602041c0af27e207640c083231e6610fc87b4019815e14644a58009815e024405d82e10012020c28c819b033203bc1b6816d0032017458040838012024402c80bb03320ccc032863080b302bc9f8811705c21b141424009815e4fc40488299015e066417086c50012184c28c8285272a04e47a0400981220b6c14c82e10d8a00240578199066605442fb82e500b2176c8a4803903ae046429485c507de1794041812f14120ddc8e982310c4207e202cc09105c21b1414c80af03320a9c02c8285272a0ad609c8f1108de3cca09cc10d07ea436a02cc2e10d8a024416d829900ea02bc0cc8333028e17dc05d851908f2179418e8227056a00043df87bd23b6034409c82fd024e4e9c008805882730bd49758ff7208600cc09c42f5a14213f480742b58d8a1d3478342a78ada4d341424299815e4fc408bc0bb05c2045a142c2851e3e100c7884285821a10fc863426d856a43ea112c003053200f47864117830203660df8764817702bc17b80d90176089404840bba59a02ec4868973008a045c9e34225839203661b380af27ca0a14170822501b2468c94482bb09460754384849481b302bc11287ad05ca4f9400a85d905c24a8496680ad01b20b1c3628181197609b446788d72276204445a8291186e344468789790e161b3446881dd0c9e421c15386e707f230840fd868319c23cf411883910d910a461a688ed187109b62ec80af0bf60b941708cbb11ae204443a826d186e201461c426d81b20d346888d0f11a2164c1fc8091228e3382112c0af12c20b949f28015050a10442fd82c705661a0c42184d30302136c236830f1a1d060617282e1013d05c6112818102e23b2a112c2251f3d099e13390d908ce3c62133c3a5021a3cc20f2c1bd0289061617293308217284c8b440ab88323c2204ac10b02d201c46b580b1015602543b181bf005a055448586c68217025403880b1021605a2055c0ab01f702540b480b101f6042e472826d008903ee0b480af0162025407d809d11ca0e9c02240fb812a05a46b581bf021600a205ac75b0d8a0a2484a4095815602c405a816911ca02cc04a88550819025605888e50b2e14e42be85bb006e02bc205808d0a6e08241cc9467012a079491e822d030a18ea05ac16904da05a407d80371ad6155c16283fd016214e405a826711a21032133c0af013a0e9a07dc0b10a720f840b4893f0b2e35ac2ab8537006e127c07d85bb0726452210dc0b10a724b94467887b075600da0d2c21b00890386070807082ab06fc14040ff861603fc27481a509ad03fe0aa80d501fe1d842d885bd09f217641c293ea82ab04fc0ab40ff837a01c4011815501fe160a0fbc1bd0521076e36480d502461d847dd41d58d5e076c21a41c78a5217842ec870d06fe099c9f541a58b821c2c2ec84ff01aa278a09fc02300e1038e00981f70026038c99181c703aa0bd40d28a4b149e0ff4468813e85eb004c04885dd05ea13ec81042f585ea071c0ea801301c64c8c25f86cb113a235c45a879d0d56024437486e5058e0c8c289842b24363fb217ac013027e075617a8012838f004c04881c70026038c991879d067a293209fc0a114c5004e00984e90616135c19486fd052213bc07186ab027e1ae496187071976233c4198f611b9a13fa09fc1d50e0e04fc038401385220ca437e830b09ae0d7435c807100261c1c20a830286bb07cc038432981220ca46f884d68653038c19492c31b890ca614884ef00461c1c26684e9025a0ca427f917d06ab35bc7b0432980461c1c048809d00a2) (ReplayFast.packedGroup 6 0x16e0498ee480af000c112847b26fe014684e90a508323c0a024c3b7257d00ee0de848680731c343c5402f8d1600bc957868b0ca60034005803b00161a2c01c8eff08063c0201cc68b0ca61d4c006402f8016194c345862113820024290802f25b64e542678199023e11ac52e402f8c42002c34589c10012147425586550ca618fc024800d0c7e00bc01c40498092013c026802f207d0126006802f087e062c84d9013007b00cc3a5937e8047008c7a1402f821a00bc006403b821a10fc3a9909a80731d4c77f402f880614fc76b919d1e01008e875841921f9005e00b843f021a433200bcf2508063c62006c00d1e2a100c791400d887e0434865400b8d16194c32886550446016c01d804900164e54011863f021a3b6c7738ecb1e7a00f429f844b10b6034402980571e7601d43c08f408017012401d805b005e088c329868b0c7e005c01e935f0fee1ff43ec8861021a4b6c9ca80230aaa112c29f83731dd23b3c94f82950016003200bc039002e012401d805b0caa194c3459383021a3b7429f92db272a133c761924f0356073200bc0bb005e00ec02d80390caa194c345863f00e202c400b87a10742044c0868edd00a2475a089c03d26be1ff4430844b0a6a0ed205dc113007600e401786550ca618fc76f8f43007a4d7c29f87fd10c202ec2254113822600ea024c03b0092044e345810c809300ec01c805b270600bc32a86510ca618fc7548eaf022e3ac201dc03b0072016c9c1802f04461954328868b00923dec7c58f7f009a04840bc93951ee9012601d8049022600bc11186550ca2051480b90430066062c744806921c21ef43c080d100ea19ac325414580b61a2c31091d3005e195401d804903160484329901900b601947eb81ab00b6019408980392706194c34592db00a2133c927846b03990486019874b0af100ee089803900b64e0c017822304561954328868b1daa3c4475682590dae3c4c8eb878118a24b6c9ca82e30bfa00ec76389d9035647e2089cf19022600e402d9383005e195480d80330af21ff41ba8f8d031602e2089c65121cd016e02d81131e161a2c3288655005e04848639013006615e43fe8375009a3c2c0c5806880b700bc3288113028a3c443298f1500b61b5c78987810e8a3c5a0a2c68b087d016e0898f19219a194408990e70226195480d868b005e044c09080330af21fdc068805b11360a3c62890e88243088c81f843f1dc5044e345810d005e195432886530c7e044c76b8f231e3e045e01e811682271a2c20140bb8d1612ac00b851c807319540038225000600bc11186510ca61a2c31f80bb0072044c79481178af214fc3fe88610896008e00b802300e1044e08680bb815e434478690410af209643fb87fd01a20dd444d90d310023e2432580b90cd60dcc86b9015063d02be0578f0d087e430a057c10d08063c6a052c11721a1024e8208419208901e60a290d2805f08ac32a868b005d014629080b10f420e841cd876103be153a01dc3211b5500e60868f2c8047005c25582230456001c32a86510d1614740018023049a28ac01d87f701a200e40bb807900a231446d583211efa49ea03cd29125b500e634580070456005c0118471145612ac28e86210bb63df48e980390d1612ac00b851d0ca618841158a2b1efa474c23d8655000e000c126803b0fee0344111865100a231446d583e9247d01460288f1b1dca4d2479540518832051444d904480471954255851d02ca19443298621004602bc255817c80733bc420c90748047045c96d91d3099e02940898a8a802f005c03c80230ca21a2c0b280070c4200e435485f9073e0e443298651079208ac00386550d16024c1a98a2b2486014462887971212133c4ea81cd1a9e3284090863481271ab435484ab0c42189462c8b95099e11dc3a0845b0e6608f200bc0790956008c1cf80910736194c32883c90d16059405d86a90d5a037c0ae86090c0e024c62c854f002e0562049c39f072208ac32a86510ca60d4c51580990126490c14f83e900a24bd41ab8c51254e1e5c267890882bb194432a822b0ca60f241cd86a901be12ac1cf80910c460f241e7815909da449a05dc0790d16194c328816501764b6c4b09383272a133c14881cc80f31a2c011839b0ca619441e484ab0456001c32a87a10a3612ac8848e7d21121aa43ad81bb06a622ba011c68b0ca2001c0ae807903b2008c05884ab022e1aa413781bf0a720e8423f40798caa001c0ae800300f21a2c0b286510ca617dc267821f022e11ec25986a903860a9c0dc803f0246049c0c88dd4854f072c66b41b983720c4420c8ebc843f057434581d9845618846e3415d80f212ac0ec815d043d0a4614881ab021a3b2a148c10d1d5d087e345851b0ca2194c31084cf23a64e548ea8171043d057634584ab03b2072c9c1807902ca194432986210d521ab414884cf18b2474c9ca815d23aa07340de821f832a02420ecc6510ca607642558079043e1ab4354868b02ca08ac32a86510ca60a442fb84cf18b20d4c515809901262b4424481bd01220e8414cc1bf01bd0a46345851a843f194434580ba80f3087c03c40398072045a10fc6530ca2076605780b080f31944345807925b602ea08bd0ef08323ca203cc079022e12ac04886a905a9070e75184191ec5056625581c2822f01e4345865125b602ec354804501bd))) (q (ReplayFast.packedGroup 6 0x137c1d081bd0df902ae09f848700060de4341803b0dfa0e641cf84b70a1e00e404d85af0e663d8446487568137103c109403b827e00ea028c0230452000c017807100121aac04d90952066095c7b98f4120a60a3c038800900a21a3433786730582035c0bc40518066013418580510f7e1ef48ed80d1040a185c33581e700ea439c17e927d03161ffc88d409b80e20024355800507be000c011802f0d0604fc20784df03e60e84211809b05261a340558e67057e0af41e586db0ede37ac36587870dfe091c04885c502e2171c01f876701ce235c27d934e8157000c011807109be0e8404d80090526373418583c5015614bc2fe87370e02107436482b913b203948eb856e8157008c017807109be0e840f9813f025a059c071818b1d95026e3448627090500be328807100120c2c04d80ed11be219404e801d0d19008e0118651005e02ac04dc30b0ef6026a055c02f00e2002411680230ca20c2c13f80ed11be270400e8864813701c4004830b12ae0a4a017c02f00e2002411680230d420014328830b013609fca0780e701ba4e0c26f8133015600741f380f105de1cec0cc91f108160d9413e40f180e2002485f9063052e40f2055c07109be1a3406380ab0cde47c439d409b805e0c2c0388009045a077409f876300521e94058402f80e20024116802306160384362877b02222704078801c804701c4004822d00e2002432a817d00460274073837106b600bc34680c70cde1e42017c07100120274017402380e205f40118009013604a407d801c82233a9c038409b80e2008c004809b01ce039407dc66100e200240ae409b80e205f401180090136062408880fb14290626038800907c614ea0aec55302d1026e03880230012026c06b8576822304fc18582850ec61aac014409b83de01c40049255027e03749c1876f050a026c088916881370c2c9e38eb70311008e0be8655027e01c400481f902ba004400784d901360d6c06e91d70046034a0c4c4d70d561bf2011ca0103120c2c03884df2306384401141898802050a0bec071001206ec0be840508520f8c0ae833282fb06ec341830b0eb601c400484df02fa414c84a8f41082e062406f8537081a175445288d710ea22d401b88050a0200d474486e483770384132807109be04fc185940f012a1cec85e86a90ec506e6707879082af176409f81bd02ae4d042c141b387c21d642f741ab80e2002409480dd0a6e021c1f5417d86161b143ad90bc82f33d04884843121f505de1fa907682cb0e2c1c2863282bb08b41198043287505661ac86c4828b0fd408690de8273119c21783a51e15040e4998153255e1cfc10a40c78006461a047c0270d5201c404780270d5201c425f879d1b025084887923f0d924c0c88d408f822e029c362808f0f3a3dca013c0c714e2040c5568027159601c4a10847e804f104c06380268207031c5388103037e2b2a081c07102062444572410380e2040c55e857d097601da081c2eb06fe040c71c8aea820701c445d8542818f031c55e945300ee04e42c48090818f0514556813901220df417580c71596040c03889311c462baa0a2c071018e0b5c5654139818e05dc56540c780e20514208807102722a1c3d58aeb258604ac0638aad03920244a02807722fa35bc8bc40c7882207240489405018e059403b41398822056455683d102ba1ea2063c13902ba05dc0638aca82ef01c4208940502ee01da0aec0710822501403b815d159605de3ce92d102cb15f4572415d80e22bac9ce8abd07e60e0c473415982b201c40ae8aeb0392239c048837b273a2af20aec4af00e1056603883f3028b2af49ce87a8822f0514541815d149a045c0ac807682bb05140e48a8282b306fc4868a64828b01c408b8077028a22ec5484145822e01dc0a28a8b02b22994038815d09762a020aec5d100e206f45269421036629fa0acc4d50b2629320a2c071022e249403b4117822e05145414143800625b208bc143022e29fc2be914b1515045e08b84811521045e03885f9028a2a0c08b917d1502233c0df883314ca45e42088da8828b01c42be89111515045e08b81438392293208bc071273a28b2089c65b24f902ee243808f0b1902c60a182c480471b243b08022815742a405590a2814b0b4c10340938ec21b2400640798b7615f42cb406d87c60e6c6d881e9256201b4003406b9dda3bbc2048ef280b719bc02bc0030d19014e00480e680a300cc14d402fa676137a005c0270d520a6453d400785be4bca001c007005e1a2c00192af0ca20294110806b0126002c11e87810dae01e4795400b800e00bc329868b00064abc23d800b0e8e0142001c093005e002c00386550ca61a2c0298c510f020a3c001805100b6015c11e87f7068a19ac101400380a6314414780930f021954003802f0006002c329868b0c4218fc19d92db23a64e541128555008e02ec0588803100e20248ed889906ea079c08b90ad1fc642bc33586f106961cd2058c201040a19ac85783431fd5014e32a8007005e000c00586530d16188431f811306764e5411280b1028a05640298f871f1e208c7bb4159821a3b92029c053021a3caa0a2d04121a6014c7c440b19006476c0f380b11006476c0f3880906ea045c0868f02822f0c3479689a91f21044e003868b015d02ee81d90490e8e412a058d3192139024e017868b04cd) (q (ReplayFast.packedGroup 6 0x1a843ad802f015a0a8c40c881f101e1fbc13081ad010e022c044813b026a0a943d3833b00d500be107807100120c2c09480dd08c20e1c049402d827e0c2c13782cb04720774131880d2276052c1de4029812a00b409f80290e7600bc01881ff027e1cac39d830b11ce1d8a018c30b01be17ac206803709ea0ab42ec808d0a524f5c1208536805f00a409f8071008a00bc02885570bd613d42cb8355113900a6019802901f6007c0388009073e1f42014c03100a200a48a58078806301c426f8033003e04fc00483790fa208cc04d930d006200bc0288383113a1aac2ab80370b2e233c46b83fb0bea023409e87e710ea14dc0d680ad03561aec136403380e2137c00f8009061602d4144908d097a0c8a016c095027e0c2c023803d0e5600b4099855f059a17644478306805b00b40388095008e00f402280fb0c7e17f426f9439049a007c0048f3903da283c816875100663e543fc80b8805b02540388047007a011407d862502ea155409f830b0ec604fc0aa85d9064604fc395873b00e206fc2c1857127ae220c447824b11ae02fc01686df025d00f6023873b05ba01c426f813f00120c2c06f85570bd600dc27a803d055a1d642ec83fb0e1a45f417593d7119e235410b80fd106620b411b8f612816165c0ee85fd050e0a0c1db87930e6e162c2a7404780e2007c179403d80e2021c04e80f0806304fc2c181bf0bd5008e00f8071001228ca00fc03d008e00c4011813f0616007c0718165037a055c137401f803e00f402380310446008c09f830b080a03fc2948a0d0416012c1b08163237a067c706835901221d6c3628165030d012e001803d080a00c400f86750046011c07f8529141a026c2fe830b255a047439b84eb24fa13146fd854f0a9216fc52b85b702b21a7a023c111007900c6038800900624d8c0188023027e01c400480ed021500f601181688063025451e8031003e082418583ff004604fc07a830b0266007c33a80570446008c0388009007a076c09180d50ec21b247608faf031e0cfa01ec30b00e206f404886fd00b21962018c30b004604fc055826e8047007c33a802300ae08240118071001200c40c281d3003e0874023804b0616074c0388185072e00241078047235205bc98680630eb61b1482d8ef520f2013c01e909100be1b22031c13f00e2002400e81290042140a02fc39700e200248d4830b02921d6c362819920b649b43a68074808f0c2c07c8071235204fc05882cb090e16bc23a88cf10f615f4203814908760eac22e40318046074c00f80710012088c0188289229e053c0594031803e088c03884df043a05bc00482771dfa418c01980010f7e476c9bf909700621d3484c40318006008c00f830b06d6375ca32927c804701c401191a90826007c33a80090616087420291290006088c346867f23820a3c01880dd003a02f43ad86c50666075c3b086c9205e424487181af1edd00c6023801f0cea000c346807100460024018830b080a44a4111867f238246a409f805f0292066c0eb86c50e3a18f40e085fd062629ba02fc0712352002433480b70335011e00f8223033100c60388fef0047007c0b7813f0616035c0018223043a04b4011820b008e01a4076805f261a3b7c7ed9011203e05b407480ef1f5200c410c87bf0fae1cec17e8337021e014401785350d561c8c4ab903280bf035c096804700d2008c207801f000605bc185930d00be3b447f4804f0242018c7f84069827e01a41678557059217aa034c13f090e12dc09e85ae80bf04fc00f8023041604b40b680ef00bd018e8ca81b90d81017e00f82230335011e00f8023025a035c0b78071001203b4986907d1dfa01440388009003e0874025803304321efc02f91db008e425202fc01f061646544ab8980808f1a943559222804704b400f821d01ae05bc33a868300e200247ff91c10512011c031805f009602cc17e84df051201c4004830b016a3bf483e8fe11f0a12ac019806900461efc3e091db110e078c21c876c825b007c10e82230006035c0b7867500e2002418585fd01f61a3426f8fff23820a246c38efd20c6011c031804b279a375c01e9096805304fc39588e70051035e00f822301ad03ee03884df0135035e00f821d000601c400480d714720d6c13840d78332007c06b820b000601c409f833309be03bc04d816c81e30c0429b40d78ed6007a017c13f0051008e09f830b04de0aac2f4401f803e008c01780d723520e541cd80ff01a20de40ab91a9002613a404881c709fd035e06b868301f603c409680d1827e0c2c068826e825b01c400486ab066a110426d40f1827e03c207dc13f059603c61d086c281af0e6c09940b186161e2c16586b2803f00bc0118379027e007c144805102d200a42ec80b107320e7c3558433047217ac0d984f480a304fc1858762803f04fc1858763004603b40178379003e1a84028813f0aae0b14328807102d2158c059821b26261e3c42f853680a3176409f8433059a02c200fc37900e2007c11483d8803f04fc028801f005a02c4166847c80a304fc03882c50aae086c29b402f804604fc0388009061600bc001822900a20f641438dd3010e0f94076809b0ec605a401681a5060200da028c13f0616014406b876281db137c03840d7827e0c2c028826f004603461d080ab837a135a028c023027e01c402884870156) (ReplayFast.packedGroup 6 0x2e41cf81990ada01d40138161001614043a690aa80eb002c03a412d81c20486339805681c3038424980a2822700dc0d08ad8819f009c2808acc80a701a402940a380d2015c0638a4080df14a4087405380c60b0a010c0ab008e06d401b806f063a27f402b8053073e0082029c047015606d401b831d012601bc4fe80570926074c69c86c507ce01a40cc8463014647dc02984930332118c0a3919708ae074c0558037036a024c06b8fff019e289c084896b1f660b7c013923f02c21404885874d2159028e0a382790c7a07d401f93a704fe028c11692b128b23ffa06cc1bf14f501be0cd8379032a054c0a68147111202ac01b81b50b8e024c350831d0ca20f9c36289fd0d1a124c1d0839f0452252c2b68e01076e186c04381cf004e0ac4022c1b111ae21d418b8160804302ac0da806901721b140c880ed13be1cbc3c080ab036a024c1bc80510e1e4b0c39b802107b60c743418044804306d41bc8127063a252c341865104460a4c01080e5008b48fc1588f3f0361006e068807b01c9005623581728023004400a819480230c74011801b0322405403283a1073e002495791d304ba08bc3108069028e05342b3806f056a043ca28804503f2004447f85c5036a019e06c809e808b002403781eb039e00ac06e8081024209ca00dc0091acd0056011800903320e7c1d0801b0c5a188433e8681045e0ad402181cb0e4a019c0598045002a1aa42218d1280cf0c94093806901e615ca00dc02323a606641cf80230012006c0078067045e116c093806901664ab40e58112825319f412f412381361b12000c4af000104869b080008223065c000410fa5c20002085d38b00010336066800081ff187c00040fb8576000207cc363000103d60fe800081e324c400040ed894e0002074c2750001038e45d800081c311e400040d78a4e000206ad031000103462da8000817f1ee400040bda4d6000205dc2f7000102e649b8000816f360400040b5a34a0002059c4cf000102c6968800081574a4400040a1a842000204ec4e70001026e9f88000812b49e40004093a5260002045c16b00010226933800080f31c9c000407181420002034c5f70001018e2ed800080bf1e6400040598f3e0002028c79d0001013e28c80008097145c00040478c26000201ec60f000100ee30480008073181c00040378bba000201ac3f508de3bb2019c1cb13f900c634a8330805f17e4000402d800217e42078142805300044b28090804b38a42a44023892e06da00ec18d03163b12009ca7b14d6373c5344001800205bc0b4801307ca01c40048e61000205bc0b4801300e210142e9801d01a1007e33c801f23a50076000801d02ca055a00ec1110039007e00482d08027000409f80710616004c00e81f3080206f41378583070a2d140ab401d800205bc0b44013802604fc36381bd0001004e00982cb00e2002400f8023066a021c00e80130d5600040b7813f0646136c23681f70501008e000813f0616008a00fc001027e0c2c00f8023837a09ba00fc013000204fc19a81bd0175004e01d8001804a007c09f80010e0e008c00983fd01f10096000801f022213fc09f87070616135c038837906fe038427486fd03e60bfc07c4013803e10140008013004603e401484e90e1e1cfc3658025147a0c2c00f811101f2000426b84ff22fa233c89d833f072a262a012c30b0002135c00f811109fe45f446a882d119e1c341f08759012201c40048217004a0c52014c30b0002135c00f811109fe45f446a882d119e1c341f08759012201c400482eb1ce6502c012c1e1046e077437e83e5013a0a0a011c001003e004c18584d7022213fc8be88d5105a0f84048807103e613a407f82eb0049007e0b4800180e20024014929d005201c48d4830b005a07cc000849d239612dc287870d06fe0502000c029005a000403881f30c6604fc2b8830b09e2227446788d710221d641fd91a902b60f74200801f00120e840118a85041608d410683bb03ba09ec046850d005e085c0198323006100ce03880090cd100c644e88d7116a007c038800904b611b415986ed0b3e094436593ef1d4a3d9420c8f5e805f01c400f8009075e09a404389bb003a0cec0db400187ba00a4016807103e604fc8d4801f00120c2c00085830e2a17a42ec889d0e1a233c46a88d90fce20b43db83a1046a07741d9808d0bea180c41e81a706360c64043808b01120ea417689bb003a02b419181ad0256131c0c98d071e6d0006014801f00e20024175837f00021764355870d078e07741d08234800300a4016802f00020eec542402f803e01c400480d10469000601491a903ba0dfc016840100e2007c00483a10046082c000802f213e3c1401884bd04b610648534031803e0c2c3ad86c5216100be00f830b00e20c8c36f84bd0d8a0a740cc849708c601d2000c37f05d6007c03880091dd6416482b8685064600d400087bf111a48c41d88472805b04fc0148071003e002418580f9005a0e84011823503f607742028429079a00bc11c82cb0f4a09bc2f484f105d60dfc71687d2805f46a4185849d096e143c23a82eb00720dfc5e6402d80520c2c0e980f9027e46a4016849d090e11d446787e7229e04ac224845c805b00a48d480710012007c1cb823503ba008c10881fb26420f3409f830b0f4a08e4165826f0df216541fe85f3005a)))) (q (q (ReplayFast.packedGroup 6 0x3a400ac01725b600b400a4017805e008c00b840f003100460128011258600e200ac0050d1e0082008c005051a00140128413001a045c1678015009a0014012800d022e0b3c209803500b6004472592cd007100d60178005004a003408b82cf082647dc010c2e701b500560028065272a474c0ba82e700690036002806b001a0094209803712c20052006c02f000a00dc03580ff0042008c0a180c1077e198c91f800c804301ac0108022807300142098014804300bc0a1822904560edc1e082830092132c0104037800a01ac01b828d005e0cb40214037805e001401c873f004a01ac02580c70e061cbc01b803d0f0a1e044e883d30cb6008c9578907046208bc19191b906f20b1c3ab89e527bd00e603580c726da00e2025c06b009601360638022809701ac059936c808f00141e99409152900960128085008e01ac0028103023e2952012c085000a012c03b802514aa164c567802f0116113a025c0fb000a009452a8043026100960028ab90136037c023890d005e00142ec80b9002a00948a58195155203f453b4047805e001405c828c801f003c088403f80be030a015c02b00dd00ee0018a0e80530144872401b87520aa2004c49f12b5001600d80290012001401780790b260792004c0bb000a02f496192cd0036024400280090076039c0ea863d13aa062c01f81b50d8a006c048804f03063afa01fc005011100ee0028020802f005c0334039849e00141464021892602ba00dc005063a00140898039002e0024068803b032a00fc002801b008e0394039890d01f60084076849301521e0403080a501a500ee0048005002e006c072807301a2001c31e809700ba00e425880ab01f600840a38075047606d40e784d90d9200ec4c3809f1e7a40bc871904f1f960134327845e80771b240c081bf039a1d9487185411f9500e60028017001203947648492804b001c221801500ee01bc08c806900f9001e0258007001200e4213803b008d001e01c8025000e066412e8009056600ee042851c807300940118039016a00ec02b8243016e0e7400391af005e03548ea4057883610841cb839d01f2001c012819100ca118c8d6862d1c560f2c02b86b702da03dc087945104e5015e004807f055e033201dc039000e4c34012819b033203bc0328463235a00ec0b680f1016204a201dc3ff06de0ee412a4039804a00e41ad831c8073001c213819900ca46b4315862d08c6066c0778425083e01649868025063a00e401d805702da067435b898d0b8a14cc8a581d724e64a9202bc025071e168c09b4025816e0094025c0511d3900960128975017a0014063835b000e01dc017805101aa012a012c00705b202fa003c08f000e035c02b4007811e038c00380632296024c294848f004a0d0437a80b2800f001c00280bc800f0e840478199028e054c0a8819b01f6038c00386c500da407416f81271bce3eca003c199028e066c07d80e3012a0f9403681c5000d025604a85b302150256071808f017a123c1a08dd701f6038c02880a107da48fc88d408f87420664011856d016d020e031810a80fb029c1964073801203d400b406b805e02e2021c5290146010a027c1c9013d010e18e835b009e01bc015852900c601a42e284c103be010a033c2e70d1e00d2021c06f01660c7401192af000a474c33e85a30d2e027439680430212057c1d18230805702cc38c852900c6045439086a300d20d6c051802300561714027c04f07ea043472c404f9afe11bc6bc402b8946129403984590055012e2be85890122023c57c40338f964b32018c28502420ad200fc0050a39007601b8094802f005c0028121015d005e18e8005809e005c02d8067002e0014027801d009e002406d4005800a00249c180dc802f013c00480350046019c00f804f002e0ad436b90dd021a3cd200fc04f009600cc027801f056a1b7c0278009002e0caa00fc04f0012007c36a86df08de41b200fc04f0569005e002804f003d0046035843f02ed0016027800500d2004496d8039002d0046002803900210016002803b009e00c40908016806300ec008c04f028a0a82002c00502fe18ac027801100ae008a008c17f0c56188c0259325001200c403e804f11fe116c032826b230e0ad401a80eb00220242002c00500ce013c02b80090cde19cc06d801d850a1b5c07084030105001604c802900ce00140278009056a00d4011801d04ba4594075c6d702f500760278023255e012c0798029001214a42b38243007e049400e8243064e08ba04cc0670096013c0084067809e012c01940058012171400286a10b8a00f40e5819f078606840ce804b009e019c01580a900a2050c011806501d6006408e80110259019e04c8051001200140ce804b00cd00ce0198057013627f2019c31d0a3a00cc091411380c60252019c0330226008c004833b255e191406e4035806a41a40868ef2825b02442bf817a822700cc02b40af827202ba084c347243d0386041810d1e41035e33880b6814f01a411d85690225021601b810a80eb038409684570ce60bc404980210156011c2db8075243a08742b6839f278e07bc11381e90212341c0f88a4504921e240e8407580d224fc09680b901ae0384178802100ea3ffc207839f0332088407a8711021215b43e780a7048a021470040758042038409680ab036a01a44868a050012) (q (ReplayFast.packedGroup 4 0x452c03c801511ce10b40238117058e18a4062823f060a003c00f4013800a000c6b5857d1581002e002838307a6000c00092c3259a243409580770e66002c0098ab7114615f441b8af910a20d242218aa503aa18a4062800f8fb6003a009c0050016000c48680770e664b3405692c3025600041c183d30d7a2a9400983691245004e0028383154a041c00d86cd15e5002e0028003121a01dc39992c302560e0c00680270bae1aa451f88e7085a15f44678117058e0b344198351019245e417481fb0016273c8a58a9e80170014966800115262ac431480c50076003a001c0050006104c006802701360f4c06c8a3f11b6215c0df800b14d2452c0b9857d00ee24fc53583f30706248c473801714cd002e00281bf001a009c04d80d9147e236c42b82f90a56045c5338055000a104c06c838905fa06fc00680270026068c0054017887a045a001c0050006104c043800d004e026c06c800b86120582001c005001600340438001259a2434932807b00ee07540118003001e15f4002800d004e2be41848aec8017002c1cf8199259a18f40cd400b800a0034013914b082605cc2e780870136002c0224015800a0e0c1c48a691ad62a9a008c7a9001b00bc05c8005004a104c0068011003a005c08b8015016600ac02187fb138600c435580d8802f) (ReplayFast.packedGroup 3 0x21ec0058003155229dc55c870f28a61b2c53692210bea24cc2268008801700140068027093e000407e806f159e041429e8a55108a24342fa8a6c80070014000809b01be003401392e5119e21ec5668301010e0234541800314aa243453683ab087a2a5a001c02f000a000404d80df001a009c566808d15060fa418080870006018c29480b300de094c197828b069e014a001c005026200060088005001a009c2eb80031ad6002c1f883ad07e62794a02862900ee000455f80130082127c2f88119119e2114291810e801700bc002800d004e175c0018d6b0352002c00092cd121a1044563804100ee1aa446d88570026))) (q (ReplayFast.packedGroup 2 0x1400680270002037c46792e4801300240028108801300bc0028001159a000c03b85f1001a009c04d80df0baa1d6424f83e125ca023406588cf15062b3c43d884500c6148c08780fd02362aa453b803d157235ac53683ab007e2a5a001c005001a009c000809b01be17543ac8acd093e033c972891f119e) (q (ReplayFast.packedGroup 1 0x2b3424f809b01be1d642ea800300ee17c40058009011a15f44228a83159e148c0178005001a018c0ce85c508224b34019898d0102383c02a88c68017) (ReplayFast.packedGroup 0 0x1010600a4002800100e20144003810080030014000800d004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39679 : (runProg 6 (evenMask 217) (s39679,get4 s39679 0) p39679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h44 h56 h60 h64 h68 h78 h80 h84 h98 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,Z7506,(R u1 Z3 1)⟩,⟨(R Z957 u20 20),Z4546,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1581 93),Z5292,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6358,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,Z7662,(R u65 Z233 65)⟩,⟨Z1141,(R Z4801 u8 8),Z1141,Z1141⟩,⟨(R u44 Z1832 44),Z5537,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2617 113),Z6658,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4013 u8 8),Z7804,(R u14 Z466 14)⟩,⟨Z1310,Z4922,Z1310,Z1310⟩,⟨(R u56 Z2033 56),Z5700,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R Z2942 u125 125),(R Z6830 u68 68),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u16 Z576 16),Z4230,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1419,Z5027,Z1419,Z1419⟩,⟨(R u44 Z2247 44),(R Z6010 u68 68),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3242 127),Z7103,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3543,Z7540,(R u65 Z28 65)⟩,⟨(R u84 Z1022 84),Z4604,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1643,Z5434,Z1643,Z1643⟩,⟨(R u113 Z2506 113),Z6430,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3741,(R Z7692 u98 98),(R Z294 u78 78)⟩,⟨Z1167,(R Z4820 u8 8),Z1167,Z1167⟩,⟨(R u45 Z1886 45),Z5570,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2734,(R Z6710 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z507 u78 78),Z4054,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1341,Z4957,Z1341,Z1341⟩,⟨(R (R Z2081 u103 103) u120 120),Z5733,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2992,(R Z6852 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4332,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1456 84),(R Z5214 u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2299 45),Z6082,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7203,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R Z7589 u98 98),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z4687,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6479,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z332,Z3855,Z7730,Z332⟩,⟨Z1197,(R Z4842 u8 8),Z1197,Z1197⟩,⟨Z1953,Z5612,Z1953,Z1953⟩,⟨(R Z2782 u120 120),(R Z6761 u68 68),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z536,(R Z4090 u103 103),Z536,Z536⟩,⟨Z1365,Z4979,Z1365,Z1365⟩,⟨(R u44 Z2151 44),(R Z5791 u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3049 u124 124),(R (R Z6877 u64 64) u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4403,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u93 Z1490 93),(R Z5239 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z6154,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3353,(R Z7249 u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,Z7641,(R u65 Z127 65)⟩,⟨Z1116,(R Z4746 u8 8),Z1116,Z1116⟩,⟨Z1815,Z5510,Z1815,Z1815⟩,⟨(R u49 Z2578 49),(R Z6562 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z402 u68 68),(R Z3975 u8 8),(R Z7759 u98 98),(R Z402 u68 68)⟩,⟨(R u84 Z1239 84),(R Z4866 u8 8),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1985,Z5654,Z1985,Z1985⟩,⟨(R u56 Z2856 56),(R Z6806 u68 68),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z558,Z4198,Z558,Z558⟩,⟨Z1400,Z5003,Z1400,Z1400⟩,⟨Z2209,(R Z5915 u98 98),Z2209,Z2209⟩,⟨(R Z3179 u64 64),(R Z6996 u98 98),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z901,Z4496,Z901,Z901⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5263,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2360 109),Z6222,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3455,(R Z7342 u64 64),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3505,Z7510,(R u1 Z8 1)⟩,⟨(R u84 Z967 84),Z4556,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1591 93),Z5301,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2475,Z6378,Z2475,Z2475⟩⟩,⟨⟨(R u14 Z255 14),Z3710,(R Z7666 u64 64),(R u14 Z255 14)⟩,⟨Z1145,(R (R Z4805 u8 8) u103 103),Z1145,Z1145⟩,⟨(R u44 Z1836 44),Z5546,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u84 Z2664 84),(R Z6670 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4020 u8 8) u103 103),(R Z7811 u64 64),(R u14 Z476 14)⟩,⟨Z1318,Z4926,Z1318,Z1318⟩,⟨Z2041,Z5711,Z2041,Z2041⟩,⟨Z2952,(R (R Z6838 u64 64) u68 68),Z2952,Z2952⟩⟩,⟨⟨(R u16 Z582 16),Z4236,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u60 Z1426 60),Z5036,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R Z6026 u64 64) u68 68),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R u127 Z3246 127),(R Z7129 u98 98),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7544,(R u65 Z32 65)⟩,⟨(R u84 Z1030 84),(R Z4630 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1653 u80 80),Z5438,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2510 113),(R Z6446 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3767,(R Z7704 u64 64),(R Z298 u78 78)⟩,⟨Z1172,(R Z4827 u8 8),Z1172,Z1172⟩,⟨(R Z1920 u103 103),Z5587,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2748 56),(R Z6734 u68 68),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z511 u78 78),Z4064,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1348,Z4961,Z1348,Z1348⟩,⟨(R u109 Z2110 109),Z5745,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2996 u124 124),(R Z6858 u68 68),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z724,Z4350,Z724,Z724⟩,⟨(R u29 Z1473 29),Z5220,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),(R Z6098 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3320,(R Z7214 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,Z7609,(R u1 Z89 1)⟩,⟨(R u93 Z1088 93),Z4704,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1736,(R Z5473 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2529 49),(R Z6494 u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z347,Z3864,(R Z7737 u98 98),Z347⟩,⟨Z1203,(R Z4849 u8 8),Z1203,Z1203⟩,⟨Z1965,Z5623,Z1965,Z1965⟩,⟨(R Z2786 u120 120),(R Z6771 u68 68),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z543,Z4095,Z543,Z543⟩,⟨Z1377,(R Z4983 u103 103),Z1377,Z1377⟩,⟨(R (R Z2183 u98 98) u108 108),Z5809,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6948,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4426,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u93 Z1496 93),Z5245,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),(R Z6166 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3366,Z7280,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3645,(R Z7646 u98 98),(R (R Z162 u8 8) u20 20)⟩,⟨Z1120,(R Z4771 u8 8),Z1120,Z1120⟩,⟨(R u44 Z1820 44),Z5519,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2589 49),Z6582,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z406,(R Z3984 u8 8),(R (R Z7765 u64 64) u98 98),Z406⟩,⟨Z1254,(R Z4871 u8 8),Z1254,Z1254⟩,⟨Z1994,Z5666,Z1994,Z1994⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6815 u68 68),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z562,Z4206,Z562,Z562⟩,⟨Z1404,Z5007,Z1404,Z1404⟩,⟨Z2231,(R Z5958 u68 68),Z2231,Z2231⟩,⟨Z3183,Z7011,Z3183,Z3183⟩⟩,⟨⟨(R u84 Z920 84),Z4518,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1531 93),Z5270,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z6246,Z2382,Z2382⟩,⟨Z3462,(R Z7369 u64 64),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R Z7521 u64 64),(R u65 Z20 65)⟩,⟨(R u84 Z971 84),Z4567,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5421,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2485 u80 80),(R Z6398 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z270 u8 8),Z3722,Z7679,(R Z270 u8 8)⟩,⟨Z1149,(R Z4811 u8 8),Z1149,Z1149⟩,⟨(R (R Z1865 u98 98) u108 108),Z5554,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u49 Z2682 49),Z6683,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z488,(R Z4027 u8 8),Z7840,Z488⟩,⟨Z1327,Z4930,Z1327,Z1327⟩,⟨(R Z2052 u8 8),Z5718,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u60 Z2962 60),(R (R Z6843 u68 68) u98 98),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z594,Z4314,Z594,Z594⟩,⟨(R u84 Z1441 84),Z5045,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2257 44),Z6050,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7149,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,Z7559,(R u1 Z37 1)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4651,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R Z1657 u80 80),Z5449,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2514 113),(R Z6455 u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z316,Z3826,Z7718,Z316⟩,⟨Z1180,(R Z4831 u8 8),Z1180,Z1180⟩,⟨Z1940,Z5598,Z1940,Z1940⟩,⟨Z2768,(R Z6745 u68 68),Z2768,Z2768⟩⟩,⟨⟨Z522,Z4074,Z522,Z522⟩,⟨Z1354,Z4968,Z1354,Z1354⟩,⟨(R u109 Z2122 109),(R Z5762 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3003 60),(R (R Z6862 u64 64) u68 68),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z768,Z4364,Z768,Z768⟩,⟨(R u29 Z1479 29),Z5225,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2313 109),Z6118,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3331,(R Z7237 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,Z7625,(R u1 Z99 1)⟩,⟨Z1098,(R Z4738 u8 8),Z1098,Z1098⟩,⟨Z1788,Z5479,Z1788,Z1788⟩,⟨(R u113 Z2549 113),Z6514,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3874,(R Z7743 u98 98),(R Z351 u103 103)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4853 u8 8),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z1972 u98 98),(R Z5630 u103 103),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u127 Z2831 127),(R (R Z6778 u64 64) u68 68),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z547,Z4103,Z547,Z547⟩,⟨Z1383,Z4989,Z1383,Z1383⟩,⟨(R Z2187 u98 98),(R Z5823 u103 103),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u60 Z3067 60),Z6966,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4450,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),Z5252,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),Z6186,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3385,Z7290,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3671,(R Z7650 u98 98),(R (R Z166 u8 8) u20 20)⟩,⟨Z1127,(R Z4775 u8 8),Z1127,Z1127⟩,⟨Z1824,Z5526,Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z6598 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3994 u8 8),Z7772,(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),(R (R Z4878 u8 8) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1999,Z5675,Z1999,Z1999⟩,⟨(R u49 Z2895 49),(R Z6821 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z566 16),Z4212,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1409,Z5014,Z1409,Z1409⟩,⟨(R Z2237 u108 108),(R Z5978 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3198,Z7029,Z3198,Z3198⟩⟩,⟨⟨(R u84 Z924 84),Z4526,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1553,Z5278,Z1553,Z1553⟩,⟨(R u45 Z2393 45),Z6262,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3467,(R Z7391 u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R Z7528 u98 98),(R u65 Z24 65)⟩,⟨(R u84 Z1016 84),(R Z4591 u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1628 u64 64),Z5425,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2493 49),(R Z6410 u98 98),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z285,Z3735,(R Z7687 u64 64),Z285⟩,⟨Z1158,(R Z4816 u8 8),Z1158,Z1158⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5561 u103 103),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2719 113),Z6694,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z500,(R Z4032 u8 8),Z7846,Z500⟩,⟨Z1332,Z4952,Z1332,Z1332⟩,⟨Z2074,(R Z5726 u103 103),Z2074,Z2074⟩,⟨Z2982,(R (R (R Z6847 u64 64) u68 68) u98 98),Z2982,Z2982⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4322,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u84 Z1447 84),Z5210,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6066,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R u127 Z3293 127),Z7165,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3577,Z7575,(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z4666,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z6470,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3831,Z7724,(R Z323 u8 8)⟩,⟨Z1190,(R Z4838 u8 8),Z1190,Z1190⟩,⟨Z1947,Z5606,Z1947,Z1947⟩,⟨Z2778,(R (R Z6754 u68 68) u98 98),Z2778,Z2778⟩⟩,⟨⟨Z529,Z4082,Z529,Z529⟩,⟨Z1358,Z4972,Z1358,Z1358⟩,⟨(R u44 Z2140 44),Z5772,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3038 127),(R (R Z6873 u64 64) u68 68),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z774 u80 80),Z4387,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1485 93),Z5233,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6134,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,Z7244,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,Z7637,(R u1 Z103 1)⟩,⟨Z1108,(R Z4742 u8 8),Z1108,Z1108⟩,⟨Z1811,Z5492,Z1811,Z1811⟩,⟨(R u113 Z2555 113),(R Z6546 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z389,Z3878,(R (R Z7747 u64 64) u98 98),Z389⟩,⟨(R u84 Z1232 84),(R (R Z4860 u8 8) u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z1976 u98 98),Z5638,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u56 Z2846 56),(R Z6798 u68 68),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z554,Z4116,Z554,Z554⟩,⟨Z1391,(R Z4994 u103 103),Z1391,Z1391⟩,⟨(R u44 Z2197 44),Z5841,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6979,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4470,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5259,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6202,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3422,Z7312,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z218 u13 13),Z3679,Z7655,(R Z218 u13 13)⟩,⟨Z1137,(R Z4779 u8 8),Z1137,Z1137⟩,⟨Z1828,Z5533,Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z6614,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4006 u8 8),Z7789,(R u65 Z452 65)⟩,⟨(R u93 Z1299 93),(R Z4887 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2003,Z5688,Z2003,Z2003⟩,⟨(R u113 Z2928 113),(R Z6826 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4222 u103 103),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1413,(R Z5021 u103 103),Z1413,Z1413⟩,⟨Z2241,(R (R Z5990 u68 68) u98 98),Z2241,Z2241⟩,⟨(R Z3206 u125 125),Z7083,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z934,Z4533,Z934,Z934⟩,⟨(R u29 Z1564 29),(R Z5285 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6282,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3489,Z7501,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,Z7507,(R u1 Z4 1)⟩,⟨(R Z958 u20 20),Z4547,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1582 93),Z5293,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,(R Z6362 u98 98),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z239 65),Z3686,Z7663,(R u65 Z239 65)⟩,⟨Z1142,(R Z4802 u8 8),Z1142,Z1142⟩,⟨(R u44 Z1833 44),Z5540,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2628,Z6662,Z2628,Z2628⟩⟩,⟨⟨(R u14 Z471 14),(R Z4015 u8 8),Z7808,(R u14 Z471 14)⟩,⟨Z1311,Z4923,Z1311,Z1311⟩,⟨Z2035,Z5708,Z2035,Z2035⟩,⟨Z2946,(R Z6831 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4233,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u60 Z1420 60),(R Z5030 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z6014 u68 68),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u127 Z3243 127),(R Z7108 u98 98),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,Z7541,(R u65 Z29 65)⟩,⟨(R u84 Z1024 84),Z4616,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1645,(R Z5435 u103 103),Z1645,Z1645⟩,⟨(R u113 Z2507 113),Z6434,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3756,(R (R Z7696 u64 64) u98 98),(R Z295 u78 78)⟩,⟨Z1169,(R Z4821 u8 8),Z1169,Z1169⟩,⟨(R u109 Z1905 109),Z5572,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2738 56),(R Z6723 u68 68),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4055,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1342,(R Z4958 u103 103),Z1342,Z1342⟩,⟨Z2083,Z5736,Z2083,Z2083⟩,⟨(R Z2993 u124 124),(R Z6853 u68 68),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4334,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R Z1462 u124 124),Z5215,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2300 45),Z6086,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3317,Z7207,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,(R Z7592 u98 98),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z4701,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1723,Z5466,Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z6482,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z334,Z3859,(R Z7733 u98 98),Z334⟩,⟨Z1198,(R Z4843 u8 8),Z1198,Z1198⟩,⟨Z1954,Z5615,Z1954,Z1954⟩,⟨(R Z2783 u120 120),(R Z6765 u68 68),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z539,(R Z4091 u103 103),Z539,Z539⟩,⟨Z1368,Z4980,Z1368,Z1368⟩,⟨Z2156,Z5796,Z2156,Z2156⟩,⟨(R u60 Z3054 60),(R (R Z6882 u64 64) u68 68),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z783 16),Z4404,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1491 93),Z5240,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6155,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3355,(R Z7254 u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z7642 u64 64),(R u65 Z128 65)⟩,⟨Z1117,(R Z4749 u8 8),Z1117,Z1117⟩,⟨(R Z1817 u103 103),Z5514,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z6566 u64 64) u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z403 u80 80),(R Z3976 u8 8),(R Z7760 u98 98),(R Z403 u80 80)⟩,⟨Z1241,(R (R Z4868 u8 8) u103 103),Z1241,Z1241⟩,⟨Z1987,Z5657,Z1987,Z1987⟩,⟨(R u56 Z2859 56),(R (R Z6808 u68 68) u98 98),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z559,Z4199,Z559,Z559⟩,⟨Z1401,(R Z5004 u103 103),Z1401,Z1401⟩,⟨Z2215,Z5935,Z2215,Z2215⟩,⟨(R Z3180 u64 64),Z7001,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z904 u20 20),Z4514,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1527 93),Z5266,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),Z6226,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3456,Z7345,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R Z7511 u64 64),(R u1 Z12 1)⟩,⟨(R u84 Z968 84),(R Z4559 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5305,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R Z2482 u108 108),Z6382,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u14 Z264 14),Z3715,Z7676,(R u14 Z264 14)⟩,⟨Z1146,(R Z4806 u8 8),Z1146,Z1146⟩,⟨Z1837,Z5549,Z1837,Z1837⟩,⟨(R u84 Z2670 84),Z6674,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4023 u8 8),Z7815,(R u14 Z477 14)⟩,⟨Z1321,Z4927,Z1321,Z1321⟩,⟨(R u56 Z2042 56),Z5712,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u60 Z2958 60),(R (R Z6839 u68 68) u98 98),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4246,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u60 Z1429 60),Z5037,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u44 Z2253 44),Z6030,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u127 Z3254 127),(R Z7132 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R Z7545 u64 64),(R u65 Z34 65)⟩,⟨(R u84 Z1033 84),(R Z4631 u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1654,Z5441,Z1654,Z1654⟩,⟨(R u113 Z2511 113),Z6450,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3773,Z7707,(R Z299 u78 78)⟩,⟨Z1173,(R Z4828 u8 8),Z1173,Z1173⟩,⟨Z1924,Z5592,Z1924,Z1924⟩,⟨(R u56 Z2749 56),(R Z6736 u68 68),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z512,Z4066,Z512,Z512⟩,⟨Z1349,Z4964,Z1349,Z1349⟩,⟨(R u109 Z2115 109),Z5754,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2997,(R Z6859 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u16 Z729 16),Z4351,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1474 29),Z5222,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2307 45),Z6102,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3325,Z7224,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,Z7610,(R u1 Z90 1)⟩,⟨Z1091,(R Z4734 u8 8),Z1091,Z1091⟩,⟨Z1737,Z5474,Z1737,Z1737⟩,⟨(R u49 Z2530 49),Z6498,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3866,(R Z7738 u98 98),(R Z348 u103 103)⟩,⟨(R u56 Z1205 56),(R Z4850 u8 8),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1966,(R Z5625 u103 103),Z1966,Z1966⟩,⟨Z2787,(R Z6774 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z544,Z4096,Z544,Z544⟩,⟨Z1380,Z4984,Z1380,Z1380⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5817 u103 103),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u60 Z3061 60),Z6951,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4434,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5247,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2332 45),Z6170,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3373,Z7284,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3647,(R Z7647 u98 98),(R Z163 u8 8)⟩,⟨Z1121,(R Z4772 u8 8),Z1121,Z1121⟩,⟨Z1821,Z5522,Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6586,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3990 u8 8),(R (R Z7767 u64 64) u98 98),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),(R Z4874 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1995,Z5667,Z1995,Z1995⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z6818 u68 68),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z563,Z4207,Z563,Z563⟩,⟨Z1406,Z5010,Z1406,Z1406⟩,⟨Z2232,(R Z5962 u68 68),Z2232,Z2232⟩,⟨Z3195,Z7012,Z3195,Z3195⟩⟩,⟨⟨(R u84 Z921 84),Z4519,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1533 93),Z5272,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z6250,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,Z7375,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,(R Z7522 u98 98),(R u65 Z21 65)⟩,⟨Z979,Z4572,Z979,Z979⟩,⟨Z1606,Z5422,Z1606,Z1606⟩,⟨(R (R Z2486 u80 80) u108 108),Z6402,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z276,Z3726,Z7680,Z276⟩,⟨Z1153,(R Z4813 u8 8),Z1153,Z1153⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),Z5557,(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨(R u113 Z2708 113),(R Z6686 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z489,(R Z4028 u8 8),(R Z7841 u64 64),Z489⟩,⟨Z1328,Z4931,Z1328,Z1328⟩,⟨Z2067,Z5719,Z2067,Z2067⟩,⟨Z2965,(R (R Z6844 u68 68) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4316,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1442,Z5049,Z1442,Z1442⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6054,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7151 u64 64),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R Z7560 u64 64),(R u1 Z38 1)⟩,⟨(R u84 (R Z1040 u68 68) 84),Z4654,(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨(R Z1658 u80 80),Z5452,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2515 113),Z6458,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z319,Z3827,Z7720,Z319⟩,⟨Z1184,(R Z4832 u8 8),Z1184,Z1184⟩,⟨Z1943,Z5601,Z1943,Z1943⟩,⟨Z2769,(R Z6748 u68 68),Z2769,Z2769⟩⟩,⟨⟨Z524,Z4078,Z524,Z524⟩,⟨Z1355,Z4969,Z1355,Z1355⟩,⟨Z2133,(R Z5763 u103 103),Z2133,Z2133⟩,⟨(R u60 Z3009 60),(R Z6869 u68 68),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4374,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1481 29),Z5228,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2314 109),Z6122,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,Z7240,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,(R Z7626 u64 64),(R u1 Z100 1)⟩,⟨Z1101,(R Z4739 u8 8),Z1101,Z1101⟩,⟨Z1789,(R Z5483 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z6518,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3875,(R Z7744 u98 98),(R Z352 u103 103)⟩,⟨(R u84 Z1228 84),(R Z4854 u8 8),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1973 u98 98),Z5632,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6794 u68 68),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z548,Z4104,Z548,Z548⟩,⟨Z1384,Z4991,Z1384,Z1384⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5826 u103 103),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6971,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4451,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5253,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6190,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3405,(R Z7291 u64 64),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3672,(R (R Z7651 u64 64) u98 98),(R (R Z167 u8 8) u20 20)⟩,⟨Z1128,(R (R Z4776 u8 8) u103 103),Z1128,Z1128⟩,⟨Z1825,Z5527,Z1825,Z1825⟩,⟨(R u113 Z2604 113),Z6606,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3996 u8 8),Z7773,(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),(R (R Z4881 u8 8) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2000,(R Z5681 u103 103),Z2000,Z2000⟩,⟨Z2916,(R Z6823 u68 68),Z2916,Z2916⟩⟩,⟨⟨Z567,Z4215,Z567,Z567⟩,⟨Z1410,Z5015,Z1410,Z1410⟩,⟨(R Z2238 u108 108),(R Z5982 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3199,(R Z7030 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z926,Z4527,Z926,Z926⟩,⟨(R u29 Z1554 29),Z5279,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6270,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3470,Z7489,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,(R (R Z7530 u64 64) u98 98),(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),(R Z4592 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1637,Z5426,Z1637,Z1637⟩,⟨(R u49 Z2494 49),Z6414,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z286,Z3737,(R Z7688 u98 98),Z286⟩,⟨Z1160,(R Z4817 u8 8),Z1160,Z1160⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R Z5564 u103 103),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨(R u113 Z2720 113),(R Z6698 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z501,(R Z4042 u8 8),(R Z7847 u64 64),Z501⟩,⟨Z1333,Z4953,Z1333,Z1333⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5727 u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2989,(R Z6848 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4324,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u84 Z1450 84),Z5211,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u44 Z2264 44),Z6070,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u127 Z3294 127),(R Z7166 u64 64),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,Z7580,(R u1 Z44 1)⟩,⟨(R u29 Z1056 29),Z4667,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z6474,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z328,Z3832,Z7725,Z328⟩,⟨Z1193,(R Z4839 u8 8),Z1193,Z1193⟩,⟨Z1948,Z5608,Z1948,Z1948⟩,⟨Z2779,(R Z6755 u68 68),Z2779,Z2779⟩⟩,⟨⟨Z530,Z4084,Z530,Z530⟩,⟨Z1359,Z4973,Z1359,Z1359⟩,⟨Z2144,Z5774,Z2144,Z2144⟩,⟨(R u127 Z3042 127),(R Z6874 u68 68),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z776,Z4388,Z776,Z776⟩,⟨(R u93 Z1486 93),Z5236,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6138,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3341,Z7245,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,Z7638,(R u1 Z104 1)⟩,⟨Z1111,(R (R Z4743 u8 8) u103 103),Z1111,Z1111⟩,⟨(R Z1812 u103 103),Z5494,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2557 113),(R Z6550 u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z395,Z3879,(R Z7754 u98 98),Z395⟩,⟨(R u84 Z1233 84),(R Z4861 u8 8),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1981,Z5641,Z1981,Z1981⟩,⟨(R u56 Z2847 56),(R Z6801 u68 68),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z555,Z4194,Z555,Z555⟩,⟨Z1394,Z4997,Z1394,Z1394⟩,⟨(R u44 Z2198 44),Z5845,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6981 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4493,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),(R Z5260 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),Z6210,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3451,(R Z7319 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3680,Z7656,(R u65 Z221 65)⟩,⟨Z1138,(R Z4782 u8 8),Z1138,Z1138⟩,⟨(R u44 Z1829 44),(R Z5534 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2614 113),Z6622,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,(R Z4007 u8 8),(R Z7790 u64 64),Z455⟩,⟨Z1304,(R Z4889 u8 8),Z1304,Z1304⟩,⟨Z2030,Z5691,Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R Z6827 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R Z4223 u103 103),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1414,Z5022,Z1414,Z1414⟩,⟨(R u44 Z2243 44),(R Z5994 u68 68),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3207 u125 125),(R Z7085 u98 98),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z936,Z4534,Z936,Z936⟩,⟨(R u29 Z1565 29),(R Z5286 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z6286,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3491,(R Z7502 u98 98),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,Z7508,(R u1 Z6 1)⟩,⟨(R Z959 u20 20),Z4553,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5296,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6366,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z244,Z3688,Z7664,Z244⟩,⟨Z1143,(R Z4803 u8 8),Z1143,Z1143⟩,⟨Z1834,Z5544,Z1834,Z1834⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6666,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4016 u8 8),Z7809,(R u14 Z472 14)⟩,⟨Z1315,Z4924,Z1315,Z1315⟩,⟨(R u56 Z2036 56),(R Z5709 u103 103),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u60 Z2949 60),(R Z6833 u68 68),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z579,Z4234,Z579,Z579⟩,⟨(R u60 Z1423 60),(R Z5031 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6018 u68 68),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u127 Z3244 127),(R Z7117 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,Z7542,(R u65 Z30 65)⟩,⟨(R u84 Z1026 84),(R Z4623 u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1647,Z5436,Z1647,Z1647⟩,⟨(R u113 Z2508 113),Z6438,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z296,Z3763,Z7697,Z296⟩,⟨Z1170,(R Z4824 u8 8),Z1170,Z1170⟩,⟨(R u109 Z1906 109),Z5575,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2745 56),(R Z6725 u68 68),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z509,Z4056,Z509,Z509⟩,⟨Z1343,Z4959,Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z5738,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2994 u124 124),(R (R Z6855 u64 64) u68 68),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4336,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u29 Z1469 29),Z5216,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2302 45),Z6090,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3318,Z7210,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3594,Z7597,(R (R Z87 u68 68) u98 98)⟩,⟨(R u93 Z1082 93),Z4702,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1734,Z5468,Z1734,Z1734⟩,⟨(R u49 Z2526 49),Z6486,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z340,Z3860,(R Z7735 u98 98),Z340⟩,⟨Z1199,(R Z4844 u8 8),Z1199,Z1199⟩,⟨Z1960,Z5618,Z1960,Z1960⟩,⟨(R Z2784 u120 120),(R Z6768 u68 68),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z541,(R Z4092 u103 103),Z541,Z541⟩,⟨Z1369,Z4981,Z1369,Z1369⟩,⟨Z2161,Z5802,Z2161,Z2161⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6912,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u16 Z784 16),Z4415,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1493 93),Z5241,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6158,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3357,Z7257,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R Z7643 u98 98),(R u65 Z129 65)⟩,⟨Z1118,(R Z4769 u8 8),Z1118,Z1118⟩,⟨Z1818,Z5515,Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z6570,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R Z3982 u8 8),(R Z7761 u98 98),(R (R Z404 u68 68) u80 80)⟩,⟨(R u84 Z1244 84),(R Z4869 u8 8),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1989,Z5658,Z1989,Z1989⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6810 u68 68),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z560,Z4202,Z560,Z560⟩,⟨Z1402,Z5005,Z1402,Z1402⟩,⟨Z2229,Z5939,Z2229,Z2229⟩,⟨(R Z3181 u64 64),Z7003,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4515,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1528 93),Z5268,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z6238,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3458,Z7351,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,Z7514,(R u1 Z18 1)⟩,⟨(R u84 Z969 84),(R Z4560 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1593 93),Z5418,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6386,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u14 Z265 14),Z3716,(R Z7677 u64 64),(R u14 Z265 14)⟩,⟨Z1147,(R Z4807 u8 8),Z1147,Z1147⟩,⟨(R u44 Z1838 44),Z5552,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6678,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4024 u8 8),Z7834,(R u14 Z478 14)⟩,⟨Z1322,Z4928,Z1322,Z1322⟩,⟨(R u56 Z2044 56),Z5715,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z2959 60),(R (R Z6840 u68 68) u98 98),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4247,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u60 Z1432 60),Z5040,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6038,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R u127 Z3255 127),(R (R Z7136 u64 64) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R Z7556 u64 64),Z35⟩,⟨(R u84 (R Z1036 u68 68) 84),(R Z4632 u103 103),(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨(R Z1655 u80 80),Z5443,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),Z6451,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z3774,Z7709,Z300⟩,⟨Z1174,(R Z4829 u8 8),Z1174,Z1174⟩,⟨Z1936,Z5593,Z1936,Z1936⟩,⟨(R u56 Z2750 56),(R (R Z6738 u68 68) u98 98),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z518,Z4067,Z518,Z518⟩,⟨Z1350,Z4966,Z1350,Z1350⟩,⟨(R u109 Z2116 109),Z5759,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2998 u124 124),(R Z6860 u68 68),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z750 u13 13),Z4352,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1476 29),Z5223,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2309 45),Z6106,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3327,Z7233,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,Z7623,(R u1 Z91 1)⟩,⟨Z1095,(R Z4736 u8 8),Z1095,Z1095⟩,⟨Z1765,Z5475,Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z6502,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3868,(R (R Z7740 u64 64) u98 98),(R Z349 u103 103)⟩,⟨(R u56 Z1210 56),(R (R Z4851 u8 8) u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1970,(R Z5626 u103 103),Z1970,Z1970⟩,⟨(R u56 Z2797 56),(R Z6775 u68 68),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z545,Z4098,Z545,Z545⟩,⟨Z1381,Z4985,Z1381,Z1381⟩,⟨(R Z2185 u108 108),(R Z5818 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6954,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4436,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1500,Z5248,Z1500,Z1500⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6178,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3375,Z7285,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3649,(R Z7648 u98 98),(R (R Z164 u8 8) u20 20)⟩,⟨Z1122,(R Z4773 u8 8),Z1122,Z1122⟩,⟨Z1822,(R Z5524 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6590,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z429 u13 13),(R Z3991 u8 8),Z7770,(R Z429 u13 13)⟩,⟨(R u29 Z1260 29),(R (R Z4876 u8 8) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1996,Z5670,Z1996,Z1996⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z6819 u68 68) u98 98),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z564,Z4210,Z564,Z564⟩,⟨Z1407,Z5012,Z1407,Z1407⟩,⟨Z2235,(R Z5966 u68 68),Z2235,Z2235⟩,⟨Z3196,Z7027,Z3196,Z3196⟩⟩,⟨⟨(R u84 Z922 84),(R Z4522 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1535 93),Z5275,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2384 45),(R Z6254 u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3464,(R Z7376 u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R Z7523 u98 98),(R u65 Z22 65)⟩,⟨Z980,Z4583,Z980,Z980⟩,⟨(R u16 Z1612 16),(R Z5423 u103 103),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6403,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z277,Z3729,(R Z7681 u64 64),Z277⟩,⟨Z1154,(R Z4814 u8 8),Z1154,Z1154⟩,⟨(R (R Z1867 u68 68) u98 98),(R Z5559 u103 103),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u113 Z2713 113),(R Z6687 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z495,(R Z4030 u8 8),(R Z7842 u64 64),Z495⟩,⟨Z1329,Z4932,Z1329,Z1329⟩,⟨Z2069,Z5720,Z2069,Z2069⟩,⟨Z2978,(R (R Z6845 u68 68) u98 98),Z2978,Z2978⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4318,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u84 Z1444 84),Z5208,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6058,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7162 u64 64),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R Z7565 u64 64),(R u1 Z39 1)⟩,⟨(R u84 (R Z1041 u68 68) 84),Z4655,(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5454,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6462,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z320,Z3829,Z7721,Z320⟩,⟨Z1186,(R Z4833 u8 8),Z1186,Z1186⟩,⟨Z1945,Z5602,Z1945,Z1945⟩,⟨Z2770,(R Z6752 u68 68),Z2770,Z2770⟩⟩,⟨⟨Z525,Z4079,Z525,Z525⟩,⟨Z1356,Z4970,Z1356,Z1356⟩,⟨Z2136,(R Z5766 u103 103),Z2136,Z2136⟩,⟨(R Z3025 u63 63),(R Z6870 u68 68),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z772 u80 80),Z4378,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5229,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2315 109),Z6126,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,Z7242,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,Z7627,(R u1 Z101 1)⟩,⟨Z1106,(R Z4740 u8 8),Z1106,Z1106⟩,⟨Z1799,Z5488,Z1799,Z1799⟩,⟨(R u113 Z2552 113),(R Z6534 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z382,Z3876,(R Z7745 u98 98),Z382⟩,⟨Z1229,(R Z4857 u8 8),Z1229,Z1229⟩,⟨Z1974,Z5633,Z1974,Z1974⟩,⟨(R u56 Z2841 56),(R (R Z6796 u68 68) u98 98),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z550,Z4114,Z550,Z550⟩,⟨Z1385,Z4992,Z1385,Z1385⟩,⟨Z2189,(R Z5830 u103 103),Z2189,Z2189⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z6972 u98 98),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4452,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),Z5256,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),(R Z6194 u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3408,Z7308,Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z194,Z3675,Z7652,Z194⟩,⟨Z1132,(R Z4777 u8 8),Z1132,Z1132⟩,⟨(R u44 Z1826 44),Z5530,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2605 113),Z6610,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3998 u8 8),Z7774,(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),(R Z4883 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2001,(R Z5682 u103 103),Z2001,Z2001⟩,⟨(R u113 Z2921 113),(R Z6824 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z568,Z4218,Z568,Z568⟩,⟨Z1411,Z5016,Z1411,Z1411⟩,⟨(R Z2239 u108 108),(R Z5983 u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3202,(R Z7058 u98 98),Z3202,Z3202⟩⟩,⟨⟨Z927,Z4530,Z927,Z927⟩,⟨(R u29 Z1555 29),Z5280,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2397 45),Z6274,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3471,Z7493,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,Z7531,(R u65 Z26 65)⟩,⟨(R u84 Z1019 84),Z4595,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1639,Z5429,Z1639,Z1639⟩,⟨(R u49 Z2497 49),Z6418,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z289,Z3738,(R Z7689 u98 98),Z289⟩,⟨Z1161,(R (R Z4818 u8 8) u103 103),Z1161,Z1161⟩,⟨Z1871,Z5566,Z1871,Z1871⟩,⟨(R u113 Z2726 113),Z6702,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z505,(R Z4043 u8 8),(R Z7848 u64 64),Z505⟩,⟨Z1335,Z4955,Z1335,Z1335⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5730 u103 103),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2990,(R Z6850 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4326,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1451,Z5212,Z1451,Z1451⟩,⟨(R u45 Z2297 45),Z6071,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 Z3300 127),Z7180,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R Z7587 u64 64),(R u1 Z45 1)⟩,⟨(R u29 Z1057 29),Z4675,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6475,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z329,Z3835,(R Z7726 u64 64),Z329⟩,⟨Z1195,(R Z4840 u8 8),Z1195,Z1195⟩,⟨Z1949,(R Z5609 u103 103),Z1949,Z1949⟩,⟨Z2780,(R Z6756 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z531,Z4087,Z531,Z531⟩,⟨Z1360,Z4974,Z1360,Z1360⟩,⟨Z2145,Z5777,Z2145,Z2145⟩,⟨(R u127 Z3043 127),(R Z6875 u68 68),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4392 u103 103),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u93 Z1487 93),Z5237,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z6146,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,Z7246,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,Z7639,(R u65 Z125 65)⟩,⟨Z1112,(R Z4744 u8 8),Z1112,Z1112⟩,⟨(R Z1813 u103 103),Z5497,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2575,(R Z6554 u98 98),Z2575,Z2575⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z3881,(R Z7755 u98 98),(R (R Z400 u68 68) u80 80)⟩,⟨Z1235,(R Z4862 u8 8),Z1235,Z1235⟩,⟨Z1983,Z5645,Z1983,Z1983⟩,⟨(R u56 Z2850 56),(R Z6803 u68 68),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z556,Z4195,Z556,Z556⟩,⟨Z1395,Z5000,Z1395,Z1395⟩,⟨(R u44 Z2199 44),Z5855,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6987,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z883,Z4494,Z883,Z883⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5261,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2357 109),Z6214,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3452,Z7339,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3682,(R Z7659 u64 64),(R u65 Z227 65)⟩,⟨Z1139,(R Z4799 u8 8),Z1139,Z1139⟩,⟨Z1830,Z5535,Z1830,Z1830⟩,⟨(R u113 Z2615 113),(R Z6626 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,(R Z4008 u8 8),(R Z7795 u64 64),Z459⟩,⟨Z1307,(R Z4892 u8 8),Z1307,Z1307⟩,⟨Z2031,Z5693,Z2031,Z2031⟩,⟨(R u113 Z2934 113),(R (R Z6828 u64 64) u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z573,Z4226,Z573,Z573⟩,⟨Z1416,Z5023,Z1416,Z1416⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z5998 u68 68),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R Z3208 u125 125),Z7087,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z953,Z4535,Z953,Z953⟩,⟨(R u29 Z1567 29),(R Z5287 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6350,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3495,Z7503,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,Z7509,(R u1 Z7 1)⟩,⟨(R Z960 u20 20),Z4555,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1590 93),Z5298,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2469,Z6370,Z2469,Z2469⟩⟩,⟨⟨Z247,Z3691,Z7665,Z247⟩,⟨Z1144,(R Z4804 u8 8),Z1144,Z1144⟩,⟨(R u44 Z1835 44),Z5545,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6667,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z475,(R (R Z4019 u8 8) u103 103),Z7810,Z475⟩,⟨Z1316,Z4925,Z1316,Z1316⟩,⟨(R u56 Z2038 56),Z5710,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u60 Z2950 60),(R Z6834 u68 68),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u44 Z580 44),Z4235,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1425,(R Z5034 u103 103),Z1425,Z1425⟩,⟨(R u44 Z2251 44),(R Z6022 u68 68),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3245 127),Z7120,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,Z7543,(R u65 Z31 65)⟩,⟨(R u84 Z1028 84),(R Z4627 u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1650,Z5437,Z1650,Z1650⟩,⟨(R u113 Z2509 113),Z6442,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3765,Z7699,(R Z297 u78 78)⟩,⟨Z1171,(R Z4826 u8 8),Z1171,Z1171⟩,⟨(R u109 Z1917 109),Z5579,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2747 56),(R Z6726 u68 68),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z510 u78 78),Z4062,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1347,Z4960,Z1347,Z1347⟩,⟨(R u45 Z2089 45),Z5741,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2995 u124 124),(R Z6857 u68 68),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4340 u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1470 29),Z5217,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2304 45),Z6094,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3319,Z7212,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z7599,Z88⟩,⟨(R u93 Z1083 93),Z4703,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1735,Z5471,Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R Z6490 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z343,Z3861,(R Z7736 u98 98),Z343⟩,⟨Z1201,(R Z4847 u8 8),Z1201,Z1201⟩,⟨Z1964,Z5620,Z1964,Z1964⟩,⟨Z2785,(R (R Z6769 u68 68) u98 98),Z2785,Z2785⟩⟩,⟨⟨Z542,Z4094,Z542,Z542⟩,⟨Z1374,Z4982,Z1374,Z1374⟩,⟨Z2181,Z5805,Z2181,Z2181⟩,⟨(R u60 Z3056 60),Z6947,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z787 16),Z4422,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1494 93),Z5242,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z6162,Z2329,Z2329⟩,⟨Z3359,(R Z7271 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R Z7644 u98 98),(R u65 Z130 65)⟩,⟨Z1119,(R Z4770 u8 8),Z1119,Z1119⟩,⟨Z1819,Z5516,Z1819,Z1819⟩,⟨(R u49 Z2588 49),Z6578,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R Z3983 u8 8),(R (R Z7762 u64 64) u98 98),(R (R Z405 u68 68) u80 80)⟩,⟨(R Z1251 u120 120),(R Z4870 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1990,Z5661,Z1990,Z1990⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z6813 u68 68),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z561,Z4203,Z561,Z561⟩,⟨Z1403,Z5006,Z1403,Z1403⟩,⟨Z2230,(R Z5954 u68 68),Z2230,Z2230⟩,⟨(R Z3182 u64 64),Z7004,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4516,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1530 93),(R Z5269 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2381 u78 78),Z6242,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3460,(R Z7354 u98 98),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,Z7517,(R u65 Z19 65)⟩,⟨(R u84 Z970 84),Z4564,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5419,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6390,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u14 Z267 14),Z3719,Z7678,(R u14 Z267 14)⟩,⟨Z1148,(R Z4808 u8 8),Z1148,Z1148⟩,⟨Z1850,Z5553,Z1850,Z1850⟩,⟨Z2681,Z6682,Z2681,Z2681⟩⟩,⟨⟨Z483,(R Z4026 u8 8),Z7835,Z483⟩,⟨Z1323,(R Z4929 u103 103),Z1323,Z1323⟩,⟨(R u56 Z2047 56),(R Z5717 u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u60 Z2961 60),(R (R Z6842 u68 68) u98 98),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u44 Z585 44),Z4248,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1440,Z5042,Z1440,Z1440⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6046,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7148,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3568,Z7558,(R u1 Z36 1)⟩,⟨(R u84 (R Z1038 u68 68) 84),(R Z4643 u103 103),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R Z1656 u80 80),Z5448,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2513 113),(R Z6454 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z314,Z3823,Z7710,Z314⟩,⟨Z1177,(R (R Z4830 u8 8) u103 103),Z1177,Z1177⟩,⟨Z1937,Z5596,Z1937,Z1937⟩,⟨Z2754,(R Z6743 u68 68),Z2754,Z2754⟩⟩,⟨⟨Z519,Z4070,Z519,Z519⟩,⟨Z1353,Z4967,Z1353,Z1353⟩,⟨(R u109 Z2121 109),(R Z5761 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R Z6861 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z767,Z4362,Z767,Z767⟩,⟨(R u29 Z1477 29),Z5224,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6114,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3328,Z7235,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z7624,(R u1 Z92 1)⟩,⟨Z1096,(R Z4737 u8 8),Z1096,Z1096⟩,⟨Z1770,Z5476,Z1770,Z1770⟩,⟨(R u49 Z2532 49),Z6510,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3873,(R Z7742 u98 98),(R Z350 u103 103)⟩,⟨(R u56 Z1216 56),(R Z4852 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z1971 u98 98),(R Z5627 u103 103),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u127 Z2828 127),(R Z6776 u68 68),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z546,Z4102,Z546,Z546⟩,⟨Z1382,Z4986,Z1382,Z1382⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5821 u103 103),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6956,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4442,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u29 Z1501 29),Z5251,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z6182,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3382,(R Z7286 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3651,(R Z7649 u98 98),(R Z165 u20 20)⟩,⟨Z1125,(R Z4774 u8 8),Z1125,Z1125⟩,⟨(R u44 Z1823 44),Z5525,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2602 113),Z6594,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3992 u8 8),Z7771,(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),(R (R Z4877 u8 8) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1998,Z5674,Z1998,Z1998⟩,⟨Z2893,(R Z6820 u68 68),Z2893,Z2893⟩⟩,⟨⟨Z565,Z4211,Z565,Z565⟩,⟨Z1408,(R Z5013 u103 103),Z1408,Z1408⟩,⟨(R Z2236 u108 108),(R Z5974 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3197,Z7028,Z3197,Z3197⟩⟩,⟨⟨(R u84 Z923 84),(R Z4523 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1552 u78 78),(R Z5277 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2386 45),Z6258,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3465,Z7390,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R Z7526 u98 98),(R u65 Z23 65)⟩,⟨Z988,Z4584,Z988,Z988⟩,⟨(R u16 Z1623 16),Z5424,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2490 49),Z6406,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z283,Z3733,(R Z7686 u64 64),Z283⟩,⟨Z1155,(R Z4815 u8 8),Z1155,Z1155⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R Z5560 u103 103),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R u113 Z2714 113),Z6690,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z499,(R Z4031 u8 8),Z7844,Z499⟩,⟨Z1330,Z4935,Z1330,Z1330⟩,⟨Z2071,Z5723,Z2071,Z2071⟩,⟨Z2979,(R (R Z6846 u68 68) u98 98),Z2979,Z2979⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4320,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1445,Z5209,Z1445,Z1445⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z6062 u98 98),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7163,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R Z7568 u98 98),(R u1 Z41 1)⟩,⟨Z1042,Z4656,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z6463,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3830,Z7723,(R Z321 u8 8)⟩,⟨Z1187,(R Z4836 u8 8),Z1187,Z1187⟩,⟨Z1946,Z5603,Z1946,Z1946⟩,⟨Z2777,(R Z6753 u68 68),Z2777,Z2777⟩⟩,⟨⟨Z528,Z4080,Z528,Z528⟩,⟨Z1357,(R Z4971 u103 103),Z1357,Z1357⟩,⟨(R u44 Z2138 44),Z5769,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3037 127),(R Z6871 u68 68),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z773 u80 80),Z4384,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1484 93),Z5230,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),(R Z6130 u98 98),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,Z7243,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,(R Z7633 u98 98),(R u1 Z102 1)⟩,⟨Z1107,(R Z4741 u8 8),Z1107,Z1107⟩,⟨Z1800,Z5489,Z1800,Z1800⟩,⟨(R u113 Z2553 113),(R Z6538 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z383,Z3877,(R Z7746 u98 98),Z383⟩,⟨Z1230,(R Z4859 u8 8),Z1230,Z1230⟩,⟨(R Z1975 u98 98),Z5636,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u56 Z2844 56),(R Z6797 u68 68),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z551,Z4115,Z551,Z551⟩,⟨Z1389,Z4993,Z1389,Z1389⟩,⟨(R u44 Z2191 44),Z5838,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6974,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4462,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5258,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6198,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3413,(R Z7310 u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3677,Z7654,(R u1 Z195 1)⟩,⟨Z1133,(R Z4778 u8 8),Z1133,Z1133⟩,⟨(R u44 Z1827 44),Z5532,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2612 113),Z6611,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4002 u8 8),Z7782,(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),(R Z4884 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2002,Z5687,Z2002,Z2002⟩,⟨(R u113 Z2927 113),(R Z6825 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u44 Z569 44),Z4219,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1412,Z5019,Z1412,Z1412⟩,⟨(R Z2240 u108 108),(R Z5986 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3205 u125 125),Z7060,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z928,Z4531,Z928,Z928⟩,⟨(R u29 Z1556 29),Z5283,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z6278,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3488,Z7496,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3542,(R Z7538 u64 64),(R u65 Z27 65)⟩,⟨(R u84 Z1020 84),Z4603,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1641,Z5433,Z1641,Z1641⟩,⟨(R u49 Z2505 49),Z6426,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z292,Z3739,(R Z7691 u98 98),Z292⟩,⟨Z1165,(R Z4819 u8 8),Z1165,Z1165⟩,⟨(R u45 Z1873 45),Z5567,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2731 u125 125),(R Z6706 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4044 u8 8),(R Z7852 u64 64),(R Z506 u78 78)⟩,⟨Z1337,Z4956,Z1337,Z1337⟩,⟨(R (R Z2080 u103 103) u120 120),Z5732,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2991,(R Z6851 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4328,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1453 84),Z5213,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2298 45),Z6078,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3306,Z7183,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R Z7588 u98 98),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z4676,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5462,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6478,Z2522,Z2522⟩⟩,⟨⟨Z331,Z3854,(R Z7729 u64 64),Z331⟩,⟨Z1196,(R (R Z4841 u8 8) u103 103),Z1196,Z1196⟩,⟨Z1950,Z5610,Z1950,Z1950⟩,⟨(R Z2781 u120 120),(R Z6759 u68 68),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z534,Z4088,Z534,Z534⟩,⟨Z1362,Z4977,Z1362,Z1362⟩,⟨(R u44 Z2150 44),Z5781,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3044 127),(R Z6876 u68 68),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4402,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u93 Z1489 93),Z5238,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6150,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,(R Z7248 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,Z7640,(R u65 Z126 65)⟩,⟨Z1114,(R Z4745 u8 8),Z1114,Z1114⟩,⟨(R Z1814 u103 103),Z5501,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2576 49),(R Z6558 u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R Z3974 u8 8),(R (R Z7758 u64 64) u98 98),(R (R Z401 u68 68) u80 80)⟩,⟨(R u84 Z1238 84),(R Z4863 u8 8),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1984,Z5653,Z1984,Z1984⟩,⟨(R u56 Z2853 56),(R (R Z6805 u64 64) u68 68),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z557,Z4196,Z557,Z557⟩,⟨Z1396,Z5002,Z1396,Z1396⟩,⟨Z2204,Z5899,Z2204,Z2204⟩,⟨Z3158,(R Z6995 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z900,Z4495,Z900,Z900⟩,⟨(R u29 Z1509 29),Z5262,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z6218,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3454,Z7341,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3683,Z7661,(R u65 Z232 65)⟩,⟨Z1140,(R Z4800 u8 8),Z1140,Z1140⟩,⟨Z1831,Z5536,Z1831,Z1831⟩,⟨(R u113 Z2616 113),Z6654,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4012 u8 8),Z7803,(R u14 Z465 14)⟩,⟨Z1309,(R Z4896 u8 8),Z1309,Z1309⟩,⟨Z2032,Z5696,Z2032,Z2032⟩,⟨(R u113 Z2939 113),(R (R Z6829 u68 68) u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u44 Z574 44),Z4227,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u60 Z1417 60),Z5024,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u44 Z2246 44),(R Z6006 u68 68),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3209 u125 125),(R Z7097 u98 98),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z954,Z4536,Z954,Z954⟩,⟨(R u93 Z1580 93),(R Z5290 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),Z6354,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3496,Z7504,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39679 ok39679)
