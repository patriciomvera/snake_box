import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s37511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375377) (lf 130853024677926) (lf 57349)) (node (lf 119309428007063) (lf 819754099167117364) (lf 119309428007063) (lf 119309428007063)) (node (lf 516139) (lf 783712102304301084) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 11007123492) (lf 1827037) (lf 1827037))) (node (node (lf 1122313) (lf 3547567) (lf 17181818990) (lf 1122313)) (node (lf 30239724199943) (lf 123151745400899) (lf 30239724199943) (lf 30239724199943)) (node (lf 1026930679425286276) (lf 8264952079822667284510) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163))) (node (node (lf 25840603766799) (lf 3506545) (lf 891813893100847160) (lf 25840603766799)) (node (lf 11142328842320922066958) (lf 7527082309176361648144) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535388921925) (lf 123151745400872) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108541542600) (lf 114358605185036) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 15944596496389) (lf 711654507528044572) (lf 972886384317087812) (lf 15944596496389)) (node (lf 9002857885867424645268) (lf 783709902341521432) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329734856) (lf 8265105214304626065460) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986896983) (lf 127553281785876) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1335435) (lf 3522845) (lf 114361557975096) (lf 1335435)) (node (lf 1286173) (lf 900819985864507427) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 7896026204447548293148) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 16509747227) (lf 6241820749) (lf 6241820749))) (node (node (lf 110511187370119) (lf 3391821) (lf 140749300858916) (lf 110511187370119)) (node (lf 22542605918217) (lf 7526956208386795044880) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 8265042151815214858270) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 8560036922513145774088) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938927759) (lf 3441021) (lf 1062958375522631750) (lf 96217938927759)) (node (lf 8781505959783715651750) (lf 963849490866372624) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 819750795330633774) (lf 114912724033677) (lf 114912724033677)) (node (lf 893005) (lf 828759097855115276) (lf 893005) (lf 893005))) (node (node (lf 810733705035423890) (lf 918841536836894748) (lf 8560226107782356140102) (lf 810733705035423890)) (node (lf 135802505339063) (lf 7379517368183718068248) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 963870381587415094) (lf 64327135043605) (lf 64327135043605)) (node (lf 206716105818216) (lf 1044953870738718740) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 17181474884) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 13086867520) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 85767544750108) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 936849887965347896) (lf 6375989279) (lf 6375989279))) (node (node (lf 13624254603) (lf 3424597) (lf 1071975469576732708) (lf 13624254603)) (node (lf 1433771) (lf 711647908646338576) (lf 1433771) (lf 1433771)) (node (lf 110514274869385) (lf 963865983540641832) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 7674674271766769500168) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225023080250834952) (lf 900799095143424016) (lf 1071986465498316908) (lf 1225023080250834952)) (node (lf 16308920467) (lf 5829873772398985314328) (lf 16308920467) (lf 16308920467)) (node (lf 52232238784527) (lf 7896125293534955274286) (lf 52232238784527) (lf 52232238784527)) (node (lf 202317522370664) (lf 107761669537806) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 87421443301511) (lf 86865713848350) (lf 9003056057440805912656) (lf 87421443301511)) (node (lf 1515577) (lf 7896125281440327368728) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 117653516222528) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753999085790) (lf 7305649325995941199894) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 1543626759) (lf 3408183) (lf 15571026024) (lf 1543626759)) (node (lf 1466531) (lf 1008916280780783688) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 6641611579735509680158) (lf 680003) (lf 680003)) (node (lf 123709890961617) (lf 792711608869699592) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112709673787531) (lf 3408225) (lf 7674674288259443916838) (lf 112709673787531)) (node (lf 15906250893) (lf 918813493921382416) (lf 15906250893) (lf 15906250893)) (node (lf 8560262142083443769540) (lf 112155286831144) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 972891877848776712) (lf 16577847527) (lf 16577847527))) (node (node (lf 936845489248239752) (lf 810737553325326360) (lf 8560226100085774745656) (lf 936845489248239752)) (node (lf 134702322573477) (lf 7379409281792660979736) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223439) (lf 98961281515572) (lf 6510223439) (lf 6510223439)) (node (lf 7852679253) (lf 8560027918612425900046) (lf 7852679253) (lf 7852679253))) (node (node (lf 7896026202252887867526) (lf 4295295011) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953443865) (lf 7895918118056491204636) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311441666201) (lf 1008918473160163404) (lf 119311441666201) (lf 119311441666201)) (node (lf 3416479) (lf 108862657576996) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 13154779204) (lf 155659)) (node (lf 119309428007049) (lf 107214463828020) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564861) (lf 6715425576528734748700) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 13153894427) (lf 1827027) (lf 1827027))) (node (node (lf 22541129293829) (lf 3260741) (lf 792724804888477732) (lf 22541129293829)) (node (lf 88859811120685952419553314) (lf 123156241842260) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 56630687948871) (lf 819741999237611550) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892547) (lf 17180983304) (lf 1892547) (lf 1892547))) (node (node (lf 43432789794827) (lf 3277175) (lf 1062950678941237304) (lf 43432789794827)) (node (lf 97318524510351) (lf 8264952072126085890064) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162573) (lf 6715425586424339398702) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 130851279847436) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465157) (lf 810737553593761820) (lf 1153030369411907652) (lf 29139004465157)) (node (lf 65424767508503) (lf 783709903683698712) (lf 65424767508503) (lf 65424767508503)) (node (lf 1008921229187940496) (lf 100061195796534) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13798700558169410289718) (lf 17181081620) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 130854232637496) (lf 7158066364012550996100)) (node (lf 10478164998020038606860) (lf 100066497560630) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499765) (lf 85767544635420) (lf 499765) (lf 499765)) (node (lf 6241755165) (lf 747687708499165220) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187435657) (lf 3539277) (lf 8707691955289546227748) (lf 110511187435657)) (node (lf 57727112241161) (lf 8264825971336519286800) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 8265060166213724373022) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 882802293115224072) (lf 7852564549) (lf 7852564549))) (node (node (lf 711647915559436422) (lf 3383707) (lf 1062963873080770640) (lf 711647915559436422)) (node (lf 8781505959233624260750) (lf 900799095949033488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 918829986595995694) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 8781478918390379118604) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 85767544659996) (lf 1071975471858434118) (lf 1237015)) (node (lf 100617327796375) (lf 8264961083723387158552) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 918844280247222336) (lf 1761367) (lf 1761367)) (node (lf 206715971502136) (lf 11812388886) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 129755660517446) (lf 10000375941)) (node (lf 999886538786652302) (lf 123151745286179) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564847) (lf 1008892084881096732) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 891820488761327684) (lf 1827031) (lf 1827031))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 9003056033251550101540) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 711647910256951312) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 900818886352863272) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986815079) (lf 8781478916191355863048) (lf 7986815079) (lf 7986815079))) (node (node (lf 97316511015049) (lf 79170072240144) (lf 140753864360052) (lf 97316511015049)) (node (lf 31339638464533) (lf 702645109048705048) (lf 31339638464533) (lf 31339638464533)) (node (lf 100948774286038799349235726) (lf 1008901980485697582) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986913395) (lf 127552879132686) (lf 7986913395) (lf 7986913395))) (node (node (lf 118207768879239) (lf 900827138461597726) (lf 1062977069904658536) (lf 118207768879239)) (node (lf 3825655861) (lf 1008889885857792024) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 918844280784126024) (lf 118211661586583) (lf 118211661586583)) (node (lf 135255903944894) (lf 118759068188694) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 4764917767) (lf 3522871) (lf 16510550134) (lf 4764917767)) (node (lf 10773348921001831055364) (lf 112163272949836) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1728707) (lf 7527055295275178770462) (lf 1728707) (lf 1728707)) (node (lf 9445746397716005191888) (lf 7231799291609604079624) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 86321394720901) (lf 3514795) (lf 8781478932684030279718) (lf 86321394720901)) (node (lf 846773498378748044) (lf 1008885487810969616) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8560262142083443769480) (lf 123151745286184) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 1062968268442927112) (lf 16577781927) (lf 16577781927))) (node (node (lf 5570207763) (lf 83567380529176) (lf 1153035866164822072) (lf 5570207763)) (node (lf 134702859493557) (lf 7895918115857467949080) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223437) (lf 7527172400960118521908) (lf 6510223437) (lf 6510223437)) (node (lf 958549) (lf 7674674275065304383502) (lf 958549) (lf 958549))) (node (node (lf 13745439023113) (lf 123158389325864) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 85766202261532) (lf 101717107974297) (lf 101717107974297)) (node (lf 123159866687640) (lf 1008923970718318670) (lf 123159866687640) (lf 123159866687640)) (node (lf 3547567) (lf 129753378816036) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 15570698344) (lf 1204357)) (node (lf 972878684850667656) (lf 98961684193332) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564851) (lf 810733700068573212) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 13959299099) (lf 1728667) (lf 1728667))) (node (node (lf 79790579942186610048679940) (lf 3211591) (lf 972868789983297572) (lf 79790579942186610048679940)) (node (lf 100617059360903) (lf 5756068777307456864272) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 918821190502973470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 972867688592605192) (lf 1925283) (lf 1925283))) (node (node (lf 81604190059559036492267526) (lf 3449251) (lf 936856486444400708) (lf 81604190059559036492267526)) (node (lf 131403519221927) (lf 819734302253563920) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 810743595673223214) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 7231862344203410636812) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321931657363) (lf 819740898585133084) (lf 1044953873959944260) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 810731500105793560) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704933395) (lf 900819986267308086) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 8560027921910960783380) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 108864805060676) (lf 2483101701)) (node (lf 990878240020267148) (lf 109962102112320) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548445) (lf 900805692616146972) (lf 1548445) (lf 1548445)) (node (lf 14832738461) (lf 1044925283906158628) (lf 14832738461) (lf 14832738461))) (node (node (lf 900803497552822404) (lf 3457359) (lf 972885282657959972) (lf 900803497552822404)) (node (lf 57728185999369) (lf 6641530507245635469328) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 963857187447930910) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 1044931879700856840) (lf 16443580645) (lf 16443580645))) (node (node (lf 783713206178758790) (lf 711647910458277904) (lf 129756869034092) (lf 783713206178758790)) (node (lf 3691421747) (lf 7896125277042280857616) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 1008901980485582894) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 1062968268711362572) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832447000599) (lf 1008895937198424092) (lf 8707908146763358076998) (lf 47832447000599)) (node (lf 135802505322663) (lf 83568521379864) (lf 135802505322663) (lf 135802505322663)) (node (lf 12617996332616565440534) (lf 1008916274136809536) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 208914994659388) (lf 14496743446) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 17181491270) (lf 13221666949)) (node (lf 1335331) (lf 918844288233209928) (lf 1335331) (lf 1335331)) (node (lf 1441187619047702584) (lf 819741997224230942) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 1044943975603830854) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42333143965709) (lf 3359067) (lf 936845490657034278) (lf 42333143965709)) (node (lf 15906250923) (lf 711647911599128592) (lf 15906250923) (lf 15906250923)) (node (lf 114912455598217) (lf 963869282075574312) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 972885280778911752) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697043081) (lf 963849490866135056) (lf 9002893914660080746552) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 702645110390882328) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644899552838074382) (lf 819754092523339828) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577896691) (lf 135249460641806) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 89620801552414) (lf 140753059381352) (lf 118209782145171)) (node (lf 3825655849) (lf 6420178592157042720796) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571270) (lf 963880277192065096) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195139) (lf 8560172038198548529174) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 134155988795496) (lf 11208302727)) (node (lf 15369412773) (lf 1008918473160097859) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115941660810297348) (lf 8264925058224903012382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564909264) (lf 90169080578056) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 112710479126669) (lf 3260771) (lf 8560226090190170095654) (lf 112710479126669)) (node (lf 1062952877562298508) (lf 7379481334988652527632) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 7181295691) (lf 963880277192015912) (lf 7181295691) (lf 7181295691)) (node (lf 7047274537) (lf 1153049057083326472) (lf 7047274537) (lf 7047274537))) (node (node (lf 14161191059) (lf 83568118751256) (lf 140751985377336) (lf 14161191059)) (node (lf 103915996881045) (lf 819738698689347608) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750363153) (lf 918833285265195060) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852433461) (lf 9002947934765865107470) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261038683667218452) (lf 95662008434734) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 101717040857240) (lf 85767544438812) (lf 101717040857240) (lf 101717040857240)) (node (lf 761939) (lf 96767426232328) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 17181212708) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 16510222454) (lf 1204359)) (node (lf 1286299) (lf 1008905279020490804) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 819740898383806492) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 15570526312) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605869320014209030) (lf 3375433) (lf 1153012775078117412) (lf 79791760605869320014209030)) (node (lf 1035923583015338118) (lf 6641512492847125954576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575462789314) (lf 1008893184392560670) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8929278100447367282850) (lf 792724803009429512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 87420906365067) (lf 3219847) (lf 140750643134532) (lf 87420906365067)) (node (lf 96218744414351) (lf 900799095143661584) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 819750793988456494) (lf 112713566560397) (lf 112713566560397)) (node (lf 893035) (lf 8707601870102859120652) (lf 893035) (lf 893035))) (node (node (lf 99516339658901) (lf 85766403784732) (lf 140751985475652) (lf 99516339658901)) (node (lf 101717107957927) (lf 810731501447970840) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309182611) (lf 918834384776822838) (lf 16309182611) (lf 16309182611)) (node (lf 7986913385) (lf 9002839851673342902292) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 129755526299716) (lf 4630618117)) (node (lf 1302559) (lf 112155286855744) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 918820091125661724) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 101166882185272) (lf 6510338127) (lf 6510338127))) (node (node (lf 1006739467) (lf 3244369) (lf 8781541981979301953572) (lf 1006739467)) (node (lf 1400875) (lf 7526974222785304559632) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077023300) (lf 95661806960680) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906676933) (lf 1107982274484158472) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898505) (lf 819744752043212816) (lf 1062977067220303976) (lf 44531361898505)) (node (lf 12148170899) (lf 1008885487811280912) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 7896107279136445759534) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976913) (lf 82472901722126) (lf 7449976913) (lf 7449976913))) (node (node (lf 84023517546404981246148614) (lf 810737553727979550) (lf 1062968273274765392) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 900803493995544600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 1008918473160097856) (lf 135804250415315) (lf 135804250415315)) (node (lf 17248936159) (lf 17181098006) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 130855843250256) (lf 1006706695)) (node (lf 417827) (lf 109964249645128) (lf 417827) (lf 417827)) (node (lf 1597507) (lf 86866653413406) (lf 1597507) (lf 1597507)) (node (lf 193520556802128) (lf 127557845188635) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 9887797105876965343236) (lf 3490139) (lf 1098975077242667046) (lf 9887797105876965343236)) (node (lf 11879620749) (lf 810727101253877776) (lf 11879620749) (lf 11879620749)) (node (lf 128107668971721) (lf 918834384642424872) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 7674737322161552801800) (lf 16040927463) (lf 16040927463))) (node (node (lf 936828446616682632) (lf 734172511369134104) (lf 8707755016679445807160) (lf 936828446616682632)) (node (lf 101716973740197) (lf 6420178589958019465240) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523155985) (lf 7896026217641687826484) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880243) (lf 6789140487533087719438) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145159) (lf 1008913529518686238) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543157) (lf 7379409283991684235292) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061472918) (lf 112155823816780) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260675) (lf 91270471270436) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 134156257230956) (lf 13355835527)) (node (lf 25841275035655) (lf 13086916686) (lf 25841275035655) (lf 25841275035655)) (node (lf 125907840311429) (lf 7527082316872943042590) (lf 125907840311429) (lf 125907840311429)) (node (lf 106994141370981130044981282) (lf 107761266884616) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13758472325) (lf 3375473) (lf 8781695105466144456742) (lf 13758472325)) (node (lf 34637770711055) (lf 8264925050528321617936) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980235) (lf 963882476215304232) (lf 13758980235) (lf 13758980235)) (node (lf 7047028777) (lf 6051207673089068548108) (lf 7047028777) (lf 7047028777))) (node (node (lf 1220629) (lf 963853888912908312) (lf 1153049060304551992) (lf 1220629)) (node (lf 9002857885867424759972) (lf 963853888912687128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556937) (lf 963869282075787316) (lf 123709085556937) (lf 123709085556937)) (node (lf 134706416615604) (lf 90169885884436) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 101715094462613) (lf 95668451049518) (lf 101715094462613) (lf 101715094462613)) (node (lf 499763) (lf 6715398554930970476572) (lf 499763) (lf 499763)) (node (lf 778315) (lf 10403020812) (lf 778315) (lf 778315)) (node (lf 3244301) (lf 108862791794726) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90117) (lf 3408145) (lf 135251071254566) (lf 90117)) (node (lf 101715094446217) (lf 98960341893155) (lf 101715094446217) (lf 101715094446217)) (node (lf 516123) (lf 783712102706954268) (lf 516123) (lf 516123)) (node (lf 1810643) (lf 11141341222) (lf 1810643) (lf 1810643))) (node (node (lf 13745036271623) (lf 3178821) (lf 135256305746036) (lf 13745036271623)) (node (lf 56628540203047) (lf 123158389325902) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878448541828) (lf 819741997895434270) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876131) (lf 129751499767816) (lf 1876131) (lf 1876131))) (node (node (lf 43432789811215) (lf 3539313) (lf 936849889374634040) (lf 43432789811215)) (node (lf 11142328850567594852366) (lf 810727102998806544) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551710789) (lf 117653516222504) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108541542600) (lf 14496661516) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 29139004497941) (lf 878288799225069596) (lf 8560181070686570725444) (lf 29139004497941)) (node (lf 1499191) (lf 7379481339386699038744) (lf 1499191) (lf 1499191)) (node (lf 114912656949392) (lf 900819985864589366) (lf 114912656949392) (lf 114912656949392)) (node (lf 7986896951) (lf 129752305074196) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1597579) (lf 3359007) (lf 14497022008) (lf 1597579)) (node (lf 33537050976269) (lf 900819985864613942) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575901) (lf 900805692213428252) (lf 4362575901) (lf 4362575901)) (node (lf 761941) (lf 16510050422) (lf 761941) (lf 761941))) (node (node (lf 84122371432581) (lf 3440973) (lf 7305739405685070168100) (lf 84122371432581)) (node (lf 57727112241189) (lf 684626313432203280) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 918821190637289502) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 9002758780282980319240) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911371) (lf 3473789) (lf 140750777352262) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 1008885487811166224) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960662733) (lf 7896026214343152943150) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726093) (lf 936845488912203788) (lf 15906726093) (lf 15906726093))) (node (node (lf 810731505810817156) (lf 85767142006812) (lf 8707800060372300988486) (lf 810731505810817156)) (node (lf 101717107859607) (lf 7527091320773662916632) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509879364) (lf 1008906378532208694) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1693418338862825528) (lf 8707908119275567382548) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 10000343173) (lf 3424553) (lf 114362497499206) (lf 10000343173)) (node (lf 86441664369572064459407374) (lf 5637693504) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 963856087936253980) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 1044936279022436408) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476787339) (lf 3539285) (lf 1108004266595762212) (lf 11476787339)) (node (lf 1400971) (lf 6420178585559972954128) (lf 1400971) (lf 1400971)) (node (lf 119311039013063) (lf 1008901980485435432) (lf 119311039013063) (lf 119311039013063)) (node (lf 9003074085041038983332) (lf 972878683709046792) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79724190736521) (lf 918823943845543952) (lf 1099008063262589036) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 6420169582758764707864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806735) (lf 8265060175009817395246) (lf 61028331806735) (lf 61028331806735)) (node (lf 202317522370640) (lf 108861181181966) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 100615985504407) (lf 89620801388574) (lf 1153049061915164752) (lf 100615985504407)) (node (lf 35737953558581) (lf 8265060162915189489688) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441649815) (lf 123151745450048) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753999085758) (lf 8560027923010472411158) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 15839461484) (lf 2617368583)) (node (lf 1351717) (lf 112155421147203) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 6715398556030482104350) (lf 1614019) (lf 1614019)) (node (lf 141302345474265) (lf 6789041405042750504968) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 10537246859) (lf 3440993) (lf 972878685722312742) (lf 10537246859)) (node (lf 12684927117) (lf 79170072018960) (lf 12684927117) (lf 12684927117)) (node (lf 7969930299079227113608) (lf 5235015720) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 8560226073697495678984) (lf 16040911047) (lf 16040911047))) (node (node (lf 1204243) (lf 819744752580083736) (lf 8707800052675719594040) (lf 1204243)) (node (lf 134702322573461) (lf 7526983234382605828120) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412305) (lf 98961684168756) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679253) (lf 8781388847497343172622) (lf 7852679253) (lf 7852679253))) (node (node (lf 7896026205551489900678) (lf 10939269160) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543145) (lf 8264852999531353325596) (lf 4362543145) (lf 4362543145)) (node (lf 123709622395033) (lf 8265105227498765598796) (lf 123709622395033) (lf 123709622395033)) (node (lf 3449251) (lf 114360215797796) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 13288996934) (lf 77978150488493595035746308)) (node (lf 972861642219094152) (lf 900818886352863267) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548467) (lf 810733699129049116) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 13154607172) (lf 1827019) (lf 1827019))) (node (node (lf 22541666230281) (lf 3293509) (lf 6789149506826970382372) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 123151745450051) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834057990151) (lf 7896026205547059920926) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892515) (lf 6125057697579801018376) (lf 1892515) (lf 1892515))) (node (node (lf 25840603750407) (lf 3375481) (lf 1071957878195994680) (lf 25840603750407)) (node (lf 131403519221931) (lf 819734301314039824) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928551661581) (lf 810743594733699118) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 135249326424076) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801187861) (lf 810733699330375708) (lf 972891881875308612) (lf 46732801187861)) (node (lf 65424633159703) (lf 7895990173451506008088) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 963870381587300406) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 7231862348601457147924) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1089541) (lf 3490079) (lf 134152767569976) (lf 1089541)) (node (lf 85837127663780156267462668) (lf 100061195821110) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499741) (lf 963856087936139292) (lf 499741) (lf 499741)) (node (lf 761885) (lf 828752501791981604) (lf 761885) (lf 761885))) (node (node (lf 684626317392527492) (lf 3359055) (lf 8781478931584518651940) (lf 684626317392527492)) (node (lf 31338833158153) (lf 5829873768000938803216) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874311) (lf 86867056377886) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 891809492369981448) (lf 7852564517) (lf 7852564517))) (node (node (lf 783705509597364358) (lf 89620667195420) (lf 1071971072335528016) (lf 783705509597364358)) (node (lf 11879702673) (lf 8265042144118633463824) (lf 11879702673) (lf 11879702673)) (node (lf 130305886822541) (lf 95662746632238) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 972885281047347212) (lf 7449927759) (lf 7449927759))) (node (node (lf 30238247673875) (lf 107212853379100) (lf 1098997069622706246) (lf 30238247673875)) (node (lf 135801968418983) (lf 900803493190172696) (lf 135801968418983) (lf 135801968418983)) (node (lf 47834326425623) (lf 109956397858880) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852630109) (lf 101165136543766) (lf 7852630109) (lf 7852630109)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 130855172161606) (lf 11074117765)) (node (lf 999903581552459926) (lf 123156241842240) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564831) (lf 8265105201110486532124) (lf 1564831) (lf 1564831)) (node (lf 14967038111) (lf 936856485035114564) (lf 14967038111) (lf 14967038111))) (node (node (lf 1155085) (lf 3473751) (lf 1153049058962374692) (lf 1155085)) (node (lf 15771984011) (lf 7379409277394614468624) (lf 15771984011) (lf 15771984011)) (node (lf 119310502125705) (lf 918833285130780712) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 1153022668803866632) (lf 7047274567) (lf 7047274567))) (node (node (lf 114908697059465) (lf 107212048023568) (lf 7305793459875714990136) (lf 114908697059465)) (node (lf 64325255864357) (lf 7379400274593406222360) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364581849158054887438) (lf 963865983540953134) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7852679251) (lf 129751902421006) (lf 7852679251) (lf 7852679251))) (node (node (lf 118209782161559) (lf 918823944785068062) (lf 1071984269159415912) (lf 118209782161559)) (node (lf 35737953558569) (lf 963853888913047576) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116164759) (lf 7896125307828606435400) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105568) (lf 972878684648570902) (lf 2105568) (lf 2105568)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 2097368) (lf 4765048839)) (node (lf 88255274414891845003001860) (lf 963882476215304227) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 783713201815928862) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 7674521149379438624776) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9731940485) (lf 3539297) (lf 1153022670817132582) (lf 9731940485)) (node (lf 1062952877965000868) (lf 6641611572038928285712) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8560262142083443753096) (lf 918844280247222312) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 140751984984072) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570224147) (lf 900827138058944536) (lf 1044953873154637880) (lf 5570224147)) (node (lf 101716973625493) (lf 8264852997332330070040) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 900818886755680308) (lf 53331750395921) (lf 53331750395921)) (node (lf 958517) (lf 8781478919489890746382) (lf 958517) (lf 958517))) (node (node (lf 31337759301653) (lf 819750800632234030) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717040857240) (lf 900805692213231644) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311374549144) (lf 10402988040) (lf 119311374549144) (lf 119311374549144)) (node (lf 3383707) (lf 130852890460196) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 15839133804) (lf 1335429)) (node (lf 972878684850651272) (lf 107214463991860) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564843) (lf 810733700471226396) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 13959913552) (lf 1663131) (lf 1663131))) (node (node (lf 79791760533807327459983364) (lf 3227975) (lf 8560036937906308562980) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 5829855753602429288464) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 86866653610014) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 8560027915313891016712) (lf 1990851) (lf 1990851))) (node (node (lf 81605370651179753903570950) (lf 3506553) (lf 118760410579012) (lf 81605370651179753903570950)) (node (lf 105015240155279) (lf 819734302656217104) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082885) (lf 810743596075876398) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 7305649320498383061004) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516071190675) (lf 878301993364799516) (lf 1062968272469459012) (lf 99516071190675)) (node (lf 93696104703966975552176150) (lf 7379508360984463310872) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102158438002440724053245970) (lf 900819986669961270) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 972878684514353172) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 114362363281476) (lf 4630585349)) (node (lf 990895282651873428) (lf 109955995164736) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 900805693018800156) (lf 1564735) (lf 1564735)) (node (lf 123160135041180) (lf 828753601303609382) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 900803498022609030) (lf 3490127) (lf 8560172045895129923620) (lf 900803498022609030)) (node (lf 10920940896786378440740) (lf 6715317483540607893520) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535120437257) (lf 1008893184392724510) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 1062946278210371592) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187857) (lf 89619861667856) (lf 130856380661870) (lf 1187857)) (node (lf 7717937171) (lf 8265060158517142978576) (lf 7717937171) (lf 7717937171)) (node (lf 8707800064226900869260) (lf 7527172397661583638574) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 140751985016844) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836371475) (lf 1008892084880957468) (lf 9003056051943247773766) (lf 47830836371475)) (node (lf 135801968320663) (lf 963853888912883736) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248672278) (lf 112155421147200) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 208914457788476) (lf 127553416003606) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 13221798021) (lf 3522863) (lf 14497218640) (lf 13221798021)) (node (lf 303139) (lf 109956397858851) (lf 303139) (lf 303139)) (node (lf 175926223028284) (lf 86865713889310) (lf 175926223028284) (lf 175926223028284)) (node (lf 193520556818524) (lf 1098987168514752539) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 42333143932933) (lf 3391835) (lf 1044931881714122790) (lf 42333143932933)) (node (lf 11476967565) (lf 7895918111459421437968) (lf 11476967565) (lf 11476967565)) (node (lf 128107668906181) (lf 1008905279020367912) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798663) (lf 8560172030501967134728) (lf 7986798663) (lf 7986798663))) (node (node (lf 114910844559501) (lf 1008895936393117712) (lf 7674737348549831868472) (lf 114910844559501)) (node (lf 93091568025198314593337380) (lf 7895909108658213191704) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 7379517383576880857140) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 17181032462) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488007) (lf 86867056287774) (lf 1108019663248212084) (lf 100615985488007)) (node (lf 3825655833) (lf 6641539521041959993372) (lf 3825655833) (lf 3825655833)) (node (lf 8191327264458147414166) (lf 1008916274136858696) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3219847) (lf 8560226081394077073430) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 135255500439656) (lf 13355786375)) (node (lf 1026919682161262724) (lf 1008918479804039244) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943859833552900) (lf 6715425577628246376478) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214430691536) (lf 91268592222216) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 13758505101) (lf 3309923) (lf 1153035864956862502) (lf 13758505101)) (node (lf 1062952877964951692) (lf 7527055287578597376016) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 5302214667) (lf 1008916274136809512) (lf 5302214667) (lf 5302214667)) (node (lf 860261) (lf 1153051256106614792) (lf 860261) (lf 860261))) (node (node (lf 12013723795) (lf 107212584894488) (lf 8707908139066776682552) (lf 12013723795)) (node (lf 134702859460757) (lf 83567179005976) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436416017) (lf 7896125296833490157620) (lf 5436416017) (lf 5436416017)) (node (lf 16443654372) (lf 1153035863346249742) (lf 16443654372) (lf 16443654372))) (node (node (lf 1261038683667218440) (lf 900815587817930787) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12416630936) (lf 963856087935942684) (lf 12416630936) (lf 12416630936)) (node (lf 761931) (lf 828747552714588168) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 11812519974) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 2097328) (lf 1335431)) (node (lf 1302683) (lf 1008913530995081268) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 7379517370382741323804) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 15838961772) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605869320014209028) (lf 3457353) (lf 828759099465728036) (lf 79791760605869320014209028)) (node (lf 1035927981061849222) (lf 6715299469142098378768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 963880284776317062) (lf 7527172388865490616350) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876069) (lf 6789149491433807593480) (lf 1876069) (lf 1876069))) (node (node (lf 96216999387275) (lf 3375485) (lf 936857585956028486) (lf 96216999387275)) (node (lf 131403384971431) (lf 918813493921579024) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871693) (lf 7379517380278345973806) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742797) (lf 8781388846397831544844) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516071190661) (lf 107212853215260) (lf 8707908145663846449220) (lf 99516071190661)) (node (lf 135802102669491) (lf 7896017195049270280216) (lf 135802102669491) (lf 135802102669491)) (node (lf 1089988771729391762) (lf 7896125297933001785398) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986913337) (lf 9076626827968315326484) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 130855037943876) (lf 2483200005)) (node (lf 10551816850382935736334) (lf 5235015715) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 918820091528314908) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 14496956571) (lf 6510338079) (lf 6510338079))) (node (node (lf 2885787659) (lf 3342675) (lf 9002902910864219226148) (lf 2885787659)) (node (lf 3154468875) (lf 702640711941718032) (lf 3154468875) (lf 3154468875)) (node (lf 114912455614661) (lf 900815587817930792) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 140749300629512) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361882121) (lf 89619861864464) (lf 1071984266475061352) (lf 44531361882121)) (node (lf 16308936883) (lf 963849490866536464) (lf 16308936883) (lf 16308936883)) (node (lf 44535523139599) (lf 8265042160611307880494) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449944145) (lf 6051207674188580175886) (lf 7449944145) (lf 7449944145))) (node (node (lf 87421443301523) (lf 810734798842003486) (lf 1098997070293794896) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 8265042148516679974936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 5637783616) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248936127) (lf 792723704437309462) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1543577607) (lf 3424565) (lf 134154378182736) (lf 1543577607)) (node (lf 1351843) (lf 109956800512067) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 86867056066590) (lf 565315) (lf 565315)) (node (lf 123710025179345) (lf 127557845606504) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9887797112474035109892) (lf 3539291) (lf 1107982276497424422) (lf 9887797112474035109892)) (node (lf 15906250917) (lf 819734300642836496) (lf 15906250917) (lf 15906250917)) (node (lf 119311039013001) (lf 963870381587218472) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 972886380290555912) (lf 16577798375) (lf 16577798375))) (node (node (lf 7674638247921714299016) (lf 734173610880778264) (lf 8781541992974418231352) (lf 7674638247921714299016)) (node (lf 101716973740181) (lf 6641539518842936737816) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412361) (lf 8264961099116549947444) (lf 53331750412361) (lf 53331750412361)) (node (lf 1108019665060905138) (lf 7231862345302922264590) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 6715326495144419672198) (lf 98959536488483) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638497305) (lf 7526983236581629083676) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798001593970114710) (lf 963882476215320652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 11812503588) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 135255768875116) (lf 11208417415)) (node (lf 56628003282983) (lf 117653516173379) (lf 56628003282983) (lf 56628003282983)) (node (lf 1026932878649893058) (lf 810734799580200990) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892581) (lf 108860778528776) (lf 1892581) (lf 1892581))) (node (node (lf 13758603405) (lf 3408241) (lf 9003056034351061729318) (lf 13758603405)) (node (lf 61026049777679) (lf 6715425569931664982032) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 1008918473160097832) (lf 15772246155) (lf 15772246155)) (node (lf 7047028777) (lf 90169349013516) (lf 7047028777) (lf 7047028777))) (node (node (lf 15944596496403) (lf 1008889885857701912) (lf 8781713129760258621496) (lf 15944596496403)) (node (lf 9002857885867424759956) (lf 1008889885857480728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912724066449) (lf 1008905279020580916) (lf 114912724066449) (lf 114912724066449)) (node (lf 134706416615604) (lf 11812372500) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119307280507029) (lf 95663149309998) (lf 119307280507029) (lf 119307280507029)) (node (lf 499755) (lf 783712101364776988) (lf 499755) (lf 499755)) (node (lf 778267) (lf 10403037198) (lf 778267) (lf 778267)) (node (lf 3293453) (lf 114360350015526) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 17181229094) (lf 155653)) (node (lf 119307280490633) (lf 98966985769012) (lf 119307280490633) (lf 119307280490633)) (node (lf 417835) (lf 7895990175650529263644) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 1441947) (lf 1810635) (lf 1810635))) (node (node (lf 22541129293831) (lf 3195205) (lf 17181868148) (lf 22541129293831)) (node (lf 56628003266567) (lf 117658683621460) (lf 56628003266567) (lf 56628003266567)) (node (lf 1630279) (lf 7527091324072197799966) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 130851011411976) (lf 1925351) (lf 1925351))) (node (node (lf 43433863553039) (lf 3506547) (lf 118759605272632) (lf 43433863553039)) (node (lf 11142328850567594819598) (lf 810727103401459728) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 123151745450024) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638249672) (lf 127552744914956) (lf 15638249672) (lf 15638249672))) (node (node (lf 46731190542357) (lf 89620666974236) (lf 8707755023276515573828) (lf 46731190542357)) (node (lf 31339772698647) (lf 7527055291976643887128) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329734800) (lf 918834384642506806) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986798679) (lf 134150351650836) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335443) (lf 3408159) (lf 127555697705016) (lf 1335443)) (node (lf 51129237020685) (lf 918834390481076278) (lf 51129237020685) (lf 51129237020685)) (node (lf 532541) (lf 918820090991345692) (lf 532541) (lf 532541)) (node (lf 6241820701) (lf 2097179) (lf 6241820701) (lf 6241820701))) (node (node (lf 110510650499205) (lf 3457357) (lf 972878685588095012) (lf 110510650499205)) (node (lf 31338833174537) (lf 684626313834856464) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 918821191039942686) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 1153012773199069192) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911367) (lf 3506557) (lf 118761215885392) (lf 96217938911367)) (node (lf 8781505959783715651726) (lf 7527172381168909221904) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510062301325) (lf 8264961095818015064110) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 1044931879969292300) (lf 15906676941) (lf 15906676941))) (node (node (lf 810733704834072708) (lf 107212853329948) (lf 1044953874094161990) (lf 810733704834072708)) (node (lf 135802102669479) (lf 819738700300075032) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544200348022960848916) (lf 963870381587464246) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 206716105818168) (lf 90170020102166) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 11074084997) (lf 3457321) (lf 14497136710) (lf 11074084997)) (node (lf 105014031999119) (lf 13086916672) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564855) (lf 1008892084881047580) (lf 1564855) (lf 1564855)) (node (lf 1843423) (lf 1071957876786708536) (lf 1843423) (lf 1843423))) (node (node (lf 13624270987) (lf 3359063) (lf 140751985213476) (lf 13624270987)) (node (lf 1925291) (lf 6641539514444890226704) (lf 1925291) (lf 1925291)) (node (lf 128107132035271) (lf 819754091852234792) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 8560117987306438590472) (lf 1892455) (lf 1892455))) (node (node (lf 97316511015053) (lf 918813493921603600) (lf 140753327489132) (lf 97316511015053)) (node (lf 1482805) (lf 6641530511643681980440) (lf 1482805) (lf 1482805)) (node (lf 61028197523471) (lf 95663149400110) (lf 61028197523471) (lf 61028197523471)) (node (lf 202317522337872) (lf 114358739402766) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 118208171548823) (lf 86865915412510) (lf 1153051260938453072) (lf 118208171548823)) (node (lf 31339772813353) (lf 83568521494552) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415255) (lf 1008923970718318656) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753998954686) (lf 9002749780780306956310) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 4764852231) (lf 3473719) (lf 15973679214) (lf 4764852231)) (node (lf 10773132748219717271556) (lf 112163272900684) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630403) (lf 783713200876404766) (lf 1630403) (lf 1630403)) (node (lf 141302345474257) (lf 972858892499451912) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112710479093899) (lf 3473761) (lf 8560118003799113007142) (lf 112710479093899)) (node (lf 15906349221) (lf 79170474672144) (lf 15906349221) (lf 15906349221)) (node (lf 8560226109437932765320) (lf 5637668904) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 8707800026287440527368) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675923) (lf 819738699561877528) (lf 8781587028970692018232) (lf 1543675923)) (node (lf 103916265447589) (lf 711652309242986520) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436465169) (lf 963869282075672628) (lf 5436465169) (lf 5436465169)) (node (lf 7852679221) (lf 9002749776382260445198) (lf 7852679221) (lf 7852679221))) (node (node (lf 7896026205551422750854) (lf 109955995164712) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543129) (lf 783712100156768284) (lf 4362543129) (lf 4362543129)) (node (lf 123159866687688) (lf 117653516222542) (lf 123159866687688) (lf 123159866687688)) (node (lf 3482023) (lf 14496858148) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 13960085584) (lf 1106053)) (node (lf 972878684850667668) (lf 918833285130903604) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548459) (lf 7379508363183486566428) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 13288128539) (lf 1826971) (lf 1826971))) (node (node (lf 40133852274697) (lf 3342661) (lf 7231871364596804927524) (lf 40133852274697)) (node (lf 88859811120682653817520134) (lf 123158389325908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 8264961087021922041886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990891) (lf 792723703497785352) (lf 1990891) (lf 1990891))) (node (node (lf 43432789794823) (lf 3408249) (lf 140749837828152) (lf 43432789794823)) (node (lf 105015240155303) (lf 7379517363785671557136) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947140) (lf 7379508373079091216430) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 17181016076) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801122309) (lf 878300893853155356) (lf 8560226106682844512324) (lf 46732801122309)) (node (lf 93694038668630720082395158) (lf 8264925054926368129048) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167571) (lf 1008906378532094006) (lf 5839167571) (lf 5839167571)) (node (lf 16577880247) (lf 7305649324896429572116) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 872488965) (lf 3522847) (lf 135252279214136) (lf 872488965)) (node (lf 121506572181645) (lf 1008913531129298998) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548469) (lf 1008892084880932892) (lf 1548469) (lf 1548469)) (node (lf 15101305037) (lf 891802890870751259) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379382255801213173892) (lf 3408207) (lf 1153022670682914852) (lf 7379382255801213173892)) (node (lf 57728185999397) (lf 702640709391581200) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453641) (lf 963857187447881758) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 936845488643768328) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206245908618) (lf 13086916643) (lf 140751448440912) (lf 783713206245908618)) (node (lf 11879694480) (lf 918813494055895056) (lf 11879694480) (lf 11879694480)) (node (lf 130306960629901) (lf 95663149285422) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 972891878117212172) (lf 7449927727) (lf 7449927727))) (node (node (lf 30238650343447) (lf 963856087935901724) (lf 1108004268877463622) (lf 30238650343447)) (node (lf 135801968418967) (lf 918817891968090136) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 109956800512064) (lf 65426780905495) (lf 65426780905495)) (node (lf 208914994790492) (lf 108861718052886) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 134153707094086) (lf 13221601413)) (node (lf 999903581552459918) (lf 123151745310784) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047702584) (lf 783713199668396062) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 1044942876092203076) (lf 1826975) (lf 1826975))) (node (node (lf 15944059559947) (lf 3490135) (lf 828759099599945766) (lf 15944059559947)) (node (lf 11879669925) (lf 7526983229984559317008) (lf 11879669925) (lf 11879669925)) (node (lf 128106595147913) (lf 98961281417256) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 7305793433487435923464) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559503) (lf 79170474893328) (lf 7674728341350577111096) (lf 114910844559503)) (node (lf 64325255864341) (lf 7526974227183351070744) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929465358) (lf 1008901980485746734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 130851414065166) (lf 7718199347) (lf 7718199347))) (node (node (lf 100615985488019) (lf 918821190502998046) (lf 1099005866923688040) (lf 100615985488019)) (node (lf 35737953558553) (lf 8265105198911463276568) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804653068487) (lf 8265060189303468556360) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162371) (lf 7674728322658879438870) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 129757942218856) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 963882483530252364) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 783713202218582046) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942040) (lf 972859992011096072) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112709673787525) (lf 3162467) (lf 7305793449980110340134) (lf 112709673787525)) (node (lf 1062946280492531852) (lf 6715398548333900709904) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1663051) (lf 109956397858856) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 8707908112678497615880) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 918817891968114712) (lf 1098997068683182136) (lf 10134659219)) (node (lf 134702591025317) (lf 783709901133512728) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448785) (lf 900818887158333492) (lf 5436448785) (lf 5436448785)) (node (lf 7852433461) (lf 972891878251429902) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301641) (lf 95661806960675) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416630964) (lf 918820090991149084) (lf 12416630964) (lf 12416630964)) (node (lf 1008925627905540248) (lf 738675560167014408) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3178761) (lf 134151425392676) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 15973351534) (lf 1597573)) (node (lf 237595) (lf 963869287243235380) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 7896017197248293535772) (lf 1564827) (lf 1564827)) (node (lf 999920077649821850) (lf 1769499) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 79791760605864921497911300) (lf 3293511) (lf 8707610890496253411364) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 684626310882066448) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118210990497927) (lf 86867056263198) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 9002749773083725561864) (lf 1990819) (lf 1990819))) (node (node (lf 81605370723237347941498886) (lf 3539321) (lf 1044942877501489220) (lf 81605370723237347941498886)) (node (lf 131404458762415) (lf 7896026197850478526480) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082829) (lf 7896017207143898185774) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071986469458493610) (lf 972867688861040652) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516339626131) (lf 85766202220572) (lf 1098997069488488516) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 7527082313574408159256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309215443) (lf 7896107283534492270646) (lf 16309215443) (lf 16309215443)) (node (lf 135805189939383) (lf 8560117993903508357140) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 14497120324) (lf 1409392645)) (node (lf 990895282651873420) (lf 109964249595968) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592311) (lf 7896107269240841109532) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 118758397141030) (lf 1826911) (lf 1826911))) (node (node (lf 900803498022609028) (lf 3539279) (lf 972886382169604132) (lf 900803498022609028)) (node (lf 10920940896786378440712) (lf 702640711002193936) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729259970569) (lf 8265105202209998159902) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 1071953477465128968) (lf 15638241445) (lf 15638241445))) (node (node (lf 9346855575561) (lf 783715955024183312) (lf 134154915545204) (lf 9346855575561)) (node (lf 92487031301390908245950482) (lf 79170474983440) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898132620) (lf 900815588220796974) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 8707908114877520871436) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836371463) (lf 1008913529384468508) (lf 1153049061244076102) (lf 47830836371463)) (node (lf 7010591510958326464662) (lf 1008889885857677336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248573974) (lf 112155823800384) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249001711) (lf 130851950936086) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 7231862348606289805445) (lf 3277107) (lf 127557308317776) (lf 7231862348606289805445)) (node (lf 319523) (lf 109962102161480) (lf 319523) (lf 319523)) (node (lf 175926223028280) (lf 900806791724859422) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 1044949473161969744) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9887580933094851559428) (lf 3440987) (lf 1062946280223637542) (lf 9887580933094851559428)) (node (lf 15906201765) (lf 8264852992934283558928) (lf 15906201765) (lf 15906201765)) (node (lf 119310502109321) (lf 100059853537320) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798631) (lf 8707745983091911983112) (lf 7986798631) (lf 7986798631))) (node (node (lf 114910844559497) (lf 1008885487811190800) (lf 972886383511781432) (lf 114910844559497)) (node (lf 93091568025198314593337364) (lf 8264843990133075312664) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412365) (lf 819754093462863924) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 6125057700878335901710) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532423) (lf 1008895937332641822) (lf 140753864687732) (lf 118208171532423)) (node (lf 35737953542185) (lf 6715326497336932417564) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571222) (lf 1008916274136907848) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227907) (lf 1153035863883120662) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 17181769832) (lf 10134610055)) (node (lf 1368103) (lf 5637783587) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 810734798640676894) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 11812274184) (lf 843877) (lf 843877))) (node (node (lf 10537246853) (lf 3342691) (lf 1044953871946678310) (lf 10537246853)) (node (lf 1433647) (lf 783705505637187600) (lf 1433647) (lf 1433647)) (node (lf 99740291179273090748661770) (lf 112155421147176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 860233) (lf 6051171644292049518604) (lf 860233) (lf 860233))) (node (node (lf 14161207443) (lf 89620398899224) (lf 8781695115361749106744) (lf 14161207443)) (node (lf 134702322458773) (lf 900803493189976088) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223377) (lf 8265060178308352278580) (lf 6510223377) (lf 6510223377)) (node (lf 134706416615604) (lf 82473304375316) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1261038683667202056) (lf 918829992434565166) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12416614552) (lf 1008892084880736284) (lf 12416614552) (lf 12416614552)) (node (lf 761883) (lf 1044920334828765192) (lf 761883) (lf 761883)) (node (lf 3178765) (lf 101166210285606) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597575) (lf 3473693) (lf 107764488110136) (lf 1597575)) (node (lf 1269907) (lf 100066497396790) (lf 1269907) (lf 1269907)) (node (lf 855787295240175770) (lf 7527091322972686172188) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 794717) (lf 15973179502) (lf 794717) (lf 794717))) (node (node (lf 84122371432583) (lf 3244363) (lf 1044931881579905060) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 684626312492679184) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035937878814244998) (lf 900806792127774750) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315726437) (lf 7674593206973476683784) (lf 7315726437) (lf 7315726437))) (node (node (lf 87420906365063) (lf 3391869) (lf 118760544796742) (lf 87420906365063)) (node (lf 131403384938639) (lf 79170072215568) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 7527091332868290822190) (lf 121510062301381) (lf 121510062301381)) (node (lf 893029) (lf 9002749775282748817420) (lf 893029) (lf 893029))) (node (node (lf 99516339626117) (lf 900827138327379996) (lf 1153049061109858372) (lf 99516339626117)) (node (lf 105015777091751) (lf 8264952076524132401176) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135158341) (lf 8265060179407863906358) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986815033) (lf 1153022669609173012) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 134153572876356) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 10939383872) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 7896125283639350624284) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 127555161251944) (lf 6376054863) (lf 6376054863))) (node (node (lf 9597722763) (lf 3375445) (lf 9076689887159191650340) (lf 9597722763)) (node (lf 7181033515) (lf 702640712344371216) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125765) (lf 918829986595848232) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 7231952413996934955016) (lf 16443547845) (lf 16443547845))) (node (node (lf 1225023080250851340) (lf 79169334018064) (lf 1099005864239333480) (lf 1225023080250851340)) (node (lf 12282388627) (lf 1008885487811330064) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806791) (lf 918829986730311726) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315726417) (lf 90169483231246) (lf 7315726417) (lf 7315726417))) (node (node (lf 100615582834835) (lf 819744752982736926) (lf 1108004269548552272) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 918817892102406168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881991) (lf 117653516173376) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577847519) (lf 6789140491931134230550) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 2617319431) (lf 3522869) (lf 135253889826896) (lf 2617319431)) (node (lf 1368227) (lf 109964249694280) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 963857187447570462) (lf 581699) (lf 581699)) (node (lf 141302345490649) (lf 1099005862830047336) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 86321394720907) (lf 3318163) (lf 140749300875302) (lf 86321394720907)) (node (lf 12685025421) (lf 79169132494864) (lf 12685025421) (lf 12685025421)) (node (lf 128107132035209) (lf 1008906378532012072) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 8560181037701221892104) (lf 15638257863) (lf 15638257863))) (node (node (lf 936845489248256140) (lf 711652308504789016) (lf 9002902921859335503928) (lf 936845489248256140)) (node (lf 134702591025331) (lf 6715326495137909162008) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465225) (lf 900818886352961588) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 7305649321597894688782) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 98966985670696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639465) (lf 711654508266242076) (lf 3825639465) (lf 3825639465)) (node (lf 123709622509769) (lf 1008918473160114252) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326211) (lf 101166076067876) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 17181802604) (lf 13355901063)) (node (lf 30239321546759) (lf 117660831105102) (lf 30239321546759) (lf 30239321546759)) (node (lf 918844288368394372) (lf 810734799982854174) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925349) (lf 114358336749576) (lf 1925349) (lf 1925349))) (node (node (lf 7526974222789667537028) (lf 3457393) (lf 1153049059096592422) (lf 7526974222789667537028)) (node (lf 11142112669538808283150) (lf 810727102059282448) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1053954476615417994) (lf 5637783592) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 128108541542600) (lf 11812306956) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 29139004465171) (lf 1008913529116033048) (lf 9076870042139403075640) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 6641611576436974796824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556881) (lf 963869282075836468) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443539636) (lf 101165002326036) (lf 16443539636) (lf 16443539636))) (node (node (lf 101715094462601) (lf 1008901984982138926) (lf 101715094462601) (lf 101715094462601)) (node (lf 499739) (lf 7379481341585722294300) (lf 499739) (lf 499739)) (node (lf 680011) (lf 10403086356) (lf 680011) (lf 680011)) (node (lf 3162383) (lf 14496874534) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3490065) (lf 12349472824) (lf 90119)) (node (lf 119309428007061) (lf 98960543318068) (lf 119309428007061) (lf 119309428007061)) (node (lf 11584834534455200006170) (lf 8264925057125391384604) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810587) (lf 12349300792) (lf 1810587) (lf 1810587))) (node (node (lf 13745036271621) (lf 3227973) (lf 17181884534) (lf 13745036271621)) (node (lf 88858040197222780681601030) (lf 117653516222531) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 819741998834958366) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 135249057988616) (lf 1990887) (lf 1990887))) (node (node (lf 25840603750411) (lf 3252619) (lf 1044936280431722552) (lf 25840603750411)) (node (lf 97318524510375) (lf 7896017190651223769104) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 1008923970718318632) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638233288) (lf 129751768203276) (lf 15638233288) (lf 15638233288))) (node (node (lf 46732801155093) (lf 107212853018652) (lf 9002902928456405270596) (lf 46732801155093)) (node (lf 65424767508519) (lf 783709903281045528) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329702032) (lf 100060793143350) (lf 123159329702032) (lf 123159329702032)) (node (lf 7986667575) (lf 135249863294996) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597587) (lf 3440927) (lf 129754720993336) (lf 1597587)) (node (lf 10478164998020038606868) (lf 918834384642531382) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 85767141982236) (lf 4094074909) (lf 4094074909)) (node (lf 761933) (lf 2097307) (lf 761933) (lf 761933))) (node (node (lf 110511187370117) (lf 3490125) (lf 8560118002699601379364) (lf 110511187370117)) (node (lf 57728185999399) (lf 7895891089861657165840) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 7896125284738862252062) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 828759097586679816) (lf 7315693605) (lf 7315693605))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 1044949474571255888) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 900799095546380304) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 900815587818078254) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307833233612) (lf 1071953477733564428) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 810733705035423876) (lf 89620667334684) (lf 1062968272603676742) (lf 810733705035423876)) (node (lf 135802102669463) (lf 7896026202248525037592) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308438262509879316) (lf 1008906378532257846) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716105719864) (lf 91269531746326) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 13221568645) (lf 3162411) (lf 127556637229126) (lf 13221568645)) (node (lf 855771350710796430) (lf 117653516083264) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 963856087936303132) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 140749837656120) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624500363) (lf 3408215) (lf 8707908128071660404772) (lf 13624500363)) (node (lf 11745452171) (lf 6715326490739862650896) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 98960341893160) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 8707691939896383438856) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697059469) (lf 89619861979152) (lf 140753461706862) (lf 114908697059469)) (node (lf 64324987412501) (lf 6715317487938654404632) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644900102929465414) (lf 963865983540903982) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 202317388120144) (lf 14496677902) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 100615582834823) (lf 107212987432990) (lf 1153055658985029712) (lf 100615582834823)) (node (lf 31339772813337) (lf 963853888912998424) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164807) (lf 918844280381472840) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753462083774) (lf 9076536757075279380502) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 2617434119) (lf 3506487) (lf 16376332404) (lf 2617434119)) (node (lf 10773348927599102173218) (lf 112155823800387) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1663171) (lf 7379481342685233922078) (lf 1663171) (lf 1663171)) (node (lf 141302345441489) (lf 82472499068936) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13758472331) (lf 3490145) (lf 8707691956389057855526) (lf 13758472331)) (node (lf 15906152589) (lf 963849490866176016) (lf 15906152589) (lf 15906152589)) (node (lf 8560262138234951729288) (lf 117653516058664) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781959) (lf 1044953869933412360) (lf 16577781959) (lf 16577781959))) (node (node (lf 3422724115) (lf 89620398735384) (lf 9002947957855609290808) (lf 3422724115)) (node (lf 103916265447573) (lf 711652309645639704) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448841) (lf 1008905279020466228) (lf 5436448841) (lf 5436448841)) (node (lf 958565) (lf 828759097989333006) (lf 958565) (lf 958565))) (node (node (lf 1253401) (lf 112161125400616) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 810733698323644444) (lf 3825541145) (lf 3825541145)) (node (lf 1008925627905540248) (lf 123151745450062) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3514795) (lf 127554355527716) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 1769648) (lf 1138821)) (node (lf 7969822186296669536392) (lf 98966985932852) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548443) (lf 7527082315773431414812) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 13288824902) (lf 1728715) (lf 1728715))) (node (node (lf 40134926016521) (lf 3162439) (lf 7305658340891777351716) (lf 40134926016521)) (node (lf 88859811120685952352403462) (lf 1008923977362178134) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 900806791725056030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 6789140484234552836104) (lf 1925315) (lf 1925315))) (node (node (lf 43433863667727) (lf 3424633) (lf 891820490170613828) (lf 43433863667727)) (node (lf 97318524477583) (lf 7527091316375616405520) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 7527082325669036064814) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 6125057699778824273932) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980840614172431630340) (lf 819744752848519196) (lf 8707800059272789360708) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 6715425574329711493144) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7718215763) (lf 7527172402059630149686) (lf 7718215763) (lf 7718215763)) (node (lf 16577781975) (lf 972867689397911572) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 17181376568) (lf 1409359877)) (node (lf 846763051944411276) (lf 109955995140131) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 7527172387765978988572) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 118758262923300) (lf 15101304989) (lf 15101304989))) (node (node (lf 900799099506311300) (lf 3440975) (lf 7305793448880598712356) (lf 900799099506311300)) (node (lf 57727112224777) (lf 6420169578360718196752) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 1008893184392675358) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 118759068073992) (lf 15906709733) (lf 15906709733))) (node (node (lf 783713206245908614) (lf 734173610343907344) (lf 127557845778536) (lf 783713206245908614)) (node (lf 1466419) (lf 918813494458548240) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 963865983540789294) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 8560226075896518934540) (lf 7449731119) (lf 7449731119))) (node (node (lf 47830836387863) (lf 963859940924637212) (lf 140751985492038) (lf 47830836387863)) (node (lf 105015642742935) (lf 83568118726680) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248672326) (lf 963880277192015936) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 208914994790460) (lf 114359276273686) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 135253218738246) (lf 11074183301)) (node (lf 8191210140077751713934) (lf 123158389325888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 810734797835272222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 936857584546742342) (lf 1843297) (lf 1843297))) (node (node (lf 15944059559941) (lf 3539287) (lf 882802295128490022) (lf 15944059559941)) (node (lf 11879669901) (lf 711647911196475408) (lf 11879669901) (lf 11879669901)) (node (lf 119311039013061) (lf 98961684070440) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927751) (lf 7674728314962298044424) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316510998665) (lf 107212048072720) (lf 8560172056890246201400) (lf 97316510998665)) (node (lf 64324987297813) (lf 702645109988229144) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929432590) (lf 8265105211006091182126) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13651122103080490516530) (lf 134149948997646) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 118208171532435) (lf 89620801503262) (lf 1108013066178445416) (lf 118208171532435)) (node (lf 4362543159) (lf 711654505716105244) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 109956800561224) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 972885281718435862) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 130857453863016) (lf 10134560903)) (node (lf 12148056197) (lf 1008918477656555596) (lf 12148056197) (lf 12148056197)) (node (lf 97926681079912863791333380) (lf 7895990176750040891422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 8559964864919107715080) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10537279629) (lf 3195235) (lf 972886382303821862) (lf 10537279629)) (node (lf 1062952877965000844) (lf 783705504295010320) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 5302231115) (lf 109956800512040) (lf 5302231115) (lf 5302231115)) (node (lf 860263) (lf 9003056017858387312648) (lf 860263) (lf 860263))) (node (node (lf 12013707411) (lf 918841536568459288) (lf 1108004267937939512) (lf 12013707411)) (node (lf 134702591025301) (lf 810731499300388888) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223433) (lf 8265042163909842763828) (lf 6510223433) (lf 6510223433)) (node (lf 7852564533) (lf 8781587005880947834894) (lf 7852564533) (lf 7852564533))) (node (node (lf 31337759285257) (lf 95668450885678) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717040857240) (lf 85767141785628) (lf 101717040857240) (lf 101717040857240)) (node (lf 778333) (lf 747682759421771784) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 135250937036836) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 16376004724) (lf 1138823)) (node (lf 253979) (lf 1008905283517022260) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 8264952078723155656732) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 1769627) (lf 1810525) (lf 1810525))) (node (node (lf 79791760605869319544422404) (lf 3342663) (lf 9002758795676143108132) (lf 79791760605869319544422404)) (node (lf 1035927981531652258) (lf 6420151563962208682000) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127007083520135) (lf 963857187447767070) (lf 127007083520135) (lf 127007083520135)) (node (lf 1597603) (lf 1153011673687425032) (lf 1597603) (lf 1597603))) (node (node (lf 81605370723245044590043142) (lf 3187075) (lf 1062957276011003972) (lf 81605370723245044590043142)) (node (lf 131403519221903) (lf 8264961079325340647440) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871749) (lf 8264952088618760306734) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 8560027917512914272268) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657349) (lf 89620667170844) (lf 1108004268743245892) (lf 86321931657349)) (node (lf 93696104730988573316399126) (lf 810731501045317656) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134419) (lf 8265042165009354391606) (lf 14430134419) (lf 14430134419)) (node (lf 1112522164304265398) (lf 8781478922788425629716) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 127556503011396) (lf 2483134469)) (node (lf 8117414155484147122316) (lf 112161125400640) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 8265042150715703230492) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 1044926383417786406) (lf 6510338135) (lf 6510338135))) (node (node (lf 1138699) (lf 3178833) (lf 8560181053094384680996) (lf 1138699)) (node (lf 10920940896786378424328) (lf 7379400270195359711248) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874249) (lf 819750793317302312) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 1098975075229401096) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898509) (lf 810737552788455440) (lf 135254427172982) (lf 44531361898509)) (node (lf 12282405043) (lf 963849490866487312) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 900815588623450158) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976937) (lf 6051198666989325418510) (lf 7449976937) (lf 7449976937))) (node (node (lf 47832447049751) (lf 783715955963707422) (lf 1044953874765250640) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 900803493592891416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 963882476215304256) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249001663) (lf 135249997512726) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1105927) (lf 3375413) (lf 129756331606096) (lf 1105927)) (node (lf 352291) (lf 109956397858883) (lf 352291) (lf 352291)) (node (lf 175926223011896) (lf 918821190502776862) (lf 175926223011896) (lf 175926223011896)) (node (lf 193520556818512) (lf 1062963868517138459) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 81000833945388945089052676) (lf 3473755) (lf 1071953479478394918) (lf 81000833945388945089052676)) (node (lf 12685025445) (lf 783705503087001616) (lf 12685025445) (lf 12685025445)) (node (lf 128106595131529) (lf 900819985864507432) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 1153029265873731592) (lf 6912794663) (lf 6912794663))) (node (node (lf 792713258540826760) (lf 1008913528579162128) (lf 8560181064089500958776) (lf 792713258540826760)) (node (lf 93091568025198314593222676) (lf 711652306692849688) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436465229) (lf 819754093865517108) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 792723703900438542) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 1008893184392585246) (lf 1153051262549065832) (lf 118209782210711)) (node (lf 35737953542169) (lf 711654507326717980) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076770979996205891734) (lf 8265105225299742343240) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3252619) (lf 8707908120375079010326) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 130857722298476) (lf 11208351879)) (node (lf 30239724216359) (lf 5637783619) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342661) (lf 7379508364282998194206) (lf 112713432342661) (lf 112713432342661)) (node (lf 827427) (lf 101164197019656) (lf 827427) (lf 827427))) (node (node (lf 112710479093893) (lf 3285391) (lf 8707908129171172032550) (lf 112710479093893)) (node (lf 25841409253391) (lf 7895990169053459496976) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 112155823800360) (lf 15772262603) (lf 15772262603)) (node (lf 860201) (lf 6051198665889813790732) (lf 860201) (lf 860201))) (node (node (lf 7748434236364146507923) (lf 83568521404440) (lf 9003056044246666379320) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 83568118530072) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 101553310987325458780586000) (lf 98961684283444) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16443654324) (lf 972859992816402452) (lf 16443654324) (lf 16443654324))) (node (node (lf 84122774184073) (lf 918829986596020270) (lf 84122774184073) (lf 84122774184073)) (node (lf 516157) (lf 6641611578635998052380) (lf 516157) (lf 516157)) (node (lf 778323) (lf 140747891343368) (lf 778323) (lf 778323)) (node (lf 3195149) (lf 107763280150566) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204363) (lf 3490077) (lf 108863999754296) (lf 1204363)) (node (lf 1269899) (lf 100060054945846) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 819740899323330588) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 16375832692) (lf 6510321693) (lf 6510321693))) (node (node (lf 110510650499207) (lf 3375437) (lf 1062946280089419812) (lf 110510650499207)) (node (lf 31338833174565) (lf 7379382255796850196496) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466154191170060422) (lf 900806792530427934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 972868788104249352) (lf 7852597349) (lf 7852597349))) (node (node (lf 96216999387271) (lf 3416479) (lf 1044943977013116998) (lf 96216999387271)) (node (lf 7010555477762724118670) (lf 79170474868752) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 819750794927980590) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 1153011673955860492) (lf 7315693645) (lf 7315693645))) (node (node (lf 702645114753925252) (lf 918820090991370268) (lf 972891882009526342) (lf 702645114753925252)) (node (lf 105015777091735) (lf 819738699360550936) (lf 105015777091735) (lf 105015777091735)) (node (lf 46734814781461) (lf 100061195911222) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852597305) (lf 972886381095862292) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 135253084520516) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 5235040320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 8265060165114212745244) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 17181311131) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476770955) (lf 3391829) (lf 1044953871812460580) (lf 11476770955)) (node (lf 10994736874783047434250) (lf 7895909104260166680592) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128106595147973) (lf 95662746484776) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 7305739390291907379208) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225023080250851336) (lf 107212047908880) (lf 140753059053672) (lf 1225023080250851336)) (node (lf 16308953267) (lf 8265105194513416765456) (lf 16308953267) (lf 16308953267)) (node (lf 44535523106831) (lf 918829987132964910) (lf 44535523106831) (lf 44535523106831)) (node (lf 1657385143260479568) (lf 11812323342) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 118207768879251) (lf 878301993499017246) (lf 8707908152260916215888) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 918817892505059352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 123151745400896) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577847487) (lf 7231862349700968775702) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 17181573200) (lf 4764803079)) (node (lf 1400995) (lf 963880284506996808) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 1008893184392364062) (lf 614467) (lf 614467)) (node (lf 141302345490641) (lf 140753058881640) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9731940491) (lf 3375457) (lf 7305739406784581795878) (lf 9731940491)) (node (lf 15906349233) (lf 900799095143464976) (lf 15906349233) (lf 15906349233)) (node (lf 128107668906121) (lf 109955995140136) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 1153030365385375752) (lf 15638257831) (lf 15638257831))) (node (node (lf 936845489248256136) (lf 878288798956634136) (lf 972891881070002232) (lf 936845489248256136)) (node (lf 99517816152213) (lf 711652308303462424) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523123217) (lf 918833285130879028) (lf 44535523123217) (lf 44535523123217)) (node (lf 958579) (lf 972867688995258382) (lf 958579) (lf 958579))) (node (node (lf 7896026205551489900690) (lf 98960543219752) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825639449) (lf 711654508668895260) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509721) (lf 963882476215369804) (lf 123709622509721) (lf 123709622509721)) (node (lf 3350935) (lf 107763145932836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 135255903092846) (lf 13356032135)) (node (lf 56628540153895) (lf 123156241842254) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412634141899923931268) (lf 7896017198347805163550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 14496628744) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3482023) (lf 882806693846089784) (lf 1171471)) (node (lf 11142328850567594852390) (lf 7379508356586416799760) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679437) (lf 117653516173352) (lf 1679437) (lf 1679437)) (node (lf 15638249700) (lf 107761535320076) (lf 15638249700) (lf 15638249700))) (node (node (lf 46731190509587) (lf 734173611149213724) (lf 7674737355146901635140) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 6715398552731947221016) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085524113) (lf 1008905279020630068) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 14496727060) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507017) (lf 819754091852234787) (lf 119307280507017) (lf 119307280507017)) (node (lf 516147) (lf 7527055294175667142684) (lf 516147) (lf 516147)) (node (lf 12765570287955020955674) (lf 10403102742) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3244303) (lf 127554489745446) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p37511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ec02e805900ae126c8068f451ff60c3c37592cb25224b3c82a83b320421e7482e449b8266017402c8057257e126c37592b125a64b447a352d38dd64ac41878f46a59f097496752b188ca4ac295fcff30dd64afa968d2910dd6119409781d709414b3e1d1829aa59b11143e152cb84ba1b7c14c52c98d621bfa963c33f08394b1619b83b6a58701440d151bda2be46dc3ce91bca583007c0ee449b80ae3ff4232849aa57f4aa4261900ea57b1ae42938482a5771b04029847e9117237444552b9923220c295bc3c316dd126e2e184c309354ad626292b38dba4aa2958c5c30986127a957c16f083920de027837503451f7e3ef8836901b1f7c40652ad8052032610f80c8860f0c34183841ca4f303140944823a4f2208a955c46509354aa6232849ca543119495052a786c21afc3aa877a8fd320b432a87e911d54a6e94d8822a54b1f9441452a3853a1b9437487c8a5431bac24e529f8dd20a6a94ec5790cd547a631791e8a53724a446f52998dce4a5e23284a0a52b49fc32a529388ca1bac250529184ba1bac14e528f8c5a15e4298528d81b64a2e4439289920e1fe2455c929115522260c78889101723dc40552878ea21dca942c62d0a6121763f4885ca507246444252818dd60a6a462c929118922c692c88e08fcb1f94458527fa3f2238293ec8c524f324a448d52658fc62322466c8cd11d2219a930c88b11ba20d28f5c63123d5486e10d821f025148663b584290f6148161608320961b1b6c37e4707a0c21e7c81147058e0a19ec3834a23a3ce2492510c0cb0e2e1d9a47ec7e511f9211e8fc8843884e499240fc4170651206607b82348fd7097c130841c8ecf0b0417747098f36408a159c4f90c290216902857d0af2199c32f862d0aa6486c17a9219103e211c10a8423058249a493083e30fd62c346c88a211446354c37b862b085a115443b887910f61f843f187e51032247442188fd0452487c3d9874501961d7c3b387170e121cac33c82f111de098c3e982b7056620ec042828e8fd70f8c211843508a221dc3f0891d0fd61dfc3e487330e0a49bc90f52718dee1d12937c79920c11fae21a83e30846114443a87eb10be0b0493792710352385c91c824b065e0e3c13a927906521ed4399902d0e0a0d64839927b85463fba93cc1a924e649d493bc3f3204549d6105835b042149ce03680af001e04a2938c2c107220e541978275247249c46ff526f87da1bdc812926f205949c610d821f1c461ed41948075025149be36d8704a4db1fac42f8390a4d710d491f526987b2499e211845510ee1f8448e92658c561dac3d85263886a4882930c5790846335c21a83cf0c56113c43b87e1123a1ec492fc76919dd49763f288050279496e43b9259923e2062403d231089d1f9e3f38806908f207c90c91eb183610941e78435089e21ec3f288fd10f21f8c487855317d61bdc92c876918651f3e3e78847057d49663d1874524af1dfc39487c8a4ab0fbc8035253824a093291ec1750495216648f88589463119c2348614903f486458c8dab1462207a91ac58d0b4d28c607f810323fe323a40fcd83247a323c10d824d0246092c03a91eb18460854215862b246a1fac4628a31124a1f9c40f82271b5a06a40c28bab038a36bc3c3863d24a316342d94a31858228d451887b30f621c5c3b58d5d085a48e419c8029248703e413782f0a46b18ac215891b246948f610b8641087a090441187eb123647ac611842b0c5648d63d887691b59486691e8dab246a323c58c81030c82085c70b91eb2476308c6ae842b0c561dac3d8891b123a24943f587e10fce208c486881f047a089c0d4817903062eac10683c124321ea291ad21d1756086c91d8d5d07be48d291ed23d1c2e490a923d21508722b2a921d24307b2109491d924715fd493e8fd8746a49b1144925d2310f65490e8f584252476490c22a88770fc22474923876b0f6217bc3158c3117b2492608191f4a48f31dc6b59245820619048fa5243956e2b2c57f862b248310e43b5923f88a248c43d8523d8436487491a922f24770cdc91cc2c1085a107291bc2150c56089a91ac21b049a092c8079023062e0e9c3e4523387b21dac22787af246347e443b522f87ca0f645c9522d885e48ae0cc8232a45310b4913c32d05dd489611a8231085e068a911c437086a346a910c3310721487e31587b0a43b086c0e1824aa4370cb480752198dee337a90bc6b10df948562128452a4271af42405211905e20e648b8838a40b15f42bc9205164e112c22487bb159604b4578920f821e4842902d205089611243dd812d241e319c64e810524231cbc7a6520fa41234d4906c10124170cb479f520982061904903c42523e9481622584490f7636ac6478d2702061cbc7a6812d825a005c097487f8fd221fa429c7e910a523b63e788ed0cf1213e47f884ea4070c0c47c884d92522132900c16d005147fe10d824ca3fb1d0c3d991fb91f647e648f891ca3ef01b409451f5842e10e4229824123e721d48f8c929104520ae474882aa3df032c17751ed885a0baa8f5c21901f647a62188234a3cf1f9c40f51e5827a478e40c891f100547862b091df8c72195222bc68d0d0a086c12581c503861e5a119c2190465115622b83f708a9477610a861f0846089a8edc2170c7610e411f51d98e5e1d1232cc4f70a5d195e32c85ef0cad) (ReplayFast.packedGroup 6 0x12729f6c23903b91ff648b87fca7d7007c09853e9840a4f9e02180b0a7171acc9c553e589461bf2435c92910d6101a98bc6b3262d4f8e34286fea7c30b740ac53df885a0dfa9d0c6db27414f7626f8704a7b71b3c2a2848ea7b31a3439a53d7870a4e429eac205008602b29e9c4650dba133424e53d184ba4a029e7c1f701614f3602180aaa7974e642e8448188c612029e4c2fb278f123c08ac1150ffe224a9e2c6ff278719f439a53c1882e0c7a9d0d3a10f2d4efe36d92c8a77b103418f53bb8dbe4d9e26b9366901f245c40753b9870a0a329d7c463009a4eba1adc36706b610721d0c39b07420b729dbc16503714dc636e846509924dc29dac30f25954ece344868b00514ec617a812aa6fb4df444a53af8a5611fa9d6c5290a3218529d5c5c70c290ec61d583b108394ea636e86fe91df24644778678a74f1b7425f9366a74b134c38253a3817a051409553a18cfe1bfa04dc6af0dfd0266224841c80030264000809aa73f0e9414d539d88b600cc238539b8e161cd29c5c46327154e6636d86fe8bb3176439353258d5e4e4a442d32511094e5e12a86d507160a329c5c05127154e5635893938dbe1bfa9c8c2550dae0a32967c6df259d4e3e12e829aa71b112c32687c4a717134c240538986224b2a9c3c20901654e1622593838c9a092a909c00d003a484a16ec2dd059e10729c0d28311214dfe006801906df0dbc0d1537d91ba20fa2dfc60b0a5d16ee2df85bb0c29176634687728baf175c30485d8a54301fc950537b8d7a4c629bcc46324254dde36985ad09214dd604b87f191ba1fc29b9c1ff00de02c21dec6e700e6127a1ddc3bb08220ef2974c25325d11ffe48387fea6e3170c24f536f802200340ed536d801a0772997c255054a0a2c99780968933119424c481391ee204a1c0c07909390df61c0840b06f94dae321866aa50301fc94053698b8212629b3c6b30df94d9622287c483c7408c0f78f7e83bf078c00c81dea6c70f547925361a6c24d8c7f382ab20494d8e15782b11fb94d867408e77055a39c29afc4390c764b52793c3db078a0f545cf4f2587ce0f8c5c84f239efe408c0f58fb08efb3c94791873b1e4d1dde3be867f0eed039600f80e524494d7633684db0cdd4d6e2bc862d0a71093620784090c8e09329acc6bd26af4d249a953558736107214ec443088e0a729a9c6450cd54d4622083b4a69f05b40ee4f6f8aca3dba8b1d16122ca1cdc8b14f6f820a1cbc7b7534d8aca15d42b68ddca2bf457c8db426984a600dc134515fa3761e7c8af512ba25244ac39b9126a47b086c91e8614a6971ba414e534988c618b424146738e424712338c6730c0219c2438c407110221c2431c91110c54d1e23186bd090508d610c8234a68b191c3355343817a04a27fccff9225d4d0612f82c300514c8e02f9322a67f0bd439a533d80361a628e9c6d7091f1174247516fa3a61e7c8b7533b88ba01ac2485339866e107299bc37f07e94cd63cd916aa66701440cf533184ba1b9434c532f90721fb2996c1750b76166a995c6e500e20a62994c76b0ed22c12993c095106320c4992c9190fdd22de98288b6a64711742478095111f223c48b87eca643006400f8128a63f168c98ec92111832444460531b8f32406298cc46309aa011c24052eda0321fe63cc90168faf193c3e543618d6e1c9c27f83610a561ed4976931b0efa1dcc3438df9081e106c711879d0fae0ba41b68e388faf0d1416d8e131c0200dc98c88330fae1fe498e80d901721cd418b8dfaa63b087c10d8133026e04ec6fd8deb062e01b4093531b8d6e14b470c531984a600dc351826ca62f134c37e452d8db21bfa1b0c6b70e4e1eec29692fd06c20b7c168841d262b1d543b953138dee4092988c3d307ca360a983c00b105e245c3e643618d6e1c9c29692fd06c20b04983530f886e1142986c42308a1243e49087a50fc71f8c487530b8dee1ea2984c61d0f594c1e3b986870e6924763d4890d0fc31f8448e87ac88df116c2375305922e223a981cfdb20220a8c7f952fd8c0e184c29843618a5a1eec35b836125f94c0600380d8a5ff094c13443618d6e0b9420e875506c21dd297ec2e9085a1df23a9c06f015914b63dc86b70e4e0b8428d852d1c0a1d4a97dcaa7153606dc54952f988521eba97bc6d90df94bd622d86a1096211ba979d28910654bc639a82c108394bbe35b8772a5db1adc28b85270f721d4e30a87530ee54bae3a98614a5d30d24351803b04d54b9e0b6819ea5cb0714325824ea5c7193422587c6a43b110c90e52d5a5aa194a970c6490f261f1296fc217087a06b411f52dd842e10fc0878240a5b710dc90a52d9884a187431b92d78caa4b5622992d391ce23a443e424b8436092a968c6270e4247f295fc63f042e06bc11e81a78b660686932882681af068400881a6816b0024002850701ad02ce05a800d01654ac6028847c8fa71fbc3e8c00b0fa61f42882c70f09f9128603e84a0902b244440a44a188ca173c37384a09ff344143ce91369f4f11243e44f438d6611ea79cc6b50e0104be02d805d00be016402b812f1e863eb48058ff9061e097496590471e721ba4827879d203e0e8c14a4f39a596411c12e92cf053a407c1d9879d209d126e3518268825f04cc02d805d00b2015c232849b1bfe3ce47d38fa9061e1bac09784a12522192c221824a8937)) (q (ReplayFast.packedGroup 6 0x1c1448c4917922e426a0b3c1671e7921be3828f6082cf3bec7f18111217a3f94102942d285e241c7ef8fa5017200e4283943102cd19de443867708dd059e22d80611ba2294c52a8b2714b2028c04e886f193a06cc7f087cd0fba220c44b8166a86750e499a542d920e3f842528fdea82700e4365933527021242a07c64d04914dde305866aa55b00e499a86cb28253efe03889109df33be47e18fc11f7e1b2c29f80650072504c99a52a39172221a85ecf3d0a823f8c4838fe5040a08249bd837d1fc214fc6b590bd1fb921be124860910dd42f67bc834d1fd942e603182551ef23bec7d28165006a02e43e850b3a14a42fc7c6c2a7212138b62a1853f2171241e03992aa90df091c12484110826182c0bb92ac8ceb110c12345418e0a0be67f182f900e64a8a29dcf611ebe08249bd8f590f3e3d9217ccfe325564a8a17bc4f901910896283846e82cf11bc33a848e82230444112806f26ee00440f081dd0886059c02080471fc63cf429f94368223044403788ff1fc108960b3806f022223fc9bb804128663f8a0b3c06f022223fc9bb804700223f8c48381ff03ba0784221940f23fd04469bb801100de3f8ca16943503ba078405990b302220ecc1d181671eba088e48f89111ead059e29f90b7217a1e748514111826608e40218041008e00ac7f18f3d016b14fc29d8541216e38b478990af1f1a423c05c845b266a09540318883110e1f343fe928902d2059c05a8111044a088c17b82f910dd42cea1a806f26ee00440f081dd08863f8c0238041216650daa1cc7cd110550de7f191ff0c02182c2988dc71fbe141c77d5435a85a3f8c9bb8047008242cca19c0a3285e2c9c79e94318a7e3f82a17cf3d026e3bea859c06f216550b603792aaa1674aac85990b7096242baa15c87508a150a6365848ea83b3d842558f5ca17742ec3cc90bca837474c9fed37d27214f5e35786fca6ef4dcc7f253358a0e4bd2859c4ab094a42ca997c6b908fd4a8e7f384ab1fc1498e06e8028a4a705b49a781e1244b110c7b1c64723fd24a63178230923f14fc29e8f62923342d425590be922f4274153908892230c44484c6e50531241e85a84a52161202e405800a920b1bac24f48ff8dba127a47bc61f0ca523d651893fc91e7017499748f1843248921b0c70b06c123a612e92a28e0f1c1c83348e78082507246ec06d28350dbe103836e91b711749bb48d980d64f5a46bc7992669126e129849a844f0854113423b842e08ea120c21704812066318881884cf094c133426d84a609b2132c25304c909ae129826a84530854114422b842a08aa239c45b08e523561e192628487085c121423f842e08fa11ec21704790a3e12a828e850f0954143449188ba1242145c25505150a2612a82889103111c929448d88ba1232434c88110d120b6440882c90432204410484b91d2212a459c8e911cd229e47488b290e723a445347dd90e61f723f9c8730fe51f6e46e87da912b237444a47fb91ba1fea452c8ff1149226e47f889a908b23fc422480591fe201242dc91110b5212648f8848880f247c20348a1923e228242ac92910a9217e494885e866b23dc19a48d391ee242227ac90709e91f6648387d89173241c45c47f792321fda3e6c9170f991d3e482874e8cf323d433c48d191e619e245dc8f10cf117fe46d85fe913b23542ff486d91ae17fa42ac8d10bfd212e46c85fe9093234c2ff45939176164a27ac89d09e9101e4368406866b215419a42bf90960afa3ecc849057d002e3ec800a8fab1f5400547cd8f9a002a3edc7db00151f763ee800aa84f1b5c035853f091d50963718498a7b701949ed537f840e4dfaa11c62f26894e460359390870311941c0429d84ba0a72995c25d265509a63538268a65b11a499651d380d6474a972c21b25c944162339104a5bb190496e52e9855a4ba2958c46325614af623192bc9e87118c7a151e9843247a20bbc21d02ed0a6612e8298852f097414b44fd88ce13f2117c219045d08c610c8230846f086411b427384b609ca14ac25d052911f6231847c8907118c241449f88ca127a1a1c2610685166e234859a8493086c124424f8436093a123c21b048d487e215921e88ff118c23f447b88c611ea1d9c07b07654fbe37393eea59f01ec96753b580ee4ed2970c44525c14a4603f9290a577118c95d5421882e104c1db541f837600a2a0ec14f01550bce1b1841c85db0bb420682f2a8370524055541980e64a5a437c5ff080e21bc46c541782924e1aa0ac0730b831b8c95443bd899611942e083bca8274e0424753af8d724ebaa08d2390659503e32385eca477110491d486f91d221baa06c34503454e7e038939e908321cc42053b9854e4ee2a05c4f90a6950261cc841ca80f011c26a9372a80b02ac94fc00f02550ece12e83b3253d500e1d283f2a80309741d286e9052d0a6e12e829b05320e6418340e58c6203929cfc25d273d4da63739368917f247c45f53ffa4b611329fed2eb0c2a05d42cd53fb803e0692949c07f25254fe60b8861488e3116c238428d84aa0a329dcc2550d9a4ee29fbc3a307e54fd609a8094a69701ec12e83b326954fce35b9286a503097494048c98bfe232448888d4a5030e8c94053f180f24a5a9cfc6e9273d4f9e3858726a757080c9f345cd8b9a4eaa9b8c07d26e14fbe232807d0b9e127a24ec46500e6) (q (ReplayFast.packedGroup 6 0x1c0a956c14d02550a6e16b829b0cf609cc1ac82cd060e10741ce8294a5171bac14c5253859a1072860c0592181430e35a9392a1834f6c85ec88f012542ee3e690b98fea03623a9c1ff0ea542de02280aea16700f41a4826aa163019c1c2828ca11f199c2c3508d8d7e09ca7f6c6010ba93f8621687669f8b03cc2994fc1837e05da7ddc06f03fa02c27d2c04500e23cf2304c6090cd53e2e44687df04d53de62aa8aa29e7b1b7c35a8f3ba71e0a6491d82729e3f1b041394f1d88260bba78dc4dd0e013c6602384d1015d3c5e02380ae9e2b4ae41e4826a9e2701c40554f1180e64f4a787c4ff0b053bee03680aa9df306642178ef78c6208ca48fc5210b11224e18b93a290df00fca06826a8fff141c7b2928b01b11ff636682a9051514e63f792b925fd14ce29986050a71088e41c87fd2722007c11147fd8dae01ac41c93b105151f7618e89088007000c79e46758ca621244704113866e0dda088c6e9053102d616486988007000c0888fe3016a19d4089853f00ca128c9cf8fef0da6123c448928300e23f9c7f284d504123f7c7b28efb11ce3f6a33acfe30222044c7ee8fe70f3a42f22a1c6850e4d15061b483f486df1b649cd400380063f6a08bc6af0a59000e79e81110006044e26f8fe4800704447f18003016a044c7ec8fe51fce044426a84a31fc6509c44b88411122019422e8117026e50bc7ef8fa50a82010447393b900323f741b78674822f044426a84a31fc6509c44892831fbe3d9408b814f1df5045e08884a31fc6509c44892830a7e13547ef8f6508ba045c7ee8543008602ac9bf86759c023bec7f687991f823fba2a1cfe30a834a0c85c8f79007a4bd42828fc482cf141497a4117854e506c1e98a9482273f6403284a3284e225c4208fe504123cec7f340b582223f942658fe0800704442518fe300de19d4473942f016a14fc03281670006424c9568f0e80070444242846b09c201947f1853f08ba01bc473942f0946095436b94271122224c44b92830ffe210478b8f8b0d421ff4089811700060bec97a84711e36141478c85e924a63bdc2d08f1f06c23c720b3c16721221354846416780ca14fc242845d00de239c25182550dae509c4488893112e1ffc4208f1702ce13547888f8b2181059e48f87dd216502d605a908f0996424205acef908b611ac33a806f094609540318543099642dc789886f017200e43fe81670a823eec0b182a7016a07848518043074e0dbc85d454380c6095485f8f15216a150c3fe4ef9a162132c77c50b1a16a1304858467583fe07f485f86752149430605c8112a17b3fbc7f887b50e763faa7e3d1d3116e15da7e2c2e11fd13f061d083f29f1f111420e4f8ba506018c12a823903ba077c9a7816307060a3c08387d11f163c4401e8ef69f173d9401a8f8a82cf116c031825502cd1f7603781fd11ce3c5405c8113047207749a781630fba3e3a7c8ccad035a368278bc06f11ce3c5c05c8113047207749a781631f221f7601a87dc9f77018c12a8239021e07740ef816307061f6c41f828e9ec349648ee4f5f881a08d27aec0672771150e2a192970dc643023fec45b01723d9401c87fd11053d6e37192968ffb1ff43e6811302c64fb279dcfdd27723e9277cc4d5215d3bd62258e2d8c9a47fa678c62d0a5d19d63ce90c3218a1ed439d90c08a83095433a854108b642ba2a0c0b900c621bc33a90af0072150248fd0b521223c5433ac063017204dc29f94272836224c1c187ff03be08e408945419eca220c41c87cd051a058c111c38303c1059e05c8039286504460b38cf100e202cc058804102ba38b47f181670a8233c403881111e7624147ae80b1008e3d6c0208ef504463d849c4891f0ce9088e03486cb1eca220c9828223091d38b667880710a82059c0888ef9016602c402089051fc605747d293891c5a19d277cccf100e224142a0816702223f8c77c8f5f1fc13d9601c93349df301c448280b1008e010477c4f5f8a7e19d633a8bb69eb31aa42384cf18e0a33c233acdd1036206bc6c8867519393d560d8849099e333c47b081111e7615040b38f5499e304442a08f591f76059c9818cf09eb3059c483854102223f8c7ac853f1f8242dc7aac6f719e33d5433a8cf09eb33f647f181670a82241c05981331eb2053c7f08bb700c2509c44987ff1ebe15040d78dd09ebf044c05c8efa9eb315040888fc30dee33b2678cb7519e206bc62a4f5596ea33c40d88cd69e6f011c359847e9aab182c337486f8d9a1b5c85b42f980e202c20b3c1671ebe0be40a78f5685f33f947af890702220be40b3804112323cec7aa8fe31eba081479b82091eb221bc03482a727721e7c6aa883b1eca4a0c9bd8f5b007a155c97a4f5f9fca241c17c816702221c140208f5f1232053c7ed4f5f84123d7a7dec53f19d93d7e7f18fa51fba3f641c28fdd1fce3f6415386cd00c60a3441f8895284e3f826aac385283514ee19c817685f33f8ca1681111fc60be479d853b283a3d747af820504124dec9dd8f371eb23d941be8f55069a0e1447f891f1aa923fe35992f68a7701cc47f853a923301c405742f985f208147f242f9920e04447f1891904124dec1be82f90d664eec7de8fe11ef23f747ec8fed0a7e0e141a68d559aaa0eec36d93669f7b3ef47e2879b0e061b6c7e34a5596060f6458e4a53867a05da48cc9071fc6) (ReplayFast.packedGroup 6 0x1cc03893c91bf204dc6fd55cf80e2572404f87052b9b3804ae5ce0305463862ae4c2db1c0938ee37087349c6b135c3824e2f9c5e05547024e2f816602ac26d84dd00e238d471782db1c7538be71782a31cb550de35f9436906320c497455a18d7a5682ae3c4a9091d57160a88041015d570e10e821f04ba01fc01455c18d5a00fc993d32725fd56fe18b812ca7531ad49d44001856207b400055bd85420252ad1c21d043e568aaddc07b07460a52adcc5e30bbe1262ac1c0792b0556de0068130ab6b01dc09855b38c5610ac3d955b1a3e611429e4cdfb1bf2383c70e8e03017214f4367806527914a2e03f928aab5f18ac3d955ad882a18343e355ab823e1cd2405c80b031d56a6371939aab4f1a04341802888ff1ae402384d108fd569626e87049c9312ac2588e48a7af1b7c9eb4e4d894a3932ad1c25b008a00a2ad0c4cf08f5567e36d87c8ab3b1b3c991559ba5e60362908d2110515566600a8698a78f02e49e355958d725652acbc4cf2b2b147c23d559380be1242ac8c37503494cc63859330ab1f087410c819ea17b1ae423f48dba17a236a9d9c26f05d111fe28f847e8fbf087410f93b28cf31f7c33c558d89861702ac5c6670b01562623788850129561e31d9558ab0b16a41c193b780b607a49db5583843e086c098558188721142abfc1af047955f6375807f289555ee30e924caaf31c3c30a557784be097418f55758c3e525aab9c1cf03aa00a23c1c46308ce14ba3b0c7830ec21e92ab8c4430c96075c125556f8d0e19ec3bc556d89d6138c36e9296aad7110c0e18246aad31524ab3c7e51195559632581c50495558e22181d3048d5586120955fa536195aaaec0f7046d556e307860b0ba955661209557a536194a8c6d18d1dc612a48d055558e1a13f2193c6490f890c8e1938413064554ce2179532aaa7163442a54efa9de1ecaa9bc7932a6d354e1ec83cf1aa55086a108320aaa30724108554f90fe17faaa6c4490f8d552e317922caa9352446d6554781e208c2a6bc10329ad551632185df0cd5550e3748296aa83032c117553f8c3a4862a9ec77106a954ee2b08b26aa7301dc14a5519aa322482a9bc1cb077154d649186f711fa1d1aa99c199045d521621f872f0c8213bc0879484aa630c0ca41854ca96305e4a58552f8c4e1ecaa96c1712a571d5c2cd5529921e487aa93c0cb2a4d20ae415830290a301ec14a482b90562142a93c179045d54964268302aa4718643285521889e0ffc1aa551f89de1442a8ec7690f49546e32287c8aa3323042d3535185224d42a8bc7db11a1545637b9510aa27249ca4754d98ed65362a88c38304ee0f4487294d522e9543e4598912aa1b0834020950b80de02baa84c43101de08bc0c8819728ee181404e8029268253040a480c8aa0f15a432855058afa18b433554ff81d653faa81c2c106561124192550187aa113aa7fc0df005153f619b837aa9f71f942a654f98c1614d2a7bc8c109da168c2358530a9eb1bdc88345018a02168aa79c53129e31ae424054ef90962492461c78711a9217642e88c2a9db0cc4a75c771297d53a62249238a903188c3d294810f61539e3d994e590e61432a71c0f302c15386277850ca9bf1bdc3d354db8c5e536aa6ec7210a19536e8f482330092038c0c88028a9b30cc4a5fc429297d535e21e863f036e1e1c121839110c6209aa6ac6e5052d534e3178232a9a3155c8ec54c588625312a67c6270f61533615090d2a9970a4408f831ea993208446154c790fe2452a62c62f28ed5306077822f05de0ba40cb94c0a98719040878242a9831aec13954bf86aa216c49087b0a97b1bdc3a354bb8ada1c84a5cd24f0f5952de215862b0e2e1ecaa5ac19906f552ce47e8744a9631d741bd54af8c86177c33654ad89de1532a55d3770a6952a637b87a2a8e719fca3954a78ada4b42a52c7690ed635b2a51c06d026152864598650a93f188c90c549d8ed21eb2a4dc6472439521e2239486a9331b9c24c5485a90a1532a4bc183044d52568fc9218a9270dfc20b82eaa923188c3b487b0a91f1da490f548d9182168aa45c1b1072152260c5822aa90f04847b15485a54a090aa41c853116952063f18920a8ff1b9c24e487390e62492a3ec9210fc61ea2a3dc4fd0c2951e649188a50a2151de0778234a8eb1adc3ba94738d1a1c9aa38c62f046951be03e92aaa8db2014414546b83ee4d3aa34c1ef216620c4000422d8092069410c822d0c29480603a9200a8cf1b5c145546582de0d0a9f5c07527d60792a31c03128c31fbca2fd2b90935517604b812f000151462b2856d28a1516e32287c4a8b301e42e054578db23ce27acc5a11eb151563f2886c8fbb01dc3ee5453868a09aa99fd33f05154f6634393d8a8a311bca27d38123a5247e267891ea86b1b04a1a542d809e50b2437c6ad10dd513635a852ca8971b040298f3aa8930a6491d938ea88f013423e5445897a1202a21c6c100a6120aa20c0c1220950fe0198096a87b05c42cd53f5805a01649fa543b8b8612f44825439809e0dd4846543786da09caa1ac053090150ce289851d0b7b16f42db8614a7470c3c9d1543180a24de2a17c511114a21b2a16c6b5283b0dac13953ed86964fb2a06c6ad08dd4fb6355826a844b1ab411253bb8d6a1bfa9dcc4f70e294ec619b83b8a7131b44145537f89b21c1299ac6dd0992)))) (q (q (ReplayFast.packedGroup 6 0x2d63f580b50839594e1978417071e09d419456519b46040c646564f887210d46464d25886e3492b26c87723f25772b03c4392c0d592e03b938eac93496c22a564785720bc2692c4351a49591609d8efcac874cf434c80230255590619d841cac7f19fc33d8796ac7b57e41bf563b825a58dc7a95639883a1fac1628698ac4b10b4b125637ac6e35240818c70ac6f04040828caeac6b56c496f5633849647fc03a812aa4a710b41ac9252a9af01342414e3f803e0782339ce3f0ce61f2ca6b96330e4a34c4674832d0dee44fc08b86ff27321b7c96690dd04ee3632a6bce271496293c1e08449247648e46c68dbf065e0cecb1987230e4a1a64399954d25c6192464c94d71b8958ce6df85652c3b161482f481d80da503a339ce3f0f965834713842d08920b0491c8dbf06b215941788ce901961bdc339961d185a51dc40e880511fa04f43a281030e524b8c64c46738ce636e2a0cc4eb28321382b18c071052938fe71f8717084a0f0422a887710f647e447e87b30c4e18ac31187172c6247ac624563199f64d34a5e512d8b0a4d34896562f83520e4271fc7cb1c7d58b60818641048138fe21283c108aa21dc92c91f91c7e5832b15d38d1c764b8a71fc449058238fc21696292c3a389ca08835905e2032ca3b9491189158a62c29627a69a417a71fc42d1c7e5896175962386b21072b10c64d08961f22b0fc7330d315876160842d043203ec91c961986b20bc2b0ac78d0d31584eb0a87cb1ace10946bd85652c321bb4b098923124e23f443f874508a61ca421c92e319015866b0c961b87c6334ab0cd1790dee334a339c5850ce5585e2ac951ea7730b149dc56159ace10941e0845510ee47e4b09d4911afd584631f8240ac1f10e4120560d865a406ab05c1ad0475582639893b8ac0f040c120560590fe114ab01c443083958060db863f047d57fe390856d249e54baafec60f0a5d54be390952e8d8711d436155fb87c21152afcc41705e157de1af82f0abeb0bb417882c1065957ce0cc842f046d576e2178232a8a315cca285509abda5422abdc4252af5574e30c85a6a82712aca0940e5801e0392724c6ab2ba51f7e72487deab8f017cae35537888a54daabfc63f2afd52d621794b4a92f109ca4b545d805a5172112c0370449164e2308592866b096419a42bf84ae0afa3e7c2570f9d1f6612b87d889eb117c27a54778856576a9d1c0772745503601f940ca8cf01aca334f59807a3d62a35c06f28d551162189476a8770144a22536980fa50ea919c46526d145be2129232a2db45bc3cc879d22d9206610c88189103086c44055d78d7a575aae1c4652b853cde26b8f36920b01fc48255f18dc21e5aa83c61b2a0d52c6215862b24b247e411394b1243d57be31181850856089a9b2c64526c9149e3148526a9b710c4a6d55ed81de54caaf5c219247557a63e592e2abcf18dc47b55e587ca11520d3c1a7047d578e1e58454a8db0904a36813e901702e401a880aabc318fc0d7823eabbf070c22183b4abbb1094a4855db8c5608a2906c44b191e1124693812d241a2c62aecc6310469149e0688228872b145c293861487270e541ff8392853b0a7412555698c7a1634ab485b08ffb01743fe486fa57221baaebc05109055756037816d03ee0782ae4c21d043e57222ecc6b70bb1574e1a7826aab2f1ae4acb559d801a4aa27c5c0750261393e356959c9c971ab401f8f8a9c93392472784a71c95574635c9318ab3b00fcace4f8b9eb20d3c7c5533f8dae01ac41c933eab9f00fca0684ff0bb1573601f86ad25fd4f9636f93e4a67b007499e559d88de498497f53e58d5e4f929baca9903de4dd441a54698a7a5672859c6ad28d12a6635690b295232a4454c818515612a460c581871521572e417880f0371572612d804b0051569e29f9322a17b1a842374e4d8f26176a71ec4bb217938e694a87b29c671b8c39a4df59bea3812717ce3d056238e2715ce010542380a6fad58f1c3537ce6f98e2f1c5537ce6f98e4d1be937be7198df51bde0a9c6f9558f8056183420a82db1c624f1e3578117266f4e643e4521b82620562714c0512b1d37b67148ded1be939563c983be9c6338c46f54e518dca0c449cd4e438dca4e6a71bce0705623862719ce511c6538c670082af1c3138ae72182af1c5538be1588e2e9c5338a471b82a11c6138a615482af1c5138ce72182a91c6537b66f782a31bd9394615882a51c6d393615682b11bd938be6fa82ab1c611f7e3ef8e549bf7072c1064df983ee02aa015cdfb00564c94701402b8056381c14f8df89bf700ac7038e19055a37e6ae48e00805700ac1048e16805700ac70247df9c9a3942015c2db0056087410d8dff00de07740ed83a707463804ae587050c1a184426684df0ba100ae3ef802b008e011402080431c0a37ec33e86850e4637e47008e0b0d5a38bc7098507243609b441a888b281a3d9425187011c31486e6fe8345069e51d470f4e2f82aa4cdc0594dfb8fbe38bc05984a3001a0104702832d05ea37e470b84cb09be136c7078e192436384c03486cb1bf614fc09b93c6a66f136c70b4e2f8fbe010470280470c26181c0aa85310fbe010c022840f08321c9c35b93368fbf57247028e2f01561f7c9e4832b0dfe1f7c14c95cca793087410f95a69c5f573c05984a31c0a237471780712b92573408b82e11c26) (q (ReplayFast.packedGroup 6 0x10b4b7c56ff8ee60de299bc52d266d5bf620b82e8ada35b4475256fb8d5e1ac4b1e56f984e21ac41bc4e379c6e37aab7bc6e900ee0a62b7ac7051e91544e21592371042544ab79c59b0c295bc6b7882ab054a3f62b78ce73053e39c2b77d6ef054e0a9474056ef9ffe0ac473956eda0c6419439b9060add71e7c3a256e986be1072b73c339083950160369404adcb0ab47ec50f3a1e63632b71c59b2af15b8603781e0a44f10ac91356df900a04fab6ece0524755b6e0388110a26701c49c75131a26644bc39b9130ad871124b6156d9888e48e2b6bc1d707715b5631385090f655b4eaa19291052a01ec2eb56d19d2e0a8c778455f8abe04fab2dc435079a11421c6d237243e05e4b2d42fd85fa10141c6435dac1a23cc1ae56cf8f96406a1aec35d07e65834479835d2d1a1f2c817560d8f9604ccb0656cd884a1ec2b65c7930f9158ee099963aad93071410656c78c261c52afcc42d2bf20ddab62c7331f4d5b0e39987312cc149762b2962d02064972b60c73902795afe37a87a8ad7b496c29356bb8c7e47d2b3ec44507d20cdc0e195df07721ba4b3e562f865e58bab2ac4490e660c843749620ac0f11243268a310d3259c43998328a25b04cc89652e581960bc2474c44b0c9a23a2908c56502793e2608091f49b47104c1784a4b8846149a4f4c7290efe58824ecc6030ba50d760998a4b07d20f043e58e2708aa21d443b91f123f2406c196835d23d627a44ec842d088e1fac44049d9884a54bcb03435d8266292c1a289d90f96406c216832d05820bd41e0845510ea217c8f888771c4e1c141f4965508921074929832f06ba0cec972964f1b463e2483a8ff1210a1e6401d86a3071e0e4413686cd0546019c9085655a3f249642129654ad73080412556b7887258b2b5ac6f50e8d5ace0e496b1892a175ab56c87b08995a7e1f18454a4570984b344881885a111ca99922b01c603d4300888104fe00a2b2ed34d201952d63d98a2328ed292e52588f3296953e630094f8a96b1f2ca5a52e58c9a11243e5954d271a1ccc18b92e50f2d489e8fc9259085a18aca5894770f66105c0659226ac9b0b1420e47e78fce04faa0fc1c1283d58de212964d08a5584e03680aea96b5a2c8174a4b82665ab4b2e96370266597419b95372d0210b4212845310ea21dc8f891f92962584c0cc94b514965a7ab09d613180d489e38b9226ad5f496c91b56ad82661f2c196968b22195a9643b8452ad37112c07f8e2cacbb10b419b96a4a4bb4974414561397c65a9c625550b8426542c1064a4b8c2e17bc3138237048203ec654408993b259740449612872f47e43d9408994963264044839711e748ec3e58e26872f0cdca9b8dc50c7e34c4080843f0482209419b842d2d3652c46164089949632646c6843d01121ca46748dbf0c82040c2b28241105223f49384089ad5a112452584a301121f2c3e1408983ce022213fc21d067248e2044cc991b7e040c6c6843d0c82090441388630aca1dfc22482f519d251b404487cb2a9a183432492391b8a0cbc0db8397072209fc47956ad9b1a292c64c8d3121e743cc6df56a38c5610acb518226a1e7040421e872f25ba20a4427830504ee33a2525c64d243a36fc2b290f32bd254543998a4b149e086c225923906761cc434c8271085a1ed47eac2c11b1a1e5c97281c5063a0c5c7ea82eb0e4a1612b38c1252ce15aae137819b06f943ce87995158f964e32879cdbf1a621cbcaf48e3b0dc219f46c68d3119d21bfca8a4fd5a1e63f541c29168a9031da4a40555d833a5572b54c1031b7d5a9e080843f2c2159f6aef81c32cfa0a62b52c4450436577c0e1841d281e0b0c03b812aad47288c90f56a1ad3a54cab4fc75d0f615a768ff80bd2c655a6e2168445066e0664a5a969986ee09c43b986870f1a0edc1dc969780f60a62b4ac64d24395a4e3b9837aaca306540ce8028ac0f32a46ee86412c0d368e6468da30c823234b288240ad23190496f531ba636405ab47c0d1114a585ab46c3e5079e2ea2b45c3e3079e337292dd25b08a55a268f98452ad0f10e41f295b12bc15a1643b8454ac0f32a4b038ddcad0747cc1204b7b87c60f945bd49d993b259fab40c437087231c2b2ac179246e5952b3fc7cb2c1959f603b940e91d323a403b8e2cacf719ec9e1567985721072b3bc41d058a1cd2b3ac417081a106c05a56738aca04fab38c123005159ae0c98028acc7092c91e81e093b3584cb2e89d88eb70cec3ad562991fa21ea4ecd6632c521f2c1608449084a553497187c30c1a18d491d89d92c9e59ac38b87230e4a5984374832908a603fc43a887b23e223f41208caf18be1594a5e566ba5c6553431a89d9089218343e182c12c1259acb3086db2cdf41f4840873720e959b6313862b187d59ae33d867f089255343e1860d0c9248ec3cb49e9884a28b453989e9249354bc91895e293b31094541924913b159a619c8028acc71f2cb3156679a02040c62f5665a96621eab31d629058210b4b31872504e20bac188847509fe128c81790051fe2410414f8e4eacc71cc439984491c4e48ecb308a2d2cc627a2b14c7cb2c51598e1e5902eacc310b491c87eb06761a62b2fc4491c595976339961290574b7421f882aacb71d741bf56158f225852b2cc19500514c6e98d90108fcf1f9c43e564b8642592c1925657809a13aab2ad5dd1891) (ReplayFast.packedGroup 6 0x92cacc835d243a55940dd87970eb244b4217978307da44321aed43708961934125938d06ba2dec1d3910ca25b08643f5841d0e225c9a1aed4370756193497187292b32112cb84821906ba44341f7842f0fd603948965437826650dab93d7c92c4f03d40cb822eab335c9cbdb8a4ea7870eb4be243ab8756406a9b3c06d2e5204a2933c00f2e591d56007800d02511d06bad96e08dab011405543ab82660eac933832d2f0a02241f6838308920b0417a83c11c4e4f0c3e190870e521ccc18883170e6240147a986d52d52018c1478455107621ec94188fd0e823fc416b82d9083a3c343aa8137210a1e643a2474185420a8c74490750e8a1d049b385732e2641029e1c3a50f220e6c1d09005083a0b7c16b8ff105420a8c74490750e0a4d9c26e85332c4d049e00f8019024d2e7636c93c28757499cacc82d705b20b34099832d0892096c0448e27083a40bc1e28b9d067a0eac3e287c30c161ccc18883172e960eec0648045038e00a4340827287571e441d5974b200a011415382730d6a41d2accd26702660cb48178ff105560ab414f8e8920ea401438293250622137483e90810e72417a99ed33d0046049aa1bd78506591d5612d8755286e1afcacc57c9ace238eabe3c6492a995f160b997c38eb20d0aa44c4270c4a5222be0c215042e2f8a07bc631032e03dabdfc4250786527c918930e9def10c477b57bd8e0a41d2bddc3ed205d5ee615490dc828303440a085269aff1da46bf435588420d5207bc0f704615ede21294a6af6b10943d946798cf24bfabd9c18706a95ec63bb9084a8eb47e4a9751c5a38a51d48e3526799d2022466983d924ce2fd2bc0c3d72c92525abb6c4272f0148debb69236af5f0f6422a57ad83163e12bd5c2e90e161aec39357a98042006c09357a78e5a5e963778744af471e1c3d257a1803e006409541b9902606e2bcfc8732c2d5e7638b82ecaecb10acbb2579b944221dabc1d79b2f06359abcdc3d907923632bccc44124095e5e2c3905eaf2b1dc43118187297d5af621196bcaf2710a4a975791aed2288ca4f578f87ae4ffca4b578d89de15642a640fd808203f2baec62b2eb95e2ebc2901aaf131cdc3d1576b90ea47c4bb556a9ad523262abfc1032afd5e1e3948328af0b4b8c18b8ef4ad971114b655783879e356a7b3c4431ecd0e5e96d91f510ee17bc1cb48199032206abc0c84710ee5dfe1ec8450aee310acbb8577da5c64e3422b8e3aaef71aec182568fad1e248abbcc04b2eef1ad41394401855e441a182c04504e50c06182840106015dd635a82ecaee71c5c299575daeba210a5cec3dd07ce2e72bb8d25923f248dc1a6921eaedf1fec15f553d831654f2bb6c34f243d5daeb9a8d00aed3109c312818b044d53ae315818b29d55d9e21a8450944310ac315925923f22882bb2cfd5144654bab00c43d2c012886a3b8a210f655d8eaa194d50f915d861579178aebf014c78f43c5878a356c1ea8d8c878b0f141e58d66aebb24948f39496aeb7004400c80aaaeb3012c846560dac1a4092babc60b0a61587e398961eaeab1e1c9285753801a067aba8c73922155d3e18b95e8ae9b011c299574bade24eecb77574989465032ba3c6f72e865242358c6b10ee65d1634386fe9d4b0a9c75257438ed251f2ba0c8fd10515cfe35a86b106f95cf634686850f2d21a64348914ae7719243e4573980da4d0a0e9c1d3039a00a2b9bd73100f60c7ab9ac43d2c595cce024804b06f95cc6192831f1ce71b949c74e719d0239cc1518e70ae5f112cb4e572d801a04aab95c64d2c655ca600780aa903b2074056555d8c6210bcaae548b8f0e522ab2cc5970c293be64138819902a07c2072c42f043218c477c881901ca5964aed4a6f94de29cc0145727843228c43188a72ae4b47e4a48572392365242b90c3770d7e0deab8fc443076d580e19b9602ae3b1e641c8551788da168c2fe850c8507010c0cf428185060a04a8b571b80ea076ab8cc63d115623142a685fd0b655c5e9188452ae2b48c490f56d7866e5b5ab89c50528195c460c29512ae1f0f9c0f94f678c96075c127482b8e5e20aa7abc7870b1a06dc2d947d38fa6025a750c2ad21a539867308f6705563d5a745ce9b1d160ab4750568dadde39dc7fa82a9204959761f2897cab3f1b64acf54cd820a04f28f1c787213b16340d3c63f034d05068f18140a1131894b2e4e8d9d1a4274a668eb09d1b3a3415482af211151b621e946c86bb5a341ae8ce8ae171894211965d830a089ab06c2a31fe94d460368071063d45a60e3935096f72dec67483e7176943ce21683592e153a3674682a31d312ea60c2923486bb0f441f38ba881130224224835c9fab10ac293435d86ba0224698844b1932111487947d9885648da339c7d90fa9022604481330ce50226b06835d011223cc6c6408986ba022464c8ce9068a10f4b2e40898f96583410d95e92476583410d835d19d2293c2168345026636349c687332d8602246df867f04e215947ea83d10dee3b2c8b4917909ba02cab2ed65d105220140448dbf2ce7040cb3940898266023c0458db101122ed2b2ed62d1b7d38be09985852cb937c67178df09db3129c76c570d866e0ed240ec06f10390e36215838ca96b10ac31594b4ae170b5420e5709849601d48ff5707885a067407a822eae0b3fcc79f82fb20295c0e02080aaae03))) (q (ReplayFast.packedGroup 6 0x4e425b8094b0f7016cc3d4f5590724c147aa828ca64f017c0189326b0f700c40f682ab012d60460fe96e091b7016c46d580bb022602ac2cc6a530b161e6830905309564112983c165260d61de3ce91acb0eb03cc95d544fa0220ab480348ff894a513cb8944d789ae23fac39c6f70dea33caae1c0532b8655f2c38c0850cd961be21588072b6561b610480b09bf301bc6fc586b898e0554b11586980ca14fca14585980726162aeac3830b525752c33c05f005e07bc04b4cc999de1dc4664541d809e5072c32c155016550fe02d81ed287d618e0198166b0c3223c24647d18d4212d49ce41ab83561f425d0d31117420f3c5d553fda7fa4ceac2fc16d03f60782ac8c0532b21617603e85c3097a4aaac2dc02d02760252c2cc50b08dd50fe25a943ea8df170ca375857a86a15e4a2150b780e242dac2ac6610b790a761d1829cb0a715a43908e38b0a30d7ca324fd99ce20abc1548fd89033061440c9088b09f0fec181584d8aea0404ab0584b887218ec96b55618c765582848c4412121612608185632d5123de43e88b311ed611e1e79766b08b06143ec88b12bcd5d6601986a508e10db61b69758acef10b491c9676a79f01bc02193ceb087106420a83b4a6034c04048584189ee14d2136c037069609b2c1fc06d015956f601895bca6771b5c99d4ff59fba3fd41508e76b07b00fc136583ba4b6477274ec29f1d39427e155909e964b15bc2ba8b24aea70064ba95619885a105cb0c58398c56194493f921eaee7238492c91f928ee56cc0659772b06f1bdc1e887a8b06b243cb6645038ed2189c2c686372a46237c47088bf23f2168c3d887ad07fa140c42a5833888e193477a824b037659c2c18c8fd11c960be228982da5a6195a3e1c4490f8560ae36e8498b0530e441fc844eb04f55c4559577f88425dfac12c6370ca520ae087882aaa33527c3b89518b04701dc9655811b02212d4257910eac1321fc22a4f578c7e3d5a66ec43d19b90b261649608acdb1874b364e4980763922abac4272ae9518e1549462844701d411155cf8d6e573aa77c42529dd544617a9510a98310c4a604e398c3a38e2c0fc423303d60862e198169da33b442588ee6b03f4ffc1144fc183263f02c0ecead05424342c0dc769135558ee080963ab03310e4af051efa96251dc20b91eea61b10e4986581780fa127aaabd5570ca9605625b8adea9af14aca6b471587661742165c2cb0e29604e75e84a71d7d604688a84a9223d603e8a784a922ad5fc6b1e847cafdf5fbcbf8580d88464b5abf8ced12fe23b9ac05ceb11d52129c7555809882210241bc58078cae60169698454b007142c780580182e2067abf9c25b2fe55ffe061841caffb39d480882a91fe55fee25a918aac07086cb0157f9a86a0b6429957f7aca208cabfac42304515fbebf7919109524692bf9c25f05d55fc62538edaafdf12bc25a9180a62b1af498a4fc18b2e3f02bf6c61b0c322cbabf5d5af08a95fa60e5970c8b3316649ba57e78d661202b1ec0532c795f9630d861914d15f8e19c833b2de55f8698a837cafbf1094ac057dd8dd24d2c14e47e98c761fa411e57db81da00a2becc3372faf11141da57d5887e32e27e0c3391f815f2ea0097cb07e55f4e82a905b0f3e4082088c077022254e2b06d60d1fb95f46b10844b27de092ab1cc42d2c7159ae024966aaf9f577469f57cda33e46dc2578ee082230444be5c4450f91524e2169492af931ae423d54d78d72535abe2c41108120dfabddc04306fd56bead783e3079e3142bdbc19b00a95ea62048376ac4701cc85b5557a53608fa872c63b2aae08fa853c4392d054246b0a87c8a1170d94b114f8f866e3e3a74fd63f250d3a4e105836b04213a3e5b883cf16e53a2e7498e9f1d1e0a8c1578e8a9d3f3a4c15882a71d153a3e74782a921153a4e7498e9f053e0aac7454e9fa1ca0a847624e93a14e424c1528e929d235ea474882a3055e3a7a748ce9105524242bd4d0bf1dce0a8487a563d885a0134028963caf3b105c206837eac8b4034b228e74af0b5e1486690d305623a62bc2d7851d620a9c753578585520a948835783893e1a1c2cd576b8672064c0bb56698fd659a420e574b80e6057ab96d23108a95ca620887c8ae4f1a1c33d8772adff096c13096fe841f01d4036820eae431094b8b96ccabb303c4aec56ff8d2a1a0cb7f56b5abba109440356a98c7610e4b49c65525360902b33d5b1048158ee21f9586ab5f314c1e88c82aab318ec21c9558ab333ec473f81e91efd50de1bd875126eb5c84b4953559166195a9a6c3cf15351f9e3f384548b5f18dc2d7533d87a62c2a71fc0171c7d44b634986890f2d38be00c800d0349337631f81b704851de62b396b4878b1a4c3408778875710ac92c91f928ee56bc065979c873706bc77c95e086bb02241ae839b089258ea1cdccdd07360f14bdd439b87560e6c8f58e2e8737337499e83ab043210c4099832d058210741ae902f073644b48f592cd269a16143948f732d521bdcb328454a67b0f741f18d6699bb0d746748c5f19a6108421c933d19ba0f0cbb5844ca67b4b8499e51498eee35fc8a4533d99d2317c6838cd32cce1084b5d512dab7e0c249aa92cc8e671ccc3cb4d7f8ed635fa886c03326e92deebd4933d0d311d6603a81dc824f049cb8d435d87564e34971864d08961ca437094371dea) (q (ReplayFast.packedGroup 6 0x61362259564b037193430a55478c62551ac09d813095e12d48a557a589523a02bb9c769247f109491f56f18852201ca4f4a138ed2284ab2dd47511c1590e212965a944711948288a23094e41d2aabc8b10cad284e3b58a12a9cb0dfc1038378933b009c4ce52c59d120a848024ff5ade23fd2297c46708c614bc170853094d318343364901843229a2453c8a712014a362bf84e09f933f2488e50638c86174a781c6490ba53b6630082328e07119482284a30d121a04381846320c2129c81a4e1fa22612a488e4e0f8e4229ca541d035208a12a473f4a7d8c7610f4aab46978d1e1a0434b86310e4e29f434086930ee529f6831906713271c84c46498d8dfe138234bc0270d1e1a04b6a85230af61c9c4d0872120c5148e0138473136a185c30386970d1e1a243408693134a148cb2191e11356238447591f910fe527c4c6923b130e264caf1899a8a4b4784b6f88e48a47009c23984a308c6161427f85250a4640d48318f031e8e00e405c928d30b129be22391fe8ea715844d24473804e1a3c34084730ea618b4317872713421c8482b88898aae26923a9c0270ea6297a239c88908e6009c3a98a691339222601387530af2222453489a09113009c3a985790d1e1a043938721111129a63178a5e911329a483e475384321a04349981b0ee6387a239c4650ea5009e232802708e61d4e3a988891c2e383c252894e91132224233846914d229bc32e8a798cc61852537c465144661e2534c46708d2197c4bec6650c292226534894f20d51d4e23190411c164b1481a4473804e128c232846314de288c2399031206e12bc73c90350ea6195c47091f9243e2224104879f2039222600e801501611d4e239846308ca40c40138a6f144640dc2578e79206625f44ab8155201111ce0138a6f1446128c00e8a790952129c82a90611d022a0c812847301960544a3b93d524b220847c088e1124e195c90f834d12ad11ce0138a79094e29bc51184a320c212a47408a83204a007400a8f0500723b64a7293d50ea602b47c08fb303ce059423988e10cae29f2239d7732ee2222423954e5804e29bc5118a79094e12a4740905502aa4042239d1f92ee6487c35484729db31a3c34084ff0a161c9c8364a83803a0054c364a79804e288c2518465003a005482384b51cf6411453c986d203d29e634086930ee6009c2328a23208e1e7c8264a6f804e29bc232846314f240c4255903694f31294258904694df288c0134a6988ca118c82084a520a1288e25186890d021bf24b9c4b51db125be1ec958092d7288c3ec478384ae09642034633887e613222cc62b29ca56ca013c4590f062a344b9896f004e544c54686810d2616843b9905a804f11643c18a8d2f22255c4b9896b085618ac11082150d1e1a04013801d002a008c2bd8a6f0c662a0c39384ef2a5e1c8448d89251c36479c51887d90c6a167c42a478392de1e0c4a7d8891c264b1482f478392de25ac3c1857f20a51e0e53c896b0f06253c5344a798d261a043b9876920cd253ebb2894e925b111c125445992de195c4b9896f11c2239492c91f92ee623f4a3b921f2b66616435488830e3229e449684590ebe23b439597a4acaf1da4c1c4973acae25bc4b987caabcf1cbc938497392e6595c231865f0cca382c5184a8f82f21f6253ec95712fb5e44546497388c640ca3c1c5790f0525be4b5897d151e25bcc498a7c92df25bc4b98a8ca58b198c32e8a30951f13fc536892523ce51dc284868f0d02118c393903894db10aca9749738d021a4c3b984630ed240f24b7d88b0c5625bc2aa8a6511c229b42f08a792e2225ca4b7c62b258a2384486896f151d4b1692c91f90aa6118c962497d8aa618ac231988712fa29f45468a8f11c249648fc92c5a8ee56cc06587170a662962547c6530c7229e253ec5530f0629a24bed88712d65dcc470890d12df1a0434987733126622c2a9842b0c56118ca489711124a479ca3b80cb12de4bf453e85e112fa194c31c897294fb544c0bc87692f22154c3158465003a00542318a6d3122286c54784e50dda1ea43d083c10efe1e1c1be8a2d1e7a11149624a6d94fa194a4b7c027003a00540118a6f12de579c2f08a6cb127622c2a985e30f065c444b75891af225c444ab80a912f95b5623184652da91e0e316878292af255c0448a1ab11f142481c588d8ed229a2c45c4650aa6118cb6ac4e10d121a0437f4a7d8c7218dc53e4a65885649648fc96d528ed29662b0856914c92946528855514b1621e28385052969288e51195b2aee749648fc87d90b42487a52ec56114b125ae52e876912d61a04349877320cd29863ae81792d4525aebb98a5112d610ac34786810e4e1c84c298e1b14c2297c331907c94bf1914518496bb116297c4b59886b11718f452c496b8bbe25acb888a5cb113199c713988aaee75dccc44988d1392086cc459886b11b190452c58898f0618b4c43ca61310b18e452c5773aee6154cc4298893116621c530588b8cb6198451858898aa6621c53086671c4d621e31586533072238492c87d90b422972c42d8852ee718ac23187830c5a2984bb98652b10b621453086672cad62162a998390ed229723c1c46708c61e0c2988717019652d2b2bc463208144de02096569f9344dc2d68fc8a8130e74a045883830e060c5f85881999e2f9c0c28b6eb0ff01c49d5587d80b2) (ReplayFast.packedGroup 6 0x4db600a95c8a6630054998535f802a536a9aac0152b454d0600a9572a6470054a7f52d5802a5422962c01526811a6600a8698805300540144f1589665c4a048c05b03da0242351c6cd00ba0aac01892c5051a1a8c1e980968d471a8c78a87eea58b017435182ab006220ec41f92b90fe209ac1ef8096a4c74aa434284fca4b7518c50451df886e213cb56504da08e41343cf901e9fc341b439c90549e9f052cb094f3d8272569a798c04f1e793cb610084cf2b4217ac28e85130b753caea78853508f902b60ae80ac9e3f1634783c6232a313936023847c96df00c402d8096948b05b40fb804310dd2906a3f85d2946301c49f44a138dbe44ca442c225110a616a504c05d2b7927260a79386938f1bacc1049bf8a0a33624d5c171247a1024119499d8ac6477a4cdc4390846187c92d8228930715d496b4957882e10341bb494b80a63f8478f48a3802a0384bed4703802a03a493145099f5639dc0f48f7c88e711cc5b983d916dd11ce1ef83e5198d11a6c41988088cb005435d9330804f00449b6401d803a009c79685051e55009e284850b231500768dc8f310a0e464a00ac027003a00544c1401d88e6255c00e894b08d2195a1e2c61f087218ec0a3c42325a90076381801c802b00540a38601245a11cc1e287cb142642120a3c46508e6051c3e58f068e0711cc4ab863b10fa22cc451865288cb11cc4ab8649133a119431d865308d323ac43f801d8d260072232c01508ca1784726847312ae009c00e89c9137e15bc1e7980688cb192400a8e4d08e6255c013801d08ca11a438185d10ba61dfc0d4899d133627244df96d5086a0f3c2a9865711be23ac42f887f3051266e2398957133600724cec47312ae5f94a3c89aa933710e4872493f8b5a4112451c47312ae5f944da89aa8d031084a8045238846611a013ca3100290076013801d0c025114a874463824255aa013c0272a1d008e46088a2803b543c49f8015003a008c5228a31138e009c300922d148204a450483c502061db47a7402788e651e43e58522802b1a042318015127e15d4327802713361f2c4ce905ea42b0f944afc575300d118e327801508c6252c32b88eb10fe5794c4d895ea25b1874c51510d87ca601a7b0c8e11e7715d432b4ed79ec2238251ac2c106560c92511c42107ae114237ec42526bd1a2632287c0802b0054340c47312ad005632780150f96288a00ac015310a28d432786890d021bf40a387cb210241d4212873b0e6e38e200ac4730f9600540a386890d021bfc84090750e76417c0aa901a88c7051caf4401588e6118c3e5902f1dae1a24340801d002a1bfcb77936105323cec1958df0a13f0aac8864f078f8e1f04222912c9dbf11143e3446388ca118c34486810dfe13942bf87cb003a005476b8e271d1241d415782a91fe2406c14d90049daf128c099814708ca118c840904120a23a24367803328d24c8c82f85451ea6053480d4ecd8c921742750c5ad20153a5e045813e94df400c83f82fb1ea1297e9aa892494bb442484f8eb294b35b4415082af21f929469628ff0922f0ac41568e968ea7245c3a9829f1d4128c60a396210c9a5972516c76b3071269629f8f4c934312ac25b8ecc932703cc298498da3d61c9a480d81d1fc52326311858d030e5462444c8c924a11d4e86682a3220d1a3eaab95748b033b5c3478ede8a5f048453744678a0e14147834147804e14bc4ab8147129614bc4ab81470aa622243a9846708c61602444c52f12ae29640a3452f828e154c480852f004e22244d0452f8c5a14bc7028a5e8d2710e490a468f894e3bc2291c68f0d021c9c349877320fa264c84241478a462634480868f0d121cd42248147288a26768f58584828f10c410c868f0d0218c42c287270656051a4c6c5231202261e3e5905e828f0b043448681003a005417782eb028e3cec18f494f886e114a291c027134a148c4a787290c3a18e432888e511fa49c44c3494f929e255a3dcd0333006415a34bc3f72a5d16063188a2c8a471c0c2c085230f7251e44ce45238b021a5c70b85230f731ee483545238af651e42918a308d2f414c344868108ca118c2a9898d08e6255c3818a5c8b0311cc4ab87030b02622c5284581a0a6385c239858120d61ee434b8a30b15310e421184529eef07bc7bb58a782423bd2c52c4252a5d628e21292d4b14360648f99580b13f06bc7d7494b8ac215d44a5589d8c3e108cc25589b8c3a1094c255475a8ea21da511c463144641024d5c61f0c3226aa592c56916493b3e2578ecea5b310d496c5899914a2392c4bc59d10a9621e1ec876b0efe60d2c09d2d308a13936324846508d23932c07c5550ca939360e58e4cacbb4874c434983804e260aa8fc651292b5254470550f804e266aa3cc2190c6228c283cd50f0f51383e2ab84ef28f12a36312876d246929cebb494c90b4d293ec09980f1d8928b6078853092af255c2128a4e9437155ca8f49b58c6251124abca4f004e26d43498957143610bc539892710fe611c22a8a2d0782597419b819926e929cea488a8c92af293c4ab8027136a0f6422a887723f203bc23384630ed64864a9787af0c2e29cc38b853692af255c1a28027136a1a3c34086930eea1dac8f587271c1e41e2c4ad6770f91624e31880f1046d6246a6387a8b11b11249025743ae865772c44c7352c41621e34486930f2e))))) (q (q (q (ReplayFast.packedGroup 6 0x10ac30e983b069e5c82339ca050cf2070c21190cd0ce6285c507861f31be249449388b310fe6094b1c9847142a18ec5008e55137119ce0128013034a19e40e186732f222a22339d0cd0d061a543bd97ad07b2187c211884329525c5449289d1086a22cc51498251caa2a1213ec27704fa19ca33cc6790386258433c86830026009434a826104b6067c3b993de92ff2a3c1bf495b88465c5233cc67912b6070c4c483e9131e0f0421186830d2a1dcc315845110ee4964113817912fd263e2199565137926261e090cd08462624b8a8433087255944e8498988465c54bc88433087255944dc495b8cf2256c2ef86830d2a1dd434586ff0e0d256e12e86792dfe1024bf49565137a070c12d892b8c56108c229892b2e4119e64ad86790385258e4fa89cb0202250a353c797271919e6353862b0846097c12d86792d6a5c54c0f986f0ed6032c38b82f1085a283a33cc6a70872258c4de845510ee47e4a47867892c710dc21a84330d161a0c34a82610436526c77a95730f2e27ac3ba98d72c420c5c80b46a787820f8c1ec86a713b9256e0e1895b12ea10b44b0495b804a006c0ee898912b60f04beb896292b718ac211895b124e1ec4c6298cb08726284bc78a1492b7108c43f88212b021f644ad8183137126264c787d902f225fc3ae921f124e21fc4c48454931f59244c4c3c10d4f10b43534961a19a2584b51497f84c2096c9ef49598c0e29a2495c75d10ee60e41be47858afa3c6a353c26104b60de453083768cf3526c4e842518c5a4d120e1c251135e070c72a898e86a71dfc4b341c3838625641f2897f0872531a128c1c312b21094128968712fd094612881c312b20f94a6342518896086c0e1895907ca1094495825107fe115443b887910b247e43f189a713121dac1a994ab06aa1ebc3d4803b0d4e1e043c287190dee19e24d3c68b0d061a541309572931f269c4c749b18c461da4c1a49a7879e10d4a6341c3ae1a070c4c783cf086a5dcc4d341c3838626bc0e589b112fe10e4aef898907b21dac91f970d8c46269aaefc25d07d25c3420496fea9531874920c42507b249024d8c1c32ae226ba0e1c25d04c252a44bf95df2936070c22183e913620efc4c4861d310d52a6c7183e913121dac4c283c10c7e10e4212825d04c256c4ac081a910f211143f183bf0efe52a2c73c61d31be639693f9824b1c718fc21297d7035210e4ad883e313095e562ee8670a46348c41ff9794b1c30cc4bca58df8c3a5b32b8ad71508a125d610d8974a3c706dc8f156ef88465bba72ac44304ba09840eb8e54b1bb18ec30f8451303e21d443e80cb23e222cc120865501fe154c0ad58dba3f254fa4dec439086a26f2c6cc63b31a7187432954c7ad6a269aa55c7a5298e11524bac44b0fd51e8e3bf87a292c352ac4b08974a957634ca558a0e92cf1144a6387a692c7259c5008a1d07ae258ac6bc76b140163163b589b8a19b1dacc62509ba1363a9c15090ccae3f1a2c341825d04b61bfc981496192c2062c4ac54ab8306269a91bc25d0036009413081dd2e3e0782380c68b0d060974009801b04b602bc3808e709fb354bc4e54f1b8c5a52aa738cfd91ce23ffc1508fe686971a2c341825d04b63fc480282a3054241d478d8e8886933fc4817834906953f7692c91f92ee248dc7ee58d5b14e1cd4971521182064842918d49f2462288a1a5c34b2d45634e0c28187131150be10b8641285d63462bc8668a85f13bca1758cf884e5e3a4b3d8cf078e0f0c4b358cf92c20f3450252d3a5a61152c66c61d3049632e3b58960a14f429c22a58c98efe4942bebc25d04c25f5ac63c409076963163b48a0ea59b51a4966446588820b0419282190862107419e833f08ca038c07a8028b187155ca5658c18dba4fc2a9dc56f2a7562fe2ba8561154562f62b08569177962ee1929331063d62e62ab8458b16f2c442aa8b0eacc31a64b3086d909c148860db83c90f0e10f491055b1ab6208fac45c017001a622ac5ac33707d20deac59c62901a2607ac58c623109162be32395c8b15b111c7b158ab890e153ac51c1af21c962662238121048d545e3109516a3e747cc96e588b8c8e507c08e8248b10b1e3c3c58698a5a74b4c329524b884a492c22956d5a46a5b54af0446585821192c41c2c1146a0cac232c31f0ece1194174588187ca2062c1cc17924b21f62c19c46d0a1960a6c4c850cb04319243e0581d884218acbc74ef99df208fac01c3e52fef1094c5057e5a3e24b72bedc42307ca5bbe9ff908894e718940c58a72a13b06bc84e4537a86a14dab6ac8c1104d5b0e2598884ad5b0e8cb1842e585aa0b9420e5675814e02840145589806612cc02e9588802b02f40248014ace347fcb35c40904692dbe0f48b6eacd301e495556618e161b8c34c565da0ba3d4409c8e86aca355841fb8e38ac731864329561f923624948f891e70482202e3ec880b28ed48f6225923cac2b1094a4892312c85584e2c686370b615726316857d0cdd56f6372831128120a5aad3cf8f0f2d480638680c109f9005600a9200a123005484855a3802a60caad0c0152fed55ce00a9638a4570054915556b802a59a2a8cc0152cd5543e00a965083a700540e9541f802a507aa84c0152c3d039600a80e4aa030054b3854ff802a5b0aa6dc0152cc102d600a80b4a8f30054b3a4881802a2202a34c0152c29) (q (ReplayFast.packedGroup 6 0x5c548274255a0d240649ca90731f0e388c12a900310223a1c145802f1fde014c16b957d05360b64827807700f63c2c16684af1ea23edcade813503d24302145d06904aa400c80c88111d0e4e54839891f122241fc14589e5899e5e3a145d01904aa400c83488111d0e247c488907f272a41cc157828b1e164ebc5f3491fa72a41cc1578f87007641a403b807f00f63d448278fb7095e3cf45b7905d0fde133c95c92132ba9204602384d5101f082417c428b84aa400c8348f87101e420c9bd8e871022423c1454811a72a41cc7c389e5096e204482e92b9189d203e80c8255200641a49ca90731f0e3924417880f123e4ab44f2c4a3095e413c94093d1120a56147db491f9f0e392441a87f104a6095480189e51d0e0a2e5b7945d1f6e079c9fb4255a72a41cc7c382552f5a3fbc151958d13ca3a1c02e891f001e00340268f0b1e5a420c724882f106a20e43f8828b14124fd417a813302563d42796c91f009a3c2c12a97ad1fde4e5483982a32b1a2794743805d20d23e1c711908f30b62dbc82e8f2d1f6d423e9ca90731f0e00eca30491f84aa5eb47f7939520e60a8cac689e51d0e0174834891f1e16423c84186bd0902133c82e946330b5423e02e939520e60a8c7c390691c9220d43f88a0930b604cc82e84cf211e421a48fc2552f5a3fbc9ca9073054656344f28e8720d240647c397d12106392441a87f1141204cc84382e120f61cf482e8667123d5f469ca907305463e1c01d90690d7a120c2408521097a417482793079e2e3cf47a849e59f0e00ec8349019008e13549bd94170412501c05889c913ca420c7a88fb700ae3c2c72480b9260d5636bd68fef20d240649ca90731c7a4ab674380472fa138f6251939520e60a8c13a90692032017425784b7209e417471e800f001a0134ac68f0b189e20bc41c828b05ea4ab45374c4fa0d209a46274e3d9c7a41ec9ca907305463e1c01d849b105e20e414582f52faa1cdc83f57d58dc61cd433e8480afa3128c10480b130ca01cc82e84ab209d5eb680c80530d82388c139925305b641ec9ca97ad20e55ec639e905caf5b421c39b87bb20fd5e3e39d905cae2b1b34363900320fe01fc488570da0ba54f47a856ffa542400ab6cc12b048a5ffab64c361210d12ee25d83809c870c747215683a542413ab35d4351fdd4306860907e9e7b12b479e56638e7241eab29c53f30c2024a9cad3a520d14c069da901890674e54841426584ca20cc41a92890fe24c02b0fd37f20d1575672490829e2f406478b8f0b05c2496e39e907a9e2f3c5c74384b70276496a78bd01900da052478b959789aa41a2abbd37b19a31e7c8414ccda0ba531c83f4c4fab2e41ea522c521288d0a3636b806b148a20ec448828d2baa4cea5f3c73720f5277e442909f1e16276e00a8f868bff189c27785fe921f18743b5890f243125be12482470c0259aa3d7c6150b7a196c2f34465802200340f04451a93e2f7a20fd8a708820cacabb82c1063e0a4423296dd2ca6107c5e78c4f2f22316a20fc441065655dc160831f05220cfc4b78e05083a107c2328a352dba10e43d78ccd13b6277c5f3862b08a21f2c66992e11f26476c8f085612d52334403088e131ce628c0d992590ed2202a228c62b0c82277c4ed84392cc6246c492892723e2479c43f8241047e089c228810d035205940f583b92c3e1ed43b497b0acc754bcad9966319951ebe21c876b07b252a4ac0971510ee2fd48fc952f0f5e2fb4b31c7170afa0bb4baf8532aca71104195957705820c7c14884652dba581e6638be92f223392b02c46d08b125be220832b2aee0b0418f8291067e4c8c10e841d083e03ac06f80f301961194b6e896f2c0a074ca075605979e577c62b496f92de1c846658bed2f2233da4b7d605296a2fb45f3952f124e21fc4b7560599c22fa4aefc7212969568662b8c590c4e1c8470787b2867f1104205833d067e4c8cc41559b87b228927c9c4252d113b0e7c981e91d855306af694c0a47b193491e51e3887a478a546c18b151950fe10d96d892e70ac4a1f46ab896225ca136c6ab04d937e60218df89463137c518553d895661a2a66c6ad307951e62099478a403146c90053b98e464ee2a63c4c72829522e10d96068503095414053dfae12598a97fc4112ca549eebe497f0a19b10bcad050b388325f8a840c2db2ff139561e9948a951f10aca9e4a89855642ca542c64d2fa129fe32498850f8929a61ec980694c31f2c9704a29886e17bc2f9854d2a6222d41fd9604944b604c3294a1d88725f5250bd7e511bd28561d5887693f3189cbda42fb93f208e412e900505ea1a44345801b00421cd4098908105f63d4a4fcc2f50d221a2c39a90810e5e4b8c4e749eb8e6e492a0edc433089211144f789eb079e5ad44fc4025942a420450a825d2002102400d8025089611143db907f142e28741c3838b20523ed40ed81f9046618bc3e54a1d88662874212845310ee47e4a9791eb1449285e50a844508921f2c12e90010cf227bc50e827713c528563dd901b0d221a2c18a8734941f00dcacd92fe940b3a1415089e294031ab4ac449dd8d221a2cc6a49d1a4f6400a4e5c423087218ecc4e8453026e5a0a4dec9d525ba29fa4dcc423307526be2b194cc934f19143e3498f8bbe5b224c6c20107e526262b0989c92c3108c31482268ef71a44341898c869f) (ReplayFast.packedGroup 6 0x23647db933b23a616a419f907b06de29bcb1093ea867f18f4000903f00663884352975908de163431084ef067d0d9e16d9018867f227493285b28123015c80182a5000240fc04887ef25725732145d00320fe29bc9c4409180ae400c02e8001207e024484f8f87054a0f04019808130f6025c04a90691f6e079c099816d26e2413c145905d2cba277c009923710de16a4448933a8517000481f86ad09b2089413593ed068a420cab79216844b20d44458f0f2819024602b9003054a000481f8033094612a4259904f20d2417436e93711f6e485c84193ed106a1fc4843809102e3199c09bc1330b0d0456254986680af587c82e811502e204dc8168e8700ae3e1c000903f09662a248618fee82e34c04b2e4137822a3a1c9678fb700b6000481f84b3026e015c7c3803d01261fbc9418f59106504de08a8e8700ae3e1c0f781e9205a4b3c7db4115800240fc02b8f87007a388c7d28fef022a3c2c9808f510172569482e8507026e40647df907f01b24a244438739044a4f9483d411580e201040b881150286246426f906882e31374ae241159ea20104038905d02e204549e9904e822b01c483484df30da02c402b8f870dbe083408a84df242e420a0b8c07102e207fc834417191ce406208ac001207e12947ac8883260a40649ed8fbf20fd015e02b81151d0d015eb0f905d000240fc7118081006612cc02b8fb700b605c47f7942d1e6250e48168077210607b4b2e86a901261fbc941825388de1414283907b05ce3c2a0b8c0571f6e587c82e80810dbe388c0b8902d20324ed419f8297073a0e649f0832c82e3000481f86ad096600cc155853930f5015e02b85a90dbe01ec0b89297209d05c6711807b1e623fbc967902d0dbe5a5c145816d000240fcb0f905d096600cc040825d090a017cb6189df1e163d44b2e804902e2025427187ef03f621ba08aca3120d1015eb0f8001207e0454a168fef20ba0d9cc1192cb25163d4402b8071209e14fc74384a9091a22449418f1504a50d9e82e9019067f0c4483f873904a505c682e813901fe000481f84b301022b7c0af93d7062241ec39c907e822b1c1408a8e87205a388c2518171209e131403f928b1e620a2c7f79301000240fc7438f512cba095602c95c082e3128c000903f022a3a1c019902d0dbe121402f817130464b2cb4b82971ea23edcab181ed04aa4174b2e965284ab136410885d717162da40878bc682e34c0481681151d0e0a2c251825502e10a2e71182ab1fde40640279777061a0d7c91c425589b241a20b8cf511d0e017c000903f00664174b2e853f30c2025208ac25d00e2010c96582f502e24f3c0b68df90946137426680290266046c82e904f016e3d44032853f022a12320b8c07125961b7c89984411c463e947f78fb7077205c425184dd099a4174827806904aa4c047a84255800240fc29f848d11224a0cb898253a64a41ea0b8c04304ba01c436f9133067a00a4965891902360cfa000c25504a605c400095971d0d000612a800104a741cc9c5906883571acc241400182e20d9c000905d099e510c7f7400184a6400c0d5904f02e2128c040825508ea127c82e84cf1fde0a2ca0e807700f640b47a8965d1f6e54f44478000899f094c80181ab209e1b2c15780311e7a3d4403b828a893f0d9c0b8425382e2094c23a849f04aa133ca0e8fee899f518c28e4253855205c483484bd099e510c827905d04a63fba28ec1710946020428e8fef14120d9c82e8f172cb91476bd6849f855205c4251902d0d4640647f7851d093e1ebe16c8f0a8a3b09543f688391eba1e7c7db908302da575c8f59590893f0174251985b20ba0d9e267906885174064145891120fd0a2e83489e502e106ae0b884bd20d105c612a943121061e7cb35902d03563a1c0b89003051612bcb41428b85160954a18925f210505c612a8171040e41a20b8d06906ce06ac743825500a2388c95884810cf605c425784b7209e4174a19849e82e3095402894f120f64ac40d58e8700ba1b341458e2316ea5ec441885210a2614740b88f0b0f5e09a4827882f1eaa05b47db436783563a1c145825500a20064408904f00f24b0c41892b1033e0d9c82e965d2bb26052418c05125864ac40cf83670a42147411a481180320174366803105160954a1890830d3e12bc5ba825320ba20447a880751f6e3d544179453258520464088adf026a3c2c2908582902304cc99342538d9a00c498341ab84a60a2c12a805130fe3eec9d5820320063edc02b806d00e602cc7a8904f20321174c32814f20ba3c2c255953d0a7e02e401b8b75112206aca0d428b84aa20c4816828b1fde0abc1518e8730fe400a145c6c1283909569ca907304aa40b4408828b10630ab4b35428b84aa40b49ca907319a22044145904f04aa40b4834939520e63e1c9bd8e87286a12bcc3388311fdd2046145904f04aa40b4834939520e63e1c25184d5099e3a1c82e82b100be619c3f6930528521e7c29e9083210e41fc1b0925a851741a425e828b2cd51b1ea378fb6851741a412a902d272a41cc14595771d0d0a2e1458255205a4e5483986c7200638f435146c7a0d212f4950428b84aa40b48349019272a41cc7c38e230d961b34363904f200641fc25e957d26d224147df83111fde3edc2d48e8725224ba402d81e902ca0e0cae54255a0324e5483982550d96))) (q (ReplayFast.packedGroup 6 0x12d474384b120ba129c82780911fde61ac80c4091812240b403184a3000240fc02b907309624174253904f024e12d4743807320d24064950815520064f547c392e9105e20e485886c68123015c8398001207e018c25a8e870962417483484a30412619480c4063800240fc02b9073022a3a1c80c809120ba018c3f7928330c63d94129406380ae000408a8063012213ac272905d207e3a1c019816720e661f47a88079026e017480186eb044504de02b80630002045404884e509d63a1c09b902d207e41cc4b98fb70b8600cc0b3905d30fa3d4404b985b03ce07bc785923713b504de08a8e8700ae018c000809109ca40640b8905d20e61cec39e907f20f60a343f792b9026d0a3602b80630002045404884e520ba406481f8e870066059c04a985b2cba3c2c03c889281230454743828d209e017c0b38001207e00cc14d809703ce015c83986cb067e220c98295930b52018c27380910af217a219fc05720e604547438001207e00cc85e84ff01230454743828d209e017c0b38001207e00cc14d80950266015c03184e70122161214dc05720e60a3482786cb0002045403184e70aa6406481f8e87006638843f787ed25064c143e890bd0516564c27f862109de163431e886d210e23f43338585029a054c7a88f0b27b661643a1428d80c6130c834428b8d96571a143ced90495088e02d92970b863eda08ad01900ae41cc08a907b2f62088c031411580c60a1c16d8fef051641fc7df9003022a015c8398001207e059c031829b2106392c8348f870996413ca9e828d1ea205249c295be85371c2c000903f02ce1adc39384ff1c9d0a2e02b907300c61cec143d05d0447136c834416780ae1bdc839412780ae41cc36696fe80c7015c8398001207e018c7438033024e4a0c85e822320ba141c0b3901904a7094c7854223a0d2018c743812700ae41cc000903f00664a0c85e84ff2b16421a09bc05720e6000481f82db1fde0abcae6412780c63a1c02b9073000240fc711883b1122406409382b105520abc378902d20063fbc950904f2b8e088c83f8137044b535416b82cd2811088e71193db0a7a3d4482e830f029a01dc94f829a824f049c834417180ba016c80192811f6d049e3f78001207e018c7438033210e049c0f3809700ba016c02f90031f6e271c827413780ae41cc17a83110ffa400a093c7ef000240fc0318e870066015c83986ef024e413c0b8907f0e76417433385ed0b863edc02d8137012905c6000903f00c63a1c019805720e651647a8805930fa02540b8905c824f22443f78001207e018c743803300be571cac980950b5215942f6866720b90246333908680c740648348001207e015c839806320063efc83f82230e6e41ec0938fef00e24fa47c38e4b21060244112902c8123088c048904f0412505cc328f511f7a4172111c0632006015c83982231fde0ab480c902d1f7e41fc834820930ca5e3a111c06320064064093d0b700ae41cc7df81552f1e41fa048d6ff00c7015c83980631fde011404882a7205a049c8278073016208248344127800240fc0318fef00ae41cc048901905b641ec0938f0b30b2220c98282a7205a41a49c3941702aa5c32093c05720e60244153902d20322724834409180c63fbc14380631fde011402b9073000240fc39e901920ba61ac0aa8f4f209e2b7c7a88091250661643d7409180d620ec4489467020a50a2031c05720e60244827806320f61cf439b8ccc80c741a402b907305464064048904f00e6049c1119083107609d49f48f87044a40b4104941730ca3d4403196c90515089602b9073000240fc97488351116573a111c001207e392c83493e91f0d049e000903f007e015c83982a328bd0456000903f007e015c08a907281234064000903f007e015c83982a3012241740aa822509350456151945f1121024680c8001207e00fc02b907305461a84a288adf029e05247858f511eca4e04a9e405780ae3a1c9ee906880af000481f805709660454834405780ae400c02e8001207e41a40488fef054240649bf905d110a3c2c093907f04464cd4827853d11fe094e170907a84471abcb314127a0d2015c80180911fde4dfc82e82a1000240fc36c81170a5a41ec382867d1e2a1324441933f209d024683486b5266a413c048902d285a3e1c35a80572006000481f937f20ba14b483f853d23a6224439c92830dfe41ec7ac868725de420a08ad37f20b9024602b900300ba000481f80331c420a940488fef024e045441d883f25061fc444a809720d2079c0f781ed1f0e3edc0b69371106e413c841933b23a61aa431e846f273a13bc310859d1111049e0488fef000240fc25184a9209e1b7479c411580ae400c152805d000240fc01981151106223498287f3012e025483481e703da04cc1cc8fb726e2413c99d85a9044504560488fef000240fc0198115209e049c7db807d256a417412986a5050f0d9c83d42538002094c81f412781223fbc02b9003054a0174000903f070a42c414386d105ea41fc1b7907b30b23c2c16c9018822b02447f7805720060a9402e8001207e00cc71188d928ce4e447db82f507060cfc44b87f3022a025c04a90691f0e079c099804f02da068c1af8371024e0e660488fef00ae400c152805d0102597414584d928ad049e03a96d9024d0cfe02b9003054a4e441c1946705ea) (q (ReplayFast.packedGroup 6 0x206e44088c70b6119e633c893d103653144cc481b92ea290a33cc81b0cf226643228933115228e240dc6791332116c23085e3148625a4312881a8cf318d433c89c50c5e508c04885e31dea4e145238a4312d22324503842f2bb60054a3849798c6a257421589d312f22616a64908892f318ac22d84610ed2168a40dc769103657ba4bac62b08b61184a478769263d22a622d845f0ada244233cc5790aa618d4322845b08ba117c51c8a3f138a189c390844b0a1a227c45488a5115620844918fd5133218bcb848ef501fe152c39789f10246486433c8a0691cf18fc10b846108be62c447349738c82040c853496387ca5f7a473c8c711cd254e317866a928f0f94b5a49438c4e24ee390924a927310e4212824123e20f94a15491f8ed25c82467c62d31a118d631a88cf123e191449949378c5a4d4a48fc9390afe247c46782170c8a19ac521862f126e10ac4cc4939923e24e449d85570aca251249dca630ada252249cca39042e116c230845f0c4e215444f94dc8c6b10e421288cf127218d4320893314c65c5ca974939884a233c10b8645126624dc230845f14ce189c39094ee926f118422f8623126b2154b9149338c5a4a72497d7b50ed21c84533491f8c8228fa40dd48d10352446390845891ff116c23087690c464c7caee48cf842e17742f188cf12f225dc47bc63f0c4623da467c5dd11fe22fc488863f11ce233c41698191486085c230845f3161244622d8461150e24163b486230b4523fe2ee88c711fe17bc4738623150d23fe2ee88ff0c8218fc53d48ff918e085c4738a8711ef116c230845f0ed22276a46889c91cf118422e81af0b610ca63da832891b3041421b85630c7228a496b899d07f6549446f48a385a6422a449c4db049d0a968bc8ef1054a43f2447c88f233a12a48da488f896a12bc8c44889a6c611ca442c3d9246111462288bd29103117c230884890db10ac71c485b879e0f4c1e48b90906f407481284a7203d20ce212926a87331a547af80c886cf0d9c1cc48318c8e20be0e9824a903f0d143b587772055204610c89ab0c291ff6aab95ee8fe311947dd47eb8642052419447d1886208d23d7c2c106511dee208881e8e2b112419592048e071c0c38a8b4b03162ee238ac183030e30ca381cc0d172606146b6470182865c0a378c6b70e1a0eaa009c01314fd005600980148da3004cc4546c780264b32356c0132ce91a8e00998848d33004cb30469580261c0a348c01311451a2e00990908d07004cad1467980264332339c0132a3116ce009950e83a7004c0e945398026507a28ec0132a11039600980e489b7004ca8044cf80262202262c01328d1130e009948a893f004c9a0449b80264c8a1dcc01325a90ebe009935e8757004c34c4029802600a20b8c067272d004e0b880132e3d0d262bd8160867f18bcaa2425b8f0e00020b8c01313c6406c0b8825b08660cfa12dc9e304b647ac1a4425b884a004c12d924b08a61c5c43b97f3075610c44c243a98e2e52d212ec1491de9070e1508ffc82cf10bcaec4021a3e64b6a00dc6f721ee3bb415090c68027059c51e80130d221a2c12e825b0036270c77a98a702921cd44f7872f1fd62814800401b838608e40b38a3d0d221a2c00d80210e6a27bc098920e869f1584397810f14525aa20e1c32b0025059e1d783a9075e004c0b389d508721094229887523e226f419589fc82cf004c1a783b902ce070a1a7c01306560d3a1dcc61f0846114c43e88b323c2273c31d88f6875f004c0b386788753004c3e589dc82cf1dec0b3439da1563b2415090e88733119c77f425f8172283a0b3c25f04b603bc0b341c38386265a1cbc72130dd0d9e3dc8467311d0d7e83a82a320090d3e21b8439136d0d2e52c96d121320aa486543498c4e279a19fc21908621faa17dc61d133909a6081920684a7187494a949e83b70f8cbb94085885a3e3a012d15122ee12c48b34013804a076c129868b0d060974009801b04b609a44cb89e32eca1c0451b84a30f961bfc04286450c5a39c433585e3015509a601281db02e319e43e540b5a65a1852012c2530d221a2c3418695043210c48f58727004a28dc39087eb12ea11244e18b7b13de04047a540258d061a448f5872702e2032c218821904a602d421289750fd610cc012845310ee21ec8fc88052a5e3f644fa89632d820e5a05ac431043202d2130c3173159076e129833f03b619e451e856520be0d2c4f141db86ba15d482f834b13c6417c1a5825b1fe2389c12e90050d161a0c34a826103860bec0ed87eb05ba55cc16f8f0d0ce641f41348349069e20bc1e0843510721154144887b0d9a1b44a59433f843210c417d81db0fd50a6e22489a6851b2484493885b10fe5482129c93b04a60f041468435086e10e449c8935125e3bd49c2864d062e0e9c7d3428d884a113c43b887d23f222cc14681c30cf218ac4a991e1128d0a36212952f23d6250a129c9331276109412d8253086210b40e1893707aa3f74b424253865a094c05ac68b0d061a5413084490169094e12e825b1c02380c14f8e0684470f6491f417184be096c0b3c43105e104de30e924a824f4f4438a4115a9aa550c3e040918bba4daa031c26f2455015e1d783a908390006000903f00ae41cc03184a3094e12c425a904f20ba3a1c0489019254261ac4e8409180ae41cc000903f00c6) (ReplayFast.packedGroup 6 0x10e4230845d21ca194c33c81a911be0f0446285af0efe15422d2c197130209440cb89b30c6e118422e845f270a3bd44d181a901fe16c446587e50ac215222a8d3b107b2262a25cc19708b3094430e89b2832f11648f584b90b4a065c2fa8637113225142a8845b08be229a44cc6370b4a116c22f8899147215ac453c65111c2228421895410a1d226631b846108ba634c33c88df11c223148fc85af0f36637a2fac251114e2a2a2a8c5551291065e0cc82510aa2065c2d2845b08c2117422f86370cea385470489651c1915462a88a8a8b4b094430e862714e112e622c88990b4a185c2f785f50c3a48b425c45a592da06440cb817908b611844b885a5117a2314077819904a225542a8c551143125560cc8191032e05e422e9613035225544b7c95d12dd25c64e9895d1de925b60778969886208ba44cc89908b1259625e847c913357b431f82170bce12e61288a8b09722862123c2350812257412396710382226429c495d823a0464014495588c2274c78389ba8bcf085c2f3489d88c211744ee45e788be118430e86748aa3188c4e844b988b6118422f86230ee2227222cc5e704a225ec30e825112f6117423084590efe16bc93288e30c6e19442b0897088b316a422c89650aa206a40ef844b09711546128897b0c6e118422e89550b6206dc2a8445984a225ec31b844509721164473895c92ab118422f88c71092085c2a8d38512b912e6128897b0c6e118422e845f0b6212e446582170fca2574326962123fe1ca407f855112e1241608e956291cf118422f82170ce919e621288e68bcf19e431b85a908c2117c30e85e70ce923de30e98e52431239e230845f144a100c33a46798cf2094454548998c160e622f3c25108b6117470a8e0d0bce382233cc8e704a2118422e8899136619e44c0489984a223dc44c89d68bcf12f42f348f78c4616a4128846108be27442f488f71c2a18dc33a48f784a22864217825108ba117c0448955270a576477a8a81035229c407f85572ad1226631b88992c71229e12888ff1499226644c88e08cf318dcb1c88df118a16c422cc1a927090e4e13b839284a311644828969114e094422e8679042a085c4cc89c52a9627bc50387710eee394a33cc8a70c46116433c8a4711ee27149c281a912ea12e247bc8a70cf2116447b8a46920b116433c8a47120a266410a88a70c4a061422d84610b4a22f422f897510a924164b688a70cf21164523845b08c2117448289c5270a06a431185a5117a23142d889758c7a28fa4b6c62f114e11640bc81872bb6281a482c8a70cf211644738a46914f1164521489b8afa4d1244cc8bf1037116c23089048cf319e422c82511466157451f467988b228fc22c881b138a19e41288a33089627bc9c285c5271a1bd44d4481b88b219e42ef896904a228cc321864108ba117c4ef889923e222ac96f8547143e1ca4b65467988b2094451986f508b611744d544b988c2117440d445988b219e44ba845510ee47e4212949114cd116622c867912ea0f941ec896d2a96283222cc67912ea267c22c98a90a4611544e68a2707ca526c4b644598cf225d422c8945139215cc37a845b08ba21ec44d84b888b319e44e4897508b2273477a948701fe298c4fb845d08be1bd42ae872f23b2229c2a544598cf225d44cf862b08b119e64f391eb0cf1279e4e486f50c8a094422589ef13cd26a6322845b08ba199c8bf89a9234127be77a94591509279e22d845d208a40c482389a9ab3e4c5a33cc8ff1352274c315867914ed272612889c893cb19144f1c62d30e219aa4efc45b08ba1bd42ae84b88cf3109433c49dd836e58040d085b093b701349bc49d5a8b2175a4e8c45b08c2527c3b8931e939323fc52d49aba06a41849d3904492eb25d44d540238a1a008c2d149ab88b6117c4d549b7acca114a4bac2510ace155c52b445984a21164390842514c619e621c821708c2117c320884b10fa114a22cc21708c2117ca77864114ae298c22d845f0ace116231ac4250aae273a128c6790c6a265c12886450a5e27244db85e304a219e4a62846108be10944ba88ff042a18ac53b89fb150e25dc21b863d07ca553c22749b784a215fc4db49cf8e5e4b424e4c2510c8a15fc2ee89b7a84624cc33c88ff08b6117c4d48a6714ee1c84c5c492f936e092a128c2510af2154c33c845b08be24bc4a289ab884a189c4e74931b09e4c3a497c6791262086c1288579135627444cf9269141a24bc96d8523139124be315887723f224bc90f49d1926226f677a89b7270926ae4d58678936f18bc21891e9002a08ca498c2510af219e431a8931139a26ae212862713a125e63b68a7284a309442ee85e312f219e447f8679084a18d4230845d13a626a44bb8a870c8a112c1f293852e1206a422a887510ee23148fc85b12a5e17bc4d5921901ca28424bcc5e30bba19e4230845f042a18ac4bc821b11fe25dc543975d142226dc4de49d188b6117c2b689cf8e42539a4e4ca27247627da4e3d5f50dee022c4e1c263056d26f696d852313f648ec51549a7866e0fa4a9b42518cf218d44cb8251134d220647f8a8684a319e4440821b04a226ac5259259104221dc49392db0a4657744218a2b13f648ec50849b790ea215431e8a76935723fc53349a78cf218d44ba9423132f23fc4e9497591fe26a2454c3cf2d69220633c88ff1299)))) (q (q (ReplayFast.packedGroup 6 0x511c95889289393199c81a49ab8af214d23fbd8ad0c8e111c497450d885e1fea1ebc62b292d0d464d589c906ae0f5c1a88bb3084a27ec5c58bc70c720becc2988eb178221fc3fb845517360f545bc44f3886a348a1a8c3570aea44341eb89c906ae086c6de86390ac613cc223843105820bec46f88e110b222848fc841d065e14346b284291c72614c38b8db701f63bdc178817919ce098c1a8450d8c7218743fb8db70e42614c27787ad0a1a0ff442a859d1b811fde223827f058210c410d9641010a107432680fb1dee18c4aae98512166136c17884f909ee503c392956b00f6130a1a8c3db06a113ce1ab8dbd0ac618e41108d2f020a0bec46f88e5115620144d7813f005a023439789d7318615342a7933b09e622443fb80da91b31cbc46c43d79392086c1ab83d717662d4c326844b270a5c244fd8b8b13fa2f1c5cd8a0585f6238447597712c1127ee30e84250aea27d44a843d78c3a0d5c4e4821b0c9a112c9c28ef52e1203fc4fd857507ae28144fe97811af20bec47088e511d64964402887f027e11540f791dc940b36f417d88e124b255d46b289fd84fe48ec0f043d78c3a30ac62184250c720bec4c188eb086a21fc610845524760f5c60a49fb93920d5c50289fd13f5281630e8c2b180a10942ba89510c72310a4fecef5270a112c326861d04360d5cb1980c31c7e02144fe82fb11c223ac92c887f2aea4b6c68a49fd9a8e35e421b98ce93f73bd49c2844b0c9a086c1ab96331b7a030c71f82fb11c24964aba80851ac927de3bb906693eb18e45e349f194be523a4f3d7111bc9277e1ef890e93bb5904ad349d785f6041446f884d0601274e90c8d7893a310a4c2949c986ae27245e68dc5196a02246c084391446272e43a91f12c5a37a24e4c3570c3a272431d89cb087210944c149cd879a58d24e5c357139218ec30e8bb30aea195446f88e123e249646de81032c5a59441fb87211b6e47ac61590891b81272664b921516d1271631c8cac937710d464549b38c6634ba4cdc9cb133526ae1ab8bcd01123604214975d189647ac6f195ff0dee341a4d4d2191829268e51088e0933f1874a4a98d893331da4a3e948e93231da4a5c42238ed6088a4c5c3d92de12516a9686148ff718bca3882330092110c41880bd1ec517beb839533017a14e2230c6410e5e043c96e92a531850d5e1ab8ad316421184553844b128a17ec2f7821b084a262c3fd8abe931726444c549978bd241aa4c5c945167e18e459b494586ae2b4c4a28b3f131626f455f499186ae26f4569498b86ae2b4c10d82150c5610ac590844b08c22a9c3fdc98b15ee0f94bae8b07247648e458a832f0a4610d443a887730de607c43592590e421c6405d82bf0fb21fec01a80d893174b6c43b92592bde2cea4c0c3f5077525ee1f28a24928b2cdc30e89450c9e2cec8f0856111be23848f588a123f22cc42c284ef0e4238442869897261125dea48927f2c71254621b92d6928b18741ab8ad304362cdc4a891e1160e23ac43f8ae716424b6caf1894515ed254655f861d166e1f868f08675908e23821abc6750fc22cfc4a883571641254655f8b21166e10e44a8842b2d11254621c8951048208fc084810d12aa21dc34947e192ee1f8455f497792a22c8421c8f9323b6090459b80610c3a4784084897592aa23823f0c61d167647ac3b496391662238439087e092e301840838955a4b247e44aa4965887e1584087956092ab0394215862b0fb208a4a978165006a42ea4a2d23b162919d63208b3686af0d5c583954b154e10e41f2867486af10941ec958110ea21dc8f8885923f210c4214876b24324be43138717166203ec77b8179166e0d5c96e826315ee0b0417848ff8dea15748ec44618c9a487458a8ef5270a10d41e784610ceb5ad459d45f5ad56586491c42fd90be213421a82fc88c306a4090855110ee0f3c43a91f901fe577442f884d086a352c68182fd84ee0bf222fc6e71289039607285f50c3e0854230845f0cea17d431c8a3f11fe29da4a6c2712be9252635e847a928b4a5c250893d80f2503a473c95d23fd229e2119766913b108c0db863f2b612266222878d0f912206320810f214d207e10d861490370cc41e494ea8b4b1bdca5d445b8f960d72127c64b093e093a22cc421308d004e3518013304211247194247aa8e03c431880f70322091a128c3c31065065e20980c881cb11640cb80e51102291a072c2510b4a0944072845b1035117607a849e88b7116c4a6845b11fe24f222dd84d270a075c0ea81cf1dea1a544ae861d08b608bc21783ef08ba25dc50883df103d117647f89d1140d116e22d845d02f201440ce877711321da48ca85c3230d22664bb8a2b14220f7ca6c481b932e2712072c25101ca274c40d876911822484984872123d6273233cc61d14be4862072c61d01ca486449285e791663cea072c44b0c92187422d845f0bce5c242ba8a1101ca299c32b87213051179e40d88bf1ec116be22587932dad14ee3bf951484a3094429d8623151514ee1288a8b04a2206c3b488c112421eb439091eb14e112e62cb81cf032a14ea22cc45904a226cc25c89810c76239a2d2c63b0bcd12e64d184b904a215844d944b984a226cc32b88df11563bd407f84b91345154621298468973117422f86390a91065e0cb8999032e09444d986370b4a22744c884b9088a) (q (ReplayFast.packedGroup 6 0x272e215862b0e425a3ca9749a9884a310c9228be0932318acb5e97210ed2377a49dc34d247e088c1e78d588f5724ec31186271bbd030e4c88261010e26a41ab80c3025a1eac90540c38c8a272c315949b08963bd4279924b2e421c5cb4e9633018648a41a649cb980a4b6c4e3c87723f2577462349c5879e4c3a4ddc5e31b8236bca4787690ae61bd44d9c92112461f8c47e87a113d21d124d6cd652f2237024d4c3571a5e26b464b89a91b7926b64c88c2b04c2021ca4d8d8b1b82523c3b489210fc660dc67349a9a5ba1cbc2b2882911fa49c4673499184c2021caa58777069a0cb480b434d8ed61da46be426186ae09841a68991196a10e421289cb08a526461a682612cfe021c1ab85e7189602249348d808bcf22ec341434d9352264413083570c3a109404385750bce612c13e8be1195a267447088eb24b247e443f87d931be11540bc875d069a31fc21698b493532644130835723d6187421285753096329c4e29852932359fc3e5978a929b287c61045e786ae109422985e710f924ee1118d7291a711dc29944f3886e13ca45dc4312c4d1b36a958614899f1f6c468426184c21b346e283570aea36dc39084cf192e18ecb2881031b79133e1ab8db71b8a5d9461580871b7a18e4c2984cf08523592438d25923dd1ee637b83dd0f511eae5068c6f020a32b23d1c2b11d491d6e7fa83512d19098613086cd86ae37142ba91eb185627c46e0468b859a0b5c20e4261810e09841ab45fb8dee1c844c843518d6a4cda164c6870d1a6222130cdc51a5e36dc4d99765192e30ac225821b0c9a10c490e91ff049637046c580ff0bde10ec5088d650e5210a4a4f83312c42614c49393c30bf659e443840db81663a2a043c08706a2281c1ab842504c2036c5b4843908a621d48f8962d178d036e10d80db178247ac5a982c9086a2e9c91d926917350b2606d8bc123d62d4c31597210ed22f2a130c35717162f1c08292db10f623f44028875109a1cbc2b283010e8a04fc1548b7881b7036c5b480e58872250a06dc0db17161fdcbb28b5281b7189c21b893a810f0d44503808701b603948f582610d160b2439882c106ae1094229887510ee47c48fc86cd243e18ac3ae87a3010a1eac30884c50eb61472345c64527721a2c3d582c988720b223d5c72506ae1094229887510ee47c492c86cd0c565fd43d180cb085a2532366cbe12c5a310a130c1df23d60fcc1f28fab04c206b4164c7b917c1013e22482c11dee03ec218821905920bc433f9641009e09ca164c219086203ec77b841d30a20bc2072c35723d6039421a82610582086c04291eb1112115443b887b10f2496447e87e31446310c3668bf30aca1ca416494bc84c33084b888da481cb47ac10d82c106ae1094229887b10f223f43f180e504c202143d1862b182a0f948b782c90e521b32164c2c10436021460a876b2c421dfcbc486cc84c347ac130862b0c46311a130c3e5084a114c43d88fd10ee47ac92587170592098439486cd144210b492a42618582595410d84492c4258fca6d925481cb10941ab845310f21f8c43d88fd23d6086c16080e5010a22243d1862b17e61b3460a86f70e521dac13047a3884a114c43b91f924b2288c4d440e5884a0d5c22988790fc621ec47e91eb07ca03943158c4317e61b3437b8565297a1ca43d582618f465882072c3f306ae098407246cd98862fcc261c56524e10396925871705920f94212845310f6201443b91f924b221d442f91eb0436112431682c12c421dfcb1f80e5144610b4a6d964104fe24ac374826f098503966218c2117e626a42b2808b287e04fc07f92fe81b7281c06d80e4871f05dc014413d91a622ea072c357084a039421c813d194d0396212845310ea21dc8f891f92a5e039213ec439137503966ed962d194d036e1a88087140e1fdc1ab821b058209f4315978101b610d41f2845510ee49645258d73010a366a06dc62b2f02085410d82c1084a114cb5e924b01b621d443b8a6b1ae61c6442f9259010a50fca7f83e52fea1f646cd832f2c420334067817b10d61dfc67c80e5071d09f62128c3d027b54bc1f2972c81b718ac21284532d7a492c43b8d730e2e4964216827125ca5fd2043c9c7140e47ac0438a2b1809021e1ab91eb010e4b6c43b887b24b223f4b8589e70e5e15949388d02810f10dc27f8425188626b4082872f0aca4b6c51491fd10ea21ecb9087190e3a213440288fd06020c0c09f813d0e8a0aec04386cd01b61fd43af88ec81cb039413e480b81ca202a3e9c0e50fa50a0607282808fab03943ea400b81ca002a3e6c0e50f99234607288d091df039447748bb81ca22ea476c0e511d91f6e07287da938f281c1a889c7146e28e450cc439086e31ba4e3c62b06ae2864bb292db2f0210dc43d8d7324960f94422842d0e2e607c06589c719f128de51b8a39884a114c43b91f92a5e52446ef4a37886e10d46028d23146710c43fd4a31820a1cbc5084a07940e2eca515d7111a95289e37a97bc944718aca4b95ef1af91ee6b888cb086cf0d9c3dc4a1faeca366a50cd7651a812846390856d25a21d0c1fd83f72405281e5038c2b2e223702507d1e528ed283608081031a8d1f4606587d0940f47ac5034a0989c21b9ca0c4a0786ae36dc3138721140e1eb43b48dc0940f15b449188fd297a339a4fec76913f746e42ec91ba93af) (ReplayFast.packedGroup 6 0x52a45ee49ff98222f4c33cc61d309105fe33c8ad3140a19e430f8ad3133a238492c91dd2fea23ac43f88e5100a237c45586390846192c1e184a31dea03fc2918af703ce17840e28571019e03344ff8d5702fe257c09f83e30f552bdeab88d5721122e3a2b8c7932d9615c42eb4ae7aaae5da2569c64f15a619e430f8a612f221dac1288d9e95a719e44f88d768cf319e456980370cf218e42128977182519e601b8679182115c639484850a9d0f0e01b85710c3a0f0c58c8afd156a2c742ad86390caa238492c9769163d0f0e2b8953b006e15c430e83c30c7610e432a88eb10fe5dfc4c3c61d0c7610e455884230b0f28941f18ad8878700dc2b8861d0b0e261c57383c30caa238492c976915a12b9e4c380370ae2161c01b865711c223ac92c887f2ed255c453b4987806e15c42c38ac50cae23ac43f85232ae22bea2c3c61d15622aac55d842107b218e45128435304d15c601b8587130e158c2b88dab193a266c618455f8abe267256fcbd317ba2b4ea9f927f05f52afe64a8c752ed22f5a553c4a720a12a460808d2a951717542e881c90b81298ea1a82ec8b0f193c2c38575309a55c45314a898aea261e3278587130d2a1e2e29384950b035c511957107de216c7be4a83aae20fbc42d902e950355c460c4a7f808e4cba53dcb1f160a25a45684a77963e2af42918b1294df29bc538ca71094e5e92538d047096a39ea537d031206e12bc73c4a6b843a596252cc04700a2082a52bc42312a1288e5488abd154a060c5824a0fa86a53c417845898ac215a4596403794ae00da05bc3c3016e194c46f88e111d647c48fc887f141a08dc1e797de878718ec31c8ace846f2bbc96e8b1c806f193c01b83c323d616142c485e11446283c11b800d092a02840d5c4e90356138a507c5e11f82192430185d3092a283a514c2c505dd288e7e081c9141d0f0e01b984d14b20f0a04cc2c1013125a621c977e878718741e1863b0ca6187447091f914464ca4b6645898c9e00dc8f58b250f9616221e1c3c3159102de5888b0b15da02dc56345f98cf6120a05bc10f2ab100de52c8431006e47ac32787cb0bf202dc51b92e1145206b4c5b45558f9641aa01bc037270909b69a68a9c83ab0f9499e40e38f1629ac1a1964d0d45035631c98c2806f06a452c8431006e47ac05bd7ed0c9e1f2c2fc92e121ca10e42aa40378c9e00dc2e29514806f25a40ea81d701c6073c2258a5908620864110864f14de06742d992c5016e0d6c20e96e906c61f2c7999171218a475401b80d525e609b2537c3ef10b61f2c8b84a6b8cf629aa4b4c0e312d129ae33f867d06864bc2533c63b2d25298e42d83ef204129363878a3d818a13f242dca4d10b628f252fce3b0f8d293642d8a4c94b707640e880288b1341ac2c4905e94b347ac3278575146d295e3278a60949b0f94523c3d9171d290e31c8976947f1f744f44a3d973e0f7c6a84a398ed61da46b14a378f965872515c3d319a90f0e5688ac707862b122aacac916362c2c58e855514f928a67bc8aa094472c7ca4f8afc846f10c40cc8fc1046d287e3018fec941f1f44a994a0d95a257745644a07882e57da4f4c337077d1c8e392872307551e8e3d182a489b3134c26c853293cf09bc1bf49d38ed2169a449d18d0d563b3c8bf445da58a0322071c0e308b9223e22388928b03223c2c049cb84ea5e1a4e3c605019106fe0e481be846f08dc3e8c0e30fa126ee2099709258926ce325844723fe092c0e784da8ad7158c2b58db290671784b5943c387861dc441945898bc216224d6c61d0c721cbc328983124e117e6566851115a106fe0df80288a2315a430d87690e424c244908923124a230445288b30ca217e42fb85112a4e574a4d4c5e1135126ae962841c935300a43569550932318e42aa9522878f0f1cc70494d803200340d1493b87ca24aeb24970a900f0ffca7547d38dea624216ec33d05b91f4607a80288f5704bc3e947578eae17d60ba859a8abf23ac43f97ae850f1cbcc61427d837606441434261884e08a207bc0470425030e2f18932810f098404380c306ae03dc2af85f524d21eac21c827d18fe0fa419b842d296221dcb4f8c5c8f5718ac212972108a61da443a91f1196258b46f245f58bea47ac4d445f58bea2f840728c3c8beb552c21285f50872329caff86f718b917d64a187aa8abf03dc64b855f185626b4bb28db71b7a17d421e8d8b0206159450780cb0c5a0b04216808507d20cdc30994b1100623ec6739673297a023c38b89ab1b5d17d6b16882523f2523c6e0455f8abe47ac6db455faa963594214862f0c4e1c84a978923114a36f43e8961681ef526c3418ef501fe26cc07b855f086a36842b29269141e356406582c1085a09bc17887172b6654d466d455fa9361a0c07b88072f1618ac2128ef501fe086c224864508a65c84925887710f61d7438b925923f22014a3b80cb0bea24ac4f1894d0abd24ae212845310ee4964a3b80cb0c56492c38b949b0cce5ae449d853300a624aa4a6c08124961c5cb90875d293619144f1893313de2a0cb1e893a8beb18ac2fa89d2900f08844a68435132103de21286832936201c07b8c21086a0f3c4e3844e900f201c3fb8c3c900f526c40384350fee3082403c42529361fdc610952f079e201a4d9c6451b7a15943fb8c2b1376272c6db89e31b821bd43b489b3291d))) (q (ReplayFast.packedGroup 6 0x20363a286f718a51a3e64192dd1b0d164e31c863b192505a65d68baf16be186c21f868e81c7038c2c981690c3a34f431c865511c247e4be7416981c6164c8868bbd0c3a18e4212895081c7164c0718169221a203252bc42507ca60ba406cb4f13e22f120b4c61b0c72603c46f88ab15f623ac43f88e123f216a4406816914da590c5fc416982d22d0a406d10d0c3618e4c0788df11562bec475887f0aa2295c5a345939642203432b88e123f254fc2c98d6081c7086c32780e2964320346d98c270cae10acb2d480d8c3a18e44068d290caa239447e95e719c1203630e880c962b03ac06f83c295f7192cb658f670e522bea406c6390c9e1f2c971980f0e522032583c1851ac52a1e37b8ce2901b237c455969b150d164e074803681c7038c01b4169842a13bc31c861b13e2603c46f88e110aa49648fc94770fb2486490f80d302d2063c3af880d0b25271e37b95109323127c12544b98ed61da45cc40e3a70a073c325844b01d255c421887cb01c50676aee927f132103a632584b9033a03a406e895d093e09220cec64b097206744b7849f12ba271a57dc0ff150d0676217819d045d2bdea8b8d2695cf44345de49c7a3fe104c4e39670859713ec1654adfa04a408439d902890e347e44384ad3a2da473255fd28b28020e8c2eb4ab1855e4282553c047090521c6a5b88708f8b5f0c4d540e38f8a038c3e34a9188ee1392544c9171de12a1e31c94ac864f38ec1934a858c921ed42ed4a818ed231f253dc10518b129de35797748b7f18042df4a73af0a4a2c2744a518c0618042e948d9a736236251bc6492d9528a627484e30d6614b250bc6b3273127fe1588eac929f0b0c06448d994521cd2448c2ef04ce1c9a403d2a128fe0eea3f4d0dd227e0a8c85047a39fc61e8c76082a121c11e8e1558e9c8f4358343d082a72dc91e867f3829f1ffd1d860239346854b0a943d18ecb055243aa364cfe30d920ab414f90f08d93458415190e08cf31c8c2d741e383c639fa2a1c67b0a85169e7bf90670b4240d22b5c21d255d0ba60828caa84cf0bbc35d82e882ff00a43e880c8816f2a9c83a4037816e00dc33c85a70fae05fc2b58a891c4e1924133954c8b4f02dc01b85a70cf32ad458f8b1d0ac227c22d3c7d7016e19e42d3906a8d1f043c5334679825a0d7c7a9456b8fae193c05b856b2c391866b1c88b12bdd0e263d083890f51162650b91e08abf04b41af8f4489af1614829435f86be2a44649435f82060414632412389c2011c27440b78fae02dcbe38123016e1f5c0bf8e270abe1624133d4ff09fe0b04216869b04e21c9417585af05e2039c7f884a31c4e0d142d48315062255ac802849520a24cec448928325725034133904106be135c52845af885a490a2c3c6032bf902de2c381230c3a1f5c97080b70b4f2a1c9c645898c9e54ecbcb45878fae41aa2afc1230c9e1f2c32785850b12417a0e2c6e70db613a20c6c47b0d7a49ea092c7b50319048e3278123038a266c2ba865711d621fc3e592e12fd5048e0e285870c3e267447092592fea032c2d3817f0c9e0b0410d842d1dea0264092812300c6157a2d3c1c50846187c2c3899d11d621fcab8894f08a610d4b4f8cb68b0f193c2d381c5084605fc2c395710aea195c47088eb24b221fc52598471b31169e0e284232ae23cec475887f08a60ffe21a84371a3d0f0e24f9384838b05fc01b81c50786158c33c895f221a0f3c5a089a717a90f0e1e1817f0c9e0ffc2c3c4470582086c2168ef5013209fc092812309b6018c07c855fae9e0ba21ffc1c50c7205fc01b855f2c7223ac43f83ff08a9157e46c8c0287ff0f041e785af11b22fe21e1c1c50c9e158c51b41c5806e3cec47091f92bba31020c6d3b90d4505fe01b817f0c3a063457e8ab50fc22c720c6c17f006e063431c855f0b0e07141e188e111d6496443f976914f50f0e01b817f0b4e06320e2c037078605fc0c686390abe161c3258a850bc207142d388df11c223ac455925910fe5da453b8ef501fe0ffa2d3c61d23c1161e55e83d9300a58e22b8d49f24fe47822afc03702fe063431c861d1562108c2af8ac50872161a2afc17f006e2ac458283c3031a18e43258a850bc20714b1c88df11d622ac43f852315f63bd407f863907ff15842b8418d95762cd4581976924b221dc52a88072efd05fe4ff817f078600dc0c685a70ac6157c2f0865711be23848f8925910b22afcb1683f707fe18643479769176118666148b490eda0f7cbd9455f8c72158c30c861f133a237c47091f111564964bb48abf02065cd43f4855f1b11186631c856318522f5c30c8103133a299c3f488df087a06a432488ab0ae230622d3cdbb1926309cbb4863b24b22384b1c418d93fe05fc01b8a73031a187c33a899c831b00dc0bf89ff14e618e42b183c318521864a9188df11c2238c45588bf0fc6128c77a80ff15021db44ca83c90ec21e943d4877f0d925884394854d2f1a1bcc2fe84f111a2169c2d1888b031a11ba539cdbb184e17de30c976924b22384329876d0bee29ca2afc1a90abd27fe0bf8d6302fe35842b1803713e2302a2afc6490ae105fe2ba83c3006e05fc4ff8ad30c3e266c2af8ae719552b4e30f899b084631ec4ce88e111d6496443f91dd0a4605e46398c7d21122d6c2f08dfb140b0f0422a49ff93fe28141ec845510ea47c4b5b8ade940b) (q (ReplayFast.packedGroup 6 0x64c0cd802892f30f743b5930a913b0f3c44e42598b1a25e212bc25704b221aa66dc7212f26189cbcf4b47968206dc5a34cd1885210ac5a249d38b1a274a49ac58d126933361378028995b18f4aee927d24a1329e1f1844e99170f3c91f4c73949a58824c8c63d2aa5140610b863f0b1a1402325c64b1321291e52383cb256d2f0ebcd97de977f1d54c1f4195885e576c0ca869504692eb6bb483d527fd2e8e26287c8970b0cdc1bf4b6f800249bc8334b63a8860bc25a1d2a907025d2a554c3f5164a0fca550cb491762062c5c84a118dee6242405c47307ba3c923fdcba5079e2eba2a5c54b0ff62f0c639892710fe4b6c5c6845b15521a4cc538b6a8ff7152c3fd8a1110162d8ca438b8525b62a8443b480b887253145a6862b123e2efa0b2c16510152cb619596dc9423152c3fd80e514221094a97892710fe4b6cb4f8b6c94231094a43952f124e21fcb4f8b568ff710943fd8a11170a2d0c96d4aa1884a2cb2508c7fb16de2a845088b6304361fdc91d8b4d24d22e52508c425087228425b7c7fb16dd05a6196816896df10945d1843508a62d0e43b8b2da3f252445df4a1196de114a497c219086202623fdc4252a5e249449391e710fe4b6c07287fb125e2d6454b8a4b14662d0a497c0e5084a54bc493887f125e5a7c54a492f85821094a97892710fe24948f38a4b08aa2224042842d2c0608645a047fb884a54bc493887f25b61fec4978b3b16fd24be212952f124a479c39086270fee492c21a8a9b14962d1a3fdcb3b16b9167631384392495152e5da8bad0c4e1c842ce8b4914da5d9448d8923153a22ac45288fd0ff62d7c22594871ec62e0407f8baf0e5e13bc2ab828729c21cfc2a5863d08d61bb424284a717662eac2ee928c8ff72eb4313842b14da24948f382271246229448d8721042a2ebc32084ef0aae538442a859f17611676a628bad0e42189c54e84310b3a1fec5af892f170204045088729146e021cb53882523f21eb43b48bb0925f10c42b682190e420b045928b912f26248c47e8b2c8b3b19142ce8b5f089624bc7b1459d953a2e7c21e859d23e25cd45d7459d842e15b43908627113e246c3d68baf0c8213bcb1694e1104a21242ce8bb098e762945da490f8f0e537a245c787121d1226244848b099d0e3619b8a3f085a0e32637c3e525a5069e21e8787034d317640b88c524a127764ee84172ced313e2b4984a90e318dc2f4c43710e11556071864f0bd21552621c42d2c0504de21b8136987b0b0c0428e3e9097022cb8744d781c6193c26b45018a02212a4cbc64f132d3086166895697cf4384154916097972f2c66345038a0630a21c6d1f924b20e325e6c95d281d28fe21696030586111419b821b2c9a09c413784c503a6588451f940e97970f9c47187e311ca23f437b927124ae1e9a5dec6e113b92e9e1638b24973303bc2189707045e24140ca92c52c05068e2b581a289af17a426b4b8f82425cdcc4c4b7b887e628a5b7c87523e25adc5de4b538c7621c2512c43508723212502c4230c3e18ec21c8653144a28148724b3f9346195259dc4351285038e0718036966f1094c294b3188da464a596d4bd16e52c962209338964310c4077832b0ece1c9c21882c101de099a55fc11b023e00a2071c64f157e038a573c3f32b5e40ba55fc7cb0656406a543c041016129f61fa902f07b711cc1ed8f2490db1c844364a578ac2328a503c51118d927b639094bc81ab18e44f6872f11be22ac06a471389fa1c4c20e4a0583d63b5a0bfd2c502fd0bf61e582fc913b10f444e47f183fa1fc2500c2a1140127b630d980e8e9315d43a4497b957e5b4a1b8c3712dd1229e2168a069063110c418487d806e021a380c06d0e011d2631d96508d331c2c34c471b887256c2234c1e708d117ce21b843918d10d4e2918b4081c71c6c0718749194617cc5de83e50c76115443e88b32c723762071c71b0be6038c32787491a7a2ef41f284372af610943e5938d0e7a0d4a438c4250c3a25ea3c4cbbd0ac62a823a4c56101c51c6e2b480e28d1f0f3445345f381c6151e2b085691b650bfe39097b4827b21fc4b140e3827a038c17f85470872295a2a3c63b0c3a1954475887f2fbe0f8c5b642ff827a038c17f834f15cd0bfe09e910d05fe04f407184390c76186c32a88df23e208fc0d4861b0caa23ac43f977f16fa186c32a88eb10fe151c3c98445140a4ec22a3c65511d621fc2a88b7e85ff04f4071861b2d52043c31d865511d621fcb4f8b7681c704f407182ff221a2d8a17fc13d01c60bfc8868b58826f1c8409b42ff827a192407185a90be65b2c34787290706443430d865511d621fc47288fd11be22ac426843716ca13bca68854712a25a7c37a83fb27fa0bfa2f9c5f30d1f18e48868b648be7186c886865511d621fc2a88b5c82d310b41f98870827b038c0b48d291a56319431d861b0caa237c4558649170247c496f8d192d961ca427785470f26238c3f188e511fa16a43948b8113da00043698cb907ce1bdc3d4873f0e921c7c38d813d0f1105a607181691b663244aaf92dc82d3192407181692d96186c2c9865511ca23f446f91f10e52203496e8a870e8905a6071859302d21a3c6d98c911b0a06b496e810f0e5e29f441485f329f51a3e07185930c36195446f91f102d21a3c2c9861b0caa237c8f892df19261cbc57dc8e511fa) (ReplayFast.packedGroup 6 0x193c3e5854d0d3a2d645c4863b084a25da34ec69d18da10941f2961512ee5ad463192e10c6e28622a6cd2d0ed2153234ec43916a515365c08d2d1972164cb1c83e70dee41e2292c56118d513c630e86fc871b0b541698532825f312409743338c9a112c77a857b064f234c23b93c709c904be326844b064e0e345c8855523d6302c30f8d610ac22f2c8f040978c3e18dc2ba865511ca23f4bd3880511be22ac45981050e5e26bc29292710e8a1d0c2a68a8f019a033c09780970f561a742fe84f10fde23bc3af878106661d3a142c285060109f6326844b043622ec218827d243a5c24b9789bb0f8a08bc20e962127b25192637d63f2c4130f68f5855497ef513c7ed4b8d86fa4c54bdb445f88be3d6cb1045af8e2e16ba193c327309a2e3246cd48f1b110c9e19388d892db193422593a112da58825bec6f90e892a0eb888dba92db567c9e248d98c9a112c10d93852c6600dc61e46318ed22fc2292c563020a14921c6c38d11b218c44b6984d2d2a34546848d110c6e2a0c0bf8bf69507158421a861f301925b646c86310aaa25b48f58bf692db23643188b7d0c3e31ba318c64f1b1615544b6864d11b20e3410d864f196e3414aa38631270a1f2c541816d25c64e3437093d92dc61cd2682cd05168932de46c896d23d63042541c64f0f962a0a0a3c637028d25b646c8191086e2e5cbed8d7692a30f3c6d341918c72108c30f895082ff25b4a2288bb032218140bf4a4f8e0a293a624c64f1b152e3610d864f0f964b8c9c686e127b238ec3cb8711010927769ec8a4d2de523661c6864f1b160c9e19380e30896086c32787cb25c64e34370842d13b90c9e225821b0c9e1f2c971938d0dc210b44ee80f3085a4e3497186e108961e2c391832711b219f4162938504ba38cc2d785cf0b8a28a42408fc491a715ec08e895d0d22234a4fac63713e92bae16182f6871b31241c68aeb0c9a32dc5be984d243a2e3265bc38d18921874637cc6f0c7234421c6cc49071a00dc0438637084a25dc57a4be587c62f921c6cc4910fa18dc225864d071a5a84c6988eb10fe5a7c90a8b6c871b21f431b842512ee634c47088eb10fe5a7cc238c03071a32da6d3c7871361349631c89518ac22542682c5612219312621b887d173b18dc8964b8d810e3444684856325b1051e30f814696ab10fca614869a44221a4bd1427b887209ea1c7c0a304060e3a13acf5b1451090e13a8d67048647ac61697911b8516765ce92f684eb16741958d1716aa38cc6bd872f1dea03fc9c281a904ba090c8f58c170c5610dc66992db249621d438b884d05fa3f141808d5b2ebe09d4b4a83f51fe925c621c92db10ea21dc8f8824112e208fa5aac59d0656381a2cec24323d633742ce832b08aa21dc92c91f9293e31245aa8437171931261eb8c4896ab167422a887723f2527c43a832b270a06a45aa96951dea03fc6828d4d05fa369a5aad76d16a92e36692969517191676195968104860cac8f5842108a621dc8fc949f24b221d442691f109fe04ccbe087830b3a56cc90f94770fb21c6438e8765006a05f41a3886b017603643fa87cd11da1f3c142872d0602042c659459d980e16745f14109821201844aa482f888620ba71ec6231269388e7118e9521920aa484b4e39802200340f24e33829a3bd2711ce2305460abc7514e23a1f60a847774e219c42388c156829f21ed388e86382a7212938868b990a90546439a53ec07525823e2a121c24303ce1f2c53e4e159da23b82708c00f001a486a706c00f2b6d3826052809f0051381e6bd8d171ace00846404e0382da4cca700d5392c6205626fcc1451de937a6a21836696c75f245b14de3886e5bba339c5390c0618041258249082204744ae867302ed2846b4f83e31421378620598c69bbf29ac3484ddb9f363e543cc8f989b4b0f9c8144d9f9fd64bdc7f34d9b87f249b24e6c43513992a3e2ae98aa90bb2a3442e8a8e91334f6444c4d798c7e19046f44d498212041c6a44cdd87b2586a5d6c41d06360efa5c7c567306525e69e083be83433d5c0d08cdc92df1044466c417067662ea3e1c4ef1321167696e8c448487152c121859d19521d2e0e08d8a8e7f0f2c17e8d9e8e2b0cac16094c08b3b36e438a8d9d0e7e35d4af6842d187e16741958bc3079633ea39fc7151b3a36e421c873f1a8635e4bb68c3e8e7f36e4bdf8de08e2b36e421c859d05820caca60966d165a5c843b58d748b3b36e46a180211bb9070619582c1171d05fe077895d12de07040bf427b88462eb2121c54b0b3a1c846df855719d2090c69882c1065653046168ce91bea1f2c37b95b31242248c3f188fd0e7e1ca4a8187150f86047c37489792892359a121ca490e5e23340b58c99309a5a546e28d8d0c7a09dc6cd416b8e5e155c27787210c4e085c320843f318654c445688b507f60aec15e88a123f22124416885314365384a678243060200e4354874b02d609e413d84ce919b03fc0878ef519310e4e3c383d1036e3d5c46683929b435224a648a8c8b3b152c390859c9b3f21d49874d9b8602520c1434b8f88c6111c5c74d8b8f9635922cecd8b314e167462f8caf084a54bc2ab95349b171f2c6b2859d18e2317c2128627086e0f8c9264d79886257b4590892f01de1a34a32822e9ae702740144d658c9a112cbbe4d51821e0a1a683c1a90421340e1ec930e99f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x319a30dc7b5151515c632787cb144d140e397880c85ff1f8cb5f4253886e2b9cbbf422f87b2599a09bc2ff02fe03bca2295ed0e2a10c411791eb0c2e05e409b85030c76369c4e882528a0731d4648859313a104de17f94450c2e47ac38a95ed026e140c2108c4f087215c41a789ff1bb115c669f85711a79140e31d8349069e2cdc6b8413785fe511430b91eb0e2a57b40bf85031d2604dc2188a068a070d2409b8c7885ff0bfc281861d1336309a281c2ff14762f5c31d8c0b1a4a309430d85692a0e238445098530e420fdc53380ff1d96140c7514ecb885a0cac16095031c0a309ca7f8a1b0196099a692cc0b119a23bc1a44a3b8c9e1d2a17fc2ff2952187417f84211476193c6c58bd11a4a2f7251dc61d03822f744cdd49523c11dc68fc98a489e330442b0989a85ff13c47438bd30ee23a8c51d82fe8ee310944668bdb1336614a129c63b0c9e36d43b88f1f04a636dc6d485e11d771f2c3bb91d49d2717cc11148d581be0b041958b531f82126c0df809d1d2647b2433c78710ce2352129c56f04a523ce1f488f2971f18845c74b63a88e2d8a75bc44128412a3e31e8a8e93a7188c4e94ea58c4653b21ccc01707312ea63128ba89a0710846814b5381d62d4a231c4632cf935e631d8d789a2f0d2468b4d7383ce35ca438c34510e13a8e1a286fc95d7039c57542ff868a0bfa74ec1e70aa9157e099855e9d2b108cc6e4399803e0e62146c42105193a1e0e0812e9cdb138cc6084ea9ca71bfc2754e4b9236527a3b6c76d18ed39262b581a4933b2674109499780ee265a71fc7690a0121a62b08c7a8edb2f64bc88c9e83cb38bc108816d03c90f263b683c910d1325e31b863b192d28b631b959a91ef23dc63e46758cea1952411d1f110ea1a4a2adc55b1a4e4b74411953e8ab718ec2ad8a2c9c0f15a4c4e4de58b1236ea6d3c3490b1235826c4c70520c106461a4819118f52e9e2c985110ca12d7622283be969b069410e93f890bb15d442e4867a942219a5a3c8f7010d2bb61ec845515cf636c43b4a899bca352c0c88dc093ff1dc4b90485d8ac22c0a245c3c909150cc619883c910b927d6c53812e93e31bdc5e74783923624948f891e70f05059692c8164834f30640d38c2a8f0708fc0b2d1f1042e090412b81648e575a7c62b454f8e56153a292c439085618ec10b86532ab24394470806124b21e0c2928228916318ec32988e1042e10ac4bb87831161266e31c8bdc8ac7158c0818a66932f4f449c786df09d1245e48b8a891d95245e48b97612159245e1558917219523ce19b916919f21f5e10f8ba68f1307fc9c242f386e60bca2a6c9ff224d135e86c8eb7055244f2071c34510e2193c47980e286a70f2c5e140e3868a21c426b832b1ae60b0422488cd01c662f44fa835316421a14398964a86a715346b98997169a195446f88eb23e221fc4f883532c025a7c5b8454d81c635cc2a6435386a62d7226bc7d71ae61e2426b47d7868a21c44cd923b0fae389a4cdcd7310fa265c01b81df23d61f5c7dc8aed168e4bec46f91f113e2266c5734d73868a21c432788f31ae52336224827f085a0cac4668e05013135ce1a288710c9e1f2c224827f0aaa10b44cb8e270132233443e803703be3ee40d78ae6919b10b4160832b01e603845a982ef04ce23340144d1588820a444f442c7852627a208dc3f30e0d0386163811b09f2038406448cd823e2332374d3d122661ba42eb4759a6421d62682d1011d560ac488f486f90de20ea26cc4d90e0932de3908a1a969b187c30d8b4c96f7510c5bd4c63895a4692624c7012e9930f673f9061096a40d2558d13f15623aea5f2c0452f752f2e75d97b9227d2f0603d938e96f701441bf49978fae2dec2d489968f1315a43c44b9da32e16b47e74b7b868a21c4c53887c96a70cac160842d276517c603e845e8b6716cc11741a7ac0206dc8f888df304a17c40d34aedb17e195a557cf771cd928668f58bd690e31bf41a4812f10e2286451dc437173928665af8965175d21c64388c3d0c3a2dec5eb9845192927c65af9601173d26bea488ca4935b028c6b9499d802a0842458c42b0c76561c8728653116205924bac16102ba01b4058495f82ba528c0b0416b821e05aa48fc0f305d9227630f843f0c764394ac3865300c2041c4ba46fd913a21f437e84f1069210fc31d813312ca23bc30f90e52b0e194c030810711c228ec4aa48ef92ca309a44ec12f069221f437e88ef086e257c30f891f1139257e5ee8639225923be6498511135a314a44ecbdf0f8b064465546fd82ce57b42aa454d97822ecca8388eb10fe5a7c5bc45118ac2324a1a4c2ff025e318431d8d0b084a25dc689422781520d220b2c06102ca089a17fc12f0a9a0bfc288863b0c3a194c47091f90dfa2feca478d2c8a4b02e44aa42ffabda144417f863b0c3a194c46f91f110fa580401b88e10a4a0fa4913889d17f514963e28d1885ff144431d861d0ca623848fc8199085e0bfc1f494fd0eba637c984872123d634a217fc63b0c3a194c47091f911be47c48f5887d2c02346417f8d1c8a23234c2888bd118da14944f84511885e0664c498c6d0a2231a2469c64f2cfd1f163e28086913b2abc5f2895e8f8b1f144cd889d15d91f1660191e317f11eae0db81a68f035a7c62642b78dee0ada34ec69d2afd1d3e3e690b88d3b4a6c4ce454d825e) (ReplayFast.packedGroup 6 0x28c46dd4191820e2c7c0c7c62f1e3e05e42188232820f041c0adc03708b5041e01b876b167a527c0838920824318fc7c441078fc61ee457440e3806e36fa06ac2191649025e52d85d4806f025c083844904fe038c09b80d5006e0b04216864f02b6048404b8107089209fc071813701aa21f4c66818f0aea23ac43f8455313656ba0c7c8eb10fe237c8f8818f2c020ba20c7d69f15b5048604b8107089209fc071813701aa00dc160842d0c9e04840adc21b2c821f2ca8a873325c5048608380e301aa21f404b844904fe04dc090861d304a238c3f1815b190656bc4878c5282b7038c06a887d006e069c46f88e123e247e4b0088d8828f32445eb9765159104de21683e90fae23cc19b811322d23332090c10701c6035443e8637012e08648f5923b0c3a151c32a88df23e204846488c9330a613bc1fe899119290486b008b0b1b0a361c08187210e91041e0a38191012e03841308137089203cc19582c1020e0484a07818f0aa615842b7815b1ad638240e69736831f09842248121281e063c160832b063e01ecb9881210746107cc1695fa831f0b041958121063e01ec06a819d1736075cb984107828e03540998261031e04dc083823717a621a43fe8c7c846f2814278410796b6041c5a24147826e098430e887d0c6e217432a88e123f2637c0a388eb10fe239447e845504c221743278236828f063c43e82fb026e098430e863710ba195447091f917a6108c0a342fb90fa18dc130818f0c3a04dc21c84251306261a11bd5e90e525baa0c7c3ff026e025c130887d0c6e063c8f58e9d046e179c59b8b94846f2cdc63c418f90fa47ac09b84390c6e098430e842530a6260c5804137812e098409b8c750c9a14bc1308afd1ac20bec47091f9031e302c51c921e831f098409b8c75012e2bf48f582611d3a357c5c897650bce302a09bc2610c7604dc06a8191172226d460586191ac504de130861d0c76280c57e85750caa237c470887d23e222ac92c91f91ac2158c081869d07ee08f43a498530f6206d40d9871d0e32357c8f58c0b28ee1f6406780cd0fb61f34404818f0ec62344244854e825f13b44c8409784c2025c46980d510e204bc11b813710d2443211bc2610692025c46980d510e208dc31d85e8846f03541a78b96812f09841a4812f012e03544388c7512ca358204bc261069204bc04b8d7318ea18cc57e409790fa08dc1308349025e140c4e08ac9012e324a281c2370c3e09841a4963b046e187c2814237846e09841a4812f23d623bc5eb423784c204bc1a48037192e21f42a3865711be47c445582372d4e0d7c64982871921094e1298ad086632aac1988bd08a072bbc2c48b1c891716ac2a443df88921e4c5d68a3685d35a7c5604237846e2b22130c2610c9e277c3bf95150c3a0984a9f89251166194c31c83df124e21fc4cf845519250986174826107ff47ac0c842e985d22bb45a4979117610cce9378000866304145ee42e981aa098601b8b4684a70ba4636422f80de07720c3caa1160e060e0c181871851089e03c8156833b27d406a819d044e122c5d242278b524e142f88ef50232187431b819101aa07340e9951f0ade2edc7048332833b187431b85612a3d064606a8554826f21c40978b5a820f187c29240d5820e18ec09b80d50656187c0c8819d085a23342a38b3e833b193c3e58191020e18ec09b8253085625dc0ce857b0eee28e46dd8561238d067631d8547066221b46af4191826e094c054810701aa0cac21c8227045d041e06a81c1026e041c0c88c75119a164c2a396571929064608380d503820cac09b8423032210b44668b2d033a5e6c291419d9912321c0ce8c84820f03540e081370c3e041c421892511662e9a083d269026d035606a8349020e10fc09b822f8c3e079c458419198f6290c63e4147a92223da083c0d506923a1c09b861f07fe0d247438137020e3a8c0c84107886e051c09b40d581aa098421f81370bee109c30f81331bca0f64117981f1372042c083810f031205f453a87cd1c0e42e2198c63b0c3e151c33a426181aa04dc2fb8d2d13123512113c4390ae1035609b861f01aa089c130833107ff324c288872f15f64782198c13701aa089c13085f70f8909862fb8c6c844f04dcc2685f71511035609b861f01aa089cc1288e511d623f443f97af192614442818c64844f16a409b8427068a094c054861f1dea4e14b4a88e9023238cc29c85f112da0fb454884e528863a2c1138a2d14d215841ff422799aa0cc467240d58c6e04dc21382530152187c37e85690ca22384475925910fe09840658157044e03fc3c087e11926035464847818f02319237ec637026e109c12980a90c3e3bd49c29695023203fc0d4853901d6058411385530ca2238445f8a8d0dfa1f846da80d51b751f8621b8a2c8dfb04dc31b861f0ca2238445f8a8d1a5a219c69045698aa615a40b080f314ad15c61ec8e948ab70fb410943c58a723e2a129c57104a60f1419581370c3e156c37e8dab1aba478421689a28dfb04dc30f81330a49156e1e281370c3e52a43f08daa878b070419581370c3e32748f088e123f2210c510842d18ed08be31d8439045d094e12981370ae204cc2ad8349078a28bc44e455ba952156a0b2c16510ed156e2ad8daa84a715c409b82531d0e0d2463b8c8f086e051c37e42538ae2193c6c58c8f04a6)) (q (ReplayFast.packedGroup 6 0x516a1ecc4091e390a1631e858d090e16c20c4c4ef28aa630a0bec62f2bb5042e3158425261a607c4ad986f10ea21dc3b2876f0e321c84426825724b21f640be8189068e21ac05d80d90fea1f343e788ed02161cb414243c9806e35e4212930d10ea095c4b883c91a9d0426084823e879300dc31f84250e364c340da887510ee25548f88d492c210ebe69e948719450a36316889a82cb01e47ad4107806e05941ec8107051a312c421874b124e32d443f930c851b0594083828d290e526c279976d075d0a361ec876b0792210c493887f261a32c41ec818b05190f265f08439075f0f64b788c4685f724fc000410785f61f2c01b8243020d0bee0b2876b07b20bec421891b1242249c42f88c10fc621fc5468d032d7e0ebca4d9487270a06a44618d20875f0f64421892710fe4c346818923114a18ac3228c6d193e0cac2bf80a9018632ac0b08ca5019632da17dc1650ed60f6417d94870eee0f242be857f075d0f269c281bb0da23bd44ae80a308be521ca4d83c90807178c4b684e88793117c3b583d912da0fb48b3915d22ee1cf4255922322dd0ebe1e48437075d0bee21484030afa15fc17d44298ed6114449087e30f722f3a201c64507b210e4214840307f910a621c85e30cd6185c111440388721dac1ec86f50f52243448a91f910fe527c3408bf087fb5ad461942fb8ed60f6421c82fb0dea1ea4486891523f221fcbc9868117d90bee17d8c2e87932ff45ff86f528fa62921d7cd0322de21ec39088fd187223fc617434da1023a2a0b2c03702ca30546c0862b075e31fca4d94871ab213cc1e7834d247d0ebe21c96371af9059601b83af182e05943a58c8082cb079c21c863f04c25ad40b243af875e18ac1e49487293625b41f683fd0ed225446848cc5086e0f8c91f43fd9aae35dc6898ccf0e5e271a1e4c3c90aa615f42bf877707fa31f463d8c7918ee1c84277960487fb15f41fe83ff8ed24214333906687fb18ac21281e7087218fc0b2878307c629b466543dd887258da1e4c62b042a10941e48c7d069e1634a48891b124223042d1846b18f6264427684ef074231e21e4c4390c7e58dc0f3816507c6333a1d7c3af17a6526c604895118250ebe212877718261da431194910592248449284ed11820ebc2be8c1109de303a1d7c58d0b4611ac1d08c0f0a0211b48dd85e318190e86316899282cb10e43158423261a1c6c0b2887486bb23fcb148d0285971ed416586a2869f1dac5404349839628dc3c989d485ff1e4c1f642e995a61d7446b916d239d09f670a827d236e12cc8c8427d896e5fea134cea7220604ec7904261806e33746b383dd19d1094601b8db107b235ba0cec7690ed6333a0cccd371a1a3a9468d418f831e18bc06a8087075e006400b88bb23d655140cc858307da26a20ccc7931066160a0c7c15b006e2c243b580d5010e298458b8b2323d62ccc3138250820f00dc8a440d5831e552c21781070582179c06a815b068a067411b418fa3d6063a0c8d8a523f61de20c7c1910c5e10c41198179020e1fdc0c7819905d218fc21c826104d2250c6b8426196062b145808b05084a13bc164419984fa357a0c7c191033209840838349031e0d3c3fb82fe869f041c2f38ad08693041c11c834905fe2c4c910886123f247acbc98b2e869310e44c54261832206640838261031e179c64a42618692098458f43498792098458542fb8c4e49020ccc2fb03320644083949b05ff1dac1ec862f043210c48f5809904660cbc0bc8f1f06aa52fc42b862723e23764b5b8ca485f706641308190859318fc10b8e3c84c347a48f5818f019636d466d8dba833306443228107088218bc2d4821908620b041d791e923d622ec04c8233258e005c00c829102f2166c11684fd288219f49028fa70ef64cdc13983a100da3a2c78f8ae4832300dc0c8845b161106463b591eb006e1f2c1ae8b330e422ce42c285572389041e083819904c216a4aa58d0b0322318421c954b23d6250c6874261833216a40c88199020e098416484250c5e552c218823302f20484174cc7d034e5772164c1992a96041c13e91eb1abd09f6313954b0c5e10c41198a391ac605e491a88c10e4224843d642618332552c0838afd084a0664aa581070c5e10c48f5823316024ca458281790c4e1ec40d3d31d13a5066601b81070332345c0448af8833306649c28ef50bde09f2044c0370111066601b8199020e069c0448237806e2cf20d3c0371ace00dc2128b09024232020ccc1070332069c01b8d5b19020e4c6694199806e188c2228199161235fc8f58d750b4a334a0ccc43103320cdc1f49699316906760ce81a7806e022456a91e3162d067601b8d5b23c63202083c34504fa041a0c8d3850376112c77a862f0c8e0864b1980c50c2a54ac164859a820f069c0ce81910c8a041c11b80c304c231b46558a3119490986311898b2bba100c21b85f312361f0c635423787b21dac11b8c6d193e1f4c681423787b21dac4c595dd086e248417f8c66834f067408384390c7e10a4920898b1f12189c8f58d3e833b06740838ac3086e262c568419d820e10e40c886450c5e10a40ce85e301864d4c2a9898b15ea2cd44e78b2e833b10e43b583d913162ca437a87a90fc62bd443c8d02832300dc0839681006e1f2c1ae83d92de22cf2083c191020e063c69641918322041c8f5818f1b6a) (q (ReplayFast.packedGroup 6 0x2d401194870c8e086cab880e908964e140ca8d211a8a066469f862d0afa0a3404885bb0b8a34dc27b96210aba1bd439a959f20a906662128435079a189c390924c832b521c05a8d2c81d3521c5c440b5816a100c01183af01d2521c69c88111a8211b45c593850352191c22597090bd61b3460287690c5e06544eb851081d3100c05a83af0046521cab880e916fe2e0c1e795dd0ed21bd4a3e40e9aae2100c05a83af270a06a401194870d9a03a45fe8bf90dea0f34ba140e98c8e521c22595711dea04643259385039e27bcb84862f01d21a5442d83ef046205e40288043149e0662366c42331010ebe01194870afe0ebc04885dd0c5a18bc2a5971118022ffc2ab872113f90ebe011948717160f942129747198102d62018023290e02d45c388c911de57743b48d11124214344608ba9180102d62019385035202d439486cc816b100c1d7938503523bd407f864708965c2431e85a90046521c14288c7016a18b4146832727be617c2769547115e25445fc48af884a188c10a8934816b03fc31e854b016a630c47588c92bba1da468789210a1a23045d48bfe816b06a431e88ad115e49648fc92652e1649443bf962127b2293405a98a517fd02d6323821b0c5e02d4a1148c79dea03fc01194871022231a142c2852ace2a3a463c7e51a6520462f5828c875f4e140d48ef501fe18f41d786cd0e521f96c61877111591b36b10877f19590ebe011857d0a9615fc2a9938503523bd407f85a9290e191c10d8d33075e0a14ab488c7119613b492c87e52e162a3c5ff87290c5e204436696208807521c2018d2b2ae234bc31e88e30c2e18b43178d2917f613bc10a842b1269238e20186470886092c0e69571290e34bc69588990b363d8c08c8023043618543858d2909fa293438692e311c6199c47b470b88863d8c323824b2ae215f414683270bd5100e9c29487080662bc694872125c64e34b15867d0e162394338857f1a4e11ec59848e58b8a5cf2201c403290e34640118b810c8e112c695970907a61da44718663032a2feca9489990f0e1bd469785dd1a4d238ea4387690c460a3469487210aae1eb44fd8921124615fc46088a515ed100ea438d191a16008ca4383c71701008ea4d9487309a3bd49c285f1023206ec4d68403290e008c4718d36880715fc20148e3a90e238c011984d2936191c47f857f0186239447548ff9a4e254468d48e591de13fc47288f78e42188c2c688f71236527247bc63d0aae13bc72b885491c7008c9c281bb1dea04644d6984d0da2526ca4386471a8e34e42bf80c30bc655b46a08d4b1a5e11ac2ab88e280476134a4d9487004623b447b8d2f1a4622a621a88a891ef121c477cd2b12a2347a1d7d48704720ebc2438d408047008ca439385309a17c4a4d88ef0aba34ac68f8d4712a23512477d49b290e23bc6978d411a4615f414683cf0402454a477d49b290e23ac2be904291d7347469489511a7d008e011856709fe4e14a43984d0be2526c32387211aca239447588ed9a96121c6a248eba346199c8d348e58896150c9cd962108ae58fc3934023a90e61342b3872108da526c4718d2f1a561da42c684ef0045238e3908621314a248c45294e11a3e25446a348e1a902366c48548df8286267246cc21b06125b9c26d48d7a49e56ca0a0c56d028107be2848e6703de3dd2469caaf1f95234665d857f0ca1230e6fe8deb03d237fa430c7690dee24722fbd0271d0607bc7c1426184c22184130808907c617da130c26101121f5a45dd00105523a12459c53f0aed226e216841d2ad6018c075889a91631c844b5427784ee1f0a44ec42d2df5226e20596fc871f07f41c7487181e621c429945998b325daa43ec425249921c6a1a891e90db190411f47958542405480093b527263d3483286af0d661c1483b903b09921414b89904b110e14fc45c8576858f11043ca82c680471884011486988465a1a01bc0371a91219e01b968090c300dc66e4243806e090a2a5c0370a95217601b987290af00dcbe04833806e593a406c0372d15202601b8fc68ffb00dc5b547e1806e31c22bbc0370aed1f5e01b8b228fa700dc6ee47cf806e36723e2c0371b2d1f0e01b8d8c8f7300dc6ea47b1806e32ca3c7c0371b851e0e01b8d4c8f0300dc6eb4779806e32d23b7c0371b891d9e01b8ca08ecb00dc5f14763806e32a23a4c03719191cce01b8c808e5b00dc64c471b806e2b5237ec03717691a8e01b8a488d3b00dc6dc4675806e36c232bc0371acd195601b8bba8ca700dc6694651806e330a327c03718bd18ee01b8ce88c7300dc6164637806e30da319c037187d187e01b8c168c3b00dc5fa4619806e33ea2fbc03715d117be01b8cf28bd300dc62245e7806e379a2eac0371a0116c601b8d428b5700dc60345a5806e34c22c9c0371791162601b8cae8b0b00dc6bd4575806e374a2b8c0371b9915be01b8b2a8ad300dc6b74563806e34ea2a7c54f214915861fa847308d23df22aac07d00de13922a7d16b0546438a2a3d3f109d103f605e814301f914e616097ab0ecd013e391804e8a5f18bc916818e8a4b29dc97b40978f26025a0cbc197037d14463bb91948a071e3cb6245018bba190c4994327823217c422581cd03a6382419344f3aea64d3a278c60705ba126a192d4790649116e31f81af213a5b543cd8ef888a31abc9f344298892) (ReplayFast.packedGroup 6 0xb6416d8f0d0a1641f2286c7051dbe1f04b9e963f0e4e59ba1e4d233284a1a221c9c3930bc20eba1c9c2432bda032419581330f961d2c27d850d0ab60e4c40683c90a9200843d8877912a21d221c9c5a50f1e1dbc39683930f85156e41985a5087e1cb22a4c8570a9216221e4c8570b4a16ac1e487e08a93038c1e485e88a2305ac34e450d885a0fa419b84450a1a56b4345964d122e5c04363450d888a0cdc1f4842d27b24dd40fd97d927621b9471d96770cfa391c6fb93930562397a27dc64f0c76194401085d483231c840c8445d9cda05621d7c705075d10ee1a0894e880b308c6d68daf04b23572201c6051aa90fbe0838a38877318b4ae494f90c1653ca1a0c60526ed088e50f9544832f18b4bab950480af015c42840c9878a05540a48ef5029e02a41dc80a3013a0cac38280c92a8a4d4c104820504460fbc20182db0006065c3bb8a392c0e41c4156902a832f0ee40548155029e052477a83c5019255149a98209040a088c195809d01461c141f7840305be07fc1a08aeb032d100e382853306ce36a46da8c91184a36dc37a825923c638646af8d85184202121f7d4f1286a4c64afc867b2c0e0bde14c87a08463361c6958ce31b760e4c6de4223878a0554064935303fe0814104954501521c140a781491dea0ee4051832b020e10b46108a0f032e087c17b80850682241c111883706ce56bc2f9842508a621d48f8823125ba36641e58cf4846323ac6a0422384620d9c111434185b617641be4223844634ca0cbc0a3013a26b49158598819302a40aa814f02920f1406486451dea0ee4051809d0656180c30286070c2e18b4331894f135a065c1f781f71f7605cc1a0842d184255aca1b837b08661d74b9080a90e0a055419583c702fe46f21a0c70506810fbe382976b0683041c3bb8a3906820f1e6d48a2f191e349c66f816b1b550d0637a91cc832f180c30d81bf1482181450f81970f91032633881ff040a177c17e86450cde180c30280c9135a05dc208833d0682516caf887c6878b02a438280a9075f1f2c42e907481bf0b0c06f80c909f622421a6c09d014605440a5845d13590bf6322841305820b1452f945a850f28fcbce8c4282fb10bca38817d1dea00549c2428582323bd2123c40507f2477c18141d390ca218c42788791261008e3a581670332008a0ddce1f1d5d06660dd8198839f3abc88e84af225d06ee77a8119270a06ec4d69487078a613422586d10c8e086c2be828d048e1a44b5c81fb020e05840e78533286a57e20e7c2d1085a09bc5c6841c8047073c146857d0e0a526c3689487052a18b4aa2864701e6008c0b3844b1dea4e143c496b901fe06a40b090811d1633946738ce30e5e0a120e7c16703334e140dd8ef5023226b4a4383c5309a27bca4d86471aca1c140cc86632fde01440c6855a83334e140dd8ef50896086c0cc89dd2c41066610d84572a5651ea0bfc55d0ace36ca0b3c17f00463bd407f81cf1b56059cc268daf0c7a53140e98da9050e22b48fc819883a7191c2259709270a06ec24d9487293623a477a8119135a15f414681610402337c382834c82cf05fc0e98811039e074c5d595711b064c446d683c71aba059c611842b2e8e337a0e9c17f039e008c6d5872f1b52155ca628c2308564b420e7c17f298a074c0e7817f004610dc17e8ba116962ee43b4895a85fb05fc21281d300464e140d48ef501fe613421b83af0c460bf43b48c8b1b290ebe6c9873f19dd0bf621b89510ed2188c91f83e319ad08c66c88dd112a2373a111c6351b1e372c4a88dc883a7073c0bf949b2ae220442a541cf82fe3bd408c864708965c249c294870436079c1119571039a22640e981cf0c5e143434a870b0bd6166c3bb8231284618540218e33149a13f4b10867d26960e9c5869785199244d20e7c22305fa073c61842fd8446073c0bf8223004655c40f38635102230ba111c17f1dea0bf4a62822318350bf6212817f00460ebca6282fc875f088c77a42fd938a21dc8fc82b9a92230ca111c0ff039e108c0bf8023270a06a496d887510ee49648448d9305fa33ba0e7c17f0c8e110c1258f630232074c07f949b0846008c21b862b039e2edc3978b75075e0ae4621822317250ebe21b8303109e21ec65341cf8c56108c21b981d25b65c8443b875d24b242243ec81791ada0cdc21689e682ff05fcc53856282ff0ebc31b8675084a073c3e2843b288a47ac0bf86170ae2195439083cd24990ebe33a81cf0f8a0ebc1e585ee875f19d40e787c508961934215843b089e21d412591ff0bde06a407f82fc839f073c2b4876b2ae2179475d41cf88c619541d783ef039e2e6431b43ef886e19d21d7c3e70bdd073e23184430436073cab885ed10ba1c148b541cf885618ac19b885d0e0a19d43e5930f227e48fc43b92530eba4964216897e833336a45368c22832b5f2453140e98dee266205ac4d502c1008e05a9487004606546964023816a008c0744195816a0654a438d4b07ca35140e78d3f09de155c31e8ef5023203fc9c285f10c4e629439081990fca246c49089231a421ca445587e3114a0734b10854929c21dfc476846b0f4e34dc376857f1c1213920e7c0b5032a521c6a58d45270a06a477a80ff0c8e112cb8480230afa0a344088327084a0f94c2f8d212a8e10d43c38c030d1e18ac4b3986f10ea27ac39e9718832b)))) (q (q (ReplayFast.packedGroup 6 0x7962048da2819317ac51b829707860fcc06481db96ee2d5c5b6802116e5072606b85608373143444986ab134106867d981e91f0106666708bed127633da0c8cbe92e2233920b6c16d084606446268de318b50646ac0817f8ee221da0b6cbf32fee2f3a074c2d905b637a2069cbfb01d234b2064cff50f421354382406380c61a2a017c02f0192034c6e0839b1929034e0698c5301d22f5a069d4810ed25474215890d122646ec6128c2b117e38fa064c3f7290234b421f8c94805f1094017843708725204636402f884a48fc227924d10ee49643ec86310e425d1c61d4023834205b40cc802f01a6008c2bf94c501920cac212819126a605fc30386170c5a032c07582cf0372084410583c106b605e4219844f249a21dc390925904565dcc61d41b98372072427186b326ad07269d3807d2ad906e627484eb00fa4d5c33d9296834305b42168199005e034c011857f298a0324195819126a6181c30b862d02d605fc06582cf1f1e06e40e38c911a5236dc6c2810f034236d20e3c7211c1e29b20dcc231192505fe2bf815908ba38349ab867b0d66151a0b5cbd717f62fa44ca8c2502d6309a0b6c19901a65314011802f01920cac0bf816d07da0794109416d805e008c069857f26a60cac064802f0046034ca62819902fe15fc1a086030c0205b422281b904160e9c0e382750f9106e60698023088a0cac064802f298a06640bf857f1c5e13c4ab6815900a24fec098417f8afe0d0432195450c0605b40bf83ec82db084c108816d045a38440d24199805e034c01180c9065615fcc2686d1293625b422f84e8832310b401780d3004615fc33880c90656190caa28fc12a0a180c30381910392126c0ac8e0d258a066410981b9083a229c2a192bd2736138c2e787c8837310b43db85d1092609dc17885d9301106660fc81990ba2124c0dc841103b609dea2182711ca5076e21682f10bb20dfa0dcc42d24a61f24178967b27cd06663db85cf24a613a444e93988323551430386031f82190c2168671041649d42e98223033612540c4c7b7135505fe0e587930445034e3a5832b09f6034c2d2817f0f05034e19584fb01a61cb43d8817f90ce019a069c32b09f610fc06980e300ce179a069c32b048657b427d802f01921cbc08780210c721e3c2159491123647c442680d306020fa413b40d39a0e2d52033c62303b5008e01183ae80b71094b57402380b65314011802f01920cac14580670312034c6298c65192a2f5c6488c930c4a11b43978b7d11f6228439094e081a7019c19580c9005e008c14594c501a62f745ed863517a1034e02d86f5065600bc011805b01920a2c03380d3084605fa0c4c55d0ace328a0bfc17f0e5e0644651417f8e0a472cb3d847b04fa5fbc2a994250b821d140e48903042221fc1e0930e81a7313463486f90331019e06980670322016a069c06708720cac064802f00460a2c069817f2c6e34fa0bfc4390e5e024a069c0670656032401780230516016c212843901a605fc087809282ff10e469e8cbd0aba1be44db40d381a634f465e86410aba1be4b0797410e89034e21c8021012758dc6ec40678656032401780230516016ca6281e702fe019c37c8093184a36cc6da8d290e5e10ac3a2972511f5024e02d832b03ce5314064802f00460a2c03386f90126016c19581e7298a032401780230516019c37c817f01a6066461340d38e5e19046a888ab11f22df2033c17f042e28746708ce319ca2fa44f08cb90e5e19042778d51290a11b4312810f115a22d4a9888a110a60af415d850f171e0c040c480d30e3e019c2c8858f0b1a002c14081b8812706645fd405b804600bc064832b00b60a2c0498d271b520e4e2308daa812710940498264851715f40798f1b032e056470694f084cb34cc0108dc6812751d4349405b991e319c64e86452a0a18d464d402f812600bc1c9828b0cce178c38280c906561be402d41998ace1c8446b4093812600bc1c9828b0cce178c2ef94c519ca2fa46738625291e1da4011842b0b1a248462988c10592168c276846b08da0e846704093805e1bd41c994c50bbe041c1a285e3005e0a2c0cc86670e0a03240f381330126156ca1a818d09fe03cc0ac80ff0062157462c8cff084a5aea018cfe31e5e3b8c01882648ab70e4c2f1802f0516199c38280c902233a0482a84b3206d024e1c994c50bbe041c21685e3005e0a2c32e86670e0a0324049850d02220b64a1295b92e4e1b9cb9494e482231434b34815881270e4c2f1802f05160664a6285df020e1974333870501920cac0c680f302b2024c3ee81108127178ca1a842d1d163834a7893792c32539202dce8120aa12b42599047206e4a2ca1a8e70805f0e4c2f1870501920cac099855b0046152437b8e8103ce5a7c1f18879204a1f8c10382010f521e9c7c08fb3005e016c46d8093208e1fbc94592831ce23d64a1a90368ab70e4c2f187050bbe531466f8daf184636b401186f70b1a1da42028c8f1c321eacb518d8302f202141f48c20877315f407998af02b238341dc454999de315450e96368a1b224c28684b3094a3b72286ced3095a460a145c3930c8a572419585e30bbe03240f3813307921c14286828b2cf611ea145c5811c4a41d482890411d12017c36586a10066024c3f787ed25064ae4982939d08de0a2c248862109de264472594cd1fe2) (q (ReplayFast.packedGroup 6 0xc62658906805f074c3229505024a510c0758023298a035c21695d7266605bc1bc83c100620cacba980510cd64d2433d82992cf6380c30b8179004a0fcc51b8b5d0efe00ba075c12503a60094a628023065603ac0f4822b0c8a3cdc1fa975f008e19ac9a481c908fa1e8433d809f05310936301860883d307a421680eb029e04940e983410292253c115824d06fa0dec95d83391c110936023935883d303ac09281d3008e008c11583f328864d640c640eb806204940e9802503c60cac01181e904560fcca2180eb031a0564706934683d30fd40f141d3804a531401181e903a6135413b80d707ea093213bc1d309aa07a40928031004a531413b8645050a14241f283e703210a1601180511c52600499982852bae0e540b786bd250e5c9c1ba80f303ca6252142c42d00460cac9999753003e05bc098837905b2056213bc1d309aa049401894c500460cac13b8e2926665d4c00f813102b20a06167827a84ef008c1f9832b04ee1af432288990ee509de0e9802307e6135401281e91186063413ac2cd04f503ae07980eb05b24d1c0c641db87ca28aa0e9c1d30046011c17c80b126f60094a62832b286a4c64ba9967b0d6617ac51b83f306fa1e840e441d383d204940188025298a008c195943503b603cc31681590e0a3834240937929e259eca0581312ea617ac51b83f30a120df40e98472849b0f6c2844249888a13144f4898083d30494018832b280e09240f4866303b603cc0ac8e0d1f1653c4a054249804653147019407024a00c4012832b0bba134c0ef8027049203cc53e81588493510c9a38483031a19ec0e483f52d2e3a2a0f4d407024a00c419583b903b711f4a238e10831b10b45c241258afe15f495d8155004a5314011832b08f611f40c68f430cf6003414c8e71039103261bf833707e500c6018814d0afa15fc7b1824d08262d8a018c0c90062191c10d8023050a0fcc1fa8831088610b419b80512c9a0dfc35e823102275c9cb3b40c99dea008ca6280250292076c08e8285022600c419593851c06112c323821b03d2091c23d9337024a17741ed846511324cb406486150cc64d94bee8e8b08d23e72064c4fd149a1a1438682990bee3a2c06442478c8e086c33f867d265a13f453c962a83d3112c41884830c9659ec63741db83c6380c9c241138062191c01180f3051a09240ac811902261c9423a847903ca192c2f541138046044c38583f28227008ca62828d270a380c0798647049262bc9d28031004a0cac08993d90f6a08b4745812507b61dd42348dda824b10b4bf0837682274e14225862d01e6191c146824902b20474c5793a500620094a628023065658849dc81252fba1314745985f27be145c2fb95f907b603262348f950e6e3e5a018c64704360b6416682d70d82014cbaf9349268a09240ac811901910096011854b01e618b42be802505b60b3416b940b0f0a3f1429a94f900a65d7c309803104920564064c11d089655aa018c0230a9618b42be802505b603cc29a8613059a09ec018405781221202018c32b0046152c2be862d01e6009416d853503b63f143c293a50c265d7c16680851c0200c426a968c80ab2f9c7604031804642042a540258192008c2a5857d0c5a03cca62832b0062065c2988fc525fa13b4305871705a201540ed827b004a1c1437f93370bba5c9cc0481e901ae09d2012c0230a9603cc2be803125fa3f14168832b298a065c316853109f2100c38b805504f6076c16f860b0c1e03240e98113094617ac251827b03b6152c09280570d9200949b9936f010a091c2ae8bae848f157412340258946176c1dd849d00e65c9c9f4837d057a00941a782771471015e94580570bb5044e011854b01e615f401892fd1f8a0b44195862d00aa09ec08981e901222e0c5d58b6100422eda13dc3f3010a0fd2089c0230a9615f40798031065653147e2805503b60b7c16892fd0192044c06b832b010a0a02089c54b0afa18b429881db0e2e182c276827504f6044c140ce010f4109ee3ba956f11320a5c3d0427586fa09d4444827716b22d9c21b806684ef10e413b427596be2ec466882c8848f2f145a78b6504f62e5a0e9c1592b6a3a2a02ac0230a9615f40188fc505be0b4431680f30a62182c97e819701924e1477a844b04ba047499b841d02e6257402a81d302ce51bc0dc41d38bba1c2cc2f40318046152c2be80f3065609d4323828d274a09240ac80ff023204749c281a90062177423b8831052a0fcc7458b7716da2dcc5bc8b71086e1cbc3c383cf03a6091c1c840318046152c2be80f304ea191c146824902b20cac9c28245274a059c018870b2ec60a02124c149280e0922018c54b09fe04cc5bb8b6d16e60d7437a855d04ba00c213ac0230a960a2c13a42bd948e3c9c5c8428ba74a08aa13ac0c90046152c2be80f3065609d432281db05022264222828b02b23a2c6f683f5066e0214ab982c30f223e2c1df428b804603242a5931904550a061f987a084ef1094926862b0c462d4213ac0230a9615f431680f30656380413a86710806572429a860d05a20b7ca0481db122e011c26a82f884eb0cac011854b01e615f4700822d27720324115865d046311145d1422d8fba3efc0ac422b8afa24da0f4cbb3178e2da40108b8a8193008c2a5857d0c5a03cc195867b2cf61c94a0587851f8a1b0423a84790191) (ReplayFast.packedGroup 6 0x5b42ec8a370bba046a015c00900ba027c009832b00460014074802b0dee3f82015c2d105b600ac2a1827b05ed017600480130046009401780050e52018404a83e700b9025603080e90012053c00980070656008c012802f000a0f1c1f0809481d300240a7864500260cac01780050e524ee47e282550e4a08c4b18409582a60d9c168802b04f6408439d902480bb01741f98a37120e17acc3c40618012053c00980070656008c012802f000a053401c806100b20f941b382d10a8612743ef827b106d0186004814f0026008c012802f1f8a4bf4168827b07ca017681090250962407201ccce30e5e32e2004c0130c8a001c195802f000a1ca4004803901e60e840ac84f9026201e427281b9029900e6002872906565314012802f00261914004800700b200e427585dd03220f940b6403980720532004c023065600240c68e0102b21114b7b87c880731bd40884013800e0cac0118025005e001439481550afa15fc3828013007229bc61e866724661a2202cccf519c232f40108c5680730a2c67540138c8a002400997cb26c1004e3228009059a0b5c0098e37007211141d887c8807319141f381150cce408a009c3f52b7609ec1b588c2801339c4b4682db059a0fd41f9827b04e25b1c11840079c66191c10d832b004600bc00287291dea112c12e93852c4201d4bee84a1000e1c140dc82651ce21d6c166908b07e9001e9c2962109423bd408c825d0896191c00384e3266e1774b1f8327048d001e12e93852c42128427240058c8a00bc0128023065604cc003800500b2002402e803920de049403086b51fd650340e988871d0a004c45c8149134a15da030ce1d266e104c13d8da48073154c011832b026659ec2968e1904ee4f9c8368505031a08b4782803930b2221c94480d901723d240a48e7104ea5a3202ed03b206e59ec29640598946016481d859d206d016625184b3094a004cb3d805925ee3a0202cd2f7282a411a009d06f1d0a3c448254009800a001c0178013001240ea009c025298a0cac2a98265032200bc099967b0a5a089477a8f490492053c7df81a11ffe016404a90468013001c2a9832b04ca0014099906f00123a140a7814900c2027c05284df02c610ec0144009824a07a47f582db0d6a41dc9c986a52b124002002c0070aa600bc19581330dda004c25886a1028a0014742825f04ca1394945900100ba5624ae084ff01d23faa002c4b10266053c0308f09000a00243ff425f9c3a12c42a9832b02663a1445d81d305623fac81482d9059a0b5ca048e00828b12c4195814504be09960b3814c84bf154c37684b1028a0994195967b04ee4f9c142816704bd0a16233850505b23a0c1578fe884ef03cc116825484cb0cacb3d802f029e09747df81a1029a095412fc153078d095601780231f8a4bf416882db04f61e820a6c54919bd0516195967b09621bb42a9802f004a53140a68191044a3bd4124814f0342393c02c84e10bba05140014059805e0094a62832b2b520162124d4c5004a00bc112832b09d605642ee80f307ca05b40cc42258292139427586e30bba4fc20a6c55306561bb40178023031a08b40a6814909ca39c4b46958304e90636011814f059e0b649b08e3104f505362a9832b27b259ec3b986ed298a008c1168159013e02940a687a107ea0fcc216818d088a4b9c0cf8249058a15aa0a6c02500460b6c166935504f60f9c39e90268027001c2a9802f00460cac705903b2cf64f643b9903d002639e40a781491f7e3bfc0d08f411fee053415182a71fbe09d480e414d8d3e00bc01294c50266097c7ef814585b601667e281988027154c00986ed005e0cac04084e52b521cf481c4013805e53141958013028a39e402c8cdf17d632ec21b873d0c56492a0a2c32b2cf6154c099814f029209747df81a11e823fdc13b8fc52b5240c404ac53f1011004e25b84ab1cf2505481840078c8a00bc19580071c1640ec819967b02aa05342be857f1c664bdc73c8f41206e016404a8a6f206a2724a1285b70cc255e40094095851609da02cce0b055e0ac41548fdf203a08947fb4007805e0cac142967b00b2025425180070a5a415204ac32b2cf6025497b9054812b001c25a84a71cfa50548214007865659ec09981451e0208b401c8ffb034242f4443888d25121fcc06c800701723d140a48e7d055202520d0c4ff27ce0d9a0a2c133029e0b640a28e7d1fc63d14157825482a7099464d405986560a149ec967b004a5314011813302aa054c0a6857d0afe38cc97b805903420a5437b8cea852b0a142be857f1c660cacb3d93d902aa4bdc0998023298a00940a9814d00b2068437b828b91a233b42308c54834312d45388deb284a1b8c73f98550e1e0eaa02cd2f71d023c147a4805914e206848304059a5ee3a0402c82770a1641b416d8e511b3e39c4ae041a18b8251bcba981a0850b0cac099905902aa054c0a6857d0afe38cc7428f091e9a0a1425a870520dd0a1602c82770a1641dc16d8feb2b820a84157900127ae41ba13bcd331b8e043c64d41e98966393c0e9c795055e41ba092c5050a0e41dc1708f0881d715f41d040618292053c0aa813320b23c247a680eb0072141c05c8fb501b201843fa92890cee1f32075c133029e05240378f091e9a00e428380b901b21fd49449305110e3d948378f112596400482584a5284d))) (q (ReplayFast.packedGroup 6 0x223a116c7f70381089643a868083d31fdc19641d38e2e1cdc7f041c183a600140f482250ac6070438a876700b610e4bb68569085a5b744068bc2844b10dc11f822503020f3c116423f886e0944116d6b50f7108960f4857507d257b42168463066e016ca588767104a4b720f4c655084a059c3b381e914c219540c0842502ce1d9c4e686410ae907a6b43878083a7056c2b741c787c6060491d821900b6071c98688771bea1c5c3098607085a0b04b1b925928ee03940658dc90a6e0bc20e3c1812476086402d844104fe04dc1608c4316c20f84b778c9e836b34dc47f8d388367001480690130e721cf480a8525202106860b38b18832356642a5418d8c1619b20c3caf1241234d2090c05b03020f34b7789431b91016e02d8c2281730f4c3b488e10f49016e02d8121086a10e40c0957117b1016e61a805b16960f9422a887723f2109415c405b8c6e016c0c38bd9293606044a88c3280b718dc02d81810172526c5ec8439024358dc61940b980b606045a583e5017255c45ec843907f902e65a58c353006059c5ec405b817221dc8fc805b181a527c619405b967630bc0b38bd9119a016a05cc1670d262f6202dcbfd004230c2005c62b0c7e10e410b84252d76250c229805b24965c8443a88770e3247c412b9259047e51dc0da81b3017200d400589550fb61f540908103057e13d420388490e9a0d1c19a41878c7e109455b91f5020630c20c1d4c50a5d06066c18cd72d3e21dc8fc95dd1b2505b661197111b5905ae11087030fb105560aa8649074601ec4bd8503271d05663bb8b6e82ab4a4c967815909d205541d1807b1ce60ecc428800102c61e043c387c482c71124a8d4159874607f4c0896ad03be629cbad4155a59e0e8c25187f10025053e2c6891b124253dc4c8414d8e5e130a087d6b5046d038e03c8cf92925034e2bf810e80ff23342248b5304fe2afc51a873116420b04002831f085a037c0a680d301c6053c03d940f26a21ca403f8bdb17da309460e843907961094227887b11fa057c2a9857f0e8a1be4617407f919a11245a9827f157e28d43988b210582001418f842d01be0534069814f02aa01eca07807f26a214e4065862702b22fa45eb87210aae3814a1794ff0b1609c41758451185216346158a85156105663138cb710e662920aacc39184e2fbc60f84252491053e5a9844904fe2afc1608005063e233421680df029a01eca0780d3029e05640aa8db282b32d4c224827f157e0014466842d146a14e406595de829f2d4c224827f157e0014466842d146a14e4065862b038e233407182c1000a11242168b5304fe2afc06f814d01a628d429c80cb063e01eca07814f02aa36143209477102e47c496f96010a9636dc2ef83a911a905562158005085a289451096a4829f2d4c224827f157e0b04002831f119a10b406f814d00f6503c0698a350a72032c315842b2b42053c6428c91144a0f2cc0f414f919a10b4002844916a609fc55f8a350a72032c31581c681c72d4c224827f157e0b04002831f119a10b406f814d00f6503c0698a350a72032c3988b21029e038cb368155038e1d8a0aad66d038e186434e83530f9d038e071858901ca1f4a0a7cb53089209fc55f8005119a10b451a853901961cc459085e90c66189c3908a1b114a248cc528638829b381444d4149ad6e17a20a2c42b142a113a092d38500ea3bd208ec11d0cae108c30f411d8842109c31c411b8c9e5adc2ea40c7818e107208ad1f110ea25a204ec4432c06092c0e689ba804b02741c74013af9a004c0128eda822306bc0d88c86821f178c01b80a911be057a086c6b5273103a689c87392275034e22094ca812b11044bc4063830e060c60540618e72405202ec77701ae288c9948f9880b30014b6740398c4e629449188a50e42155ca7084ef124a479c10a89610b3e53ba01bc0a90afe0582017d163005e45ec39e9174805f458c017873b22e500be39c916280471c94011402b8e1e14d2012c4ab1dcd008e23a935a802712dc6314009898a0eda003c4ad11650016009800904360014121842d065637e477a844b01fe046408e80630b66001c2ea86510c3a4b6c21b872f0c5621d4925884d0e2e591c18140138012086c0028243065618ec77a844b02320474031800680130014011832b0266002427f91eb09f6004c37e80e30d461694396863910561cbc08792dd085618ac15d88251052496442782290fb20c040c0817b04f21d3a009c86709f6215c00987fd0eca0f84b7787b080271094349887510ee47c412b80130c820084120823f0b56043401b89548027164c2f483e12dde179a004c54b0012004c1f085d50c9e194423086188027219c212844d10ee47e4012858900261f82012d8a50fa600842d84009801218ea009c6350ec5002607186a30b4a1444396400784ba37e471987cb25c659ec116852d069500160178025298a008c00980090e0a191400280f3032e3f1497e872509be0b4416d93250dfe4cdc13d97271fea60240e4400580121c14003832b0046531401280050e5200ac01c805907ca05b451b85dd24ed00ae015969f10ee47e402e98a52bba30ea02ec93b314a34fc6ec8021194900ae1f380d302d61cbc54140098026001c1958023298a009401780050e5200240a7805d005600e40308fc525fa0b4413d83e515bd018602c83e506ce) (q (ReplayFast.packedGroup 6 0x511c0ca40078272001a143c6b511390a160f383da84fb04cc29742798b961d5a13bc6490a0509d63178929008623c20e7c9073056071a0ddc03503763d0c0e74271a3d6152a0eace0d03aa067a136d10322121cf48834265acca4b6a130c0050659097e17d8fb084bb18b417698570a6909563898614849f093c53d8c4c849f04040818cbe811b023401a40e9a256093c0744057a692015a128cead1d621cec75a424fa2561cec39e914084930f9458d41ef806a1bd483a41e380de5b8491281dc83b7084c0f1854a8343076c0d081ee848f00d438297ee8323082c0c84243a40213f40628156848361e401a423f802200640584237800a126c55f815c845b1bd401a410b821640420f5c0c502b9076e76188d283ab007c00c8130838f09f42758034838300d4382827c8373159c01a40df81be440a0dac6f707ce45e20d9ceb50542435a0d0c1eb03da39920c3d01320221cf480640df8e76442a056c04500e6241c32180ad030e10b405780b12a0a3f0406f8028815b199c2ef80ac830f127433d8304816f00d405b90408303602c01a416f890e00d20b6c87523e25adc2c2406383ce018a0b5c94b05d905a60b483e707c60f445cf416983b63a3a0b3c1d504d9004e27480130069044e27281b90069043ebf7803481b3022402dc05b046e09843eb853b1361016e13087d70e3610e40874035806a36b406c805b02d6060440d8d5d02ce00d40b48b19022636bc33a86450bbe6134a82807f078d05ae01a8dad022636bc06c816b00b505a601a81131b5e036402d8dab02d206046d6816b82da5e445d589a71ab905a601a80d900b6044c6d78133241a10ac0b581692aca323cb9a882523f255220b4c0d900b600d42158169175505ae01a8133241a044c6d780d9102e47c4b9a8c8f2aca059e0b68baa822700d46d5863d022613bc06c805b0c5610ac10a89351b59044e01a80d900b636ac31e8167022651dc40b882123e22314493816b03025804647938503525d546d6416b806a19d406c805b088a526c64792dd1a4e210c6ae814f84fe04da089c0351b5219d432289e3006a05ac2228da90b5203642028337006a36b43b480cb1b5619d431680d900b618ac2158645042a52440a7866707fe1f1c713811282d7059c01a8dab0b5219d432281810f0e05ac6d691e3191e112cb5c8001034258fc58692870aca0ffcbe9416b806a36a44f2867482d342246d64167806a2eac06c816c82a73174844410ba01a1cec80a40d9a3d60362084c3e72e8d036606c80350ce9036601a8da901b2349c0848a311b55042601a80d91a4e04246d440d9806a0364a628b1881b300d46d487f7191e085c17a862701b218bc10c81330a5e15b42a585831b56040c32084ef0c8a3d145df810b24f218542c585ff10aa20b448d86972c59042e218862f0032003403b807923d208cc82b8e7d1ff6410c9d782e70116519c819886f1fc504260d08393191d036601a87211b5100d606c8167006a0424c52892710fe4b6c0728c668213042406c8167006a054a084c109084a016c0e080d90afa042c21b845310ee47e4ad9871702430014438410b81b2059c01a8c670212016c4f981331a6a1a4c05dc87510ee47c405d41098382531406cc0d9086e1094229887b11fa58dc5948dcf029a33ba06cc03515e2070406c8b830a5e016c0848c67315221d48f896b71a69042601a81c101b22e0c225949b2aca06d206cc0352bca21dc8fc98a51a6603648f5805a81b300d406c8c672bca21dc8fc925903ce1f641eb921f02f234343ae828702d103660c3803581b200d4084805b024210e40e081330a5e10944a1845310ea21dc8f888592d6e371c497843104320704224864505823bdc07d816f02d65904453810b0e46140c043416b82f20cbc917816b0ed635aa0b5c3551ad504860e081330a5e2d8409095e4821300d40848c55021200d4b4f812190ee47e4aee8c9e8213042406c410b88725784b008181038e04dc5ba4109b15221d443b91f123f25adcaee8dce81b300d40e080d902125314565410981b210e421284530382531443b91f92bba2ca206cc03501b221dc9238035021201fc3b6410980b6108cac0807f245e01fc1e081c1020e177c6a983e30692107a06cc05b006a03648fc95b30e2e4964a3b80cb042a04240908439021504868fc95b30e2e01fc00298a5038235a42be887082175dc40854109a3f262940e08c9b0afa06ca06cc94115962c9c41180bb8c8210e4084960e806b0bd40e0821b290e04843fb805b084a08540b58aff247650fc0c0832f086a148c43a887710d649648fc94770fb26294ad9803501761c64bb780d882d70704423887708b20604a4d975d153d04860e0821b045a016c93481212476526c5c9893b1ad9048602d81c1088e521c3238181086a0f3c291887510ee217c8fc81212aca092c04381a90f0e0e44197943f294a487a090c05b24d2060421a83cf0a4621dc8fc925910ea231442f81c1088e521c323823f010e140c0b5827f0482136c1278aeb0242152a120c05b02d6090c120812082d749640b5424185820902090c181086a0482121c2c11726152c120d43f067619e211fc2c10f0e0904a1f823f065e39542a585af2b6509063c38d6b1726282ca3b87d92b66487c31e81b102f6033c06687190e3a1d7c24485b4847f111c13f943f2c5e) (ReplayFast.packedGroup 6 0x511c726816085df41ac33282ef20c10d3e1a7836b206e0abc823436b858a0af4818436780b203621aec05902b50d5627c895e86a717c449e845e869f410c81982b920a90d2e5af80b50ed228445ab434991f647e4aee80b483470b04220923b03450d1e26584c91d150cd688982b922390cce20493bc865f14f429f8f6a82d705ac29941a1ae360682196d01f20420afc73b432b8e0a0632194c70500250c9e005950c85fb1c2483342fb8002408c3ce906081ab0354043425d81820972168d055006a40ca131c2631cf23a0415c8e7a856f0a5c74040f7831a014407b42b5845a05bc823426384c640dc15d904684c70b0c01a903084bb145427e425380ca14fc0fe82d0825702f49a189b3025507f645b82fa83eb003424041e5920e59a40af415b82b6016a0acc22d059e47620a6ceef23820afc8d94141830a0562090d32914461ddc7c240ff8c5e0354a578086816b1ec464a8c5b016a2b4407f827d16ce0f8404584252bf621dc43c91f9102a54bc6528ef702f207d207fc0b515a2316c64a8bdf08460f8c07f8b67011618acafd978110ee21ec63e925923f2211421682292b66032c38b95f504c60ada07fc0b515a2316c64a8bdf084604840a08ca507c618ac22a887710f649648fc884511fa08a4b668cab019615943f380ff04a62bac1608449029a0a5c3a289cb0569053622487b10c8a316c2bc8023069e4cdc37b827f0d5a3b8a090cc5b192a2f7c1f187b10c8a108c05a8ad10102023c2f1862b08aa5d9443b887b194a49648fc88fd0c5a15e411495b32d9a32ac065813b0e2e0d3c0a6802324e214d463687290c2613dc2248fa7038a536a05ac7b1192a1914a628bdf0c5600140908c7d18b60f5405a887d069e1ddc21986f7227a4f1c8a14121824201fc63641218f6253145ef862b18b6325421b864507c621f405ac0050f621c5c3908ca50afa03cc0909505016a3f120a7c441029d069e371981682b3069ca48411589ce063207ec22d236d02262ef81068073175c26382228017002c01c8209004b08b4830400b815200e40058025011207f410480fd0a020f049c28147022a0fa43c98158822b045421a81e512862f6a0f2c4350846148c43b91f9141a62cc4d74115958e2f54bb28c8481fb02a401c800b03fa082404380fd00024e140ac83e906661e1c6288a11190503f60fe9385273e087405480250112082408a963f2e7a0fb432289330e4e07943da87b701fa105ca08900e843b087c10e86ac81fb10b420e96252c32098407e877a83cb10b4322895905fa07942248261201d07965de87c6822b0fa40058209069e27da01cc00b011207f410487050152133426e824d20c6021c12f93a1277e0fa4a4d834f20cd002e0f2800b0112082401c8e4d0c5a19ac32280888073022408a86450071045600581e5022a393201cc1e508fe002c01c8907011207f41048f190b06021c00c862d0a42144c12f98572a56185420795f4849f10b4afa41e583ca002c38241e58072002c1048907031900e6005808903fa082408e8039295e093c0238e4d08fe3d3c08a85210a263c6448c80730bae615c12e95f503ca09842068328849f08240fe8089001600e408e87050c860634a3f955b14d60d3400582090e0a063424e92a100e6170411c92732c463d1c13b824e831b063483042efa06a0b14829424f84c25c14981824f15ad063682282b9206900e63018a1f28fe418a005c0a90072021c01280890412191449982ef031a0f040058933042e2c6c58e8a6d123618a4182c4ef13222c7a177c0890412191449980a90072021c31f80250782020417783052eca36cc081856528da04fc6c2880307d247e44218d5e860b0f041048089004a02a401c808705de002e2118439089a21d48f8960100150bbe322893301020bbc21c8973128630e2177c645126630943138c270ada18fc10b810309de59cc40091f111562154245823c8073009404483c10a0200e4177830517d230946138c290ab218842fd4305887225ccb5a8c4085df140404082ef2eca36d46d9948f02061594b6f892285df140421c8423261a62cc43a887723e247e4b5b94911bb10896321867126ba131c4ec4039811202a4280822505de2b845728add15c6190401c42ef844a02a4044850107820bbc21c80e506035ad459742ef96362c7c314872110c1089605480890a0200940c6cab90317039455a416d8ada27b20a4c42d05dd0476321824d1482088a08dc605031904560448209045503765ce9180804b022429782030c5e08cc20589290412054406e824d004902260fe9385078202241f483af0152063c08e805b022a195c399843902da113208ac089075e04541f480a9031e18e410482030f1e062c7bf411581120fa41d780a9031e016c0fe811524d21d940a4843923e2089208ac05b0ca618ec9c2864f022a046a044c089078a016a0a4c1490ec9022604483ec85f7128c2bb42f9894611c217bc4a308dd0bc6251849085d7128c24742d18946123201ac4b50069023e0478034859f157401a42cd8ae600d2164c4b300690b162588034858712bc01a42bf895a00d215ec4ab00690aee25480348573129c01a42af894a00d214cc4b700690a5e37d803481bf037c88342238bbe088a0cbc57d032d00262228008812f192404b406380c62a8214ac4d31e850a2eaf9818e832b))))) (q (q (q (ReplayFast.packedGroup 6 0x14625482ed060212a410380510916071c10181f704464fcc2458706840f081c25482ed0bb1081e103800b0916083425482ed02960c041ad84e106b90d6e2e782e8840f122c25482ed0416084c0e5820728861ae41ad80130b9e0fb42ec93e72f8a5cea1adc20709521ae417697c90916093424884bf2795081e24584a905da0c040e3405180a24af20fcc037017a057a0c9c1f90922081c12685d3092a064c0cd84a90c0e088c3db92c506b5143600294108a17122c5b7450988661f220cac507022a00140ca4507886602b2281c0050a862d0a1aec35d2316460415e919086bb0d748cf82b9236d0d7615782c523490316062835c828b05141ae43fd87fa0d72280c97d06b90f2e1e5835c878f0f1c1ae4127824e0d721e1c3c306b90f161e2835c844b08941ae408981120d7207fc0ff06b900e601c835c845708ac1ae44fd8a5e0d7227dc50106b909d613a835c83c7078c1ae411d823a0d7227ad28506b913c6678835c8237046c1ae44ed919e0d7219fc33f06b9034e069835c8447088c1ae43c987920d72275c95306b9065e0cb835c80af015c1ae44e9af2a0d72011c02306b90936126835c89cf4d5c1ae434186820d7201bc03706b91396a57835c89b754141ae428d851a0d72214c42906b909f613e835c81d703ac1ae40c381860d72262c9c906b9130e499835c812302441ae44b79e360d7225ac98f06b912ce368835c896362bc1ae44afb0ae0d72256d36506b912aeadc835c895355141ae44a7a6a60d72252d35b06b9128e9a2835c89434d741ae449ba51e0d72248c64306b9123e32e835c891b196c1ae448b8bbe0d72244c5dd06b9121e2f1835c88ff191c1ae44798afe0d72239c57d06b911c62bc835c88df19c41ae446d8cde0d72234c66d06b9119e335835c88c719a41ae44618cce0d7222fc66506b91176331835c88b319841ae44538cbe0d72177c62f06b90bb6316835c815b0d7405695050152393419540ad9e220d74a8280a901460014056866b06d60bba056c35d000a3d3c0a8849d0a8602b4176444f841a002c105436786ba15fcaca811486c3444c01a8eae84871c3412142bb800a406c227835d000a152c2be82bb02161ed400083610ff20aec1b3444f86ba152c15d857d089b00140c34165800a00c40b2815e8877202c1fa80de886719141ae416382c60d72015c35d0dca18b4998802b07550aee1ae854b04561c1426f82bb0a95109e00281331fb640348048e7514023fca210c53d0d9e060a20fc35d0afa0dbc32284d32a090d361ae86430afa00140b080ed02be044c02b852b0a3219ec33e80e92b560d32205c06b0dae0a3a1b7c35d0c5a1b641b786590e69101e1ae853330ba3c6a1f5c7d108090f363908c90846b0d74a62852f046625341ae8431058218bc22482350ad61f42119c35d0862534a0dcc55715c503d61ae84310c5e03d411941a3859a06e402d418f831e39fa07ac35d034603d48f4429b85360d720d1c35d08620864a62852f03450e663718227a5520014039822686cf001480842eb9fb60bac84d43018a86026a175c29f05563a6215dc0050af6538a145c7532ef65e12124c0052035084600281e483fb001402382ba831f408c0f68fb0830707f417540c5818a02f4947414b8d722a9a0a2c59720c5043e53092e1028a072c32185df0cca052c087800b100e37ec8318043134e183c5a6828b148a0caa087c14b25c2051433285df039608441f48705031e060c2ef820b0c86418c087860f03af29645a641838bbe072c10581830421052e2ef86432a0a072c0a5820b2562075a0a5d2e1028a19942ef86430396002c4d3814b0146201c6fd90630c1e165c5a683991359075e0e587050bbe0844105810f03070fa40eb81831c5d075e2e08a36828b0514970417d859a0b3c52a414583961e4c11187ca80b72c6c57083e300b62b3421c830080b72c6c02d8249161e526c2a581d7160205f40a28ab883af016c1248b0f2936152c9c281d7010e23245974249889609242a5956506ce021a124c43504920f34b778b2e84932ae421a838300b614bc0b38300828b5d74580833704360924222923b147e2bcca08843702890d9e4a88b2e857701340b04285887a582a12ad123057244620b7c16f234907a68cc82bb1dd5056e03c811281df2dec24140c7818e095206cc169200d01668f580ef030603bc02c80d9031d03be077836702fa03be2a580ef0266056c20383eb03d20a1480344079466056a077c40501de26f402d4405a3d2056e0ad8403a98a01621ffc3f507710ff6316940a87c34df4175434d8a52377a056c49d0cf6241c0a88073000a011413980b1015a3f042ef811b06990f6e002816087af0f5c1ed91b1055e46fa1edc2c50572468a1ebd19b230a0af48c742bb857646ba1eace7d0576410a1e5c667078f1a24214967a878b0d3c333818c8787178cc6084e2819303241fa43bf9cf20b1474043b9877e0ee416482c51d890efe8a68ec1006a45821dccebd0532453a1d8c2c9206d0ebe7e982c91fa10ea667e970b17dd0e865f7806718810e6e6728ce717d2368466343759c9a1c141ba43938e0a0d3a1c8d1bf05923bb21c7c2c5006a3b921bdd42529321f22093c64327a2049c83143798e0a08b48e443779dd2464c01a91c8818f031c30a437580620d3a168c2d11cf90b1e163813086d7) (q (ReplayFast.packedGroup 6 0x1403e8051002e046c2308151023d046e03e8005225d005e23c8473002e11ec0c6846100fa001489f405180fa11e4239805120e901f623c8473002e11ec002807d00a2150c08d825480fb01f423c800502ae054412a415788f200142308151066901f600281bb02ae01f20ddc005228a055e2309130823f475c03ed13f0e6e451a00bc07d0866005c08f87c7081200142098266823f11cc23c800508c201443829130802f005c230811e802f005c22c811f82a207a200bc00508f259ec0dd811f08e6005c88283c700321124219867f00fa089c0f4815726a2105c206841b018e16e42cd4227a542509418f841b0b9906ee23c87050b8207a423081bb016d07a60dd8479065506ee219847308f2001423e800f001a441470285c103d2185422c81ba83d311e4239847d002219fc2cd81bb0b720f2a0ddc47908e6393400281ba82a301f423c8398823701f423c822680fb11e403e848d05e60544248811b3056114c0f4411b80fa114c246811a848f39fc8308035206901f603e84790e0a116422f811b85e6054423c8eeb23a200d48cc407d88f2098c03e84610e0a0bcc0a88479018341d417c8e8880fb05441798479048e046c12e86850cfa11cc060847924c6126403e955b161a11e40a882f3024d098e1b0835d0c220bcc0a8847906ce118413185bd07910d9e179815108f20014165436188f21c121aec6151c2e185423084790e0a397c23c822c85f300d482042f7845a3972179c47308f2511a174c80b07fd0ae68369057057a41220bac1ff0c2a16ec0ba82a783c6257411741cd8886073447342959c460e6a112d111222a0af488741eb83ca044a0d1cac315de2bd421c8946832b39ac73482c51cdd03de88d82b92221014607b81a3032a014423081eb14fe0e4a0f5d04307aa39f481982c3052a41520e7c005240207acaaa40f78e0a0654028846101ee0d3a0cac05108c2140c02881a308c25f240ca80730e0a0b420cac543255101463828051044a5f240ca80b3038d014611297c90b060d7402881ce844b5f242a18705044a00145a1835c848744bc75782c322390896230819588a61c1411282a70b0600142a181951c0a090c24c85010b8e176428542cb86c244ba153c583044a1c142308453000a150c12183671c0a140424c92a90b9206442019752844b11843828a7f0a8606fe24e818c824f39fc83080350989043673f82c3208903de0fe932e817f3d0c23d8e4d08fa19ecace8012815b10cc118403f8922030c382848b007e0074242818c807f002c245804726f238d4383403d8c461eb201cc2ed0b0500761e080f7007a00e4086822d015a122c37684e10d421244233860700a211bc00591bd22be173c3bb9287041a0d1467c86bf06e63f8c093803f0d9209ac41a888b05ee007405f87b705e502b624584910682014427880ad0dee06e6165856d0371043601c80f7007a0f04245918b0916014439e919280730f0401c810d206d049e245800b041a1ba447996da821b122c07b803d049a12440938f11021a1742093cf110916124407b803d049a0f0400585d10ba6452c85783b3277e07dc876918706fa0a7c0ce4039891603dc01e83c1044a00e42669044807300e424584e1014e1244233860700a2002c0568127096a08340df85cf054e0ba484692a729d10a9e1a0812d030e0b644a74127891600e4a1c800b0e0d00e6245812703961e4c01c412780a2122c2708491068213c4237824d001602b409382a70b9e0be48df91610d9243c47e983850e42336217cc42705f20e1c71090931f8614141c2805b0aca3662213c7b5005d0e1e17c829f1c421ed439c90f885f30b2c282906c8597016c2b28cf4854f122c126812700a2002c8db916b217e43d48e791c9053e0e1c4df4225891603dc01e8341078201442788491015a0cac78881a320a903de1e0848b00e60284195403d891600f405380f71e22009207bc0a70e0a002c053848b01ed00f6248848b015a02bc26384dd044a411c24583c12302122c00581f722aa06fc24880ad015e3e7c21390ef054e00f454c90b509161e743cf91ad235e46ac35f82ca807b00f4350883511160be42d0879d235646b48d793f30f6a469c39b91a8884f122c0059155076661da112c491091602b405784c70016118c112901e86e70dcc3bb422589160894263842688c7122c24880ad015e131c26e904685974fcc16544278bae1ed48d4879f0e6e46ac9f991a687830f04248848b015a0bf4005901e878338d4248848b015a0bf402391a5084e3e7c0fb8f03049a13449bc83c0884f124424580ad05fa38d48d28047001605e4a8584c30ec20f063cf91aa81cf510c07383fc85fb011c03984c1015d070e24886052ab61ed423141018206040469e419380ae1b749dd89a70e0a015c24a86dd271e122c3828057099a064c73f81c31fc9064e245984d08de12a4303870500ae133425f86dd201e001496482610892504493a85cf00020bf41e081930b4e02d46728ae512e633f21adc4272012141480942b3a1aa0a84759419ba5465d2202bc48b092209342e88a170916015c0cd973f0016070627181c083371244245824d0ba211bc7e0805105961c1435684e280af122c248819b049a174c0fb805709c61c1202bc6b300ad087e176821f0565081e103805b0aca36ca103c56d0aae2c72101c8a9158d) (ReplayFast.packedGroup 6 0x43da802f03a605f482c40898b5a4132021c507041202a438282670916005c002803103ca0f1201cc47f125900c6018848720d500c60188043069a0224176803902ae082424680b7263258fc78c80713086080205bc34d0e0a241c05b4157811203fe17682f6807310a401c40898062010c2c14031869a11bc243833502ae00c43828088806300c4237408988de121c1a740398072010e28380a90112005c382822d238500e619f800b069a021c07f835d08de083402180392656531c12f86e11c764f643df87110f2e3784bec8e4880730d3419f835d08de18040438039098e097c237800b2b4a3b7c74f870686bb0bb4243845906e90cfe1a6843308d2128423695a5067e1f0476f83bd2c7e4c641ae433fa98e0cfa1aec487016d0d36245801d09ca1214528433f816e59ec98c433585da0cb6219846c8483241c120432b85da119a18fc67f2e890be6005820c82ff05fc22a410d821a418217bc43308d1034e00280d300a104460888f9085e7100c04342d19546251c59a42c980da04aa162c43309850afe26f84c2827b005c17780f1012204f215ec53d0a8a3da2157d8032d6a02d214cc395090509ae0028037090e141c0fc84b30ce609760fe956c820b328c0828c688427014410980472a1507ee0fd8000849716fc23341bf837e091a101c0b504062b220dcc3e307a22c2a09ec5f927e10396125825d01ca092c2ab856d159e081cc52813d124d039602c820701ca152c12585570ada2aec53288772bf606e2072c0e504950976072854a8497081c02d85650496328c21c80928497016c2b280591872092c2a596951b3222a46ec424b80b61594b888dd881cb155c103856d0e4227e4493887f01ca092c58840e5840e5a54072424b8aa2081a112c33f01a9039602d855701ca2b3a07bc2d101ee0efa100c019001a120423e867f0a265bca0fdcea11f5107b61dc81ed077e39f20e6c21b043213ca0d3c443039a092a0cec59b275906567d68fb3057a3eba03ed74924c2533203bc077025101ee3d7826080230044219844500f6170c9f781a70f9101ee0ca9407009b08b482a9047057e3a02008c0110b86122c0ca9407131a05a41964011809a0654a1a807b002201f4a1889490a2e17ac10095f90eed01f62f5804d032a501ca1a820103f60df40ce847d29e21204203867b053201f20cec195286a07ec100837d00f60044a03800d1c72089428b81e900fa3a2c4288e732cbe0c3c074407d833a01f2112c47b2c7e05366398ef480f70654176845d08fa11ec71c867f0cf61a9a008c04d032a01ec00884651e5501ee9bc8e39043611fc47a401184020654a1a81fb06fa01ec0269407002219fc35c932d0a6a11f4219881f1c7100460ce84810022003471c821b08fe1854bc1807d845a053203dd407286a37cc745807b271e1a1c33d932d0902185423f8e38809b09540ca807d009a511c4ed8519090219fc996826b04ba089214ccbc11d1509762409407286a086c20c840f2792077ca72807b04023a2c12e426b890250d424585bb0832103c71493c906fe01ec1f880db04bb067417b4255832a501c1ed804d090219fc9969447000a057c03a93c9044b10cc9d64195a8de0d3a01ac195075e00d414c8fcc81ef0b4414c83b0817f005c00280f7017d07ae00b800502be05740398a8681ef089415782c5223d028e00b800512e90226243870504aa121c0f58205014603dca1a937929e2022207bc4870916005c07b834e83d7005c243848b000a07ac243801703fa53c412e4267890e005c0fe94f126f250d4102808986fa022212ac005090e005c12a836b0412122c1334255802e08241ed8005090e122c12a93af04cf1c140f54255802e08241ed80ed090e0954bf3825c84ab08242438017000a122c0f2825484c7121c382425584aa0abc1648eaa84ab3aa415f910e811308ac12a80890e0a097600d873d002e00140748eb105920afc88a911f04ba5092044c22b04aa005c002826301d2057ca2c80890225097600b800504b902261159435002e001413180e904aa099c24583db02be0dac06580f10fba0224480839a84cf005c002826301d208ac12a85eb04bb057c1b594590699095612e82550456005c002826307ae5054074426384561c1212ec017000a38d4074822b04aa505415c4255802e001412a8e35030d09561158017000a1c1407482550e7a44541579415223d09561158705002e00140749415017d08ae002848707ea0846405900683eb11d4252402d890e0aea00dc01b005a3a0c15f90568037006c824402d803600b43829049058641b2016c37908c23bca00dc01b08d61c141bb802d08c23bcc01a846123ad00b6382801b071e0e4200dc211045a07d4950822b04aa00b4a1a801a805b4a8487b8e1b239207a4a3792331fae41ec1c58171107620f495c8813037616a424885b7276e4eb4a1a8fa31e6a431ca1d802d0d3619ec13592a9068a253212ac22b25660034bf3422b845a1c148cd4211842240e2113c0170b05084623e800d255219ec23d41f5845a3b549d38eec83774aac0dd849883d3122c25592ab037719ec0fa415789aa393207bc017042102fe00b800501ee449a028c0510456005c05f415185da129a08fc3e507a6361a08dc3f513d20fca03ec2ed288d01463828017000a4494002912f058a444a00bc4790e0a))) (q (ReplayFast.packedGroup 6 0x2bac02b8013014208749158099018b098404b4057803a022401b80490d82014c0058031018a11c406d975f00ae021c36f86db0db210ccacf811d082a0f647e485f50531031602482d9012d011621993368063002c024975f05da022423884a3006e0074990812d026e0b040188997008a039c09480c505b211240448a2906410316160808905da14d40a4861306260dc4845820e808b002c01b82ed011211c4251812d0062007400987230db207140b14031806e0bb4044800b08e2128c02480a12e7249e429a82db012d002e0249435003a012401b80890e0a0454022800b0062542a024c049012d02c606291f68093051402480b11c6a02240ab82e1068213d20abc2ed0112092a0a2c01d02ae01240a2808903821acc23b84e682af1c140244145809202c623887048093022400e80490162004c29081148163012401b8089003a0104018832708e2138423a84e68097153c0a2804a8093022400e804908e2138409180b0828b0ab47c640b188e211d404484e6809742fc14f90f480930074024803100160224109818c809302240098471022a147c02580372bea10b40248089002600dc27e8261061a0c4408a851305da0a6c22987c90766075c105404b8112090a024c0891d2100760588471003a12f40a8401d81620074025804908e2126c97e814506821bac04484cb068e0fcc1fa8e8d247609820a2c0b1003a1c8c252410785da024207bc2a3219d012e36e84bf0136129200ec0b10096007436e8723099211c4083401d809603cc02480b108e2121407b807309965c0c005801d25261d4c17081078b7e130a07bc04b009202c423881c709124a4c7458ded01120a0474640db85da0eac391984080930124025c0b1097a0b12024c0b101ee012423880db0cf6124c24b941d00961c5c1738df50936183c27c8107038e002c02280ab1c125dec146833902ee43cc1cf81de820f19ec24b804b283a0224083413d84620fca083c2e7093613e430787171bea0fd41f9826f21e60e7c52980288097507423882ed094a16fc27885870096119c9b684f904e602240148359114605dc1cf83f281b702c423880db01ee012417683ab0d7612942df84f105c6184c2338089020e0e345544107816211c407b80db075611c435d80db01c61cd407440db85da036a07bc47105da1b7425f86b50756036e27b865905ce13d2024c0b108e203dc024800501e6036c53984c1032d036e0248037000a03dc058847101e605ac39186eb2f0a0d0406d4049816211c4083807309821b540718048820f03dc0588471038e570cbc2810585b20b6c25b4101837200ba07bc0b1099612f424492932f0a038e16d82d90949036e03984c101d61b52058c0db01ee1c1405892a101c6001400b803700a2095406984910b6e087cbc282e907e655c409e40f780e6011405740e381b61c1405892a12c46038c07b8089246651bc1dd81690772118415240f781621c1406d9623048d038e06d96230e0a02c40719499284a034c0b180f681c7036cb1187050162038c044824681c7036cb1187050162038ca37824681c7036c1fa836506b20fccb1187050162038c70b83df01ed038e1fa835907e64a849198b5c81b71c14950848501c60414044923328de051408380db07e604041308e8c828b16dca37808909224a84002875307e60fd4ab8821f027b07ac087c38100f20b1a082c70501c612140288105020f0074059410581621c1407181c709220bb409384688203043c220811a81ef098416540e3a542241c74880d3811217aa058d3a7286a4a84738807301a502be0588037015d034e17e84c1008e00dc05840c381863f6c15582ad1d61030e7ed84011d4d030631f81032afe4afc41485fd29f502a60808104810b0b046f58084812f022480740498112071c00584e1090a00745048ff8806307dc01840378112141c00b800502be014401b80490026071c89b813d019607e412684a705da510c9a380a90182025c94983ef020e0a52060c089002e129c17680a907da034a054c08900a2001401b8507002e057c0248013038e44dc0fc93472886535c07140498182022400b850700a202a42278005006e01240af80f3318206aa060c0890152005c069822303260bfa054c089002e034c05481cb03260fb2054c6b10112034c05483e900a2001401b8507002e057c00a84a705da09ac1808e3929264ea40d540a98112141c00b800502be01d4069805103f20fb40de802903fa0f0a044c2630112121c05484610186030424381e8818702a42308089090e029e0538e888153121c044848b009a06ec07b408983fe0222053d07505864142018c0a90062010e21980c28063010c04480a902ae05f4005870705f63a7c01880a90112002c0ab817d0e0e083410e82fb2bae010c2198751287a1ed43c8818b08be185437896ec8087010c04480a9014e055c0be800b041a1c1c17d84fd043a0284018801d090a0dcc0a281a506c606220c5c0a9011250620bec4dd20a5055e02180e4823b0984224807a816f062c55540a98152121400e8906815300c404480430152114c22f8583007e021c08e825f078a385c05b82f8823b569405440b78a262512054c089023a1c1412040898062122c2438461120e0e4c2458487120e010c01884610412081471a937b2ba206544838e35010e0ae4a1a837d0112) (q (ReplayFast.packedGroup 6 0x153409d84212275010629580e88057000c00e8471145200e4b3d843309122424296802b0032044c6f8819c803f11c40058003003a003c00f880b0082012451484891cea0cdc1308311062a0c2c21683b7076a1b84ad381cd286d01264058049010a0982024ceb51d5a14f4755404187ce0f8c5d7401f801e0e0c001801d08e2007c0208ea6803f3afc760801f1d4d00e6bc2944d05d5007e130831706220bd401c8e631d3614fc36b83e1051d003e0078261003e000c18a831108661d6a00fc00f001605a42388003003a007c75f915322b61cec39c915722b20b6c99290a30542437a00fc00f000a002c0b484710006010400f804922ca0154551813b02723ca47b582d927460e7202ac00b02d211c48b280050aca2a74552805715350126005800f04c205a400184710092019c15e830f062601543d1843306a1019e5d28baf178a015e21a8066809314f45d28baf11522f12020c26108e23b04764873b0e723b1476386af2732058a01cc06b00ca3a6c1878e62803f002c0b4847109fe017c045801f22ca00e41978f6b0306094c36286d30b521e5c8be4039801605a4722800f04c200142388003061e0c4c1ce82d701c60b6c34584772ebe015c080985111b25c6c9d29598803f003c002808b00be09840058169000611c427f84211c82007c15e830f062601543d182d701c61a2c23b93a52ebe015cc2888d90341007e58e8b35125647ac55d400f80160362001c2ed00160124007801f01665d6c00194050122078ca07401f801e11fc001800b0092007417684a3007212240528041003e20bcb18938507e6012417684a309120294020817309aa137c002875301e6001410d815d094a09141724041854e2f3201cc23f0e0a00445e68047069d003e005804902a2002c02482ed065a002c0208003001e1ed41308038801f000c130800e80730124085400f8072003c043800b2eb608bc00e81fa801f002c02480030072003c26a80f3009700141aa84f4801f034c00740418e0a137c03b403980160124176849108ce4f7401c84890006002c024801d016600141a795d1263259ec07440398922002c024832a801f0144059400380160124176800f000a02cc04880032cbe002c024800f000a3bec6248309062e000c223821b00721d04b1083ad05be1072001c00f000a002c9b3800b001e0014059804b09aa137c001806f00823c4c07187a080df012c0058049001e001405984d50a660b6c02984df00065d6c13a92ef05061c8c16f87a106fa0a4c1a183068097002c0078049009638d403785330e46045c36f811c80df0bb4170824a8097007400780030016001402480b302463c4c082804a8007002c024806f05da128c005800f000a01c400180b30092041a038c0050eaa2372001c00b001e0014bad822f00de01c400e8003062a3efc3da811a800700140248087016613fc04a8e3501c60fcc1fa800308820d1403e807b273e037204ac049000a02cc0918f13023901c6005804908de01be0058049001e001405984d50062014e309958f09e100c61fa923b07e5003e029800f008e0074005803100de02bc051809500e261d43a94095808e08fc02880af0146203c55f921301e20ccc1419435019101de005804902a101be0058049001e13540a8405784fe5d7a029c00f008e002c0598f131df611d428e8322801f015c029801d0016012401882ed001e16fc29980410e025c0c78983230aaa01bc04a87b5094101be1f9816904d9003e02b8053003a002c01882f5001e01dc050806d01621b54223875307e60e0c055840d06d20c8427f8fdb00de5d24441883901320a8c86c87e90f6a1e6486d40998132447a055c01d001600c40078057014201b436a8753279a4bbc06440a180160074018800f00ee015c19980a107e60cdc05f80ab25de2f9205fc00b0092014c00e8031001e02841f9832300ee0bb42aa8d150f6a1ef425040a1801e0c8c00e800b00621d4c35d851c80ef0fd4145400f80a600740058049006213842448057010e003c03b800b00a60074024803109c2015c03883f509121b54a27800280ef01c49e686d500ee0df44ab86b7317625bcbd44077a73e0fcc1d181fa801f002c024805700e25c0c27a860b1e26003c9e686d5003a00c403b87dd0632028405f83f305260a7205fc37d2caa1bc2050c00b0875015e0058057003a00c40b483f329e9015e005804900a638140708e09003a00c4220833d00ae0b940c340578016007401880572605026620590d280df03dc88a405780a6007400580490062138401682ed00de4e7c219846d0f6a015a037c053003a002c024803109c201bc244870100060384704833d0882381405282ed09fe058c18d841d0866147404c851b02ea04cc7d48001201a402c03486d3030614fc79f40998d861504a27406f803a002c024803100de058c18e815c80df0aec9cf80570f6a06d202bc3e701bd014e00580b3003a02fc018c0491c6a00c2024c01708e202ca018c0310a3a01241918a130dbe110419240498e0213d430582bf0e0900c635785bf0a661c04018807106461c1403786af09e216fc26f84ed013e070c3da8fc9010d00c602080ab015e137c26d400b803a0bb404480370092002c23884a3006213840e086b5043a02c47d280c501c614b419140318112002c2388049003a014cbaf842d0062) (ReplayFast.packedGroup 6 0x137c00b8033063a042a01bc0050022006473a84df20220024ae89009002e403441d883f250622547b2953d006100d6002900b0022006473a80a5013e092400b900d00660bd401380091c0a006c01b946b03be07747bd838308820cf41728fdb007600d4247845d2ba2137c0ba90092022073c90086cb09fe057497a810b1106390c41c8ff326060a22019c011000a00cc01c84df201d00e600b8005001200cc08580110036005c9cd84330a86130c07995d1009500ce00c80051ce900be34380030a85009e00b80110912124427584fb0012006c01b8005005e00cc0af802703aa0642019c0090022005c244824d0066122435784cd27323b32019c011005e002427d8543273600ca017c009002e004427d9473006e152c244849109d600e4013814b00821a6422886bb00fe00bc0e44041802200242448039004e13ec2a1809f002e029411b81d122660b0422487ea8073005c008809109f600dc2a584e90912001450f87b50082064479180392f320fca020c011002e122401b849109d601fc06b401980120064002801701021abc0b0920129ae4f8c07587268033001400b808102c2002400c94d7038d006600280170102057c00d8161017a0024a6b801902620044244811302ca4a640b14027800a005c0af8161017a006c7c580150022009c27d81db29ae05540e384513119009e00b800502be006c03a8011006e009c014956c807305549cf8a1e806b00148074009800a403c00b80050012061a018cefd02863cfa004c00500620024809800500c1002600884df0062134c002801702be058405e801b001251341ad4033802e0014085402f802e00145fb81552605006e01780330036004427d8353006212c4c5388e909fe00140998ff3201601ac210901527b259ec3da841f0ee64c6a019c011002e001405280ed02c100be01a802f08ba0922017d385007200dcc538011002e3bd408c8033014a05a41f9849f06a625b42708483029659ec0174033800a005c0b08033162a0d4a01cc011002e241400d9571014a097201ac017094600441158035247a00d4216833908fe086c307844b018d00d600b8011012200dc0028035024a4e1477a814d03c204644ae8a3d074e1e34704867d0ee65ccc0b04035802e004404884a3314e11fc10d8037024a4e14c0d932d11320782019c0170382004414681fd035500c600b8005201900ae2d686d305e100a635c84e680231c140158051002e00449c28037005207ac03983bd28b202bc0b18e0c8053005c014834e8057005c0148051002200d401b82bb03da034c089800502c2057c05e82e907e655c408740298e0a005c0fe94f1002e113200fc70503dd00762198ede80270194009401980da056a009c53f0305003e023881c801b124424484ec801726145d44009863a56d2003c08902a1000e0018009003a0034238801303821acc005843314521bfc003868502790036382801d0016000c004800d0026045428f8521022a004c25780512bea10b4007808f056d003e06b805114460a5c7d0400d80120144001801d001a1c1408a851f0a4212bc0078261049e08d2007c003001200743828242801b000c004801d06510026004847100061184006801d014d0026007800d00060024bfe800f0012002c00383f309120064043801d0746500c0fd401b88fe069a00cc0050006538a007c00d00060074026400d80361c1423893a500123814005800707e600640018445008a1abc00f8901001e0dbc7ed82b30e72003200fc3a50001006e382800b000e0fcc23893a5001238143bf8433088a1f24007836e80334e9438280e32186006438b801b05b2136200dc717274a1c142528e0505a6002c13d8006803300646fa8003003a13fc00f802b0052448486a801b2272017c23893a50d6a14b48948533222e45041b680330842450c35494508057000cbc280070e0900a616a800b04f5007e00c8df500060074376829705525e1400f847121a24354baf873b21e600a486b401980063acc35d82e7003212bca1a84d30e463ac43b984d704a21b843cc8eb880531eec5e54019803a000c7558019003f044c238818080333a6403584ff0e0a00642388eb51d5a59142104019822e14b475990d50d6a0a847ed400f801600c4003400d83663f6a004c00b000e0fcc1fa833708e2098422080090a1a000c17686131bea1c5c6f5853505b238aa003c00308e2003c00382610012003400f8def0031007e17693a5094d0066745923b2ebd0036007800704c20024005801f000a000c00e84710382014c07184890f46021c91d8235101601740458565178a2d3c12c8b96801311042388311061e0a4c14893b915d61c8c1d581f508ea03e402982dd0051001e00f800f08e2000c00e8009000e003414982911c0a0064015400788e2000c00e84ff00721b941488e05005600e43ee8a292186134c7ed8e610556440c88090ff0336001a015c1132896030a00cd0c3013629747ed82ab2ea2440a006c4412f0a0bac75b83210d6a1b6ca3c4009803e003c23880030016007427f802b001a5e1417586b50dfe1a1400c833700110066175978510165de4134910100be0152006c00f001601049c992cb00320034024821080ab440488184212215012619b973f2df210bc0cf40418056007c001801d08e213fc08980411a0a017c06f877d0562)))) (q (q (ReplayFast.packedGroup 6 0x338c37b94b90ed236ea014c031047201440148035011e021c6c381ad050a2094414882723f223f440a886301363bdc0bc81f0813702cc6d987212a5e189c3a387ad07f25c72047c031006a014411c97df128621d48f891eb01520a146cc402980a200a48f8887512c601440148829100a08e404391eb0166026c6714051887210fc69540298472002caf08081146e1ca48f5802904760144244822d2de901460d4879305de02ec028955b011e0faa014c087005202a205dc705044e02ea052c705012708b4052905480ff005c2a58025ae2236d2004c009004a152c03f83e508720e5cbed8dd880ff00240388db2804b0024012843900fe024a012c00900e2005a004c025058a022405e80250912020400488691b7500960238089017e029401240bf811202f65d783dd178902ee05280fc80e7108c8fa406ba4b201aa014c42500e5004e0148012804f009c009401b8036004a05cd2090025001600282c8816f030400940a98152004a007c005001d02ce00280e48163001409540af82da004a055c005028d029e0028758814b0b34009408d811a004a04ec4330139028e219861a814300145df409f800a0cc204dce97002502664258012812b157c009408f886629aa045c0050ea9021e1af8012810b0014bd04083800a499a040c005010d01feb5e801280fb0014afa407ba422004a03bca4b002501d6002932080e7529c0094071aeca004a037d25d002501b6002972a80d7149c0094069abfe004a033cf6f00250196066801280c7033c0094061827e004a02fc10300250176068801280b704d400940578106004a02ac13b0025014e2b2801280931a0c13040458866022409182790a0100de2198ef50896053422b8a3c804b004c002808d01663a24010ce7d08c239fa009c0050042004c58e802506ae01142a580530092016455a8037163d014e002801300b600843138721113e246c50d8a6d0196101455a4049800a0084564821700262c74012835700b6189c1824045800a008458e802506ae18f4009805b09de035455a8215085638f458f4025800a004c02d80210c4e2c742778207004a2ad45368911123622c400282150026016c2778021163e06142cf8a9d10aa61343208ac8804b0014009805b0042189c3908b1d163e1da43d68923114a286c06584048043001400980210a960f940bf805a8043009421a8020804b0094010c00500425a54589876914222b6a012c005079e004c02d8397000a0084b4a84fd0026016c55984350e420092010c00509fa00840028013016e016a010c0050026016c31498a5124e21fcb4f855125b60084022924115b101160028ac080430014010814f15ad0096002801300b6189c1e7887c8043001456d401380421c140098024804310cc2618013800a01148f5801301120084552876914222a52009c0050112004a010c005008a10948f58021157a04245564021800a10cc21680450042086c044971115ca000cb4f867f0d0e1a3419d88770896536ca58889907e500ee244802f845a1c14167805520e900860028045004200ec01780b504065c444428aab2bd62b12017c03b008a00840028439042e0f940448425128e600cbef808710ea21e424491f104ae1f8c11682d12d221ea40178b13265257ac55e403b800a01140448a93087258dc5524021800a022401d8a931546008454b403b800a02241f2803b045a012421c81a311020b42024c005159e2b0c39782cf04c900ee002848906ae068c21b803a808b00140228049163a014c1678705045a4b84830805588c24152029c4fb0091014624481d92d610136219822d0e0a0dec0b74049800a0d5c0268089153a2c7c01b8048809b00142198add00062c7418f86870dee0d5c176804b08e250642358b1f0b1a1da43118e5b1cb247342d192eb025e22f2025c49902dd0116002804b06ae2c2c3c38045153a06c458f802b87a600aa025c4fb000a01140b38005045a2c7c4cc8049a3d62ad2023c22d1b110116219800505da0114564844b006661348ff847106ae59a438282b5163901160028b0b087a01142388b1d09fa08b455a8b1f0ed2487c48d892123e21f8c1c4886c808b00141128ab516162c7c3b4948f12421f8cc1b8adc8083003400f403b87ca0aba01cc127038d00de2158140806b047c3fd40338112128a018c00509f900be90480ba805b035c031877714723e12015c0b907ee5202014c8ab11f2009e0b68be8803715b439094bd0dee23e4aff91f107ee58b42128c268033000c6714017800a016c13e8c250c5610ac6da948f124a479c11480cb2f22357ca8981790112338437b9061085a10cc04486b1050e4cdc2d3841101dd004e06b812080230bbc478400b800a04b2004c63f035e0614312845b07ee002c40c879b02a5001601380190022005c0028e75013e00242668f5b0215002600880050012402c01a8fa900d2004c80886af27320004015889701364e4c420801a802700140098011003239d4052801700121bb401484e0803700bc0b88ff28027001480580351f5201a400c8e75002e403401380090036004401695d109be40248088013070606c408894130a7e00c2009c005201600dc00880191cea137c80886cb049200d47d48069002e403401982f5001204cc1478ff300723cfc009810b09fe1ed42ec92ec8073001400880191cea) (q (ReplayFast.packedGroup 5 0x4c4a006cce5063e000a004c7050031001600480530022079c02f8239001a001400a800900a600440f3805f047202340108066802b11c427d8f450102029cc4f4013844e0292002c005002200a4009807e801b0014008802900265c446da800900a600440f3805f0c8208e400a823d1f7220a44028061011a11c400680a71ee5005600881af00820202008c0050012017c32080730026005401180110026005400b822d05da02240048239094e006c0058449008e1c1401f8277007212ec086401b8012017cb7a40158012004402f8239002a08b405284610036002cb7a401b845a08e4004805f0892011c38282771e9206fc25d80a10219005600880050012088411c854b00a611c427d802d1c260254040923b006a013a008c00900a600442a5905f08e2007a008c0130022005a009c0050012017403d806f10060fdc0354011811203fa002c015004e08b40048053000a017c0088bfb087e1cbc3a288f911f621348fc830307f652446144011802a0044002802f0036152c0098016803700540088005169200bc0138449002a08b40048005011203fc01d80470146165400d4047809a020201dc0890e0a472a017c0270e0a0054116800900220014394816316920224017801b97d2005400d8003002d00be343878b00960202013c009017200440028b49004e005c5f4801b800a006a013c0050022010c5a440238086005a008c0290012004400286410076011c27d8c2500261ca451b8c1925be20a400ec8fd004d004604081e7001206bc0088053009d004600481af00be079c11c8fb9014e3d4a002c031000a0bcc00881af004600bc00e804f8012017c11c8051014e019a017c0530011008e00282f3001200440d780310472077c7dc805300a1004617980310012017c3208023006a08f44138011009e4994c64402385e60024222802301a60132011c0310a96005423880f501f6008c01740679e8e11847a240519f6211847d7404f802a096c5cf4035801206bc0db80b9173d00be00887690012014c02f823900162e047b8806727b21dca00ac0b90011004600480b917610016018827100120bbc0028091005e129a002c00900be00147a984611e8d00161198031001208e403a808b002202c4002807900760054018818f0bae1e4c1f9402181420082014c00900be190449c40138012017c32080133185007600492e1095a0074179877f0e5202da00cc22d20ea08b48308461012500260048019184e10e41d04019806202f42188031043200a416080f5046a112401a9641003210e4c018943010209dc02784392d6a376200cc219058210c411a9641003202cc6d986270e42) (ReplayFast.packedGroup 4 0x141a5800d800a004405a8015000a003400880b519220f343b4803d124623f40578c52801b001400880b5001a006c8f5801717ad006e0028011001a0f9450c4011803600441f2800d00b2115443c881508964e0c0d4809917e1006e008801587ca005a008c015002213ec004401180b200346148081002223246058019888638b4216821b2476020c04e4015801a016400a83e5002e05fc61d4017ae5a577200ac00d00b230a461287690e4200f400e8922802300346148c190f0e06c4015400d8022014c00683e508aa21ec422887723f249644958423044218acbae94770f6635dc06580550e2e1cf421683a9138601f2008c005001200341f2845510f21f8c008877f0f4e1bdc00a84710de61bbca55892b016a205443b91f924b221d4211862b28ee1f643d987190ebe032c032806302f64e1438b8737094a0ff40d4847703e6127c02b805b01025c6453a84ce8023001400683e508aa21ec47e892b016a588439487450dee1d0c38b938d0896002443c881510ee496400881a903e6005423894770196016c1fe8067201a0c5c0364015801a0f9422a887724b201dc11081988023001400683e512564e1405a400d80e200940089711001900460029711016a112c10d975d1ac6079c67283e7000619fc343868d29b61cd40568ce507e6))) (q (ReplayFast.packedGroup 3 0x2940a8848908964e1477a812500161ddc25c905a8017000c17680330032078413f8084800f000c00682ed006647ac5a78005001a2ebc5e288a924d258dc5d28b97086e48ec5c340058436000e00680050006001c0048b5e800f0034002800316be00c40554003801a000c0188270800700140088425000627c40344003800a00445ed8349001a0014005844900222f740298b410112001c238822d008e1d143948163179e1e2c0014007801a001400880071681002e006800500222f740298b410112002c5e8809f002a05642388f6c802b00141a44011800a02d4a47892710fe0014038872b0022002602180088023) (q (ReplayFast.packedGroup 2 0x3bd4000877f0a12403c18b8260800300040038013001a58fc9cc8003000a002400393850022003c1a98037008a0122008c0970011003e0068003271a5cf4bc5962a801b0024b4a800280170224004c007001a152a003c0090006001c23889ef003e1c141e28461001e0432003c003001a0bb4019800700a6) (ReplayFast.packedGroup 0 0x4001984d00110006001800b0896)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37511 : (runProg 6 (evenMask 217) (s37511,get4 s37511 0) p37511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h56 h60 h62 h64 h80 h84 h86 h96 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s37511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3392,(R (R Z7419 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z601,Z4422,Z601,Z601⟩,⟨(R u29 Z1474 29),(R Z5107 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z141,Z3620,(R (R (R Z7485 u16 16) u64 64) u80 80),Z141⟩,⟨Z953,(R Z4631 u103 103),Z953,Z953⟩,⟨(R Z1762 u106 106),Z5242,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2509 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z308,Z3831,(R Z7634 u24 24),Z308⟩,⟨(R Z1171 u24 24),Z4829,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1925,(R (R Z5392 u84 84) u103 103),Z1925,Z1925⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6938 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z470,Z4123,(R Z7734 u44 44),Z470⟩,⟨Z1359,(R Z4968 u96 96),Z1359,Z1359⟩,⟨(R (R Z2077 u103 103) u120 120),Z5638,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u60 Z3002 60),(R (R Z7196 u16 16) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,(R (R Z7436 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z671,Z4473,Z671,Z671⟩,⟨(R u29 Z1501 29),Z5132,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z176,Z3672,(R (R Z7511 u24 24) u64 64),Z176⟩,⟨Z992,Z4742,Z992,Z992⟩,⟨(R Z1817 u103 103),Z5272,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2525 49),Z6812,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z334,Z3876,(R Z7655 u24 24),Z334⟩,⟨Z1196,(R Z4853 u96 96),Z1196,Z1196⟩,⟨Z1963,(R Z5525 u106 106),Z1963,Z1963⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6971 u24 24),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z508 u106 106),Z4156,Z7770,(R Z508 u106 106)⟩,⟨Z1393,Z4992,Z1393,Z1393⟩,⟨Z2156,(R Z5681 u103 103),Z2156,Z2156⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7272 u44 44),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨(R Z748 u16 16),(R (R Z4524 u96 96) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5165 u103 103) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2397 45),Z6502,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3710,(R Z7548 u44 44),(R u65 Z227 65)⟩,⟨(R u93 (R u86 Z1070 86) 93),(R Z4768 u84 84),(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1848,(R Z5334 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2558 113),Z6831,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4009,(R Z7678 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1299 93),Z4904,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1986,Z5553,Z1986,Z1986⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7072 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z543,(R Z4209 u96 96),Z7805,Z543⟩,⟨Z1413,Z5023,Z1413,Z1413⟩,⟨Z2223,(R (R Z5732 u96 96) u106 106),Z2223,Z2223⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7311,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,(R (R (R Z7468 u16 16) u44 44) u80 80),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5222,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2472,(R Z6736 u24 24),Z2472,Z2472⟩⟩,⟨⟨Z277,Z3759,Z7580,Z277⟩,⟨(R u86 Z1137 86),(R Z4790 u84 84),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1865,(R (R Z5364 u84 84) u96 96),Z1865,Z1865⟩,⟨(R u113 Z2612 113),(R Z6856 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4070,Z7706,(R Z405 u80 80)⟩,⟨Z1342,Z4927,Z1342,Z1342⟩,⟨(R u56 Z2038 56),(R (R Z5600 u96 96) u103 103),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u60 Z2949 60),Z7089,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z562,(R (R Z4269 u84 84) u96 96),Z562,Z562⟩,⟨Z1430,Z5067,Z1430,Z1430⟩,⟨Z2277,(R Z5797 u106 106),Z2277,Z2277⟩,⟨Z3331,(R (R Z7402 u16 16) u80 80),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R (R (R Z7424 u16 16) u24 24) u80 80),(R u1 Z12 1)⟩,⟨Z611,(R Z4428 u96 96),Z611,Z611⟩,⟨(R u93 Z1484 93),Z5115,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z153,Z3637,(R Z7489 u24 24),Z153⟩,⟨Z958,(R Z4654 u106 106),Z958,Z958⟩,⟨Z1782,(R Z5251 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2513 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z315,Z3855,(R Z7638 u24 24),Z315⟩,⟨Z1177,Z4833,Z1177,Z1177⟩,⟨Z1940,Z5509,Z1940,Z1940⟩,⟨(R u49 Z2682 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z476,Z4138,(R Z7740 u64 64),Z476⟩,⟨Z1370,(R Z4972 u106 106),Z1370,Z1370⟩,⟨(R Z2082 u120 120),(R (R Z5656 u96 96) u106 106),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3025 u63 63),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,(R (R Z7440 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z695 u16 16),(R Z4486 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5141 u96 96) u106 106),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2338 45),Z6350,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z185,Z3679,Z7517,Z185⟩,⟨Z999,Z4746,Z999,Z999⟩,⟨Z1822,Z5280,Z1822,Z1822⟩,⟨(R u49 Z2530 49),(R Z6819 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3881,(R Z7662 u24 24),(R Z348 u103 103)⟩,⟨Z1200,(R Z4861 u106 106),Z1200,Z1200⟩,⟨Z1968,(R Z5533 u96 96),Z1968,Z1968⟩,⟨Z2787,Z6988,Z2787,Z2787⟩⟩,⟨⟨Z512,(R Z4163 u106 106),(R Z7778 u44 44),Z512⟩,⟨Z1400,Z4997,Z1400,Z1400⟩,⟨Z2189,(R Z5708 u96 96),Z2189,Z2189⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R (R Z7295 u16 16) u24 24) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,(R (R Z7456 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z772 u80 80),(R Z4533 u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5173 u106 106),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6534,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z244,Z3719,Z7554,Z244⟩,⟨(R u93 Z1083 93),(R Z4773 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,(R Z5342 u84 84),Z1852,Z1852⟩,⟨(R u49 Z2577 49),Z6835,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z385,(R Z4019 u103 103),(R (R Z7686 u24 24) u64 64),Z385⟩,⟨Z1321,(R Z4910 u96 96),Z1321,Z1321⟩,⟨Z1999,(R Z5561 u103 103),Z1999,Z1999⟩,⟨(R u49 Z2895 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z547,Z4216,(R Z7818 u44 44),Z547⟩,⟨(R u60 Z1417 60),(R Z5031 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2230,(R Z5754 u106 106),Z2230,Z2230⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7336 u24 24) u44 44),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3579,(R (R (R Z7472 u16 16) u44 44) u80 80),(R u1 Z103 1)⟩,⟨(R Z906 u22 22),(R Z4596 u106 106),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5226,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2482,Z6769,Z2482,Z2482⟩⟩,⟨⟨Z284,Z3763,Z7584,Z284⟩,⟨(R u86 Z1142 86),(R Z4794 u84 84),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1869,(R (R Z5368 u84 84) u96 96),Z1869,Z1869⟩,⟨(R u113 Z2616 113),(R Z6864 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4079 u96 96),(R Z7711 u64 64),(R u1 Z415 1)⟩,⟨Z1346,Z4931,Z1346,Z1346⟩,⟨(R u56 Z2044 56),Z5608,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7120,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z567,(R Z4296 u84 84),Z567,Z567⟩,⟨Z1442,(R (R Z5077 u84 84) u96 96),Z1442,Z1442⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5823 u103 103),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3339,(R (R Z7406 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R (R (R Z7428 u16 16) u24 24) u80 80),(R u65 Z21 65)⟩,⟨(R Z616 u80 80),(R Z4443 u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5119 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),(R (R Z6317 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z162,Z3644,(R Z7494 u44 44),Z162⟩,⟨Z979,Z4733,Z979,Z979⟩,⟨Z1789,(R Z5259 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2517 113),(R Z6799 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z321,Z3861,(R Z7644 u24 24),Z321⟩,⟨Z1181,(R Z4841 u103 103),Z1181,Z1181⟩,⟨Z1948,(R Z5513 u103 103),Z1948,Z1948⟩,⟨(R u113 Z2720 113),Z6949,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z486,Z4143,(R Z7748 u44 44),Z486⟩,⟨Z1383,(R Z4980 u96 96),Z1383,Z1383⟩,⟨(R u45 Z2090 45),(R Z5664 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u127 Z3043 127),Z7209,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R (R Z7444 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z719 u80 80),(R Z4514 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 (R u86 Z1534 86) 93),(R Z5149 u103 103),(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u109 Z2364 109),Z6378,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3684,(R Z7524 u44 44),(R Z191 u84 84)⟩,⟨Z1009,Z4755,Z1009,Z1009⟩,⟨Z1830,(R Z5292 u106 106),Z1830,Z1830⟩,⟨(R u113 Z2550 113),(R Z6823 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3983,(R (R Z7668 u24 24) u44 44),(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),Z4870,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,(R Z5537 u96 96),Z1972,Z1972⟩,⟨(R u127 Z2828 127),(R Z7017 u44 44),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z522,Z4170,Z7782,Z522⟩,⟨Z1404,(R (R Z5005 u96 96) u106 106),Z1404,Z1404⟩,⟨(R Z2211 u44 44),(R Z5712 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R (R Z7300 u16 16) u44 44) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨Z830,Z4556,Z830,Z830⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5196 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6578,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z262,Z3733,(R Z7570 u24 24),Z262⟩,⟨(R u86 Z1125 86),(R Z4777 u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1857,(R Z5346 u84 84),Z1857,Z1857⟩,⟨(R u49 Z2588 49),(R Z6841 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z392,Z4025,Z7694,Z392⟩,⟨Z1328,(R Z4914 u106 106),Z1328,Z1328⟩,⟨Z2003,(R Z5587 u96 96),Z2003,Z2003⟩,⟨(R u113 Z2921 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,(R Z4226 u106 106),(R (R Z7822 u44 44) u64 64),Z554⟩,⟨(R u60 Z1422 60),Z5059,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2236,(R Z5762 u103 103),Z2236,Z2236⟩,⟨Z3319,Z7356,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R (R Z7476 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u86 Z927 86),Z4603,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1736,Z5230,Z1736,Z1736⟩,⟨(R Z2486 u80 80),(R (R Z6779 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z288,Z3771,Z7606,Z288⟩,⟨(R u86 Z1146 86),Z4816,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R u45 Z1885 45),(R Z5376 u84 84),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u60 Z2637 60),(R Z6873 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4091 u103 103),(R (R Z7717 u44 44) u64 64),(R u65 Z441 65)⟩,⟨Z1350,(R Z4940 u84 84),Z1350,Z1350⟩,⟨Z2048,(R Z5617 u103 103),Z2048,Z2048⟩,⟨(R u62 Z2965 62),Z7149,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4379 u96 96),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5081 u84 84) u106 106),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2298 45),(R Z5982 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R (R (R Z7432 u16 16) u24 24) u80 80),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4451,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5127 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z166,Z3652,(R Z7500 u64 64),Z166⟩,⟨(R Z985 u84 84),Z4738,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1812 u103 103),(R Z5263 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2521 113),(R Z6806 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z328,Z3868,(R (R Z7651 u24 24) u64 64),Z328⟩,⟨Z1186,(R Z4849 u96 96),Z1186,Z1186⟩,⟨Z1957,(R Z5521 u96 96),Z1957,Z1957⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6954,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z497,(R Z4147 u96 96),(R (R Z7753 u44 44) u64 64),Z497⟩,⟨Z1388,(R Z4984 u106 106),Z1388,Z1388⟩,⟨(R u109 Z2128 109),(R Z5672 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3054 60),Z7245,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R (R Z7448 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z724,(R Z4519 u96 96),Z724,Z724⟩,⟨(R u29 Z1556 29),(R Z5157 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),(R Z6450 u24 24),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3691,Z7535,(R u1 Z195 1)⟩,⟨Z1042,Z4759,Z1042,Z1042⟩,⟨(R Z1839 u44 44),(R (R Z5329 u84 84) u96 96),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2554 113),(R Z6827 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z360,Z4002,(R Z7673 u24 24),Z360⟩,⟨(R u93 Z1286 93),(R Z4878 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z5545,Z1976,Z1976⟩,⟨(R u56 Z2843 56),(R (R Z7053 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z536,Z4202,(R Z7798 u44 44),Z536⟩,⟨Z1409,(R Z5014 u106 106),Z1409,Z1409⟩,⟨Z2218,(R Z5720 u96 96),Z2218,Z2218⟩,⟨(R u127 Z3245 127),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R (R Z7464 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4560 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1659,(R (R Z5200 u84 84) u103 103),Z1659,Z1659⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6629 u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z270 u22 22),Z3739,(R Z7575 u24 24),(R Z270 u22 22)⟩,⟨(R u86 Z1133 86),(R Z4786 u84 84),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1861,(R Z5354 u84 84),Z1861,Z1861⟩,⟨(R u113 Z2602 113),Z6848,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4050,Z7700,(R Z401 u80 80)⟩,⟨Z1335,Z4923,Z1335,Z1335⟩,⟨Z2034,Z5592,Z2034,Z2034⟩,⟨(R u113 Z2934 113),Z7084,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z558,Z4236,Z558,Z558⟩,⟨(R u60 Z1426 60),Z5063,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2240,(R (R Z5789 u103 103) u106 106),Z2240,Z2240⟩,⟨Z3323,(R (R Z7398 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R (R Z7480 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z942,(R (R Z4624 u103 103) u106 106),Z942,Z942⟩,⟨Z1757,Z5238,Z1757,Z1757⟩,⟨(R u49 Z2505 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u86 Z292 86),Z3826,Z7619,(R u86 Z292 86)⟩,⟨Z1165,Z4821,Z1165,Z1165⟩,⟨(R u109 Z1906 109),(R Z5384 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2647 56),Z6918,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z459,Z4099,(R Z7722 u64 64),Z459⟩,⟨Z1355,(R Z4946 u84 84),Z1355,Z1355⟩,⟨Z2067,(R Z5626 u103 103),Z2067,Z2067⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7188 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z594,(R Z4394 u106 106),Z594,Z594⟩,⟨(R u29 Z1469 29),Z5103,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3375,(R (R Z7414 u16 16) u80 80),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3393,(R (R Z7421 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z605,(R Z4425 u96 96),Z605,Z605⟩,⟨(R u29 Z1475 29),(R Z5108 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2314 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z146,Z3632,(R (R Z7486 u16 16) u80 80),Z146⟩,⟨Z954,(R Z4632 u103 103),Z954,Z954⟩,⟨(R Z1763 u106 106),(R Z5247 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2510 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z309,Z3832,(R Z7635 u24 24),Z309⟩,⟨(R Z1172 u24 24),(R Z4830 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1930,(R (R Z5397 u84 84) u106 106),Z1930,Z1930⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R (R Z6939 u16 16) u44 44) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z471,Z4124,Z7735,Z471⟩,⟨Z1360,Z4969,Z1360,Z1360⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5653 u96 96),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u60 Z3003 60),(R (R Z7197 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,(R (R (R Z7437 u16 16) u44 44) u80 80),(R u65 Z30 65)⟩,⟨Z688,Z4475,Z688,Z688⟩,⟨(R u29 Z1503 29),(R Z5138 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6342 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z178,Z3674,Z7513,Z178⟩,⟨Z993,(R Z4743 u103 103),Z993,Z993⟩,⟨Z1818,(R Z5277 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z6815,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z340,Z3877,(R (R Z7659 u24 24) u64 64),Z340⟩,⟨Z1197,(R Z4854 u96 96),Z1197,Z1197⟩,⟨Z1964,Z5526,Z1964,Z1964⟩,⟨(R u86 Z2770 86),(R Z6974 u24 24),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4159 u103 103),Z7771,(R Z509 u106 106)⟩,⟨Z1394,Z4993,Z1394,Z1394⟩,⟨(R Z2157 u44 44),(R Z5682 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7278,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3510,(R (R Z7453 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z750,(R (R Z4527 u96 96) u106 106),Z750,Z750⟩,⟨(R u93 Z1591 93),(R Z5166 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z6510,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3715,(R Z7550 u44 44),(R u65 Z232 65)⟩,⟨(R u93 (R u86 Z1076 86) 93),Z4770,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1849,(R Z5335 u84 84),Z1849,Z1849⟩,⟨Z2574,(R Z6832 u44 44),Z2574,Z2574⟩⟩,⟨⟨Z380,Z4014,(R Z7679 u24 24),Z380⟩,⟨Z1304,Z4907,Z1304,Z1304⟩,⟨Z1987,Z5554,Z1987,Z1987⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7073 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z544,(R Z4210 u96 96),(R Z7807 u64 64),Z544⟩,⟨Z1414,Z5024,Z1414,Z1414⟩,⟨Z2224,(R (R Z5733 u96 96) u106 106),Z2224,Z2224⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7314,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R (R (R Z7469 u16 16) u44 44) u80 80),(R u1 Z100 1)⟩,⟨Z883,(R Z4591 u103 103),Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5223,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2473,Z6737,Z2473,Z2473⟩⟩,⟨⟨(R u86 Z281 86),Z3760,(R Z7581 u44 44),(R u86 Z281 86)⟩,⟨(R u86 Z1138 86),(R (R Z4791 u84 84) u103 103),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1866,(R (R (R Z5365 u84 84) u96 96) u103 103),Z1866,Z1866⟩,⟨(R u113 Z2613 113),Z6857,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z406,Z4074,Z7707,Z406⟩,⟨Z1343,Z4928,Z1343,Z1343⟩,⟨Z2039,(R (R Z5601 u96 96) u106 106),Z2039,Z2039⟩,⟨(R u62 Z2952 62),Z7091,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z563,(R (R Z4270 u84 84) u96 96),Z563,Z563⟩,⟨(R u60 Z1431 60),Z5068,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2286,Z5802,Z2286,Z2286⟩,⟨Z3333,(R (R Z7403 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R (R (R Z7425 u16 16) u24 24) u80 80),(R u1 Z18 1)⟩,⟨(R Z613 u80 80),Z4429,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5116 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z158,Z3639,Z7490,Z158⟩,⟨Z959,(R Z4655 u106 106),Z959,Z959⟩,⟨Z1783,Z5252,Z1783,Z1783⟩,⟨(R u113 Z2514 113),Z6793,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z317,Z3858,(R Z7639 u24 24),Z317⟩,⟨Z1178,(R Z4838 u96 96),Z1178,Z1178⟩,⟨Z1943,(R Z5510 u96 96),Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z478,Z4139,(R Z7741 u44 44),Z478⟩,⟨Z1380,Z4973,Z1380,Z1380⟩,⟨Z2083,(R Z5657 u96 96),Z2083,Z2083⟩,⟨(R u127 Z3037 127),Z7205,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨Z35,Z3465,(R (R Z7441 u16 16) u80 80),Z35⟩,⟨Z696,(R Z4487 u106 106),Z696,Z696⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5142 u96 96),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6358,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R Z188 u84 84),Z3680,Z7518,(R Z188 u84 84)⟩,⟨Z1003,Z4751,Z1003,Z1003⟩,⟨Z1824,(R (R Z5285 u103 103) u106 106),Z1824,Z1824⟩,⟨(R u49 Z2531 49),(R Z6820 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3903,(R Z7663 u24 24),(R Z349 u103 103)⟩,⟨(R u86 Z1230 86),Z4863,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨Z1969,(R (R Z5534 u96 96) u103 103),Z1969,Z1969⟩,⟨(R u56 Z2793 56),(R Z6994 u44 44),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z515,(R Z4164 u106 106),(R Z7779 u44 44),Z515⟩,⟨Z1401,(R Z5002 u96 96),Z1401,Z1401⟩,⟨Z2204,(R (R Z5709 u96 96) u103 103),Z2204,Z2204⟩,⟨(R u62 Z3175 62),(R (R Z7296 u16 16) u80 80),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R (R Z7457 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z773 u80 80),(R Z4534 u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5178,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2421 109),Z6538,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z247,Z3721,(R Z7556 u64 64),Z247⟩,⟨(R u93 Z1088 93),Z4774,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1853,(R Z5343 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2578 49),(R Z6838 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z386,(R Z4020 u103 103),Z7688,Z386⟩,⟨Z1322,Z4911,Z1322,Z1322⟩,⟨Z2000,(R Z5566 u106 106),Z2000,Z2000⟩,⟨(R u49 Z2901 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z548,Z4218,(R Z7819 u44 44),Z548⟩,⟨Z1418,(R Z5036 u106 106),Z1418,Z1418⟩,⟨Z2231,Z5755,Z2231,Z2231⟩,⟨(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R Z7346 u44 44),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u1 Z104 1)⟩,⟨Z907,Z4597,Z907,Z907⟩,⟨Z1712,(R Z5227 u103 103),Z1712,Z1712⟩,⟨(R Z2483 u80 80),Z6771,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u86 Z285 86),Z3764,(R Z7587 u64 64),(R u86 Z285 86)⟩,⟨(R u86 Z1143 86),Z4813,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1870,(R Z5373 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2617 113),(R (R Z6868 u44 44) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4084,(R Z7712 u44 44),(R u1 Z421 1)⟩,⟨Z1347,Z4932,Z1347,Z1347⟩,⟨Z2045,(R Z5609 u103 103),Z2045,Z2045⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7124,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z568,Z4374,Z568,Z568⟩,⟨(R (R Z1460 u84 84) u96 96),(R Z5078 u84 84),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5970 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3341,(R (R Z7407 u16 16) u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R (R (R Z7429 u16 16) u24 24) u80 80),(R u65 Z22 65)⟩,⟨(R Z617 u80 80),(R Z4444 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5120 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z163,Z3645,Z7495,Z163⟩,⟨Z980,Z4734,Z980,Z980⟩,⟨Z1799,(R (R Z5260 u96 96) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2518 113),Z6800,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z322,Z3863,(R (R Z7645 u24 24) u44 44),Z322⟩,⟨Z1182,(R Z4842 u106 106),Z1182,Z1182⟩,⟨Z1951,(R Z5514 u106 106),Z1951,Z1951⟩,⟨(R u113 Z2726 113),Z6950,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z488,Z4144,(R Z7749 u44 44),Z488⟩,⟨Z1384,Z4981,Z1384,Z1384⟩,⟨Z2107,(R Z5665 u106 106),Z2107,Z2107⟩,⟨(R u127 Z3044 127),(R Z7241 u44 44),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,(R (R Z7445 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z720 u80 80),(R Z4515 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1553,(R Z5150 u106 106),Z1553,Z1553⟩,⟨(R (R Z2381 u106 106) u126 126),Z6406,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨(R Z192 u84 84),Z3686,Z7525,(R Z192 u84 84)⟩,⟨(R Z1011 u24 24),Z4756,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1831,(R Z5293 u106 106),Z1831,Z1831⟩,⟨(R u113 Z2551 113),(R Z6824 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z353,(R Z3986 u84 84),(R (R Z7669 u24 24) u44 44),Z353⟩,⟨(R u29 Z1273 29),Z4871,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1973,Z5542,Z1973,Z1973⟩,⟨(R u127 Z2831 127),(R (R Z7021 u44 44) u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z525,Z4171,Z7784,Z525⟩,⟨Z1406,(R Z5006 u96 96),Z1406,Z1406⟩,⟨(R Z2212 u44 44),(R (R Z5717 u96 96) u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7301 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3543,(R (R (R Z7461 u16 16) u44 44) u80 80),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4557 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5197 u84 84) u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6589,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z265,Z3735,(R Z7572 u24 24),Z265⟩,⟨(R u86 Z1127 86),Z4778,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1858,(R Z5347 u84 84),Z1858,Z1858⟩,⟨(R u49 Z2589 49),Z6842,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z395,Z4030,Z7697,Z395⟩,⟨Z1329,Z4915,Z1329,Z1329⟩,⟨Z2030,Z5588,Z2030,Z2030⟩,⟨(R u113 Z2927 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z555,(R Z4227 u106 106),(R Z7830 u44 44),Z555⟩,⟨(R u60 Z1423 60),Z5060,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2237,(R Z5763 u103 103),Z2237,Z2237⟩,⟨Z3320,Z7371,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R (R Z7477 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z933 u84 84),Z4604,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1737,Z5235,Z1737,Z1737⟩,⟨(R Z2487 u80 80),(R (R Z6780 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u86 Z289 86),Z3773,(R Z7611 u64 64),(R u86 Z289 86)⟩,⟨(R u86 Z1147 86),Z4817,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u45 Z1886 45),(R Z5377 u84 84),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z6877 u64 64),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4092 u103 103),Z7718,(R u65 Z446 65)⟩,⟨Z1352,(R (R Z4941 u84 84) u96 96),Z1352,Z1352⟩,⟨(R u56 Z2049 56),Z5619,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7151 u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4381,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z5082 u84 84),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2299 45),Z5986,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,(R (R (R Z7411 u16 16) u24 24) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4452,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),Z5128,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z167,Z3656,(R Z7501 u24 24),Z167⟩,⟨(R Z986 u84 84),Z4739,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1813 u103 103),Z5268,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2522,Z6807,Z2522,Z2522⟩⟩,⟨⟨Z329,Z3873,(R Z7652 u24 24),Z329⟩,⟨Z1187,(R Z4850 u96 96),Z1187,Z1187⟩,⟨Z1960,Z5522,Z1960,Z1960⟩,⟨(R u56 Z2737 56),Z6955,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z499,(R Z4148 u96 96),Z7754,Z499⟩,⟨Z1390,Z4985,Z1390,Z1390⟩,⟨(R Z2133 u106 106),Z5674,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3056 60),Z7246,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,(R (R Z7449 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z745 u16 16),(R (R Z4521 u96 96) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5158 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),(R (R Z6466 u24 24) u44 44),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3706,Z7536,(R u1 Z200 1)⟩,⟨(R u29 Z1056 29),(R Z4760 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1845,(R Z5330 u84 84),Z1845,Z1845⟩,⟨(R u113 Z2555 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z366,(R Z4006 u96 96),(R Z7674 u24 24),Z366⟩,⟨(R u93 Z1287 93),(R Z4883 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1981,Z5546,Z1981,Z1981⟩,⟨(R u56 Z2846 56),Z7054,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z539,Z4203,(R Z7800 u44 44),Z539⟩,⟨Z1410,Z5016,Z1410,Z1410⟩,⟨Z2219,(R (R (R Z5725 u96 96) u103 103) u106 106),Z2219,Z2219⟩,⟨(R u127 Z3246 127),(R Z7308 u24 24),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,(R (R Z7465 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4563 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5201 u84 84) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2466,(R Z6630 u44 44),Z2466,Z2466⟩⟩,⟨⟨(R Z272 u22 22),Z3741,(R Z7576 u24 24),(R Z272 u22 22)⟩,⟨(R u86 Z1134 86),(R Z4787 u84 84),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1862,(R Z5357 u84 84),Z1862,Z1862⟩,⟨(R u113 Z2603 113),(R Z6849 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z402,Z4054,Z7701,Z402⟩,⟨Z1336,Z4924,Z1336,Z1336⟩,⟨Z2035,Z5593,Z2035,Z2035⟩,⟨(R Z2942 u125 125),Z7085,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z559,(R Z4261 u84 84),Z559,Z559⟩,⟨Z1427,Z5064,Z1427,Z1427⟩,⟨Z2241,(R Z5790 u103 103),Z2241,Z2241⟩,⟨Z3325,(R (R (R Z7399 u16 16) u24 24) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,(R (R Z7481 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z943,(R Z4627 u103 103),Z943,Z943⟩,⟨(R Z1759 u106 106),(R Z5239 u103 103),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2506 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u86 Z293 86),Z3827,Z7620,(R u86 Z293 86)⟩,⟨Z1167,Z4826,Z1167,Z1167⟩,⟨(R u109 Z1917 109),(R Z5385 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z2648 60),(R (R Z6932 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z460,Z4103,Z7723,Z460⟩,⟨Z1356,(R Z4947 u84 84),Z1356,Z1356⟩,⟨Z2069,(R Z5627 u103 103),Z2069,Z2069⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R (R Z7190 u16 16) u24 24) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z595,(R Z4395 u106 106),Z595,Z595⟩,⟨(R u29 Z1470 29),(R Z5104 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2305 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3378,(R (R Z7415 u16 16) u80 80),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z5 1)⟩,⟨Z606,(R Z4426 u96 96),Z606,Z606⟩,⟨(R u29 Z1477 29),Z5109,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z147,Z3633,(R (R (R Z7487 u16 16) u64 64) u80 80),Z147⟩,⟨Z955,(R Z4650 u106 106),Z955,Z955⟩,⟨Z1765,Z5249,Z1765,Z1765⟩,⟨(R u113 Z2511 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z310,Z3840,(R (R Z7636 u24 24) u44 44),Z310⟩,⟨(R Z1173 u24 24),(R Z4831 u106 106),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1936,(R (R Z5398 u84 84) u106 106),Z1936,Z1936⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z6940 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z472,(R Z4126 u84 84),Z7736,Z472⟩,⟨Z1368,Z4970,Z1368,Z1368⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5654 u96 96),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u60 Z3007 60),(R (R Z7199 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,(R (R Z7438 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z689,Z4478,Z689,Z689⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5139 u96 96),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2336 45),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z180,Z3675,(R Z7515 u44 44),Z180⟩,⟨Z997,(R Z4744 u106 106),Z997,Z997⟩,⟨Z1819,(R Z5278 u106 106),Z1819,Z1819⟩,⟨(R u49 Z2528 49),(R Z6817 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z343,Z3878,(R (R Z7660 u24 24) u44 44),Z343⟩,⟨Z1198,Z4859,Z1198,Z1198⟩,⟨Z1965,Z5527,Z1965,Z1965⟩,⟨(R u86 Z2779 86),(R Z6976 u24 24),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4160 u103 103),(R Z7776 u44 44),(R Z510 u106 106)⟩,⟨Z1395,(R Z4994 u103 103),Z1395,Z1395⟩,⟨(R Z2158 u44 44),(R Z5687 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7293 u16 16) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3512,(R (R (R Z7454 u16 16) u44 44) u80 80),(R u65 Z64 65)⟩,⟨Z767,(R (R Z4528 u96 96) u106 106),Z767,Z767⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5167 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6518,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R (R Z7551 u44 44) u64 64),(R u65 Z233 65)⟩,⟨(R u93 (R u86 Z1077 86) 93),Z4771,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1850,(R Z5340 u84 84),Z1850,Z1850⟩,⟨Z2575,Z6833,Z2575,Z2575⟩⟩,⟨⟨Z382,Z4015,(R (R Z7681 u24 24) u64 64),Z382⟩,⟨Z1307,Z4908,Z1307,Z1307⟩,⟨Z1996,(R (R Z5559 u103 103) u106 106),Z1996,Z1996⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7074 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z545,(R Z4211 u96 96),(R Z7811 u64 64),Z545⟩,⟨Z1415,(R (R Z5029 u103 103) u106 106),Z1415,Z1415⟩,⟨Z2225,(R Z5738 u96 96),Z2225,Z2225⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7317,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3577,(R (R (R Z7470 u16 16) u44 44) u80 80),(R u1 Z101 1)⟩,⟨(R Z904 u22 22),(R Z4592 u103 103),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5224 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2475,(R Z6757 u44 44),Z2475,Z2475⟩⟩,⟨⟨Z282,Z3761,Z7582,Z282⟩,⟨(R u86 Z1139 86),(R (R Z4792 u84 84) u106 106),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1867,(R (R (R Z5366 u84 84) u96 96) u106 106),Z1867,Z1867⟩,⟨(R u113 Z2614 113),Z6858,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4075,Z7708,(R u1 Z408 1)⟩,⟨Z1344,(R Z4929 u103 103),Z1344,Z1344⟩,⟨(R u56 Z2040 56),(R Z5602 u96 96),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u62 Z2953 62),Z7092,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z564,(R Z4275 u84 84),Z564,Z564⟩,⟨(R u60 Z1432 60),(R Z5074 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5817 u103 103) u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3335,(R (R (R Z7404 u16 16) u44 44) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,(R (R (R Z7426 u16 16) u24 24) u80 80),(R u65 Z19 65)⟩,⟨(R Z614 u80 80),Z4435,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1486 93),Z5117,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z159,Z3641,Z7491,Z159⟩,⟨Z960,(R Z4656 u106 106),Z960,Z960⟩,⟨Z1787,Z5253,Z1787,Z1787⟩,⟨(R u113 Z2515 113),(R Z6794 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z318,Z3859,(R (R Z7642 u24 24) u64 64),Z318⟩,⟨Z1179,Z4839,Z1179,Z1179⟩,⟨Z1945,Z5511,Z1945,Z1945⟩,⟨(R u113 Z2713 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z479,Z4140,Z7742,Z479⟩,⟨Z1381,Z4974,Z1381,Z1381⟩,⟨(R u45 Z2084 45),(R Z5658 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z3038 127),Z7206,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,(R (R Z7442 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z715,Z4496,Z715,Z715⟩,⟨(R u93 (R u86 Z1531 86) 93),(R Z5143 u96 96),(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u109 Z2357 109),Z6365,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z189,Z3682,(R Z7521 u64 64),Z189⟩,⟨Z1004,(R Z4752 u84 84),Z1004,Z1004⟩,⟨Z1825,(R Z5286 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2532 49),(R Z6821 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z350 u103 103),(R Z3946 u106 106),(R (R Z7666 u24 24) u64 64),(R Z350 u103 103)⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),(R Z4868 u103 103),(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨Z1970,(R (R Z5535 u96 96) u106 106),Z1970,Z1970⟩,⟨(R u56 Z2794 56),(R Z7009 u44 44),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z518,Z4165,(R Z7780 u44 44),Z518⟩,⟨Z1402,(R Z5003 u96 96),Z1402,Z1402⟩,⟨Z2209,(R (R Z5710 u96 96) u106 106),Z2209,Z2209⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7298 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,(R (R Z7458 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z774 u80 80),(R Z4535 u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5194 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6546,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z249,Z3722,(R Z7567 u24 24),Z249⟩,⟨(R u86 Z1122 86),Z4775,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1854,(R (R Z5344 u84 84) u103 103),Z1854,Z1854⟩,⟨(R u49 Z2579 49),Z6839,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z389,(R Z4023 u106 106),Z7689,Z389⟩,⟨Z1323,Z4912,Z1323,Z1323⟩,⟨Z2001,(R Z5567 u106 106),Z2001,Z2001⟩,⟨(R u49 Z2913 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z550,Z4219,(R Z7820 u44 44),Z550⟩,⟨Z1419,Z5042,Z1419,Z1419⟩,⟨Z2232,Z5756,Z2232,Z2232⟩,⟨Z3317,Z7354,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R (R Z7474 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z908 u22 22),Z4600,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1723,(R Z5228 u106 106),Z1723,Z1723⟩,⟨(R Z2484 u80 80),(R Z6772 u44 44),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z286,Z3765,Z7588,Z286⟩,⟨(R u86 Z1144 86),Z4814,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1871,(R (R Z5374 u84 84) u103 103),Z1871,Z1871⟩,⟨Z2628,Z6869,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z4087,(R Z7715 u44 44),(R u65 Z434 65)⟩,⟨Z1348,(R Z4938 u84 84),Z1348,Z1348⟩,⟨(R u56 Z2046 56),(R Z5610 u106 106),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u60 Z2962 60),(R Z7145 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z573,(R Z4377 u96 96),Z573,Z573⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5079 u84 84),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R Z2293 u124 124),Z5974,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3351,(R (R Z7408 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R (R (R Z7430 u16 16) u24 24) u80 80),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4446,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),Z5121,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (R Z6321 u16 16) u44 44) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z164,Z3649,Z7496,Z164⟩,⟨(R Z983 u84 84),(R Z4735 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1800,(R (R Z5261 u96 96) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2519 113),Z6803,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z323,Z3864,(R Z7646 u24 24),Z323⟩,⟨Z1183,Z4843,Z1183,Z1183⟩,⟨Z1954,Z5515,Z1954,Z1954⟩,⟨(R Z2731 u125 125),(R Z6952 u44 44),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z491,(R Z4145 u96 96),(R Z7751 u44 44),Z491⟩,⟨Z1385,Z4982,Z1385,Z1385⟩,⟨(R u109 Z2121 109),Z5666,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3045,Z7242,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R (R (R Z7446 u16 16) u44 44) u80 80),(R u1 Z40 1)⟩,⟨(R Z721 u80 80),(R Z4516 u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1554 29),Z5151,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,(R Z6422 u44 44),Z2382,Z2382⟩⟩,⟨⟨(R Z193 u84 84),Z3688,(R Z7532 u44 44),(R Z193 u84 84)⟩,⟨(R Z1014 u24 24),(R Z4757 u96 96),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1834,Z5298,Z1834,Z1834⟩,⟨(R u113 Z2552 113),(R Z6825 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z354,Z3994,(R (R Z7670 u24 24) u44 44),Z354⟩,⟨Z1278,(R (R Z4876 u103 103) u106 106),Z1278,Z1278⟩,⟨Z1974,(R Z5543 u103 103),Z1974,Z1974⟩,⟨(R (R Z2836 u103 103) u120 120),Z7022,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z530,Z4172,(R Z7786 u64 64),Z530⟩,⟨Z1407,(R Z5007 u96 96),Z1407,Z1407⟩,⟨(R Z2214 u44 44),(R (R Z5718 u96 96) u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3242 127),(R (R Z7303 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨Z87,Z3559,(R (R Z7462 u16 16) u80 80),Z87⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4558 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5198 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6606,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z268 u22 22),Z3737,(R Z7573 u24 24),(R Z268 u22 22)⟩,⟨(R u86 Z1128 86),Z4779,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1859,(R (R Z5352 u84 84) u96 96),Z1859,Z1859⟩,⟨(R u49 Z2590 49),Z6843,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z398,Z4031,(R Z7698 u44 44),Z398⟩,⟨Z1330,Z4916,Z1330,Z1330⟩,⟨Z2032,(R Z5590 u103 103),Z2032,Z2032⟩,⟨(R u113 Z2928 113),Z7082,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z556,Z4234,(R (R Z7831 u44 44) u64 64),Z556⟩,⟨Z1424,Z5061,Z1424,Z1424⟩,⟨Z2238,(R Z5769 u106 106),Z2238,Z2238⟩,⟨Z3321,(R Z7376 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z936,(R (R Z4621 u103 103) u106 106),Z936,Z936⟩,⟨Z1750,(R Z5236 u96 96),Z1750,Z1750⟩,⟨(R u49 Z2490 49),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3774,(R Z7612 u44 44),(R u86 Z290 86)⟩,⟨Z1148,(R Z4819 u106 106),Z1148,Z1148⟩,⟨Z1894,(R (R Z5382 u84 84) u103 103),Z1894,Z1894⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6887,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4094 u106 106),Z7719,(R u65 Z447 65)⟩,⟨Z1353,(R Z4942 u84 84),Z1353,Z1353⟩,⟨(R u56 Z2050 56),Z5620,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7173 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4386,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z5083 u84 84),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2301 45),Z6006,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3372,(R (R Z7412 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3455,(R (R Z7434 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4470 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5129,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6334 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z172,Z3665,(R Z7506 u24 24),Z172⟩,⟨Z988,(R Z4740 u96 96),Z988,Z988⟩,⟨(R Z1814 u103 103),(R Z5269 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2523 49),Z6810,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z331,Z3874,(R (R Z7653 u24 24) u44 44),Z331⟩,⟨Z1193,(R (R Z4851 u96 96) u103 103),Z1193,Z1193⟩,⟨Z1961,Z5523,Z1961,Z1961⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6956,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z502,Z4152,(R Z7758 u64 64),Z502⟩,⟨Z1391,Z4986,Z1391,Z1391⟩,⟨Z2144,Z5675,Z2144,Z2144⟩,⟨(R u60 Z3061 60),(R Z7247 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,(R (R Z7450 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z746 u16 16),(R (R Z4522 u96 96) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),Z5159,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),(R Z6470 u24 24),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3707,Z7537,(R u65 Z221 65)⟩,⟨(R u29 Z1057 29),(R Z4761 u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1846,(R Z5331 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2556 113),Z6829,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4007 u96 96),(R Z7675 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),(R Z4884 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1983,(R Z5551 u103 103),Z1983,Z1983⟩,⟨(R u56 Z2852 56),(R (R Z7068 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z541,Z4206,(R Z7801 u44 44),Z541⟩,⟨Z1411,(R Z5021 u103 103),Z1411,Z1411⟩,⟨Z2220,(R (R Z5726 u96 96) u103 103),Z2220,Z2220⟩,⟨(R u127 Z3254 127),Z7309,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3570,(R (R Z7466 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4564 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5202 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2467,Z6662,Z2467,Z2467⟩⟩,⟨⟨Z275,Z3756,(R (R Z7577 u24 24) u64 64),Z275⟩,⟨(R u86 Z1135 86),(R (R Z4788 u84 84) u96 96),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1863,(R Z5358 u84 84),Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z6850,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4055,Z7702,(R Z403 u80 80)⟩,⟨Z1337,Z4925,Z1337,Z1337⟩,⟨(R u56 Z2036 56),(R Z5598 u96 96),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2946,Z7086,Z2946,Z2946⟩⟩,⟨⟨Z560,(R Z4262 u84 84),Z560,Z560⟩,⟨(R u60 Z1428 60),(R Z5065 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2273,(R Z5791 u103 103),Z2273,Z2273⟩,⟨Z3327,(R (R Z7400 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z944,(R Z4628 u103 103),Z944,Z944⟩,⟨(R Z1760 u106 106),(R Z5240 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2507 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z295,Z3829,(R Z7622 u64 64),Z295⟩,⟨(R Z1169 u24 24),(R Z4827 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1920 u103 103),(R (R (R Z5390 u84 84) u103 103) u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z6934 u16 16) u24 24) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z465,Z4104,Z7728,Z465⟩,⟨Z1357,Z4966,Z1357,Z1357⟩,⟨Z2071,(R Z5632 u106 106),Z2071,Z2071⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7191 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z599,Z4402,Z599,Z599⟩,⟨(R u29 Z1471 29),Z5105,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2306 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3382,(R (R (R Z7416 u16 16) u44 44) u80 80),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3397,(R (R (R Z7423 u16 16) u24 24) u80 80),(R u1 Z8 1)⟩,⟨Z607,(R Z4427 u96 96),Z607,Z607⟩,⟨(R (R u29 Z1483 29) u61 61),Z5110,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2317 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z152,Z3635,(R (R (R Z7488 u16 16) u64 64) u80 80),Z152⟩,⟨Z957,(R Z4651 u106 106),Z957,Z957⟩,⟨Z1770,(R Z5250 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z314,Z3854,(R Z7637 u24 24),Z314⟩,⟨Z1175,Z4832,Z1175,Z1175⟩,⟨Z1937,(R Z5403 u84 84),Z1937,Z1937⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z6941 u16 16) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z475,(R Z4128 u84 84),Z7738,Z475⟩,⟨Z1369,(R Z4971 u103 103),Z1369,Z1369⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5655 u96 96) u103 103),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u60 Z3009 60),(R (R Z7200 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,(R (R Z7439 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z694 u16 16),Z4479,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5140 u96 96) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z182,Z3677,Z7516,Z182⟩,⟨Z998,Z4745,Z998,Z998⟩,⟨Z1821,Z5279,Z1821,Z1821⟩,⟨(R u49 Z2529 49),(R Z6818 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z347,Z3879,(R Z7661 u24 24),Z347⟩,⟨Z1199,(R Z4860 u103 103),Z1199,Z1199⟩,⟨Z1967,(R Z5532 u96 96),Z1967,Z1967⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6978 u24 24),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4162 u106 106),(R Z7777 u44 44),(R Z511 u106 106)⟩,⟨Z1396,Z4996,Z1396,Z1396⟩,⟨(R Z2159 u44 44),(R Z5688 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7294 u16 16) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R (R Z7455 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z771 u80 80),(R Z4531 u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5172 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),(R Z6530 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3718,Z7552,(R u65 Z239 65)⟩,⟨(R u93 Z1082 93),Z4772,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,(R (R Z5341 u84 84) u96 96),Z1851,Z1851⟩,⟨(R u49 Z2576 49),Z6834,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z383,(R Z4018 u103 103),(R (R Z7684 u24 24) u64 64),Z383⟩,⟨Z1317,Z4909,Z1317,Z1317⟩,⟨Z1998,(R Z5560 u103 103),Z1998,Z1998⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R (R Z7075 u16 16) u44 44) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z546,(R Z4212 u96 96),(R Z7816 u64 64),Z546⟩,⟨Z1416,(R Z5030 u103 103),Z1416,Z1416⟩,⟨Z2229,(R Z5753 u103 103),Z2229,Z2229⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7318,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3578,(R (R (R Z7471 u16 16) u44 44) u80 80),(R u1 Z102 1)⟩,⟨(R Z905 u22 22),(R Z4595 u106 106),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5225,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2478,(R (R Z6764 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u86 Z283 86),Z3762,Z7583,(R u86 Z283 86)⟩,⟨(R u86 Z1140 86),(R Z4793 u84 84),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1868,(R (R Z5367 u84 84) u96 96),Z1868,Z1868⟩,⟨(R u113 Z2615 113),(R Z6863 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4078 u96 96),Z7709,(R u1 Z414 1)⟩,⟨Z1345,(R Z4930 u106 106),Z1345,Z1345⟩,⟨(R u56 Z2042 56),(R Z5603 u96 96),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z7107 u24 24),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z565,(R Z4278 u84 84),Z565,Z565⟩,⟨(R u60 Z1433 60),(R Z5075 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2290 u106 106),(R (R Z5818 u103 103) u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3337,(R (R Z7405 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R (R (R (R Z7427 u16 16) u24 24) u44 44) u80 80),(R u65 Z20 65)⟩,⟨Z615,(R Z4442 u106 106),Z615,Z615⟩,⟨(R u93 Z1487 93),Z5118,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z160,Z3642,Z7492,Z160⟩,⟨Z962,Z4676,Z962,Z962⟩,⟨Z1788,(R Z5258 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2516 113),Z6795,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z320,Z3860,(R Z7643 u24 24),Z320⟩,⟨Z1180,Z4840,Z1180,Z1180⟩,⟨Z1946,Z5512,Z1946,Z1946⟩,⟨(R u113 Z2719 113),Z6946,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z483,Z4142,Z7743,Z483⟩,⟨Z1382,Z4979,Z1382,Z1382⟩,⟨(R u45 Z2089 45),Z5663,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u127 Z3042 127),(R Z7208 u44 44),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R Z718 u80 80),(R Z4513 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),Z5148,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),(R Z6374 u44 44),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3683,Z7522,(R Z190 u84 84)⟩,⟨Z1005,Z4754,Z1005,Z1005⟩,⟨Z1828,(R Z5287 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2549 113),(R (R Z6822 u24 24) u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3982,(R (R Z7667 u24 24) u44 44),(R Z351 u103 103)⟩,⟨Z1254,(R Z4869 u106 106),Z1254,Z1254⟩,⟨Z1971,(R Z5536 u96 96),Z1971,Z1971⟩,⟨(R u56 Z2797 56),Z7010,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z519,Z4166,(R (R Z7781 u44 44) u64 64),Z519⟩,⟨Z1403,(R (R Z5004 u96 96) u103 103),Z1403,Z1403⟩,⟨(R Z2210 u44 44),(R Z5711 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7299 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R (R Z7459 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z776,(R Z4536 u96 96),Z776,Z776⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5195 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2435,Z6570,Z2435,Z2435⟩⟩,⟨⟨Z258,Z3724,(R Z7568 u24 24),Z258⟩,⟨(R u86 Z1124 86),(R Z4776 u103 103),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1855,(R (R Z5345 u84 84) u106 106),Z1855,Z1855⟩,⟨(R u49 Z2587 49),Z6840,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z391,(R Z4024 u106 106),Z7691,Z391⟩,⟨Z1327,(R Z4913 u103 103),Z1327,Z1327⟩,⟨Z2002,Z5572,Z2002,Z2002⟩,⟨(R Z2916 u61 61),(R (R Z7079 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z551,(R Z4222 u103 103),(R Z7821 u44 44),Z551⟩,⟨(R u60 Z1420 60),(R Z5057 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2235,(R (R Z5761 u103 103) u106 106),Z2235,Z2235⟩,⟨Z3318,(R Z7355 u44 44),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R (R Z7475 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u86 Z926 86),Z4602,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1735,Z5229,Z1735,Z1735⟩,⟨(R Z2485 u80 80),Z6773,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u86 Z287 86),Z3767,(R Z7598 u44 44),(R u86 Z287 86)⟩,⟨(R u86 Z1145 86),(R Z4815 u96 96),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R u45 Z1873 45),(R (R Z5375 u84 84) u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6871,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4088,(R Z7716 u44 44),(R u65 Z440 65)⟩,⟨Z1349,(R Z4939 u84 84),Z1349,Z1349⟩,⟨(R u56 Z2047 56),Z5612,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 Z2964 62),Z7148,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z579,(R Z4378 u96 96),Z579,Z579⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z5080 u84 84) u103 103),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u45 Z2297 45),Z5978,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3352,(R (R Z7409 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R (R (R Z7431 u16 16) u24 24) u80 80),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4450,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z5122,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z165,Z3651,Z7498,Z165⟩,⟨(R Z984 u84 84),Z4737,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1801,(R Z5262 u96 96),Z1801,Z1801⟩,⟨(R u113 Z2520 113),(R Z6805 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z325,Z3866,(R Z7647 u24 24),Z325⟩,⟨Z1184,Z4844,Z1184,Z1184⟩,⟨Z1956,Z5516,Z1956,Z1956⟩,⟨Z2734,Z6953,Z2734,Z2734⟩⟩,⟨⟨Z496,(R Z4146 u96 96),(R Z7752 u44 44),Z496⟩,⟨Z1386,(R Z4983 u103 103),Z1386,Z1386⟩,⟨(R u109 Z2122 109),Z5667,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3049 u124 124),Z7244,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R (R Z7447 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z722,(R Z4518 u96 96),Z722,Z722⟩,⟨(R u29 Z1555 29),Z5152,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6426,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z194,Z3689,Z7533,Z194⟩,⟨(R Z1015 u24 24),Z4758,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1837,(R Z5328 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R Z6826 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z357,Z3998,(R (R Z7671 u24 24) u44 44),Z357⟩,⟨(R u93 Z1281 93),(R Z4877 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R Z5544 u106 106),Z1975,Z1975⟩,⟨(R u56 Z2841 56),Z7039,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z531,Z4198,(R Z7797 u44 44),Z531⟩,⟨Z1408,(R Z5013 u103 103),Z1408,Z1408⟩,⟨Z2217,(R Z5719 u96 96),Z2217,Z2217⟩,⟨(R u127 Z3244 127),(R (R Z7305 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨Z88,Z3563,(R (R Z7463 u16 16) u80 80),Z88⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4559 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5199 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6609,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z269,Z3738,(R Z7574 u24 24),Z269⟩,⟨(R u86 Z1132 86),(R Z4785 u84 84),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1860,(R Z5353 u84 84),Z1860,Z1860⟩,⟨(R u49 Z2591 49),(R Z6847 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z400 u80 80),Z4032,Z7699,(R Z400 u80 80)⟩,⟨Z1333,(R Z4921 u84 84),Z1333,Z1333⟩,⟨(R u56 Z2033 56),(R Z5591 u106 106),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u113 Z2933 113),(R Z7083 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,Z4235,(R Z7836 u64 64),Z557⟩,⟨Z1425,(R Z5062 u96 96),Z1425,Z1425⟩,⟨Z2239,Z5774,Z2239,Z2239⟩,⟨Z3322,Z7383,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R (R Z7479 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z941,(R (R Z4623 u103 103) u106 106),Z941,Z941⟩,⟨Z1751,Z5237,Z1751,Z1751⟩,⟨(R u49 Z2494 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z291,Z3823,Z7618,Z291⟩,⟨Z1160,Z4820,Z1160,Z1160⟩,⟨(R u109 Z1905 109),(R (R Z5383 u84 84) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6903,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z455,(R Z4095 u106 106),Z7720,Z455⟩,⟨Z1354,(R (R Z4944 u84 84) u103 103),Z1354,Z1354⟩,⟨Z2052,(R (R Z5625 u103 103) u106 106),Z2052,Z2052⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7181 u44 44),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z593,Z4387,Z593,Z593⟩,⟨(R u29 Z1468 29),Z5102,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),(R Z6026 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3373,(R (R Z7413 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3456,(R (R Z7435 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4471 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R Z5130 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2333 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z174,Z3671,(R Z7507 u24 24),Z174⟩,⟨Z991,Z4741,Z991,Z991⟩,⟨Z1815,(R Z5270 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2524 49),(R Z6811 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z332,Z3875,(R Z7654 u24 24),Z332⟩,⟨Z1195,(R (R Z4852 u96 96) u106 106),Z1195,Z1195⟩,⟨Z1962,(R Z5524 u103 103),Z1962,Z1962⟩,⟨(R u56 Z2746 56),(R Z6958 u64 64),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z507 u106 106),Z4155,(R Z7769 u44 44),(R Z507 u106 106)⟩,⟨Z1392,(R Z4991 u96 96),Z1392,Z1392⟩,⟨Z2145,(R (R Z5680 u103 103) u106 106),Z2145,Z2145⟩,⟨(R u60 Z3067 60),(R Z7258 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R (R Z7451 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z747 u16 16),(R (R Z4523 u96 96) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),Z5160,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),(R (R Z6490 u24 24) u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3708,(R Z7546 u44 44),(R u65 Z226 65)⟩,⟨(R Z1065 u22 22),Z4762,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1847,(R (R Z5332 u84 84) u103 103),Z1847,Z1847⟩,⟨(R u113 Z2557 113),Z6830,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4008 u96 96),(R (R Z7677 u24 24) u64 64),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1293 93),Z4889,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1984,(R Z5552 u106 106),Z1984,Z1984⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7070 u16 16) u24 24) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z542,Z4208,Z7803,Z542⟩,⟨Z1412,(R Z5022 u106 106),Z1412,Z1412⟩,⟨Z2222,(R (R Z5727 u96 96) u103 103),Z2222,Z2222⟩,⟨(R u127 Z3255 127),Z7310,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4568,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5203 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2469,(R Z6670 u64 64),Z2469,Z2469⟩⟩,⟨⟨(R u86 Z276 86),Z3758,Z7579,(R u86 Z276 86)⟩,⟨(R u86 Z1136 86),(R Z4789 u84 84),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1864,(R (R Z5363 u84 84) u96 96),Z1864,Z1864⟩,⟨(R u113 Z2605 113),(R Z6855 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4056,(R Z7705 u44 44),(R Z404 u80 80)⟩,⟨Z1341,(R Z4926 u96 96),Z1341,Z1341⟩,⟨Z2037,(R Z5599 u96 96),Z2037,Z2037⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7088 u44 44),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z561,(R Z4263 u84 84),Z561,Z561⟩,⟨(R u60 Z1429 60),(R Z5066 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2275,(R Z5796 u106 106),Z2275,Z2275⟩,⟨Z3328,(R (R Z7401 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R (R Z7484 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z945,(R Z4630 u103 103),Z945,Z945⟩,⟨Z1761,Z5241,Z1761,Z1761⟩,⟨(R u113 Z2508 113),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,Z3830,(R Z7633 u24 24),Z300⟩,⟨(R Z1170 u24 24),Z4828,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1924,(R (R Z5391 u84 84) u103 103),Z1924,Z1924⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z6936 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z466,Z4122,Z7733,Z466⟩,⟨Z1358,Z4967,Z1358,Z1358⟩,⟨Z2074,(R Z5633 u106 106),Z2074,Z2074⟩,⟨Z2999,(R (R (R Z7195 u16 16) u44 44) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z600,Z4421,Z600,Z600⟩,⟨(R u29 Z1473 29),Z5106,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6234 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3385,(R (R Z7417 u16 16) u80 80),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37511 ok37511)
