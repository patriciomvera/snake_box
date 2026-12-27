import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s25848 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112158508154947) (lf 57349) (lf 57349)) (node (lf 7583703087) (lf 123157382922292) (lf 7583703087) (lf 7583703087)) (node (lf 135804653068487) (lf 135248185573456) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304291786976) (lf 7305739406784581795878) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 110511187370119) (lf 1080963975791640630) (lf 110511187370119) (lf 110511187370119)) (node (lf 106115288719513) (lf 1144037464077221960) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709958095064) (lf 1153030365385375752) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359031) (lf 9076689898154307928120) (lf 3359031) (lf 3359031))) (node (node (lf 810731505810817156) (lf 98966248063028) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1613893) (lf 85221547048972) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 9076861011850404134926) (lf 16040960235) (lf 16040960235)) (lf 3457393)) (node (node (lf 1035927981531652258) (lf 7527172396562072010796) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388872717) (lf 1130511269750145062) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389566579) (lf 6789149506826970382372) (lf 8389566579) (lf 8389566579)) (lf 819749701120606252))) (node (node (node (lf 1335435) (lf 139653010710654) (lf 1335435) (lf 1335435)) (node (lf 64325255864341) (lf 8855337975369133785142) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441666201) (lf 7305577260705321746440) (lf 119311441666201) (lf 119311441666201)) (node (lf 3211529) (lf 9002983976757023670310) (lf 3211529) (lf 3211529))) (node (node (lf 7453250302387237781643) (lf 1144024266179592264) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564827) (lf 131956428636244) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 6051207673089068548108) (lf 1892515) (lf 1892515)) (node (lf 3293509) (lf 1062957271447371844) (lf 3293509) (lf 3293509))) (node (node (lf 819738705199775878) (lf 131954281480304) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12027736550504451858498) (lf 738675560972320788) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 132507057823917) (lf 8707691946493453205524) (lf 132507057823917) (lf 132507057823917)) (lf 3539325)) (node (node (lf 1333096279248764936) (lf 1144037462198173740) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 13624729743) (lf 138001057775664) (lf 13624729743) (lf 13624729743)) (node (lf 7986798679) (lf 1071946878650023972) (lf 7986798679) (lf 7986798679)) (lf 98966985932852))) (node (node (node (lf 13221568645) (lf 131951597060208) (lf 13221568645) (lf 13221568645)) (node (lf 9002839869819446395028) (lf 1080973874617516104) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810587) (lf 747672310303211528) (lf 1810587) (lf 1810587)) (node (lf 3277079) (lf 1062957271447273520) (lf 3277079) (lf 3277079))) (node (node (lf 1171471) (lf 15033565308) (lf 1171471) (lf 1171471)) (node (lf 12953559213) (lf 747682759421771784) (lf 12953559213) (lf 12953559213)) (node (lf 1876133) (lf 828739302619283468) (lf 1876133) (lf 1876133)) (node (lf 3375445) (lf 1098987168514834502) (lf 3375445) (lf 3375445))) (node (node (lf 828746454143238280) (lf 117657945423956) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 48933166964745) (lf 1130493676490096662) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090799) (lf 7231862349700968775702) (lf 132507192090799) (lf 132507192090799)) (lf 131951059927107)) (node (node (lf 90673421238059478307651596) (lf 918829987132964910) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134419) (lf 17181138992) (lf 14430134419) (lf 14430134419)) (node (lf 7986913337) (lf 9002893903664964468772) (lf 7986913337) (lf 7986913337)) (lf 1144014369366499382))) (node (node (node (lf 4764917767) (lf 963865987433283630) (lf 4764917767) (lf 4764917767)) (node (lf 135802102669479) (lf 131956429291632) (lf 135802102669479) (lf 135802102669479)) (node (lf 761933) (lf 828737103596027912) (lf 761933) (lf 761933)) (node (lf 3457321) (lf 1099008059235991600) (lf 3457321) (lf 3457321))) (node (node (lf 1204243) (lf 105564794454062) (lf 1204243) (lf 1204243)) (node (lf 141300197744825) (lf 1071941932593037320) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892551) (lf 6789140487533087719438) (lf 1892551) (lf 1892551)) (node (lf 3514795) (lf 9076861052532334362712) (lf 3514795) (lf 3514795))) (node (node (lf 1400995) (lf 1008901985585709100) (lf 1400995) (lf 1400995)) (node (lf 14564270217) (lf 1130511269615927332) (lf 14564270217) (lf 14564270217)) (node (lf 1657386792662171728) (lf 140747555078166) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 13087473748)) (node (node (lf 61026184060943) (lf 7896107282434980642868) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426915254343) (lf 1130533261996294212) (lf 65426915254343) (lf 65426915254343)) (node (lf 14020088513050138345532) (lf 9003074047650059616292) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 12886237308)))) (node (node (node (node (lf 286739) (lf 15033073731) (lf 286739) (lf 286739)) (node (lf 3691421747) (lf 1144013269855338548) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 1130533263338471512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303352131776) (lf 9076626837863919976486) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 110511187435657) (lf 112163072114764) (lf 110511187435657) (lf 110511187435657)) (node (lf 105565532897432) (lf 963882476215369804) (lf 105565532897432) (lf 105565532897432)) (node (lf 140752589652184) (lf 1107960283043332104) (lf 140752589652184) (lf 140752589652184)) (node (lf 3506487) (lf 140749837041720) (lf 3506487) (lf 3506487))) (node (node (lf 98966046916740) (lf 918834389742878774) (lf 98966046916740) (lf 98966046916740)) (node (lf 97926681079912863791333380) (lf 1130533258238197772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 7969669061156398088212) (lf 1941613) (lf 1941613)) (lf 3408249)) (node (node (lf 3288653861) (lf 918828887621337132) (lf 3288653861) (lf 3288653861)) (node (lf 100344827885064449117683724) (lf 137999850012710) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389566517) (lf 7969741127546529169444) (lf 8389566517) (lf 8389566517)) (lf 123156846370860))) (node (node (node (lf 7158066364012550996100) (lf 139648916504700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568025198314593337364) (lf 1008918478931460150) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311374549144) (lf 738665108900970504) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178765) (lf 9076897053841562697766) (lf 3178765) (lf 3178765))) (node (node (lf 9887797121270128132100) (lf 112159850725452) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056371) (lf 1080987070233444438) (lf 2056371) (lf 2056371)) (node (lf 1990851) (lf 7305649320498383061004) (lf 1990851) (lf 1990851)) (node (lf 3227975) (lf 8707836088069808390212) (lf 3227975) (lf 3227975))) (node (node (lf 963870386017198214) (lf 109961364013128) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12027736550504384708614) (lf 137998641790996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080994218402152620) (lf 8707754996888236507156) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3441023)) (node (node (lf 11611234443) (lf 7379508373079091216430) (lf 11611234443) (lf 11611234443)) (node (lf 122059348295822) (lf 138001997414448) (lf 122059348295822) (lf 122059348295822)) (node (lf 140204310421687) (lf 7231952429390097743908) (lf 140204310421687) (lf 140204310421687)) (lf 123158390014004))) (node (node (node (lf 11074183301) (lf 810742500590780460) (lf 11074183301) (lf 11074183301)) (node (lf 31339772698647) (lf 963882483328925772) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826971) (lf 1153012773199069192) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 1062958370958917680) (lf 3359007) (lf 3359007))) (node (node (lf 96216999387271) (lf 783720903363379244) (lf 96216999387271) (lf 96216999387271)) (node (lf 516151) (lf 828747552714588168) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 8707754992490189996044) (lf 16443547845) (lf 16443547845)) (node (lf 3359063) (lf 9003074066341757288518) (lf 3359063) (lf 3359063))) (node (node (lf 972878684850651272) (lf 139648178307156) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 48933703852041) (lf 891797948437413910) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194287) (lf 8707601875600417259542) (lf 16175194287) (lf 16175194287)) (lf 94568939978796)) (node (node (lf 130303739125925) (lf 123156980269102) (lf 130303739125925) (lf 130303739125925)) (node (lf 46734814781461) (lf 138001057972280) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716105818168) (lf 9002902910864219226148) (lf 206716105818168) (lf 206716105818168)) (lf 12886237268))) (node (node (node (lf 11208302727) (lf 105565197041716) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651925158) (lf 139650862661756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 7305793433487435923464) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 1108016358136594480) (lf 3391789) (lf 3391789))) (node (node (lf 12013707411) (lf 963865987970154542) (lf 12013707411) (lf 12013707411)) (node (lf 1153027620231151800) (lf 140754333794312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 8707601871202370748430) (lf 16040911015) (lf 16040911015)) (node (lf 3342691) (lf 1153056759033544792) (lf 3342691) (lf 3342691))) (node (node (lf 88255274414894044026257412) (lf 810742496564248620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5167996939) (lf 1062939682415673380) (lf 5167996939) (lf 5167996939)) (node (lf 16175194349) (lf 8707745990788493377558) (lf 16175194349) (lf 16175194349)) (lf 15033720984)) (node (node (lf 91277957943850287122169870) (lf 9371846808334429126708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232641372183) (lf 140750642962500) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544365527102) (lf 1153056755543883812) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 139650862661699)))) (node (node (node (node (lf 1204357) (lf 8322187331) (lf 1204357) (lf 1204357)) (node (lf 12282388627) (lf 963875885588070454) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 1130537662727225452) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 7969876236634862157862) (lf 3293443) (lf 3293443))) (node (node (lf 900803498022609030) (lf 131954281414768) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11585104751533025017898) (lf 1008923977966075980) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1892581) (lf 1153040260990173192) (lf 1892581) (lf 1892581)) (node (lf 3473723) (lf 1153055657374416952) (lf 3473723) (lf 3473723))) (node (node (lf 10256777044238822162438) (lf 1080963976328511542) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1026932878649893058) (lf 140747891376140) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 68727060930605) (lf 738671708118220820) (lf 68727060930605) (lf 68727060930605)) (lf 3187075)) (node (node (lf 3288653833) (lf 9371864818334892130348) (lf 3288653833) (lf 3288653833)) (node (lf 121509793800333) (lf 1130533259983028262) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443654372) (lf 9076545771971115532324) (lf 16443654372) (lf 16443654372)) (lf 810743601377476654))) (node (node (node (lf 2483101701) (lf 98966248226868) (lf 2483101701) (lf 2483101701)) (node (lf 103916265447589) (lf 1008923976489680950) (lf 103916265447589) (lf 103916265447589)) (node (lf 761939) (lf 7969732104954111623176) (lf 761939) (lf 761939)) (node (lf 3211535) (lf 101160438923312) (lf 3211535) (lf 3211535))) (node (node (lf 112709673787525) (lf 131951059927124) (lf 112709673787525) (lf 112709673787525)) (node (lf 1548349) (lf 1144046261780856944) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 7231871351402665394188) (lf 7852630117) (lf 7852630117)) (node (lf 3408201) (lf 9003074065242245660740) (lf 3408201) (lf 3408201))) (node (node (lf 119307280507029) (lf 109961364340808) (lf 119307280507029) (lf 119307280507029)) (node (lf 14430036103) (lf 1130511268542185492) (lf 14430036103) (lf 14430036103)) (node (lf 1080994217999302828) (lf 9002983966861419020308) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 107213927612460)) (node (node (lf 1417261) (lf 900825490267897902) (lf 1417261) (lf 1417261)) (node (lf 1071978770662473870) (lf 138003205521456) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140204310192311) (lf 8707691955289546227748) (lf 140204310192311) (lf 140204310192311)) (lf 1144013272338382900))) (node (node (node (lf 1105927) (lf 918828891647868972) (lf 1105927) (lf 1105927)) (node (lf 93694038668630720082395158) (lf 117660629778516) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056395) (lf 972852292208689160) (lf 2056395) (lf 2056395)) (node (lf 3326245) (lf 129749620490288) (lf 3326245) (lf 3326245))) (node (node (lf 783705509597364358) (lf 918828892184739884) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1040447) (lf 891797947497889800) (lf 1040447) (lf 1040447)) (node (lf 7986864231) (lf 8707836057283482812428) (lf 7986864231) (lf 7986864231)) (node (lf 3178841) (lf 1062968266563715152) (lf 3178841) (lf 3178841))) (node (node (lf 1279072875734794252) (lf 1144031963297857622) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 13490512069) (lf 747687708499165220) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 1153011674626949142) (lf 16040911023) (lf 16040911023)) (lf 12886237336)) (node (node (lf 1062952877763674276) (lf 1008906384169156660) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135043605) (lf 140749837656120) (lf 64327135043605) (lf 64327135043605)) (node (lf 1024123) (lf 1062939679261327396) (lf 1024123) (lf 1024123)) (lf 117660629778499))) (node (node (node (lf 13355835527) (lf 963869285968166964) (lf 13355835527) (lf 13355835527)) (node (lf 9076653868811560468630) (lf 1080973869248577608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321431) (lf 9002893888271801679880) (lf 15101321431) (lf 15101321431)) (node (lf 3457327) (lf 7305793459875714990136) (lf 3457327) (lf 3457327))) (node (node (lf 7748434236364146507923) (lf 1144009973065302062) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 565315) (lf 1130493675819008012) (lf 565315) (lf 565315)) (node (lf 16175128777) (lf 1153011674090078222) (lf 16175128777) (lf 16175128777)) (node (lf 3342701) (lf 1153055660864077932) (lf 3342701) (lf 3342701))) (node (node (lf 1026919682631049378) (lf 810742499248603180) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663115) (lf 1130537657895387172) (lf 1663115) (lf 1663115)) (node (lf 140753663541484) (lf 1062931982679932950) (lf 140753663541484) (lf 140753663541484)) (lf 10201563203)) (node (node (lf 131403384938639) (lf 963869282075836468) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151126) (lf 1130533262130511942) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445881521099734106302) (lf 91264834207782) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 963880277192015939)))) (node (node (node (node (lf 1204359) (lf 1144031961552699459) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 1144019870683217974) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 140754334679156) (lf 5973385289) (lf 5973385289)) (node (lf 3482023) (lf 8707755006783841157158) (lf 3482023) (lf 3482023))) (node (node (lf 9597722763) (lf 109960827142216) (lf 9597722763) (lf 9597722763)) (node (lf 1548443) (lf 1144037464345657420) (lf 1548443) (lf 1548443)) (node (lf 1876131) (lf 1153055654153191432) (lf 1876131) (lf 1876131)) (node (lf 3178821) (lf 9002902928456405270596) (lf 3178821) (lf 3178821))) (node (node (lf 118207768879239) (lf 112163072180300) (lf 118207768879239) (lf 118207768879239)) (node (lf 1026932878448541828) (lf 1062934733740933134) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507057873101) (lf 9002758786880050085908) (lf 132507057873101) (lf 132507057873101)) (lf 3416479)) (node (node (lf 3825508361) (lf 1008923975818592300) (lf 3825508361) (lf 3825508361)) (node (lf 1062970472097464460) (lf 1130537658029604902) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443539636) (lf 891802890870849572) (lf 16443539636) (lf 16443539636)) (lf 95668451377198))) (node (node (node (lf 4630814725) (lf 112160387760204) (lf 4630814725) (lf 4630814725)) (node (lf 134702591025301) (lf 918844288031883336) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827037) (lf 1153011673687425032) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 140749836845104) (lf 3277077) (lf 3277077))) (node (node (lf 7527046280383705464964) (lf 1080981567977685078) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 499757) (lf 698139315229851656) (lf 499757) (lf 499757)) (node (lf 6778560549) (lf 76971183046668) (lf 6778560549) (lf 6778560549)) (node (lf 3490125) (lf 1153055658179723332) (lf 3490125) (lf 3490125))) (node (node (lf 101715094446217) (lf 123158993764428) (lf 101715094446217) (lf 101715094446217)) (node (lf 48933166964805) (lf 1098963531162615828) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574767) (lf 1153055654958497812) (lf 69826572574767) (lf 69826572574767)) (lf 109960827043875)) (node (node (lf 59926672416781) (lf 900815588623450158) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513271052884082760) (lf 134150821412912) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1144050111280234678) (lf 1153022670682914852) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 123157517459510))) (node (node (node (lf 1543626759) (lf 1080958478233501740) (lf 1543626759) (lf 1543626759)) (node (lf 93696104730989123407757334) (lf 123159665180758) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820749) (lf 1107960283043069960) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 1062968266563715120) (lf 3309863) (lf 3309863))) (node (node (lf 79724123619464) (lf 1080958478770372652) (lf 79724123619464) (lf 79724123619464)) (node (lf 12819292335) (lf 972862740790706184) (lf 12819292335) (lf 12819292335)) (node (lf 7986798631) (lf 6051198666989325418510) (lf 7986798631) (lf 7986798631)) (node (lf 3391835) (lf 140753326932048) (lf 3391835) (lf 3391835))) (node (node (lf 303139) (lf 131951596896368) (lf 303139) (lf 303139)) (node (lf 13490512009) (lf 137999715532836) (lf 13490512009) (lf 13490512009)) (node (lf 62129856946257) (lf 828744798566744086) (lf 62129856946257) (lf 62129856946257)) (lf 109964250251336)) (node (node (lf 1062952877763625100) (lf 123158188687412) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974708232082422267924) (lf 138001863278660) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056427) (lf 140748494864420) (lf 2056427) (lf 2056427)) (lf 15033983168))) (node (node (node (lf 1122313) (lf 105565331259446) (lf 1122313) (lf 1122313)) (node (lf 466999) (lf 8855401035659521736776) (lf 466999) (lf 466999)) (node (lf 17114587351) (lf 7969885227341442498568) (lf 17114587351) (lf 17114587351)) (node (lf 3424565) (lf 9076680890955053170744) (lf 3424565) (lf 3424565))) (node (node (lf 5704687637) (lf 98966247735348) (lf 5704687637) (lf 5704687637)) (node (lf 1614019) (lf 137998104920076) (lf 1614019) (lf 1614019)) (node (lf 15436906696) (lf 8707745986390446866446) (lf 15436906696) (lf 15436906696)) (lf 3260783)) (node (node (lf 3691372583) (lf 900825490133680172) (lf 3691372583) (lf 3691372583)) (node (lf 59928551710789) (lf 91269867372582) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880243) (lf 9076861016248450646038) (lf 16577880243) (lf 16577880243)) (lf 139651064201342)) (node (node (lf 1071961176664260750) (lf 1008923976355463220) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415303) (lf 138004547862608) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358904033) (lf 1098969576328527910) (lf 141304358904033) (lf 141304358904033)) (lf 112155823800387))))) (node (node (node (node (node (lf 90117) (lf 1144026463994478659) (lf 90117) (lf 90117)) (node (lf 7583703085) (lf 1144037462735044660) (lf 7583703085) (lf 7583703085)) (node (lf 135804116066455) (lf 138005219033168) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304291786944) (lf 828753596270444582) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 84122371432581) (lf 100065222819894) (lf 84122371432581) (lf 84122371432581)) (node (lf 106115288703129) (lf 1080973870054113352) (lf 106115288703129) (lf 106115288703129)) (node (lf 1153045214564942040) (lf 972852292208951304) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408183) (lf 1062950674377605176) (lf 3408183) (lf 3408183))) (node (node (lf 83572884127876) (lf 1144013271600185396) (lf 83572884127876) (lf 83572884127876)) (node (lf 46734412161093) (lf 137998105182220) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726059) (lf 1153052356020912142) (lf 15906726059) (lf 15906726059)) (lf 3482023)) (node (node (lf 1035923583015338118) (lf 7896107278036934131756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162573) (lf 891803996086911014) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679253) (lf 7231871364596804927524) (lf 7852679253) (lf 7852679253)) (lf 105564660326444))) (node (node (node (lf 1597579) (lf 131952335093872) (lf 1597579) (lf 1597579)) (node (lf 64324987297813) (lf 900819989354315830) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622395033) (lf 7305586267904576503816) (lf 123709622395033) (lf 123709622395033)) (node (lf 3227913) (lf 9076861025044543668262) (lf 3227913) (lf 3227913))) (node (node (lf 1155085) (lf 112159850397772) (lf 1155085) (lf 1155085)) (node (lf 2056383) (lf 15033401428) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 7969669056758351577100) (lf 1990891) (lf 1990891)) (node (lf 3342661) (lf 1098986069003206724) (lf 3342661) (lf 3342661))) (node (node (lf 963853893275631750) (lf 12886147196) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12027664485213765386246) (lf 1130493676355878932) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132507057627309) (lf 9002839851673342902292) (lf 132507057627309) (lf 132507057627309)) (lf 3359103)) (node (node (lf 1400875) (lf 1080958476891324460) (lf 1400875) (lf 1400875)) (node (lf 14966907023) (lf 107762541953072) (lf 14966907023) (lf 14966907023)) (node (lf 7986667575) (lf 1098968476816900132) (lf 7986667575) (lf 7986667575)) (lf 963869282075697204))) (node (node (node (lf 10000375941) (lf 10201727100) (lf 10000375941) (lf 10000375941)) (node (lf 9002857884217955877012) (lf 109964048695368) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827027) (lf 7969741112153366380552) (lf 1827027) (lf 1827027)) (node (lf 3391773) (lf 1098986069003108400) (lf 3391773) (lf 3391773))) (node (node (lf 1215997189164187654) (lf 139653010292862) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12685058221) (lf 1130494775062216712) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 8707691942095406694412) (lf 16443613413) (lf 16443613413)) (node (lf 3391829) (lf 1107994367903793222) (lf 3391829) (lf 3391829))) (node (node (lf 972861642219094152) (lf 15033630804) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 48933703852101) (lf 85222217875478) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194343) (lf 7305649325995941199894) (lf 16175194343) (lf 16175194343)) (lf 10939924604)) (node (node (lf 90673421238057828838834188) (lf 1008918478394589230) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16309182611) (lf 17181925424) (lf 16309182611) (lf 16309182611)) (node (lf 7986683961) (lf 891802891542118436) (lf 7986683961) (lf 7986683961)) (lf 109964049014856))) (node (node (node (lf 4765048839) (lf 123156980432942) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669463) (lf 15033958524) (lf 135802102669463) (lf 135802102669463)) (node (lf 1024093) (lf 8707691939896383438856) (lf 1024093) (lf 1024093)) (node (lf 3506473) (lf 1108015258624950320) (lf 3506473) (lf 3506473))) (node (node (lf 1543675923) (lf 900815593186852910) (lf 1543675923) (lf 1543675923)) (node (lf 141300197728441) (lf 1130534357481406472) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892519) (lf 7305649321597894688782) (lf 1892519) (lf 1892519)) (node (lf 3162467) (lf 9076870059731589120088) (lf 3162467) (lf 3162467))) (node (node (lf 1466531) (lf 864790096044785708) (lf 1466531) (lf 1466531)) (node (lf 972888033719779464) (lf 891802896575283236) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1657386792662171696) (lf 7305739397988488773654) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 117657945423939)) (node (node (lf 61026049777679) (lf 1008916279773954100) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106488855) (lf 1071964473856475204) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852565098911132447113276) (lf 9076861023945032040484) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 12885917763)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033983060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282405043) (lf 900825490804768822) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 1108004265991782488) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 1153022670817132582) (lf 3162371) (lf 3162371))) (node (node (lf 684626317392527492) (lf 12886081620) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 499763) (lf 123158993207372) (lf 499763) (lf 499763)) (node (lf 843877) (lf 140746615816200) (lf 843877) (lf 843877)) (node (lf 3359035) (lf 9003074058645175894072) (lf 3359035) (lf 3359035))) (node (node (lf 98966248267908) (lf 100065759363126) (lf 98966248267908) (lf 98966248267908)) (node (lf 97926681115941660810297348) (lf 1071941932861472780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930667) (lf 9002686729286012026900) (lf 68727060930667) (lf 68727060930667)) (lf 3424633)) (node (node (lf 3825524773) (lf 1008918478260371500) (lf 3825524773) (lf 3825524773)) (node (lf 100344827939107644646129676) (lf 972868789379727398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7852564565) (lf 8707610890496253411364) (lf 7852564565) (lf 7852564565)) (lf 123158389948460))) (node (node (node (lf 1089541) (lf 139646433460291) (lf 1089541) (lf 1089541)) (node (lf 93091568007182266614972436) (lf 8855355989767643299894) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1008925627905540248) (lf 7231862342004387381256) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195149) (lf 1153055656166457382) (lf 3195149) (lf 3195149))) (node (node (lf 95117487743115) (lf 1144026465202847820) (lf 95117487743115) (lf 95117487743115)) (node (lf 1400987) (lf 123159664623702) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 738667310071709708) (lf 1990819) (lf 1990819)) (node (lf 3260743) (lf 9002983993249698086980) (lf 3260743) (lf 3260743))) (node (node (lf 963870385950048390) (lf 963880281621315656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14430052551) (lf 828747553519894548) (lf 14430052551) (lf 14430052551)) (node (lf 8855504637150434525356) (lf 9002902902068126203924) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3473791)) (node (node (lf 11745452171) (lf 1008905284254859310) (lf 11745452171) (lf 11745452171)) (node (lf 130855441318030) (lf 10402529328) (lf 130855441318030) (lf 130855441318030)) (node (lf 135805995245751) (lf 7305739405685070168100) (lf 135805995245751) (lf 135805995245751)) (lf 1080962877555081268))) (node (node (node (lf 13221666949) (lf 819749699845537836) (lf 13221666949) (lf 13221666949)) (node (lf 65424767508519) (lf 123158994092108) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728715) (lf 882780298319101960) (lf 1728715) (lf 1728715)) (node (lf 3408159) (lf 1098987168514752560) (lf 3408159) (lf 3408159))) (node (node (lf 9731956871) (lf 810742501127651372) (lf 9731956871) (lf 9731956871)) (node (lf 8523341879) (lf 1130504670667014152) (lf 8523341879) (lf 8523341879)) (node (lf 16443547813) (lf 972854491232206860) (lf 16443547813) (lf 16443547813)) (node (lf 3408215) (lf 9076861042636729712710) (lf 3408215) (lf 3408215))) (node (node (lf 1269907) (lf 123159664853078) (lf 1269907) (lf 1269907)) (node (lf 12101460473106039095364) (lf 972862741730230294) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 17114718443) (lf 8781388851895389683734) (lf 17114718443) (lf 17114718443)) (lf 95668451606574)) (node (node (lf 130304812884133) (lf 1144037462332391470) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327403610181) (lf 1062950677531951160) (lf 64327403610181) (lf 64327403610181)) (node (lf 1693418338862694456) (lf 9076689887159191650340) (lf 1693418338862694456) (lf 1693418338862694456)) (lf 12885590083))) (node (node (node (lf 13355786375) (lf 900818891184865332) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925142) (lf 918844280784126024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523604055) (lf 882780299124572168) (lf 8523604055) (lf 8523604055)) (node (lf 3457325) (lf 140753461166128) (lf 3457325) (lf 3457325))) (node (node (lf 14161191059) (lf 123156980498478) (lf 14161191059) (lf 14161191059)) (node (lf 140750441922748) (lf 698139315498287116) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781959) (lf 8781388847497343172622) (lf 16577781959) (lf 16577781959)) (node (lf 3178861) (lf 9003083094431732973676) (lf 3178861) (lf 3178861))) (node (node (lf 99517413499013) (lf 7896017206044386557996) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679563) (lf 1130533259848810532) (lf 1679563) (lf 1679563)) (node (lf 141303419363565) (lf 9076680872263355498518) (lf 141303419363565) (lf 141303419363565)) (lf 15033630787)) (node (node (lf 96218744414351) (lf 1008918478797242420) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426780905495) (lf 140754334285892) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457101795695841518534718) (lf 828753594659766310) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 139651064529022)))) (node (node (node (node (lf 1335429) (lf 139646433132611) (lf 1335429) (lf 1335429)) (node (lf 16308953267) (lf 123158188703798) (lf 16308953267) (lf 16308953267)) (node (lf 48934106603593) (lf 1108015261108060268) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 9002893904764476096550) (lf 3318163) (lf 3318163))) (node (node (lf 900803498022609028) (lf 12886081660) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1564861) (lf 8855401037858544992332) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 8781713103371979554824) (lf 1925349) (lf 1925349)) (node (lf 3522875) (lf 891820483728162884) (lf 3522875) (lf 3522875))) (node (node (lf 100615582834835) (lf 100065759690806) (lf 100615582834835) (lf 100615582834835)) (node (lf 918844288368394372) (lf 738675560569667598) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129722466349) (lf 8707601874500905631764) (lf 62129722466349) (lf 62129722466349)) (lf 3219847)) (node (node (lf 3825524745) (lf 963864884029325356) (lf 3825524745) (lf 3825524745)) (node (lf 1062970472097464516) (lf 1071947981182058534) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 134706416615604) (lf 1153012775078117412) (lf 134706416615604) (lf 134706416615604)) (lf 819750800632234030))) (node (node (node (lf 4630585349) (lf 100065759854646) (lf 4630585349) (lf 4630585349)) (node (lf 103916265447573) (lf 1080987068085960758) (lf 103916265447573) (lf 103916265447573)) (node (lf 761931) (lf 8707601867903835865096) (lf 761931) (lf 761931)) (node (lf 3244303) (lf 1062950674377408560) (lf 3244303) (lf 3244303))) (node (node (lf 112711552868493) (lf 9664692308) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094074925) (lf 139653010145404) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 828739301008605196) (lf 7315693637) (lf 7315693637)) (node (lf 3490121) (lf 9076861041537218084932) (lf 3490121) (lf 3490121))) (node (node (lf 101715094462601) (lf 1144024266716463176) (lf 101715094462601) (lf 101715094462601)) (node (lf 8486466154191170060422) (lf 85222083919892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 9076770943156391444500) (lf 1957999) (lf 1957999)) (lf 95668451541038)) (node (node (lf 26941055131685) (lf 123158188638254) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 129752774836272) (lf 62127843418185) (lf 62127843418185)) (node (lf 135805189939383) (lf 8781478931584518651940) (lf 135805189939383) (lf 135805189939383)) (lf 105565331415094))) (node (node (node (lf 1543577607) (lf 94567664353324) (lf 1543577607) (lf 1543577607)) (node (lf 93696104730989123407855654) (lf 15033958484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1663131) (lf 1062924286098276360) (lf 1663131) (lf 1663131)) (node (lf 3211559) (lf 134148203872304) (lf 3211559) (lf 3211559))) (node (node (lf 79724190736521) (lf 94568201224236) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953575607) (lf 1130512367248523272) (lf 12953575607) (lf 12953575607)) (node (lf 7449927751) (lf 9003074034455920082956) (lf 7449927751) (lf 7449927751)) (node (lf 3211609) (lf 1098997064119550032) (lf 3211609) (lf 3211609))) (node (node (lf 188431) (lf 131956428963952) (lf 188431) (lf 188431)) (node (lf 110514274869385) (lf 1130494776941264932) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718383) (lf 747680004737122326) (lf 17114718383) (lf 17114718383)) (lf 12886147139)) (node (node (lf 1062944631225090188) (lf 8855256909476329340980) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632900) (lf 140754334187576) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1040507) (lf 1071946878650286116) (lf 1040507) (lf 1040507)) (lf 117660831973462))) (node (node (node (lf 11208417415) (lf 123157383086132) (lf 11208417415) (lf 11208417415)) (node (lf 1515577) (lf 109959484964936) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 9076680864566774104072) (lf 1843423) (lf 1843423)) (node (lf 3309873) (lf 882806687403638840) (lf 3309873) (lf 3309873))) (node (node (lf 1220629) (lf 105565197107252) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 747682759690207244) (lf 581699) (lf 581699)) (node (lf 131956832239816) (lf 1153012773601722382) (lf 131956832239816) (lf 131956832239816)) (node (lf 3162479) (lf 1153056760375722092) (lf 3162479) (lf 3162479))) (node (node (lf 1026915284114751620) (lf 7379517379178834346028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772246155) (lf 1130538757407031332) (lf 15772246155) (lf 15772246155)) (node (lf 7986913395) (lf 1107967979624726550) (lf 7986913395) (lf 7986913395)) (lf 13087473788)) (node (node (lf 855780147877691534) (lf 123157382594612) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441748167) (lf 140754334302278) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445881521099733975230) (lf 972868784883105830) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 123158725681224)))) (node (node (node (node (lf 1335431) (lf 15033401411) (lf 1335431) (lf 1335431)) (node (lf 29140480991253) (lf 900819986669961270) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549287205854937160) (lf 140753998405750) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3514795) (lf 9076689888258703278118) (lf 3514795) (lf 3514795))) (node (node (lf 11476770955) (lf 123158725263432) (lf 11476770955) (lf 11476770955)) (node (lf 2056381) (lf 1080976069077368908) (lf 2056381) (lf 2056381)) (node (lf 1925351) (lf 1153056753664835592) (lf 1925351) (lf 1925351)) (node (lf 3195205) (lf 9076689904751377694788) (lf 3195205) (lf 3195205))) (node (node (lf 118209782161559) (lf 12886147156) (lf 118209782161559) (lf 118209782161559)) (node (lf 1630279) (lf 1098963530759962638) (lf 1630279) (lf 1630279)) (node (lf 132507057873069) (lf 1098959680723877908) (lf 132507057873069) (lf 132507057873069)) (lf 3441021)) (node (node (lf 3825606665) (lf 8855401020266358947884) (lf 3825606665) (lf 3825606665)) (node (lf 8707854107422429315212) (lf 1130538757541249062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 90165322580004) (lf 2023543) (lf 2023543)) (lf 1144009973803499566))) (node (node (node (lf 9463472261) (lf 10201727060) (lf 9463472261) (lf 9463472261)) (node (lf 6936804533563976614036) (lf 109964048367688) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 747672308155727880) (lf 1810643) (lf 1810643)) (node (lf 3162391) (lf 891820483057057840) (lf 3162391) (lf 3162391))) (node (node (lf 918828891648401546) (lf 117657408864342) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8389107757) (lf 698140414741495816) (lf 8389107757) (lf 8389107757)) (node (lf 1941733) (lf 972854491231944716) (lf 1941733) (lf 1941733)) (node (lf 3178833) (lf 1153056757691367492) (lf 3178833) (lf 3178833))) (node (node (lf 119307280490633) (lf 1080976070956417100) (lf 119307280490633) (lf 119307280490633)) (node (lf 40136939708425) (lf 1130537656821645332) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143666995246) (lf 6125057705276382412822) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 112163273441356)) (node (node (lf 59926403915789) (lf 7896107279136445759534) (lf 59926403915789) (lf 59926403915789)) (node (lf 184725470322760) (lf 138005084799024) (lf 184725470322760) (lf 184725470322760)) (node (lf 1112522164304265398) (lf 7305793448880598712356) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 123158390030390))) (node (node (node (lf 2617368583) (lf 94567664681004) (lf 2617368583) (lf 2617368583)) (node (lf 101717107957927) (lf 1080981571198910550) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369941) (lf 140746615554056) (lf 8389369941) (lf 8389369941)) (node (lf 3326247) (lf 1098997064119550000) (lf 3326247) (lf 3326247))) (node (node (lf 9731948684) (lf 94568201551916) (lf 9731948684) (lf 9731948684)) (node (lf 17114325175) (lf 1130522262853320712) (lf 17114325175) (lf 17114325175)) (node (lf 6912794663) (lf 6051207674188580175886) (lf 6912794663) (lf 6912794663)) (node (lf 3440987) (lf 1108016358136594512) (lf 3440987) (lf 3440987))) (node (node (lf 319523) (lf 1144046256949018736) (lf 319523) (lf 319523)) (node (lf 14564270277) (lf 828752501791981604) (lf 14564270277) (lf 14564270277)) (node (lf 62129856946225) (lf 891795194289455126) (lf 62129856946225) (lf 62129856946225)) (lf 112163273506892)) (node (node (lf 1433647) (lf 1080969475765698612) (lf 1433647) (lf 1433647)) (node (lf 102762974726246480931749908) (lf 972885282054144068) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14020088513050675347548) (lf 8707836070477622345764) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 131954281570416))) (node (node (node (lf 1188989884648439812) (lf 918834389206007862) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 466997) (lf 963880279742267464) (lf 466997) (lf 466997)) (node (lf 2089183) (lf 8707754990291166740488) (lf 2089183) (lf 2089183)) (node (lf 3473717) (lf 891813886658396216) (lf 3473717) (lf 3473717))) (node (node (lf 10182981059645083369476) (lf 963869286505037876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1630403) (lf 828747552983023628) (lf 1630403) (lf 1630403)) (node (lf 16108011720) (lf 8707754993589701623822) (lf 16108011720) (lf 16108011720)) (lf 3285391)) (node (node (lf 88859811120685952352403462) (lf 918839888643194924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 137999849750566) (lf 42336231399437) (lf 42336231399437)) (node (lf 16309182643) (lf 9076870023447705403414) (lf 16309182643) (lf 16309182643)) (lf 783720904101576748)) (node (node (lf 1071961176664227982) (lf 8855401024664405458996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441649815) (lf 130852286480464) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358904001) (lf 1107976775717486630) (lf 141304358904001) (lf 141304358904001)) (lf 963882476215304259))))) (node (node (node (node (node (lf 155653) (lf 1144026468625399884) (lf 155653) (lf 155653)) (node (lf 1369155862660497452) (lf 1080962874937835572) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9076798002144061571270) (lf 17181139024) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304291655872) (lf 8707691956389057855526) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 110510650499205) (lf 1144014370574942262) (lf 110510650499205) (lf 110510650499205)) (node (lf 105565532897460) (lf 9372026963314640552008) (lf 105565532897460) (lf 105565532897460)) (node (lf 140752589668572) (lf 1062924286098538504) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424567) (lf 1098979471933440056) (lf 3424567) (lf 3424567))) (node (node (lf 98966248267922) (lf 105565331324982) (lf 98966248267922) (lf 98966248267922)) (node (lf 97926681115943860034904130) (lf 972862741059141644) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040943819) (lf 9076897040647423164430) (lf 16040943819) (lf 16040943819)) (lf 3252619)) (node (node (lf 1035927981061849222) (lf 1008916279237083180) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 1130512369261789222) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389566565) (lf 7305658340891777351716) (lf 8389566565) (lf 8389566565)) (lf 918828892922937388))) (node (node (node (lf 1335443) (lf 131949717749827) (lf 1335443) (lf 1335443)) (node (lf 93089501971846011145191444) (lf 9371846809433940754486) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159866687688) (lf 8707538817509052563464) (lf 123159866687688) (lf 123159866687688)) (node (lf 3260681) (lf 1153051258119880742) (lf 3260681) (lf 3260681))) (node (node (lf 5167489035) (lf 963882480107700300) (lf 5167489035) (lf 5167489035)) (node (lf 1466539) (lf 139653010145364) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 6789140486433576091660) (lf 1925315) (lf 1925315)) (node (lf 3162439) (lf 1107993268392165444) (lf 3162439) (lf 3162439))) (node (node (lf 963870386017198226) (lf 139650862874750) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12027736542807803314182) (lf 747682760227078164) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307497500845) (lf 7969876226739257507860) (lf 130307497500845) (lf 130307497500845)) (lf 3383707)) (node (node (lf 3154485291) (lf 9372026947921477763116) (lf 3154485291) (lf 3154485291)) (node (lf 16040648847) (lf 138001863180336) (lf 16040648847) (lf 16040648847)) (node (lf 69826975031351) (lf 1107975676205858852) (lf 69826975031351) (lf 69826975031351)) (lf 123157383241780))) (node (node (node (lf 11074117765) (lf 139648178454654) (lf 11074117765) (lf 11074117765)) (node (lf 9002857885867424645268) (lf 1144024269400817736) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827019) (lf 8707610875103090622472) (lf 1827019) (lf 1827019)) (node (lf 3490077) (lf 1107993268392067120) (lf 3490077) (lf 3490077))) (node (node (lf 96216999387275) (lf 131951060025456) (lf 96216999387275) (lf 96216999387275)) (node (lf 1564735) (lf 85221278351368) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 7969876222341210996748) (lf 15906676933) (lf 15906676933)) (node (lf 3424597) (lf 140750776565830) (lf 3424597) (lf 3424597))) (node (node (lf 972878684850667668) (lf 131951596798036) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 44535120437257) (lf 137998776008726) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114734831) (lf 738672807629848598) (lf 17114734831) (lf 17114734831)) (lf 13087408252)) (node (node (lf 90673421238059478307602444) (lf 1008923975952810030) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1089988771729391762) (lf 882806692436803640) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852466233) (lf 7969885242734605287460) (lf 7852466233) (lf 7852466233)) (lf 109964048269379))) (node (node (node (lf 9597689991) (lf 1080959577745129518) (lf 9597689991) (lf 9597689991)) (node (lf 135801968320663) (lf 139653010686078) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305037) (lf 9076626821371245559816) (lf 15101305037) (lf 15101305037)) (node (lf 3522857) (lf 140753326932016) (lf 3522857) (lf 3522857))) (node (node (lf 3422740499) (lf 918829991696367662) (lf 3422740499) (lf 3422740499)) (node (lf 106115624304824) (lf 1107970729612066824) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577847527) (lf 738668409583337486) (lf 16577847527) (lf 16577847527)) (node (lf 3195235) (lf 9076897081329353392216) (lf 3195235) (lf 3195235))) (node (node (lf 1351717) (lf 7379508371979579588652) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 90170356006948) (lf 1663051) (lf 1663051)) (node (lf 1657386792661942320) (lf 828744800177422358) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 117660831645782)) (node (node (lf 91276186993368266130636814) (lf 8855337974269622157364) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 65426915254295) (lf 1107993270875504708) (lf 65426915254295) (lf 65426915254295)) (node (lf 2089087) (lf 9076897052742051069988) (lf 2089087) (lf 2089087)) (lf 13087801468)))) (node (node (node (node (lf 1106053) (lf 131948912214083) (lf 1106053) (lf 1106053)) (node (lf 12148170899) (lf 918839889314283574) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 140754334449752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3187075) (lf 7305793449980110340134) (lf 3187075) (lf 3187075))) (node (node (lf 900799099506311300) (lf 117660630253654) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 516147) (lf 1080976068271833164) (lf 516147) (lf 516147)) (node (lf 876647) (lf 8707836055084459556872) (lf 876647) (lf 876647)) (node (lf 3391803) (lf 9076861034940148318264) (lf 3391803) (lf 3391803))) (node (node (lf 1237015) (lf 963870386016665654) (lf 1237015) (lf 1237015)) (node (lf 97926681115943859833552900) (lf 1098963530625744908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129722712109) (lf 738671705970737172) (lf 62129722712109) (lf 62129722712109)) (lf 3449251)) (node (node (lf 2617548809) (lf 8855355984270085161004) (lf 2617548809) (lf 2617548809)) (node (lf 100344827939109294114897932) (lf 1130522264866586662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7852433461) (lf 8781397866791225835556) (lf 7852433461) (lf 7852433461)) (lf 94568939749420))) (node (node (node (lf 872488965) (lf 94568201715756) (lf 872488965) (lf 872488965)) (node (lf 93091568025198314593222676) (lf 918834387863830582) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159866572952) (lf 7305649318299359805448) (lf 123159866572952) (lf 123159866572952)) (node (lf 3244301) (lf 1153056755678101542) (lf 3244301) (lf 3244301))) (node (node (lf 112709673787531) (lf 117657408553044) (lf 112709673787531) (lf 112709673787531)) (node (lf 2056363) (lf 1144037465016746070) (lf 2056363) (lf 2056363)) (node (lf 8929278100447367282850) (lf 7969732107153134878732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293511) (lf 9076770969544670511172) (lf 3293511) (lf 3293511))) (node (node (lf 84122774184073) (lf 123158725328968) (lf 84122774184073) (lf 84122774184073)) (node (lf 13490512007) (lf 1130504671472320532) (lf 13490512007) (lf 13490512007)) (node (lf 1080994218401956012) (lf 972858889278717972) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3506559)) (node (node (lf 15772016811) (lf 7379517380278345973806) (lf 15772016811) (lf 15772016811)) (node (lf 130856783528078) (lf 16844980272) (lf 130856783528078) (lf 130856783528078)) (node (lf 140204310323415) (lf 828752496758816804) (lf 140204310323415) (lf 140204310323415)) (lf 98966986260532))) (node (node (node (lf 13221798021) (lf 105564660170796) (lf 13221798021) (lf 13221798021)) (node (lf 65424767508503) (lf 1080976073640771660) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056403) (lf 891787497708060680) (lf 2056403) (lf 2056403)) (node (lf 3440927) (lf 140750776483888) (lf 3440927) (lf 3440927))) (node (node (lf 11745239183) (lf 105564660236332) (lf 11745239183) (lf 11745239183)) (node (lf 516143) (lf 882790748243132424) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 1062926485121794060) (lf 15369543845) (lf 15369543845)) (node (lf 3424599) (lf 9076897071433748742214) (lf 3424599) (lf 3424599))) (node (node (lf 1269899) (lf 1080981568514555990) (lf 1269899) (lf 1269899)) (node (lf 12101460473106039095304) (lf 1107970730551590934) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 17114718439) (lf 9002749780780306956310) (lf 17114718439) (lf 17114718439)) (lf 98966986489908)) (node (node (lf 130303739076749) (lf 7379517383576880857140) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 1071957876786708536) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716105588792) (lf 1153030367264423972) (lf 206716105588792) (lf 206716105588792)) (lf 13087801428))) (node (node (node (lf 10134610055) (lf 918833289694380084) (lf 10134610055) (lf 10134610055)) (node (lf 9076626847213796245654) (lf 963880277192114248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778327) (lf 7969876220142187741192) (lf 778327) (lf 778327)) (node (lf 3359023) (lf 140753863868464) (lf 3359023) (lf 3359023))) (node (node (lf 12013723795) (lf 1080959578282000430) (lf 12013723795) (lf 12013723795)) (node (lf 140750441922744) (lf 698140415009931276) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781927) (lf 9002749776382260445198) (lf 16577781927) (lf 16577781927)) (node (lf 3195245) (lf 9076870070726705397868) (lf 3195245) (lf 3195245))) (node (node (lf 125906229502117) (lf 1008905284120641580) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980235) (lf 1071946881670430756) (lf 13758980235) (lf 13758980235)) (node (lf 17248952559) (lf 8707754997987748134934) (lf 17248952559) (lf 17248952559)) (lf 15033983128)) (node (node (lf 131403384971431) (lf 8855355988668131672116) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151174) (lf 138001997496390) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304358953199) (lf 882796790993518630) (lf 141304358953199) (lf 141304358953199)) (lf 109956800512067)))) (node (node (node (node (lf 1597573) (lf 1080981565829988419) (lf 1597573) (lf 1597573)) (node (lf 16308920467) (lf 1080969475899916342) (lf 16308920467) (lf 16308920467)) (node (lf 5973401685) (lf 1130538762238869612) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 9076680881059448520742) (lf 3350935) (lf 3350935))) (node (node (lf 1138699) (lf 139650862809214) (lf 1138699) (lf 1138699)) (node (lf 1548467) (lf 1080987069562355788) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 9076861008551869251592) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935))) (node (node (lf 118207768879251) (lf 1144014371111813174) (lf 118207768879251) (lf 118207768879251)) (node (lf 8412634141899923931268) (lf 1130493675953225742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68726792233005) (lf 9002749779680795328532) (lf 68726792233005) (lf 68726792233005)) (lf 3375485)) (node (node (lf 3825606693) (lf 123156845723692) (lf 3825606693) (lf 3825606693)) (node (lf 990904631520952460) (lf 1130534359494672422) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443654324) (lf 828752495148138532) (lf 16443654324) (lf 16443654324)) (lf 105564794544174))) (node (node (node (lf 4630618117) (lf 12886147216) (lf 4630618117) (lf 4630618117)) (node (lf 101716973625493) (lf 123157517140022) (lf 101716973625493) (lf 101716973625493)) (node (lf 680011) (lf 9002749773083725561864) (lf 680011) (lf 680011)) (node (lf 3326223) (lf 1098979471933243440) (lf 3326223) (lf 3326223))) (node (node (lf 774698310208405636) (lf 139647641436244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 499765) (lf 1144046255204171888) (lf 499765) (lf 499765)) (node (lf 7315693605) (lf 882782497342357516) (lf 7315693605) (lf 7315693605)) (node (lf 3539273) (lf 1153051260133146692) (lf 3539273) (lf 3539273))) (node (node (lf 119307280507017) (lf 112160387268684) (lf 119307280507017) (lf 119307280507017)) (node (lf 1646665) (lf 1062934734143586324) (lf 1646665) (lf 1646665)) (node (lf 62129856929839) (lf 9003074038853966594068) (lf 62129856929839) (lf 62129856929839)) (lf 98966986424372)) (node (node (lf 26941055082509) (lf 105564794224686) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271052884082760) (lf 138004547862576) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1144050111280365782) (lf 9002839860469435924516) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 918841538581725238))) (node (node (node (lf 2617319431) (lf 963864887921655852) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407855638) (lf 131954281152596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 1071931485487235080) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227943) (lf 135247849717808) (lf 3227943) (lf 3227943))) (node (node (lf 79724123619464) (lf 963864888458526764) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953575599) (lf 85221278613512) (lf 12953575599) (lf 12953575599)) (node (lf 7449927719) (lf 9076861010750892507148) (lf 7449927719) (lf 7449927719)) (node (lf 3277145) (lf 140751984590928) (lf 3277145) (lf 3277145))) (node (node (lf 778263) (lf 15033630844) (lf 778263) (lf 778263)) (node (lf 14564270279) (lf 90170355744804) (lf 14564270279) (lf 14564270279)) (node (lf 9372026984762366017710) (lf 7305658333195195957270) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 13087801496)) (node (node (lf 1062952877763674252) (lf 900825490670551092) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762089264516544363790356) (lf 1130512371275055172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2089211) (lf 1098968476817162276) (lf 2089211) (lf 2089211)) (lf 15033958563))) (node (node (node (lf 13355901063) (lf 98965711192116) (lf 13355901063) (lf 13355901063)) (node (lf 3825655861) (lf 1144024264971288648) (lf 3825655861) (lf 3825655861)) (node (lf 17114603743) (lf 1153029265873731592) (lf 17114603743) (lf 17114603743)) (node (lf 3375413) (lf 8707746009480191049784) (lf 3375413) (lf 3375413))) (node (node (lf 5704425491) (lf 900818891721736244) (lf 5704425491) (lf 5704425491)) (node (lf 614467) (lf 1130494775330652172) (lf 614467) (lf 614467)) (node (lf 16108011748) (lf 140747018207246) (lf 16108011748) (lf 16108011748)) (node (lf 3211631) (lf 1153056760912593012) (lf 3211631) (lf 3211631))) (node (node (lf 1026919682161262724) (lf 7527091331768779194412) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 140748495478820) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 9002983967960930648086) (lf 16577896691) (lf 16577896691)) (lf 139648916717694)) (node (node (lf 1071961176664260774) (lf 1080962874132299828) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415315) (lf 138003205521488) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445881521099197104318) (lf 1062940778772693030) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 109959484866627)))) (node (node (node (node (lf 1597575) (lf 15033983100) (lf 1597575) (lf 1597575)) (node (lf 31339638464533) (lf 7896107283534492270646) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 140754334695542) (lf 123709622509769) (lf 123709622509769)) (node (lf 3547567) (lf 1071947978161913894) (lf 3547567) (lf 3547567))) (node (node (lf 13624254603) (lf 1080973871396290632) (lf 13624254603) (lf 13624254603)) (node (lf 1564851) (lf 9372026965513663807564) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 6051171644292049518604) (lf 1990887) (lf 1990887)) (node (lf 3227973) (lf 1153030369411907652) (lf 3227973) (lf 3227973))) (node (node (lf 118209782145171) (lf 117660630319190) (lf 118209782145171) (lf 118209782145171)) (node (lf 56630687899719) (lf 140754333843470) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307900154029) (lf 140747420860436) (lf 130307900154029) (lf 130307900154029)) (lf 3473789)) (node (node (lf 1333096278577676296) (lf 1080987067414872108) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1062970472097415308) (lf 140754334040102) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523800663) (lf 972867685371478052) (lf 8523800663) (lf 8523800663)) (lf 819754099167117364))) (node (node (node (lf 10000343173) (lf 117657945899094) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424759972) (lf 963880284305670216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810635) (lf 7231871349203642138632) (lf 1810635) (lf 1810635)) (node (lf 3211543) (lf 107757508788272) (lf 3211543) (lf 3211543))) (node (node (lf 918828891447050372) (lf 1144031962760986710) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1024061) (lf 738675560167014408) (lf 1024061) (lf 1024061)) (node (lf 2007269) (lf 1098955282677366796) (lf 2007269) (lf 2007269)) (node (lf 3211601) (lf 972886377069412422) (lf 3211601) (lf 3211601))) (node (node (lf 119309428007061) (lf 112160387596364) (lf 119309428007061) (lf 119309428007061)) (node (lf 48933703852103) (lf 1107970730417373204) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503584177088541573166) (lf 738672805482364950) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 13087408212)) (node (node (lf 90671650296583557193433100) (lf 1008916279371300910) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839167571) (lf 135250333057072) (lf 5839167571) (lf 5839167571)) (node (lf 1144050110474928310) (lf 882795692287361060) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 100066497888310))) (node (node (node (lf 4764852231) (lf 1144008873016803372) (lf 4764852231) (lf 4764852231)) (node (lf 135802102669491) (lf 117660630089814) (lf 135802102669491) (lf 135802102669491)) (node (lf 761941) (lf 7231952413996934955016) (lf 761941) (lf 761941)) (node (lf 3375401) (lf 1108004263508508720) (lf 3375401) (lf 3375401))) (node (node (lf 9731948680) (lf 1144008873553674284) (lf 9731948680) (lf 9731948680)) (node (lf 17114325167) (lf 1062934733338279944) (lf 17114325167) (lf 17114325167)) (node (lf 1958119) (lf 6125057700878335901710) (lf 1958119) (lf 1958119)) (node (lf 3490139) (lf 140753863868496) (lf 3490139) (lf 3490139))) (node (node (lf 1351843) (lf 139648178307196) (lf 1351843) (lf 1351843)) (node (lf 119310502109321) (lf 1130504672546062372) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856716849) (lf 1098960780235505686) (lf 62129856716849) (lf 62129856716849)) (lf 10939990100)) (node (node (lf 26941189316623) (lf 105565196877876) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400518164) (lf 1130522266879852612) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14020088513050675347516) (lf 9002983975657512042532) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 131954281152579))) (node (node (node (lf 84122371432583) (lf 963870385479794742) (lf 84122371432583) (lf 84122371432583)) (node (lf 106115288719541) (lf 1080987069293920328) (lf 106115288719541) (lf 106115288719541)) (node (lf 141302345474265) (lf 9002902895471056437256) (lf 141302345474265) (lf 141302345474265)) (node (lf 3506485) (lf 8707755016679445807160) (lf 3506485) (lf 3506485))) (node (node (lf 99516071190675) (lf 123157383151668) (lf 99516071190675) (lf 99516071190675)) (node (lf 1663171) (lf 882790748511567884) (lf 1663171) (lf 1663171)) (node (lf 16107995336) (lf 1062927584633421838) (lf 16107995336) (lf 16107995336)) (lf 3309935)) (node (node (lf 100617059360903) (lf 123158188621868) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710733) (lf 828753601303609382) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224480056519836713138) (lf 9076897045045469675542) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 878297596391964716)) (node (node (lf 3288719405) (lf 963869284625989684) (lf 3288719405) (lf 3288719405)) (node (lf 135804250415255) (lf 138004682096720) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358772929) (lf 140748628820006) (lf 141304358772929) (lf 141304358772929)) (lf 963882483530252364))))) (node (node (node (node (node (lf 286731) (lf 117653516222531) (lf 286731) (lf 286731)) (node (lf 1466419) (lf 9372026952319524274228) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 17181925456) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1157564758318907584) (lf 9002839861568947552294) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 110511187370117) (lf 109964048859208) (lf 110511187370117) (lf 110511187370117)) (node (lf 101717040857240) (lf 1144024264971616328) (lf 101717040857240) (lf 101717040857240)) (node (lf 140752589668568) (lf 1098953083654373384) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473719) (lf 1107986671322398776) (lf 3473719) (lf 3473719))) (node (node (lf 810731505810817156) (lf 900819991233364022) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97926090784102505085681668) (lf 1062934733606715404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224444023324234301610) (lf 6051207677487115059220) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375481)) (node (node (lf 8486322024707295297670) (lf 8855337969871575646252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947140) (lf 91269867634726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389566549) (lf 747687703466000420) (lf 8389566549) (lf 8389566549)) (lf 918841537910636588))) (node (node (node (lf 1597587) (lf 1144046255204073539) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593337380) (lf 918834385179476022) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159866687640) (lf 9002686722688942260232) (lf 123159866687640) (lf 123159866687640)) (node (lf 3326217) (lf 1153052357631524902) (lf 3326217) (lf 3326217))) (node (node (lf 5167751181) (lf 1080976070419546188) (lf 5167751181) (lf 5167751181)) (node (lf 1466523) (lf 131949717749844) (lf 1466523) (lf 1466523)) (node (lf 1925283) (lf 7231862344203410636812) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 140750642348100) (lf 3211591) (lf 3211591))) (node (node (lf 7896026202252887867526) (lf 918844285347528776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 98531217821732469624815622) (lf 85222083657748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080994218402152652) (lf 9002893894868871446548) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3408255)) (node (node (lf 11745468587) (lf 1144008871808827436) (lf 11745468587) (lf 11745468587)) (node (lf 130856783528134) (lf 108862053597232) (lf 130856783528134) (lf 130856783528134)) (node (lf 140204310421719) (lf 140748494602276) (lf 140204310421719) (lf 140204310421719)) (lf 123157382455348))) (node (node (node (lf 13221601413) (lf 783720902826508332) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 112163071623244) (lf 1499191) (lf 1499191)) (node (lf 2056415) (lf 9002758780282980319240) (lf 2056415) (lf 2056415)) (node (lf 3522845) (lf 140750642249776) (lf 3522845) (lf 3522845))) (node (node (lf 9731956875) (lf 1144046256412147824) (lf 9731956875) (lf 9731956875)) (node (lf 4228309039) (lf 137997836484616) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 9002893890470824935436) (lf 15906676901) (lf 15906676901)) (node (lf 3539285) (lf 9002983994349209714758) (lf 3539285) (lf 3539285))) (node (node (lf 972878684850667656) (lf 10201563220) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 48933166948361) (lf 882790749182656534) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203907735727) (lf 7969732112650693017622) (lf 140203907735727) (lf 140203907735727)) (lf 139647641436227)) (node (node (lf 95119232770189) (lf 1080987067549089838) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369477) (lf 1130512370469748792) (lf 48933972369477) (lf 48933972369477)) (node (lf 206716105818200) (lf 8707755005684329529380) (lf 206716105818200) (lf 206716105818200)) (lf 112163071557699))) (node (node (node (lf 10134560903) (lf 1144009972528431150) (lf 10134560903) (lf 10134560903)) (node (lf 7010591510958326464662) (lf 131954281250928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034196172) (lf 1153022668803866632) (lf 15034196172) (lf 15034196172)) (node (lf 3375405) (lf 1099009158747635760) (lf 3375405) (lf 3375405))) (node (node (lf 10134659219) (lf 95667712852014) (lf 10134659219) (lf 10134659219)) (node (lf 1153027620231151800) (lf 140747891343368) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 7969732108252646506510) (lf 16040911047) (lf 16040911047)) (node (lf 3309923) (lf 1153055659521900632) (lf 3309923) (lf 3309923))) (node (node (lf 3557138469) (lf 7527082324569524437036) (lf 3557138469) (lf 3557138469)) (node (lf 7181279307) (lf 1130522264732368932) (lf 7181279307) (lf 7181279307)) (node (lf 1657386792527724592) (lf 7969876227838769135638) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 15033630755)) (node (node (lf 91277957943850287122169894) (lf 900818889842688052) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 47834326425623) (lf 1107993268728021060) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093884496544902398014) (lf 1153055656032239652) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 139650862964862)))) (node (node (node (node (lf 1138821) (lf 10939760724) (lf 1138821) (lf 1138821)) (node (lf 16308936883) (lf 105565330767926) (lf 16308936883) (lf 16308936883)) (node (lf 9076798001593970114710) (lf 1071986464089030764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 882796791798988838) (lf 3195139) (lf 3195139))) (node (node (lf 900803497552822404) (lf 15033958544) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 417835) (lf 1144026463994544204) (lf 417835) (lf 417835)) (node (lf 106994141370981130044981282) (lf 9002983960264349253640) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440955) (lf 1153051259327840312) (lf 3440955) (lf 3440955))) (node (node (lf 5838921751) (lf 123157517369398) (lf 5838921751) (lf 5838921751)) (node (lf 112713432342661) (lf 1107970729880502284) (lf 112713432342661) (lf 112713432342661)) (node (lf 68727060930637) (lf 7305649324896429572116) (lf 68727060930637) (lf 68727060930637)) (lf 3506553)) (node (node (lf 3825606695) (lf 918828890305691692) (lf 3825606695) (lf 3825606695)) (node (lf 112713566560397) (lf 1062940781927301158) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727329169461) (lf 9002758795676143108132) (lf 68727329169461) (lf 68727329169461)) (lf 1144008874291871788))) (node (node (node (lf 1409359877) (lf 95667713343534) (lf 1409359877) (lf 1409359877)) (node (lf 101716973740197) (lf 123157516812342) (lf 101716973740197) (lf 101716973740197)) (node (lf 778333) (lf 738665111048454152) (lf 778333) (lf 778333)) (node (lf 3162383) (lf 882806686598234160) (lf 3162383) (lf 3162383))) (node (node (lf 95117487743109) (lf 15033565268) (lf 95117487743109) (lf 95117487743109)) (node (lf 9224227824150015983770) (lf 131956428734576) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 9002749775282748817420) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 1153040265016705092) (lf 3342663) (lf 3342663))) (node (node (lf 101715094462613) (lf 1080973871933161544) (lf 101715094462613) (lf 101715094462613)) (node (lf 15503909063) (lf 882790749048438804) (lf 15503909063) (lf 15503909063)) (node (lf 1067481769849749676) (lf 1098959680724140052) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 94568939913260)) (node (node (lf 15771984011) (lf 1008906383766503470) (lf 15771984011) (lf 15771984011)) (node (lf 130856783495310) (lf 118757658394672) (lf 130856783495310) (lf 130856783495310)) (node (lf 140204310323383) (lf 7969822192339821985828) (lf 140204310323383) (lf 140204310323383)) (lf 98964368547892))) (node (node (node (lf 7231862348606289805445) (lf 900814493138354220) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 65424633159703) (lf 112163071950924) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728667) (lf 74772159791112) (lf 1728667) (lf 1728667)) (node (lf 3490079) (lf 118753162035248) (lf 3490079) (lf 3490079))) (node (node (lf 11745222795) (lf 900814493675225132) (lf 11745222795) (lf 11745222795)) (node (lf 8523341871) (lf 1130511267736879112) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 1098955282677628940) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 1153055658313941062) (lf 3490135) (lf 3490135))) (node (node (lf 172045) (lf 117657945735254) (lf 172045) (lf 172045)) (node (lf 119310502125765) (lf 140754333909014) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203773452463) (lf 9076536757075279380502) (lf 140203773452463) (lf 140203773452463)) (lf 100066498117686)) (node (node (lf 846771849111306380) (lf 819754093865517108) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610133) (lf 1130537659237564472) (lf 64327403610133) (lf 64327403610133)) (node (lf 206715971371064) (lf 972867685371740196) (lf 206715971371064) (lf 206715971371064)) (lf 117660630409302))) (node (node (node (lf 11208351879) (lf 98965710864436) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651826838) (lf 123158724771912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1040479) (lf 8707745983091911983112) (lf 1040479) (lf 1040479)) (node (lf 3408175) (lf 140753998102576) (lf 3408175) (lf 3408175))) (node (node (lf 14161207443) (lf 95667713179694) (lf 14161207443) (lf 14161207443)) (node (lf 140750441906360) (lf 738675560435449868) (lf 140750441906360) (lf 140750441906360)) (node (lf 15503777959) (lf 9076536752677232869390) (lf 15503777959) (lf 15503777959)) (node (lf 3309933) (lf 9076897092324469669996) (lf 3309933) (lf 3309933))) (node (node (lf 810742502000967812) (lf 8855247897879028072492) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1925323) (lf 1130534359360454692) (lf 1925323) (lf 1925323)) (node (lf 17248952557) (lf 9002902903167637831702) (lf 17248952557) (lf 17248952557)) (lf 10939990140)) (node (node (lf 131404458746023) (lf 918833288352202804) (lf 131404458746023) (lf 131404458746023)) (node (lf 103366625961301253300994070) (lf 1130522267014070342) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445881521099734106334) (lf 891803990382477350) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 963880282359513160)))) (node (node (node (node (lf 1138823) (lf 117656066375747) (lf 1138823) (lf 1138823)) (node (lf 8929043885775664726162) (lf 105565331095606) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401673) (lf 1108016360619688046) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 891803991053746214) (lf 3449251) (lf 3449251))) (node (node (lf 1006739467) (lf 918844284810657864) (lf 1006739467) (lf 1006739467)) (node (lf 1548459) (lf 123158993535052) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 1153051256106614792) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 8707755023276515573828) (lf 3547567) (lf 3547567))) (node (node (lf 100615582834823) (lf 109964048924744) (lf 100615582834823) (lf 100615582834823)) (node (lf 1026930679425286276) (lf 828747553117241358) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110016382146554406048989228) (lf 7231871355800711905300) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391869)) (node (node (lf 3288637449) (lf 94566322176044) (lf 3288637449) (lf 3288637449)) (node (lf 1062962225558880396) (lf 1098969578946330662) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 134706416615604) (lf 882795691481890852) (lf 134706416615604) (lf 134706416615604)) (lf 123158389964846))) (node (node (node (lf 4630683653) (lf 109961364504648) (lf 4630683653) (lf 4630683653)) (node (lf 134702591025317) (lf 1144037462869262390) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844770111562) (lf 9076536749378697986056) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3195157) (lf 1107986671322202160) (lf 3195157) (lf 3195157))) (node (node (lf 918813498284261508) (lf 123159664787542) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8389107765) (lf 698134917183275016) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 891789696731316236) (lf 7852564549) (lf 7852564549)) (node (lf 3457357) (lf 9076897070334237114436) (lf 3457357) (lf 3457357))) (node (node (lf 119309428007063) (lf 963882480644571212) (lf 119309428007063) (lf 119309428007063)) (node (lf 44535120453701) (lf 1071941933398343700) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856897071) (lf 9076861015148939018260) (lf 62129856897071) (lf 62129856897071)) (lf 12886237328)) (node (node (lf 59926672416805) (lf 1144019870146347054) (lf 59926672416805) (lf 59926672416805)) (node (lf 184723389907016) (lf 138004682096688) (lf 184723389907016) (lf 184723389907016)) (node (lf 1144050111280365750) (lf 9076626836764408348708) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 963870386754863158))) (node (node (node (lf 4764803079) (lf 123156846215212) (lf 4764803079) (lf 4764803079)) (node (lf 93696104703966975552176150) (lf 12885917780) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810525) (lf 1098953083654111240) (lf 1810525) (lf 1810525)) (node (lf 3260711) (lf 17180524592) (lf 3260711) (lf 3260711))) (node (node (lf 79724123619464) (lf 123156846280748) (lf 79724123619464) (lf 79724123619464)) (node (lf 17114341567) (lf 137997836746760) (lf 17114341567) (lf 17114341567)) (node (lf 7986798663) (lf 1153051256375050252) (lf 7986798663) (lf 7986798663)) (node (lf 3359067) (lf 1108015258624950352) (lf 3359067) (lf 3359067))) (node (node (lf 1288081174635397134) (lf 139653010358398) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 119310502125705) (lf 90168208261156) (lf 119310502125705) (lf 119310502125705)) (node (lf 1974385) (lf 9076545764274534137878) (lf 1974385) (lf 1974385)) (lf 109962102767688)) (node (node (lf 8707709974640019669132) (lf 105565196550196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632852) (lf 107762542051396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056435) (lf 1107975676206120996) (lf 2056435) (lf 2056435)) (lf 15033958467))) (node (node (node (lf 13356032135) (lf 1144013271063314484) (lf 13356032135) (lf 13356032135)) (node (lf 3825655861) (lf 1008923977697640520) (lf 3825655861) (lf 3825655861)) (node (lf 1827031) (lf 891787498379329544) (lf 1827031) (lf 1827031)) (node (lf 3391797) (lf 9002893914660080746552) (lf 3391797) (lf 3391797))) (node (node (lf 5704425477) (lf 918833290231250996) (lf 5704425477) (lf 5704425477)) (node (lf 680003) (lf 85221546786828) (lf 680003) (lf 680003)) (node (lf 131956832239816) (lf 1153022669206519822) (lf 131956832239816) (lf 131956832239816)) (lf 3244399)) (node (node (lf 1368103) (lf 1008906383632285740) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 140754334023716) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443662515) (lf 9076770944255903072278) (lf 16443662515) (lf 16443662515)) (lf 139648178307139)) (node (node (lf 1071952929991475342) (lf 1144013269855010868) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610110881991) (lf 129752774836304) (lf 122610110881991) (lf 122610110881991)) (node (lf 9408965512754617893054) (lf 1071947978161651750) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 1144024264971190339)))) (node (node (node (node (lf 1204363) (lf 139653010145347) (lf 1204363) (lf 1204363)) (node (lf 64325255864357) (lf 1008916279908171830) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622509721) (lf 8707502788712033533960) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178761) (lf 1098969576328790054) (lf 3178761) (lf 3178761))) (node (node (lf 11476787339) (lf 109960827469896) (lf 11476787339) (lf 11476787339)) (node (lf 1564843) (lf 123159664312404) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 9002677717688710758412) (lf 1892547) (lf 1892547)) (node (lf 3260741) (lf 972885277557784644) (lf 3260741) (lf 3260741))) (node (node (lf 118209782145159) (lf 15033958552) (lf 118209782145159) (lf 118209782145159)) (node (lf 47833655336967) (lf 698140415546802196) (lf 47833655336967) (lf 47833655336967)) (node (lf 132507057823949) (lf 828743700665794580) (lf 132507057823949) (lf 132507057823949)) (lf 3506557)) (node (node (lf 1333096279248781320) (lf 123156846051372) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 16040681671) (lf 101165472088112) (lf 16040681671) (lf 16040681671)) (node (lf 8523800631) (lf 1062939679261065252) (lf 8523800631) (lf 8523800631)) (lf 105565197197364))) (node (node (node (lf 11074084997) (lf 15033630864) (lf 11074084997) (lf 11074084997)) (node (lf 9002857885867424759956) (lf 123158725656648) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056413) (lf 7305658325498614562824) (lf 2056413) (lf 2056413)) (node (lf 3227927) (lf 972885277557686320) (lf 3227927) (lf 3227927))) (node (node (lf 918828891648401540) (lf 131956428898416) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953559221) (lf 1130493675550572552) (lf 12953559221) (lf 12953559221)) (node (lf 1876165) (lf 7231952416195958210572) (lf 1876165) (lf 1876165)) (node (lf 3244369) (lf 1062958370958999622) (lf 3244369) (lf 3244369))) (node (node (lf 119309428007049) (lf 1144026465739718732) (lf 119309428007049) (lf 119309428007049)) (node (lf 44535120453641) (lf 140754333892628) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194347) (lf 6789140491931134230550) (lf 16175194347) (lf 16175194347)) (lf 131952335257712)) (node (node (lf 90673421238059478307651620) (lf 8855337970971087274030) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16309215443) (lf 138005219033136) (lf 16309215443) (lf 16309215443)) (node (lf 7986913369) (lf 7969876235535350530084) (lf 7986913369) (lf 7986913369)) (lf 1144014371850010678))) (node (node (node (lf 2617434119) (lf 105564794388526) (lf 2617434119) (lf 2617434119)) (node (lf 101717107859607) (lf 1144031965982212182) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 7305739390291907379208) (lf 8389369933) (lf 8389369933)) (node (lf 3424553) (lf 140751984590896) (lf 3424553) (lf 3424553))) (node (node (lf 9731932296) (lf 810743600639279150) (lf 9731932296) (lf 9731932296)) (node (lf 1144019871287656622) (lf 1130533257969762312) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 2023655) (lf 738668407435853838) (lf 2023655) (lf 2023655)) (node (lf 3318163) (lf 140753998102608) (lf 3318163) (lf 3318163))) (node (node (lf 1368227) (lf 7527055302971760164908) (lf 1368227) (lf 1368227)) (node (lf 13490495625) (lf 882795697320525860) (lf 13490495625) (lf 13490495625)) (node (lf 62129722499121) (lf 1107967979624464406) (lf 62129722499121) (lf 62129722499121)) (lf 10201235523)) (node (node (lf 61026184060967) (lf 900818887158333492) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761367) (lf 1062957274601717828) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675216444) (lf 9076770951952484466724) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 12885917731))) (node (node (node (lf 110510650499207) (lf 123157517303862) (lf 110510650499207) (lf 110510650499207)) (node (lf 101717107974297) (lf 123158725099592) (lf 101717107974297) (lf 101717107974297)) (node (lf 1153045214564942040) (lf 9076689871766028861448) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522869) (lf 9002902921859335503928) (lf 3522869) (lf 3522869))) (node (node (lf 99516071190661) (lf 1080962876816883764) (lf 99516071190661) (lf 99516071190661)) (node (lf 1728707) (lf 1130511268005314572) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 9002983963562884136974) (lf 7449976939) (lf 7449976939)) (lf 3342703)) (node (node (lf 819750800901554310) (lf 105564660006956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162629) (lf 882796796832153638) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007157) (lf 747687701318516772) (lf 2007157) (lf 2007157)) (lf 810742501865848876)) (node (node (lf 62125695688749) (lf 1080987067951743028) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804116164807) (lf 138005084799056) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303419248833) (lf 7231952430489609371686) (lf 141303419248833) (lf 141303419248833)) (lf 1080976073842098252))))))
set_option maxRecDepth 524288 in
private def p25848 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ce46c38055032636b437e900a8e73138431ac15f0c6a061237fc4e106a2404231dc05305e200cc03d86210c3e1c4c388869b0c763e34184830b022237541c283cd01c232ac68880430472042231ac2610c691bf67cd807a8c6b408c6d64007a04e138417d8dd106aa0ccc27c84fb1fba0fec1fc8499097e37546a28dd71b7a15cc02982f1000e060c81740078aae076c2a48dd309fe134429d86f50dfe1c4c34a86e50c6a123c003873901863fa2356c6ad0a761b7c37e50279b86408c8138daca06308e42cb5027a04e40be6c3902d8322366a002c05705e60f8c0028326a0571a6c38990298d4e3eaa813c05705e6057c2718f6d030a351412382611bae3f841f580058d4a1aac38886fb0c3e190403d80050221409600f80bca047066c6cd5021897613d280fcdd3074a339280bc4bb202d40762e18dd6a03709840c24f5f87be0f8c6a2812f1ebd400617c9000a03315bc27a501789ea40562b78dd8a027375c2df8fdd1ba9404625f84f88a7b155c2f285451ba613fc0ef853ca0170bc4019830b1f1a0f348058dd504723442807c0cd01b93e6e7cd869aa01b00cc7c6500b80663e346ea85bd897a16f2804c4bd0b2d40060259000a00f138c7b6500582be0612801c4e302be09940c2500186b60c5a7ffc56d1bb13ff617984d707c20c9a7fdcd451ff3054c6724ff79e721a9a7fac6950d5d3fce0328ce500ce3fc60a98d449fdf11141c94fb99f723fb625185549fd714a425185909f1b0bc425b83cb0615103617d83531f19102e205844308193fa60668ce49fc73f847f181109fcf031c06d4fe589923e3a782c2f91e093f8e7ec86aa9fc3135c1f583269fbf04d4033808e84df13ac035833284db09b414e826e817300ec06980b89fbb12f427c46338e0a18ca7edc3fb06653f6637d8640848b0d840494241848a0a541204fd788ee0cac2024f3780ee3cda7a2c4730909166623d85450bdd04a616e8f44824b04a400c81248b2b0574022816e8a630dac1d4452d8b3212542ca44938a62124c2964fd58e3a19ae381866a9fa716242c68a5683d306940f44fd181e200a27e7c09901693f3629983a69f97039c0914fc98922124c2aa4fc7888e0ea2781c1e90ba63c0a7e2c0e7020d02e604c80b89f87175430245bd8aea165a2dcc5b9093a16f20c3c15f09da061a7e0c465017d3efe16a8f489f7710e47dd4fbd88e612047ddc43d074d122617c84650631121e2448439090d1a4e14886970d251a1638686849f7313942f685b69f6f0be426483189f6b026405b4fb3829a02da7d8c161035200a27d7c2d505c93eb606580dc8c1b183435283249f57136c192c2f306490c4617c83109f530bcc03183269f4f082c1574fa58096040a32cc15f09d212b2309c6590c261ab41944fa386be13ca7d0c47307513e7e274806903053e76047809300ca036a43acf9d10ea161c4374f9d8b1216344594f9b8e2618827cccf870d753e5e35287110c3d3e560d381f2979f2f3c10e8b3a9f2703e42c38b3a9eb70b047ad4f918e361b1638686c49f1f0be41ae8f8d80820c5a7c5c4dd09e915de2bb85908e171c6c2e586178c2e1c2a7c4c2f106110c8617983209f0f1c443524f858882114c1ca45dd8ba217727c1c06500d60ea22edc5d10bb53e060378f7c9eff13742794f7d80ee0ea27bdc3cd12853de60d382ae817f11cc24040bb8176003c05f4f778baa11e42d885f288670aec28a85e0871b11d47bb4389871210cc1c64f778baa17f47bac2d70be9042e799864c820b0414008810a85df057401f84cb046e05d2176c2ef05260bb2049c093001a02427b9c04b0625034620180d09ee30b742fb4f6f897e0c427b6c15f04be06127b5c26b041604227b4c3f906653d9e0af84e3030503461328650813f027c0f580d09ecb12f427a4f638aea098c2dd4f61841609a27afc0e7024d17de2ea85f69ebb0be40ae804d00513d6e0d381ce9eb31c4c31b46f38e221bca18ac4cd009a0c527abc6df0d4119462ba85ba8c2b185432840a1829a028236ac6fb0da93d562328f5386d60e527a8c01f02553d3e0af818681db03b40904f4d81ce04827a5c4a30b253d260d381f89e8f154c1d64f458baa11ec2a985f49e87057c27781869e8317ec5314f3f8d3a1c143164f3d9e7a17f42fc8a4c9e7b2a542fd8a4a8c731a7c37d86389e7715d42c8467f88ca0e5230ec61d0cfd3ce6389869a9e6f13bc0c246c98e4a1b22334c7190cd13cd636487250e291b3e37086ce9e67185c3664f318d9e1b843444f2f85823c5a2f8c5d50be13cb62c482b70bbd3cae28085289e5319e4386871a8e471c8c39286749e4f069c0fa44fd892216da27dc4fb092213f2792c61b0e3d1c0627285b68c3318643804f0d85723c32791cefd0e293c863938f1f8e2e3c5278ec2c105c93c5615a8f149e370a0c77c4f1982c2058c1574f17834e0752783c5d11e0d3c562e884630b12177a321c7190c8519de38c86769e2710541de83d69e230ef41f84f0f8a220702786c4630a221782785c20b034e0b0c1574f0984120952783c4630bbd3c1626483168dc71834371848e9e0717a439586718e0619c2336c7250cd93c0607380288e2f1c6438b46498e4a192277fc72d0c9f1b843274efd8e4a1c8a77dc29504d13be615f82e48c8b0b0c0e8461b8c36191277bc507055611521b7c36f074d) (q (ReplayFast.packedGroup 6 0x12ec6e884fb03d6019467280691b0e019c6a280511ffe077426d815b05e6194c37b87050d521954194810f02f5194e27f855b0a750c5e0f580051b860cec6de8335097e007400683168c271c4c37643af8c2605ea1d5c3ab088a0eba0f5cdc305e6001419a81eb0ca6373c1a083390d5a30bc6de8d870082409c03184db011e137c09981391bae351468883e101c6093c08886410df61aac194462f8e2218ba329c2f3000a0cd46cd8ffb027e13ec817808f0aae34440088041007636f465586a1099e138c26e84df1b0e374c6eb815b03be195c0318d45206605ec32987130dda3e6c80bc1b909660e1480b5033848e048232bc15b00c2038c12783eb02f6195c37d864102211a86002833509f6155c27c84af097637440dc83851fc61a8436f86ef0a2e13fc7ff4ffb9b3630bc7fd84e30322361a7fdcffb185d07ae0f58dc2a05f04ec815c03d011d400625f9000a03f0be402383169ff7001419d8dbd097e3fca7f1c4bf1b7a12bc7f1803706193fe62fc867388ea12120f5c6730d5a07ac6e74ff7819a024a356c00506820ce4617902f1b7907ae6d686ad03d63fea356d0031bae3fdc25e86ac9fef138c0028ff3866a13e2345c7250d160a42183cdd71fba1ab20f5cd9b09c6057c6d68005066a0c1c27c81831fba12ec0f58dd51ba23fdc01e803b1fe53fde25d8dd11baa366c6d68005066a023404780d302763fce65581d31a2209040dc8fe3044225a2183cdad033630ba002c0051fe60c1a7fac2d70bf60baa7f8c0e3079a00dc07d4307860e00127f4c5750b690c1e1838d87205a30ba7f1c4bf097a3fa46de430780e60c1c6a2452b897614042b4852a9ebf08841e880fa9bb3122c192432385e60c8a368cd871b5a064c617430780de3fe2102cfdd0409024624d8526800b0014617830701211a960af8f36860f138417d835906660c1c7ed84032026373a316c12d011d0c1e27083591a8a0c1c7ee86ff09f613e46ea8dbd0aae12bc25d82f11ba21a94047802b007a00ec6888cab07a20e1418586a10d3a1b7c38286ef0c5a1b440dc8d9a8da3145c05484ff012e407a352cdbd1baa04fc09c8dcf1a220f2c44c8153029e33940698caa860f36b4270835909f212f46ea8205045717146e742059baa36b47b4903281cb080c48e8f1d11a9029616081ce81230014617820501220d841af8dcf1b7a08ac0528133011600f468883cd107502966e78005185e370c1798d4500c20f8c072815b09b60c9c35387130d36183c352808b005600f401d8d111956038c1e6800b014a0c1a352c3e305e6018419386a50e221b4409c8d11079a106a072cdc31b9e35141f18061000a30bc1798d8701ca057c27181850272091c1308d111bae038c7f1422b800a30bc6e1820501220d7c6de83611b9e02247f8822b1b36401c6c384db00c632ac01a82f31bb20a1c81f82391ebe37541938ff71f19376603182631fea375c0ef8ffd1ba61a9c389869b1f1a37546ec867b897a19862b68f8a845700146178dc3040a02441af8dbd1fe232ac01a808501120d846e782f31a8a01841f180e509b60c9c35386ab0e261bec34d86411f1a37540a78d1104720a1c12381078222038408340e59b86373c6a283e300c2001413982f31b0e057c2718185048e09846eb840b1fc21aac0ce85bf0df619846ea86410e06044433d80e501c608ac688823911f53fc66e18205012202241af8dbd06c2373c0698d9b19ca01747f88d8709b607740a98d4520563fd481c8f4d1a2140e602e82f3006e0f347c68dd520720c9c35287110da2106a81cc3df07c2375c26f86509feb136c0ad824704c605ec6eb865b1fea3ff2815cce500ba40aa7f8cce509c63db47f84091a07202340488041007a04fc6de8d111b9e0f3444c5039a0723514099808f007a00ec81f5039a07232ac81e808f007a40fe688814f195540f609c814f1a2140ee17c8316a073034c7fc42059b5a0814257903906c20d7c6e78dbd096637442e18dd91bae15bc81a503989f2138c3395037897a40d626f84f4a053112c22284048d5b17046ea4205840a19ce6c390291b5908166e186ad195636b410283611b9e15062e285c31baa375c184c4bd1e7506b627a84ad035a15040fc4205a05e36f401a84e302be060c0ed82f309f613e42ab84bb1ba20e1418486a10dbe19cc6cd81b904091ab66d686ad1b0e40a60c78d9aa03b1a6c389806320511ab66d6815f09c6061481a83611b9e1ab46a2826520391ab66e1903506c2373c271815f0306076c6d683e300c20bcc2e28dd51bb212f427a85570ade15b46e88dd309a613fc3568326a06b138c0af8185007636b404684f901a612f46728dd502a6351413290338b82375a7ffcfff1ba540be271902786be4042093c263024d408e1b583aca02f13fc28b5015847204127edc4e105f60d547ed4391893e1284014438f87220e3c22a500b87fe11527f4c3d11ba93da617d84df06aa3da2003c4d3064900160038005205d18d624e8590800b12bc0af84e3030a13d427c82470c6a375c8118dad1eda35140028dbd09663e6e80a8dd0800b0d6c1a88dcf000a370a31ac4e30c691ce602b8ffc800b135c0024007800e405c271902e8c771c4c372848e800f40bc81380070e72375c37f8dbd1b9e13846e8815f030a40741238dad1eda35141f2863a8e731bfc6de80331b9e) (ReplayFast.packedGroup 6 0x32741d54fd1812a109478680051f3e361e0a98d871a753eae0a98d3f9a7e34ec0c78d3c9a8f351c1f08d4e9f3f054c6a14f9b875a0dac7bbc09d016d32762a484fa884b001464e87131e1a0eac332842509f611cc2b684849eeb15b42794f7380d202327b7c4df1fd13db6440810f11713d0e0af8028994308440784c9d913600ec77b489b913604ec6508c9d029e3362650c89b012a04ec0a98ca09e5b1114240489b800a3cb444d87139e1a1c4a7a0c66314ed226e786866301b6226a650cca1029e341a79bc1531a8d3cb66e780410cca40ec1898f0f898a194a6e7c04100d6373a786c06b0dd13c2e26e83aa9e0f010477bc4bf207537666a3833d1a8537560a98d3e9ba737647c440959baa3bdc03386e91ba6025277bc0670dd202540208011000a1c4c09a81229baf36146d5818f1b31375603380950022048a6e9c135010636be331889a812b025403380050dd2023c7ef81330cc636bc6d5833d14ee0f846db86ed1b0e36026e1cdc31955374627383329b9f0ccc248903a9b873e641dd4dbd8266023a382c5570abe1c146744dad8886112c1d44d118c6613ea3f9cdbd1b3918ce2ff82ec812b019c002808d011e3f7c06d8d1102be1bb438183ab0cc613a40c1900503b615240898dad0e261fcc6738dc51bbe017426b83250d5218cc06180950052125c27b47f394ee1fcc53e8029015626141018d991b7b0f846d24dad85f200a405683129a23001437483ab0cc634441398a3f05da366e2b684fa9b0f32ac35486bf077635162ab84fa9a2334446c4818f1b39344619e8d99031e3612392c0bf08e61ad238cc4e903051c4e3898dc5066e36fa389c343067a36ea388c4730a611c3612381248e0b12ec279470389de0cca374c4e10665198e05f84730cc51b9e2ec8ef68dc30aec78746df8ab6405a36ec2f31fc110ce2e884328db717e47a045e38ba2178a0b4c15902d10c161788304861b0bc4186417b82b605ea193c2f3064d17ae2e985ea8bcf174c2f346b98ba23c3234bc5d11e59177e2e885de8bc317442f045e98ba617a2323c6970c8d1a4637086908d2b1b8435c46278d2a189a308c6df0c211ade38186b68cf31c3433c465f8e1a197a347c7190d1d182e38c860a8daf1c9436b46818e4a1a0235fc7050d7d18ae389862a80171c44005448f8dd2123a36cc6e7091d10de36d84368daf1b5c21b46918dba10da347c6d9086d0a4634782908d1b1a44148460b8d1a0a42005c60b00151846308800a99cb130c7f5400780ba001a122c13f04891ce61a087388b3317542cc4cab80c63eaa617c2f91ee52d9616a8f1c8df717547ba46f985f23dba37bc0731ed9027e037809e81e3052c078457d8bae15f22f7c5d50bdd17ce2ea85f28beb17542fa418382be060a0c0c15f030105d60ae817482e305740b8417382ba05ca0bfc15f02fd0c4e17c831286330be418c45078bb2141a199c2fb0665085e0b18216878b0bfc1e2416f82ba05ba37ac2bd1e0d1bb60399002822311ec088419d89d60672372c073200d1b4616d8f768d9b01dc7a1431585f20c52361c2a5053e09a2144c287057e0a220ecc029093e060a0e9c1d3052e076235ac43d07591ace00f80b48d5b033406d426f86ae0bec1fc826e8d431404293469b847214b2332c4390cc710f41d4465b85b23c2a0c2c06902be3e7c27481ed03de061232bc06903d5195634a865a830b061412d82ae8ca70dac1cc453d89ca14f2320c04106ba3f7a31fc44b081d18f60af826109da060231bc36b074d07ae0af81ea8c1f1c64361440385e6100a185c2f1061514f62f685b484bb057c12e440387c60c9a1a6c3ed060f10dc366870d0db5097612f8f36840b15d4264903083d713b480d41a18b3e24ca088c5531ee100260718110800b07ac2708005066a3f746ea81a11b9e00246a2819d060d00266cd8005066a07ac0d08dcf09c23f746ea8307000a0cd41028403185e07ac03585411a2206846e780e30012017c27084f90976374424a86ff1b7a0bec19983df09f6097408882470b6e151429e85710dea17ec38982850c6e08647f8425d83d61384002833505f6100c617806b06660ffc10285411a22038c004805f021a1bfc6de803709f212ec6e882f10932125427d815b16ca18f432087130df61a6c30786f91fc6002c29e8385012a16dc655825d00763f420d0c005066a08142018c2f03d601ac2a08d110dfe36f4178827309c20c6c208813f069a023c359803b0dc232ac33186a10341150609c902a880740b400444018802402a1d7c5bb092a13e2194c0751fb50c5e1d18454833b0bec03a8403066500260f584e1000a0cd46c38077040a057c0c2826106360024139819d0cca1a5c35a901306990c1e2df8dd6801300140f5807709c208147b68d4500a60cd47ee8dd502be06141308dd70ae6091c0c181db05f60ccc1ef86ff09f613e46de85570a9212bc25d82f11ba6374426884ff0a761bd437b87130e0a1b9431f8008840b08146e785411b5908160f5820500d60c1a115c3351fb9081636881eb000a0cd427080771b5a13e425e8dd50456001419a81eb09c20812183cdad09c2001419a8f69060d00262478009022107ae0f580511b860bcc18b8c2f00ce01a40328d451b0e33940ad84db0652137426f8dd31bae078c1f5824f075d0ca66cd8317185e00146e1833509f2))) (q (q (ReplayFast.packedGroup 6 0xfc2018de29a77398c69d81951bc534ee7318c15182633bc0c78e229a1f0f5c36284369a0f10e420447f3892205ca1cbc3970fe6378c671c4c106b2138427c439d822a03c21cbcc13182a1fcc6f18cef1c4600fc2608175072e398c1ce8d0101a6338c66a87f31bc608d40a78d36873b304c60a87f31bc633bc711803f073a398c0a9818f1af23a34678c0671b7933be01f806919b1339e2608172873b3b2c1cb807f0fe6378c01f8e63182a304c66c84c11c4605d41ce8ce3831e3a321cec35f1d660cd43f98de31dc20bbc11a8eef1a6e12dc01b839c8fe71fcc670c04106be3bda206c4bf08191fce3f98d791dc23acc7318165072e3b5c1a181531a02034c66a81d30466337c0da83810112260266fceb302ca398c66a81d3046606d41c088d08fe7100c73143978fe60e5a66dc3cd06151fce0338e63182a304c2018de3007e1fcc746818f19b5100e0c481951c461b947464397872e100c6bc4397872e335401d8d791dc2398c032808d01160cd466f8e2300be0d6476583e309b60c9c3538f39031e3a3409c8d370312378c177835f1dde3e347594cdf80ca0e5c66a803b011a338403281071dda0e5c66a803b011a0cd46bc8ee1182a304c03083e309a60c9c3538f3906be33647598de3097200e47c483751f6914f626e8f74872f3b8429e8d0119be01940518e63011a010401f8eb31bc6074c0da8397109d337e66f8ce186b23b2a66fcee11af20c6c1f1840b01460d7c7598ed704660e044524cdb9c46336627184c1200a060c0ba865b02e532ae2668174962b0b041728b13853e07523f9c0670266022a318c03f02dd14f60a98d78891701ac1ac808c8807054c680439d879a4074185439786863b5a123c6090c020b842fb4233872e10f41ce41ef89de03340c141859ea60dac21c83a6820f07c438c40e580c2100a04ac53d0916025419a87f319c632ac3188cdb00c2338467383e301ca195c67786dd0d563f641d58b15162601a42748185200a091c0048cd9007a08cc08340e58a7a1fcc671863119b6338467383e3091632ac1d5806909d2060c66f81ef19e203944a64cf18ada33c2670c361012918c629e848b012a18c43768cef0dca170c6704cab812a14f4318853d1956336c04a80890fe6338c20883e31ee533ae14082e4995714f404a80890fe6338c24581350dda339c6558cee85cf0b4c1734cdd87721af435d8f391f0e374a386c4ed03051c160fc82a5035600a407885a18886112c1d6453d891614f432b870d00ba001404a833506c21b9468387050d520c9419185a11a8e0f8c6ef47058dca34ea29ec70d091602541b087050b361bb466e85331e6e37542e281530a791c1604a833509161c341b0835f09c6001402e8ceb1b5e343c6df8ddf1b3a376c26b837f0abe1c141924d0f9b5e343c6db8d951b5236c47fe837f0abe1c12687c5c50b8637946f484bd0ada13d2675ccdd0e1933a622484530751337618d83aa99570f847b9470d812a1c3424587f309c601a4802818305b2057c65585c50b8637246e68dcb097a3dbc2ba84f50bf606b42fc87d8995736ac3728f9e8fe70d6404a470d86b20d846e2463186c2339a245c005012a0cd42458cdd19be0d646718dc30abe15746748daf19d5122e687805d000a025419a86311afe0d841af8d891b061c341dd86bd0d763ce47c38325000e0c8c2458d8d082a36bc182837f1b151c36002855f0aba362c6d78d8c8c63001468787f3012a0cd41af863100ba32ac357865509b60774354870d1a771afc1dd855f0aba34ec0a98daf1a9134ee0a98d4a8c6332ac35786551b2e37641bf8d9f1a0e136c02e870d03c636bc6d0462b8966025c01a81b901523cfc7c4405b83ba016c04b80350702030c318862f0c561aec05482030771343e04a83591f3e02543f9836106b20d7c0338fcb1b76371468786631ef5341e0a98d3c8e1b1c340bd47f3812a02243f9836106b236246c28f7307c60f8469d8d91026636042e28d871b1d1fce04a83350fe604fc099813906b20d7c7cf8f3719561aac36a86a90d7e1a9c79c8d071a8136be26e84bb0ad213d23f9c09501120cd41b0835906be375c6558fab0d521afc0028dd91ee60eec1bf85570fe6063c2ae8db11b6612ec7c547f38fe636bc6cf4fab9b2e063c6d44d07800a37641dd837f0aae341c20d83ab079a3e2c25d8d129a0f0f8c6a38d0709be3f4427a4f738cc622da6a7c557206d14f629e8d4e9a83054c6a04dd999563e641db4daf89be40826a8c2db055d14f66a58d510a7a35326c3cd930a7a0eaa212c4650725025604a8069084a024e0498713811e00ec06d47059f320ee229ec5750a79025604a8cdf1e1a338c66e871319561aa435f80050756137438283ba812b36bc00280950e26361a6d7cf0d012a3e7a69fcd9d07ca3692676c04106251c4e21284290e25327625f8f8e888b11142424713800a1c4c6738f0d067a338a44dc4df09f11c4e2128005012a1c4c0a98dd88e271c4c020806b011d10962128daf027604fc44d8cd919c232742718fdd048233b411089d51a22278a64ecce119be063c66e489b9b5e04fc786889b0076025469f807d193a3eaa69fcf7302a604fc69f4f418a92060a6d7cf0d1b5e338c04a8cdb19ce0f8c2128f409fa312fc25e8d411a9a3e3601b8f8c9b5f3c342128daf00fa3f4464ec4e30306) (ReplayFast.packedGroup 6 0x4152773c52d1dcd146e290851b0959418e04180de8cdf11ac3374ceb85a633aa803c1a70cfb03340f9460b8c1619f448b8a3f110e401c5218a3b08ba107c51e83bd0822161c82f8f01148a1c5438d84750d921b1478883d7141603cc07c82db13aa0b0c105823f0476132c2c885750bee09a41358107026a0372830c5f908ea1b247888a0b05b615142fa505f88da0b442ce8e639cc63c02803ca3f20863514520903f148a0b442378a43057a118c2ef87151dfa179c165859b0b3a282c51e811b08e2401a82ec4650901415e0579056a0b7069c066855305ba07e282cc5390bd1415e0558028a0ab031c0505053890e120423a8602a0a30ddc1e94a738b3629ca827c4c5207541361048fad8b1e3eb2825c46f0595412634a8386a08f02cc06f467d8c16410c33e50458b0e28ea821ca3b0b0e290a33ec60b122e19f451f90430dea290a821c7150d923c44821904188de4102821c7151dfa0b2c820d03d148940fe2fc8486a07b121c2fc84fa9e23104420f8a3d147611b408785a31e213eb615b903c84ab0b2423682549f5701f47d64255821e168c0ab82550d0a19327cec4e903013c3608780f91a1519f6305867d110d29ce08d84088cfb182c51f89170cfa115c5394a878a9207d2539ca0b1476290c13f89d50b1e03e415e827309f629cc243856f0bbe1c6c38f86790c3608b40a881651e1919f63058a3f122e282c13f89d50cfa13ea53ac17d019207ca33eca430b12118c53984870cfa17e41688a4494e70ad4208841f027e28f451d80df01f20ef405183d702a2289632386c68cfb121c24085f908d211c478a8a451f3a28f2337c59d0bcd182e1608fab144a0b5c7858ff505ca3c6c1398281143e0b2453e89e314fe0adc10485d10cfa068c0d3860b137a19bc3418179040229be128815303c919f653f89e308c619f45374a2594e63eac5438a811a220a0451282c9050627a41408a25041209cc23182bd0ba20b0478a87150d16068c33e8a74a07b08a433c871b0bbd40e616082eaa06718041764fb989ca3ee2818c2c11dc140ae0bc8e2a94e729cc7d5902b05020a0c50f8a7f205b11bc16587270e2e3c544f1502b85820b941698a1f14fe11bc16587270e2e3c04537501b8afe08fa7ffc17904a529ce7d58fff14e529ee104859f02f2094c3428729059529ce1608dab05da0a0c24385e5083e04dc2dc852d1447288c50ecfdb1dea16742cf8a1c9447288c4f38a7b14e6167c087858d1af9405e2c68a72a0272a0c51089e51e420b2a805c11b083e401e2049003887602fa7ffc5ff09f53fee79683989fe303cc1204feb883e02fa7f1c06f00513f6e2c3858913bd3eae4968fdb125e0b04785893305a211bc41b82c11e1624cc7d589310bd21c9c38b8fe30de93eae29985391f56238a7f1c58712513f8633886869fb724b42ff848712620b042ff82eb05a6241c20886331fea24cc237892904e606862c3893303423bcc1654fd18a4602cc0ea4fcb88b61a5a7d5c0cd1f7d3e7e2ff8f448cfb0adc2c780f9045219f433c861b0e3605442f180a30a1207527cec59d1cc53e5e2c48f8d81f234e27bac7270e2e1a5a7b9c2431e7f0a940e84f37853e0742786c0a303a53c2e16b85fd05d53c1622d85870bbd3c062c386f49df33c8c2ef4ef38b96185c3944eef8d221cb2776c6c507a53b8616a82ea9daf0b540fc4ecb877a0fb2165c2cb0b3e179a759c2090d153ac61598459014e3a3607c81509cc73c8c2f34e2389c606026f1c03f011d377e367872c8d2b1a5438f4dd9899605c26ebc71b0c2e173a6eac14f1a49374e169827d1df1373613d89e49b9701240b74dc585a2055c2f3810d1b7f166c1354dbd898205c26d9c17102de124400681829b570b4c14082e89b5313046c8c03f02e536361ac8f0c9b0f12f425f8eb09a8f01b4780410780de041a680c4cd009a05ca64ac04502e5002e0248d00800f351c0058c951cc6001c6c381971bc5361e2608f8a9b0b010c0844d83913a0cac45c4d818d960fb26bcc0470625352e266804d063135261698f1a9a8f001c2b68ef29a8308dc0ba43f7899a013481d43f387ee0fcc22a4d3b80963c1218bc3a1062d34de35f86229a03130466fc23502e9335625e84f2982b12e47c44c13841609aa04bc4bf06b613e202dc4e106a23f72003ceed00163254003809718263354022805a982700ac0058c951cc606440cd81971c463a346f186e5009a35e4759805300f6188c35f8ed70aba0e041dc462989c2100e1aa84f8872f138c27c4097812e3b2c0058c950dfe3acc1a28ed6815313bc0c1402d89a6015c01680590649025e0058c95067e3b5a003c00b192a001c02dcde3032e398a003c00b192a016c74680071c460644731405b801632540cd8e62800f3bb476b800b192a305460984c119b205d4028807700de08d47658d011a6e0cfc017800700b33e5c03d400b872e0d84005803b072e34ec746813f1cc6023c035806900ca388c0c48de309823c2c27c400b9dae0e5c69d8e8d027e002c020835d1f39002e7318cd5080635e475982f1006a0e046a08cdf1a02025c02c800b00d601a47658e23066e016a005c4031af233541cb8d3b1d1a04fc7318541011e34dc01f80e31bc605640da800b0c5202a266fc3971a763a3409f8065011e00fc66f8de29a830d841cb4403872e0d841cb8e631fbe)) (q (ReplayFast.packedGroup 6 0x2c424d6c2f9070a0e0c5eb49a9892e0be44d481b90f0e0e140b98b5e935305cc577477d829605343be877b0051261e0db8aee9307125c0b94979846e05c228cc5190a3e12b2282c5d90a0a115244cc1ab03f1221e17c82fd072519fe24e84910b2d18fe23b863f0761182e19b834518bd08960658331075506860d089170342089451f45778aee08ea2efc439087a41aa116cf290459130e2618f4b0a5107ee23c85f283ef07ec14f81f6879303342a481f886ef01c419942258342182c1128979057219fc22b84651472290c51d85d10a2a0f24208841f08fa28f423683bd2086417c2f18a450e2a1c6c83086d70d8a124c1e983771db10f2644389790cfe115c2328a39148628ec28a80a7087a10e415c84870bbe1c7438f866b0d6e186c0a880f30292020c18983c9113225944d8906b1482124c1018e4092cb07f40d281c091330ddc1e68ed11996124c2b58898879328e44bc8a430a2a17441c583c920821a4233fc67f017e25e405384610572221c20f8a3b147a0ef42368a430ba2145482f8587148a178c23a8ff90e2a1c7452086d70cd60d9483989b1019a3d1a33fca390cfe290a467c0a301ad19fe4438feb147a11b44bc85d108c6177c38a871b0d8a02fc2088a3b077a417c2c386d7148a0f5c1e983651ff203cc07c830113aa19fc1c980b119ca233c12045df88c60ae482285de925f17e4391c5470e45227e2d8892e90d70434427c0c102ad0f1e1e386d68e470b742fa461d88e2402a112c1a1044a09fc30e8a0b148a290c81e8f1114761b2c363c7171e0118760d0822504fe11bc5218a0b05961c9c38b90450de90ac6363861d11e9089613981a10c1625e44ea8a430bba2904158846504490ac67fc8feb148a28f482f8a3a844b25e44ea8a431472191c51d41a18c1606846a282b1044a0afc4c185ff130e0a044b28487113e107c09b884f0e4641fc435496584e6121c20f813d027e04dc29680dd01be03042ca89651352277c4f389e1139a161c0878d4d184e065c6ae49a9883e059c80b8d4d1a2a03e450d810f14d9261e30581a11a8a08944c186330561260e15f82b1130e2794541827b02ce16244c18a710a5a03e46da8dcb1a45260e15f89e505020b8c5108487083e04f409b8a710a5a3c3453c497381821c92112c1a10c163514158822505063442450c2d70bfa422a44ec5ff090d095620f8486844b182c0d08d450562227411285ff1dc23c2c675863305d6121c139813d027e04dc162841f01ba037c06080a30b2a259445089a9135a09544dd496592e625944c1825584120952450c1a50b7207f445089e913c227342ce810f1abd228615c816716ae34340de80f90cce3acc50d42258562261c6e689e50572059c11285fd150a11bc6759012844b36ac7708487144226fc20f82c902f208245388a7901f2043c11282510d0219d244ecd45113a26f445081a10c16351415885ff1b56121c20f85b9113e14b450e49bd8342182c6a29081056126162968db48e4714b42dc8a2311410ac64c28723052a0a4c15882bf13c629fc4de8a1f05020bb41408a7d0bf63c54540871505a211bc53b49bd93c616242e882c904ee08248168a8114fa059c23182270cea19e4345871b034a178c4de85090a8e17ec2b84723930a33ac848872305da0bac1398283058a0b545408a1f137a278c2378a7a8e4733ac39182d505c22a0450f89bd0b3e09e40fe81791c6e37ac0c0c4ed03011c8e67582e51e3609cc4f182b314fe2a0450f858908de08240b382270e460b2a80bc589202d42467fa8a7c8453163c114508f878203c253bcefd0bce166c2ce826b023629da0e2c2b30406071244cc0b90759225e23b83310a6121ae44c886b0c8e225a846c03d011907160b381c49dff11bc16885a51dfd422e15f828305d141e6037817ea0cb029c0e04fed8d4a0eaa7edc19d0e0609a27cbd0650e353c9629c892a925f046c135492b85a211bc2f4492988e6408a493c679044d241e38d867911eb0acc0b3827b0459238e1b880a0919f131c0b9483788c6144483c475985aa3c6a323c2b91d62163c323872120dd1d5e24e8fec8e0b117c2f041a18342182c41b892d11ea0b4423788cf0eae1d6449886b90e2a3bf42f485e7059614cc29c859d120e238c49582d3019a374c0fd80db01ba0eac392810502fa00ec1fd870491eb24b40d0860b119e24cc2fe89310a221ae438e871f0cd6186c7a282b908ca249c49480a71d6241cc47a88e3057e3b820d0c60b125a24bc0d088cf12660ae483f8ff51ff224c449382bf08ae145447a8fdb1252178c7928eb0834311bc2f2892d0bfe121c319841104e63e5c13e8907126206844944f9791ea041429689311f2e24a2385c70b0de93bfe08785eb1dfe055a339c5fd0ce53bd62c48ef4a11311ec37d508780e605fa842cda71cca29be26381708d1b05e416482910d1a1a143388a6e83cb05e40f2508388ca3d1210dc21b02a142062a2838ca0ff11947fc45dd8a220aec2c485dd0e361c7433c866b0406059c0df828f044d41e683c85e0a0fb03340fc507b841209dc11350798e3a18642b150778e3a19ac839507584521a2c33a5073834a07fc0e0507182ce089a837c51508be178a219c45f086541b61b5839283670a3c0d98226a0d7152406683aca0d310542c385caa0cf0ef420a83f0a0cb1b141eb505586e2) (ReplayFast.packedGroup 6 0x914229814b088205340c8819b135a2bcc5c38b7d1eba002c314839516fe2c945c58381079a037c45144a385320a84172439b89c613d21ccc0a7108d0e5e2298449074d0e460a5814d1746040c59383cd0ec21d7401441038296040a02cc0590db90a9e0a5814d0721091601682370976016e02d84f4846f114c224822b89ba13841d341db866e06820ecc4bb09f106b61a481a080b715bc5e0402d85560a640ea81d9005a2ecc57b805b174601340208b55158a06b40c68b79097e0d6c1cb41ad80822b140258b27175e01345aa81bb0892113c0cc818d173e2de40f586e509c62ef42048b43200a0f9446a899301f209fc4b5405b805a2bdc5d981d9035a06ec5aa804900b506b6220845306020e6c0168af717660e1425981d900560a6415581d5035a00fc0248ac5048a076c5cf819316f2138c11589811f121a8c313823706aa2e9c02b807a846f2c9c1538bae83b70914593823703b6259a122cb270c2a2ee20d6c44108a60c041cd802d15ee2ecc1c281d900560a6415581d5035a2b140278399048a08e44c4862b17710e665628b5503322e7a122c3850966041409e812f175e2d0c1a380530dfa3e220d6c03d00b7053c593402d805a076402d8add007a2cd40a78b0682d304fc7fb405b805a0a6415581d503b2004c00a819716d2130422982ab054206440cd8b8f1796138c0c1805b095a141c08381ac805b0a6415581d503b200b40b482450372114c22084a307322b541c1865889470914020803d0946053c59744a38882114c020839b007a00fc0dc8385029e2c84599855f131a062459284e91e8109162298441156e010401f803d0736261c26e82451362128c1b08fdc89472bac57e8b05054f0f344c4424595d62bbc57e8299054e133a0b4c169005a198426e81d90026005414c82ab03aa0a840c8819703362bcc57782450306130425146618322041c579465981be21420b4c19702d118ae2c3898e83b703e44c4416982d201e44d681b903b20a6415581d508a6052c220814d1eba0124260839b0336076c4bc819116fe2c945cb83850c2b0f444c441db83222df20b4c19b005a13740dc81d90026005414c82ab03aa0a84083818303b613040b484a3894606b20edc10700f20a6415581d508a611041cc80d9000a0e0c4284169820e137400a814b029a3d74260865900b62c5c5e283851fe618aa02dc2a7089e07ac02d402d83b2004c00a829905560754229844905421104153844f0dce19840fa8169032e066c122802d16da076c5e64245854e113c5778afb03b7130427181eb048900b6220845303b2112422786e705560a8433081f502d2065c0cd802d073607e414c81d5136206e40ed453b8dde3d5c7c44245895a016e4bc857c805b004c00a82a7089e01345778b5b09c612fc0f584ad0afa3f7402d8335005a2d8a0b4c2ab054219840fa84410892114c22786e703b2004c00a82a702d209141808785032a2b2427184bf03d612b42be805b074d09160b48ab703720a6415581d5054219840fc845308820e6c566838503b70334428416985560a8433081f9019a076401f898700820a6415581d5054219840fa87870892113c0b48785032a2f1432b86e5048a2f945a38bdb08120f9442a416985560a8433081d9007e261c220845300820e6c01e81f503b600ac14c81d502d22bbc1c2885082d3156c0ca89b102d1133e586824307a2088c4b44169896613fc28b86eb0dde1bc43798f570c2a14ec1868169099e134407c90051656098459e478796162b8401e89bc8f0b1e14026804115791e16566803f16bd198633087851ece26b2330c7850cc22bbc0c487868cc3110422981d900820e6c14c82ab03aa1e144d48987008219845af838512be077c7b38b508cc301040c489d5070a19824eac851010623424d4cb6d031226a23c2c1d900921e1458589bd829e2cda4d4cf6717251e162208453029a052c7ae839b03b200fc0158299055607543c28ab703221e1e7b38af28f0b06e43c2838509661b7c4af86ef03be3d5c7c48f6715820d145c34785959a0644330cf6716fd076614c82ab03aa1e1c3308299055607540a582a1029a26f44ea89870f0a07640fa815f00520be44d882f9160e26a45ef49cd832e2b720ecc9870f0a052c0a6877d139a277c60781df171e057c0ec49df8efa1e14229814b089205341c18bfb074e077c17d8f43170d27363be814b029a2c1c58581df15e6057c01482f91361261e4e68987160d27562298441073127360da81b916d126f614c82ab03aa114c2208bb3139a2bda330c2990556075422984410cc22ecc57b89bd139b0e645aa81bb0f0a0e0c5d549bf831a2b124dec299055607543c349bb8892260e17d83a88f0f052c0a687868cc3260c14c82ab03aa19842298441073226ec579818919ce2bba4ddc14b029a06e43c289b107063d745c381890009183619a860c8f0f05cc0ae849700511e160a5814d0f0a1e1c01449b193620e0c1bf8afc93632c041c28bd6935b26b40c48197158126b65a881911579260e14c82ab03aa19840a5814d171e260c014815d1359260e14c82ab03aa19845c78983135b06245b4466188a6052c220814d02be00a417c84970736198458389ad02e62da24d6c2f917be06d43c389a987022fda330c44108a60be41cd89a90882114c17c839b036e1e1c4d684970cc2)))) (q (q (ReplayFast.packedGroup 6 0x2bbe22f850f0bc52bb615d8f04870f0f4c21a838694430b5c51041bd834a06f2575c37f12bd2b9e2d183bd082a043c1f84a218bf6288255ec4dd15792b967ce8dfc95c3154480281f295bb316c6fe818d1b4d29fe26f8a7f0b6d2b660c78c3c95ab167c7374acd86d62aea564c59d14612b16105826695833e2c27a8abd89be17da55dc32b157311dc1d349e388ee278a55bc179146517c627a8f8b09be17c2542c4df0b6d2a0e167866e9503137c2dd8a7f892a13d253ec4e50eae16da31ac16d0c6929e67ce81810be129c603490048c7f11dc16d85b114e101ce039863e94ef36b42034a3b947628d2538c5450bed29162cd875c8a9f153c7b84a418a46074a4f1c9e3080d28f61958362944315145104a3b82f2272251cc32b0755261e0b1898694470e14739437786ee0eb2510c47b0be9287e2108146943b05ac7da4a1b8b2208f24f4c0730305279e2c8823e93cb03f4014420f841e15f24c5c5111315261e10680288b5f16bc4c349e388960e9a4f0c04519cd277e037900493ab083c15749cd892a12442dd41d783ae090a11bc2fd046d26fe0b681d2937b11ec2f749bb82f237f24d8c06902fd26b678289429353388c6fe4993845e0aba4c3c5a90959260e22583928e0b143c382432d865a0eaa0ebc2a503ad14fe29f85430959260623b83ac83670acc0d94979859e416237ec36b0df9227e16d889e8bbb09ec2ee496b806e336a3aec46f0eb925a6232865292bf00e460a48a58976361a423c34720191e1e15d906e8c531324314478586be33b2381c0770e051d7616885e68dfb3c3c1ca46f38c1204a2373c1f503f202647f1463585863cfc11e428d87ee08ca12cc2dd0a8e17c212bc259051a095a315c043204a3612314c04b0631112605985268857103c242842a845703e44184103805a016e2298449045618a402d81230056003467384bb020613d427c85231a960cb41b146298976114c2248daf09f20d541d34123808a048a02dc103098a138c02d852b15cd016e08184c500b6138c5ba852b8976406202dc4e30976065c02d44c5935a2de44df8b54872f18d427a4391898a0c420f5c11b0289040e37e81028247131c0e6817282070a84081829905ca1124220802b0076048c047808b066a07ac1b0848083d71f642954123805600ec1cb82a70542040c14c82e508a61124091836103d5048e04684f7024615a41d641eb889211040448481111d040e0818133027e112422781eb09760d643158d8c8247034c015410388a61124081806500d61b9a081c391029600ac01d808f06be0d8408186f30246048413186288de711042248481168e2d2c7bd8b1e8dcf36bc1d846298892113c1ac83610809133e25d862887230e44006803b00550e5e0a5814d099d0e4637e875d0de60434224844f011e022c01580d3072e0d641b0840702061b9c04a818907222eba1cbc453029611240a6815f072d1d7637e835f011d1bf622984491f051bce2298449098e05cc0e68f8300551bbe19c81a08dcf113c224810d080e2e2c5c18b7f164a0f8c1e689408dbb132c6a0466186760682016c45308921b741d486e7005a2c1c330804705f2052c0a6806b06a600a424c903a8cc319842208453072600b458386ef0dcf1b9c56e46ef85560a640a6803b03a202f2373c66116d2065c5d946dd976619845b4802d160e0aac14c81d10dba034c4e646dd88a611040a680bb016a011c1c94661805a2c1c229814b088205340228661171e1b747ae83931f662ecc37780d30dcd1bbe0168b07029a0114229814b0dba05744dd80288dbb1b74229844907522ecc0328add0cc206445c746e783222b7236ec06b15ba1b9c330c45308923e040168b07008a0574229814b0892053401482fb075200b4583814d008a114c0a5815d00520bec2248107074d00b6051802d16321bbc33086dd15b91bc627084f481f7162407d46ef971e01bc0154661805a2c640518660805b114c05186ef15ba112406083a900d600b2377c0c108a6028c22486e71efa00aa373cb8f0dbb06445d9466180ca00b232cc33f0341185623182bd0bc114ae0a5814d034202140448751005102a603b80a8899f125c24c8028872f260c014425d807a042211bc2fb074d00ae12e802d005608dc25d839706b213e212ec02d05320aac12e81cf005612ec11b852b0ad23e8c7c2425d805600b40a6814b02ba00fc01482fb03d509161b084f883df12ec2b48f7e805700ac01681eb88a611246d783a6805700b46d7802d097605340a582fb099e057c014802b09de091422982ab08920a84220844f0dfe0e5430a825d015218a40f581f908121ba40f786590cc213d42b78c048cc30cd43308be317b62f945a3855d07ca360c2b78be88cc311242278409054217dc36e8b0518160e0433046dd866a0a8422485f70dba2c3c60b8b4d0702157402983b91a6e01ea36ec3350cc20e045858aed0aba0f946c1856f16211986452859d11551966224844f0812114c2208395156e2b545668abb15b22b941c083e511491856122802d0c2a19642b7819b17a1196626784ef204200b230ac02d0976133c277861509e918ae44d84088c2b15bc57344cf899e2b0456a8ab7005a12ec12284530556052c1508441029a063c4d68ac91eba002c3148395159a2ae456c8381079a36bc0fa8ae103be2702267c02d0976) (q (ReplayFast.packedGroup 6 0xdfc1824cad836e32b27aecf5d118a14544534f5d8a2614444544001866e0dfc259832500023e22316c067007a18b27a5c18b1bf93d1e1a8819c8a77136c7d44035870a00d429d86de9e8700147428d1f8446347a5e6cbcd13fd3d0641b908c9e7f24ec05388d898c73cfc6198c630316311279fcf3f0332064c6c54f3f9b6206347024f299eae0c3278bc2bf1b0e0ba2788c2790b9d3c3e1608cea8e1f1b3c3874f0d85a219ba779cfcb0b1e3e5a6e2c06f1ecd2b9e1688156930326041d548e388da2b9a37dc2c90df5033e06788e285570aac081850905320752588c46f1b891b9e58886e699bb0cdc66e4eb380ea3f6a746c59f0596161c7794dcb8b0e381a31ac4bd0c690fee1fd8dca9a7708f469d823a9c830a4c1354d5d85723572027c16b009d37fe00b800d01790e7607e839c9be3313c0c68df095b32b646ff819118b92b660cd8ad89c5f37d4719819318a5377e6258ded032638ba6ecc7030755375e22384510759373623b84068763110c1d84dcb80ea0cca4c0c9810665141e3768404835f06bc283404d809a0c4a6c4c4910665361e14e8293047936160c48197188135460ae8d50943b0b0c0e88a1d03a9360e2238451074d35de15f8fae9abb0af44bf42ff85fe12a424f85b7081d35460b081d0873b0f041ce4d4da0f21c346094d4582362b12666c1b7036a33326a0c315062230bc26482409a6f313c0c98df099cb12f4260823c9887352c11e41d78b4635da026c04d03ad303e6078c3199ca310c0c48c3099cb065c0c88d88966b2cd405e4cdb816200a265dc20b05b6099a1cec20d073932ce09280f09447288c7414c5181120372613c2c31ee5279601e89e5011d013e07f804e9327222c2c38892846308c44c94c178baa082c6a841d78586011c02581d6981f37cc628818d1b392e1e1068b8697a3161c38543ff87fe0c5a5c3c0fd01e12d1e260889a956f12742488590943705740b184ab0932286a53cc1a1068e38f251dc1a11c9e31441a28e3e838314540e049e7997606ec6ce49a9858e3ffa1d8c44b076115d611f8575130b132c4f348378032003408446fb88da043c0ab46878766159a2cbc4a9092e165a2f8cb8720e5079e4d481e713fe2fa44b68129135611ec15c82010df614cc41b8a0083cf26a416b90390d0e26a409489850d0e080461389a9025211ec16b85f30df614cc13d859b059a17c451a899f147608240d281e71fc2094a2f8c9a902520b5c3438c270be2125453c85dd12ee40242c4902a930b25842ee89c88d0f26a409489c708f61bec16682d70be6166c299898514662adc13a82091ffe1a1c3388ae520722672572c1fd168d26164d48129138e254c1408dab05822abc2c4846304f62f344ce81fd034a261454a898b14df029c0e0498594de26124d4ccb3135227fc50189d117a225b48188ae513552f464d489ff140632cc4e882030b3e29fc7374b47834a079a4d4ccb3181e336c5a38a3717a2305c81889cb040226a260bc17702f2272c16a9006968f336c6598c17206233945728b4699cb28d44d7846f17f63c52572c2010a722b9260bccdb1966339460b8b43133d339651a89770a22059c101908499b732cc5588a3316862aba5a3cb47139129ee13a8a7a9967309c64a88fc995714e415c883694df340453785950465309e6138c9585020bb2613c953184e0b0446b8c1782ce080c60b4c2785a60baa60bcda7210a340453785950466262a5e8cbd1134130566ec8e90970f2e1c3334c0f917e303c81888c110e6177442b4c0f917e230c4318539040239ac605cfc91f1530164bc8f230e092fee79189788bc33c8c2f04bf7855e096c0f94baf8a5a39b42bdc57b175e28022bdc5890af52ade55b89c697d30b5c81c4be5821a055a5f1c2b508ba3a32572ce6b02f22b925efc27b13b12f6e5d5843297af0a0c1764bd18bba2aca5e6c1671339078e0f18dfc960b1cb45824bcb889a03c25e2c3bd06060f4a5e0c2c905a228da595c45f0d2d178e15b85e29317262c54b899f0a262aba4c5cb2b0a1e262a595cb2b13392ef626385268b97168c20a85ca97670b1c7594baf8b1a2a8a2bdc58713e5085e2bd83c1042d2eae791904a8d6b10e435a4ba7803e004405b4ba3807602da5cfc4910aa9249e108826a8523249c1484b9388da2ab25c7c7270cdd2e2e27084ac970f3bf44bc46b380861acc6c24b8382ee03040f944c39c6a130c7194b7f898e2da25bec1a71e2e2de60e88b75808a2db6260817496d300fc0ba4b638e2a3c525afcf230cdd2d6e25e84f5093a164a5abc4c103a508a607c822896a3138c4ef4b4d88c603e47d64b4b8b3610225a3c9cb1687118c7ba904a967b01346554b37942609d44ec4b35808a010c11d4ac9966a2b2451b4b358b3e168c5564b0b847e012411e495f961600fc11d492d866a257a34ac943083224b21c4c3890d2a10ca599c4bd072d2cbe2c38dd69657145454a4b278afe3fc2592c4bb0be12c8626084bd04812c7e1958a7788ee29da58ccfed03ed2c5e28881c091c706ac4714b1182c2057c0fa4b0f88f217da586ce331b2a06ec6594b0b8476132c0b94b079faa070a24dc4bb09ea126c2944b058a6624aa4eac5d713a92b8657081f89603377c1f64afd8782115257dc4cb192a08ea57bc7151e09132e11d84cb047d2bce21a83d283830aec0e08fd50bc5) (ReplayFast.packedGroup 6 0x1fbc35584ad1fb2138c5ce818d00c62ba40208cf1169e093c00447cd981a01dc5f9833d180d1ed62eb85d509be16d23bcc447089a1de2030c53b064e2e7403086e5169d1de63728ad3081d1d6e2c6899680ef1d1459f875b183a00045bb84510536111c15185d5055213847ee8c190486088c3bc8beb07a227dc2df8c0d065213ec2cf89cf04e201dc7b3906b10dd1de600a8b3f00022ddc60c822305520a6c12185d90bae12fc04b84ad181a0f3c3d0475b83423dcc60686ff0eb51d865e980010ec22dda1fec5d705461754154826904ce137c1fe47738bae12f42c84765892216d23a2c00116ee1d145e98761832a2f0a3adcbeb0686301a3a2c01500022ddc2ec85d70e8a2ba40c68b9d02be138c25684bf0eab2fac1228c068e8b11442238f830a811cf616b8b0e8e7717543014597802a02b466d4237846e165c665837f1989165e1c183851d3d08de7688cd107023aa200ac015046e165a398c3eb183917be23a85ee8a5f10fc22384848a072edc0cb8ae2899b0af40a8449f85a6127a254c27d1ec1078e67a81e31cd5129616a8f26893f09f46094497819a07da17fc1bb036a394217ec00116ce2d841e58b7085f70ab43ec4245868a0682013c0051b0a37c2011cf230865007675c8edd066e3b3a00ac597002a119450e84cd0ad63d1200ac755048a28742cb85ff0a0614cc17d8027003a005401184970f9a10e424f80bd20722fa4169880505fa1ed40608eff05fe1ff224fca1d0b2e17fc176850301be04fc3ad44978e76091612287550b2e28742ff8be90a06127c24b84f9084610743b087790eca417c3b94245894a125c00a8023017a14bc1228497095216443a287310e7a029c28a858719a509162cb8503093e125c12280de8f9b28742cb8f9f0ea90bfe20f812105fd1d5650e85450b2e140c3f58755083e1f4c3e6905f0fc90bf617d82fd1f410b9e15f82e691eb0b0479b903890430c0c75c45e18bc224aa2b2c2010ac920761608f0a901702cc7aa47d9800207423ddc6011dc11ea600082ad053607423cbcde71cda062471545978b2e1f623c5c0d302811db622e858d1e25165e3b68027002a04243c5876d0f522cc424f8497003a00540ba81830f2e165c68d8d19031234523cbc58d10151e2e24b80150eda05d43d482b51662207423185891e2a1c6c38f86790c3623d40a8878b01463d6a3b6c76d057e33ac00e849f0eb2060c3cb828310160afc24b87bb04f205e4410881d1e76372a410c2791c12167c41082d705c92cc6598876c85cf09f41734b1d857e2c72598cb310fb12f1e1278e80977b09e40bc8e08973f16745c5cf210eb92e166d18d8f032230d2598c0f3101603e43d48283057e12a44c2829d05c92c76105827d047d2bee105827d05a6099a56cc1791c21140e50e8503090d287624f849709e9221e23884068fff163469846bd9c9236640dd8cb68c5f0b547ca461385823fd228bc1b519a1140e2b68236899b1194443423788e608da259c47308a912c6634833d18d5123e13f8d44891b118c824861487730afc175430d95b2377a185c3d106190be6280850303f105ce034854080b3014c02c4123866e407457540c38a022e7c293405d80720c2a001c447087e1332000c00109622e2c59840018006048c000815d09822e2c5ea805d01862fc41bf8d830bb2175c26e84ad0ffe15b45f940c380022e2c0918afb0ade2fca02ec00117162ea400181230aae157c57d8bf0800700045c58bec80030c6c6c1800109823e2c2b68c06800305cc09182f90bb2175c0ae8a1d09821374256801519ce000c7c58015055a0a6c2ab856d03aa030c1bf8bc300022c74083848f00ba2ba2061c015176a2e140838b9103222b7c02ec0d31f69000e2ec85690a4d0006259805d0772337435e86bb0006184c79c8f870c5e0004061848d03fa145a57dc5d9177905ce091831b0bb213040b98afb17c105ce0b98a1d8636360a0b9cb850a1213042ec82ad0bae0a6c0ae84dd095a00540b981d5098205742eb85d909ba12b400a817502e6041c5c08123055a2e940c88acf01a628725c2c31b08a23f1a598c4dd1b052bee29385691b052b4e2eb85d509da09842db46558092337a247cb9d03222f0a17cc33505f2123c18a865515a60cfc19d8bd895a72b5c19b8ace8cab0be419a848f062a2e2c5698bd5068a2fb2247c33507ee048e228843f072a048c1c942f985f201942238b8b08a20ea217cc03f17160cd4047865505f2125c24f8175066a0a6c1548bdd1fba123a32ac335007e023c14d82a915f62fbc32a8b3c95f70cd401f808d1a02007c0478b8b05360aa40ae8bdd205e04fc598905715f605ba598c03f066a023c5c58451055a02346808bdd027e40bc7ef82a3014203147be8d4d17922cc419b8b85178e063c5d44b3195fe053c5984bc9975a2f240c78b889a0300fc19a82a9089a05740148f7517df0cd401f808d17160ab414d8bdd1a020c547e884fa97bb2f747bf8bef066e2fd27bfc34306722fb25eecbd517b20cf45ee4f7d855a0a6c0b78175098e07527bacfdf205e03c232acfe5091f40bc09f823e82f7056c2b9824f091e19540bd4b8b82ba13045c5432589ae0c927b9c5d70baa13ac1fc85b487fb0ff42da4b8b8bb2175c17d8b8a950b175c2ea8a84899b12047e144b18bb2175c0ae82f9099a12b2182c4b10796))) (q (q (ReplayFast.packedGroup 6 0x57c0ae82ed0e5e0a043a1877f0e8a2b740af81610312080c0cb81fd0f56311439887908e8b1e74250815f02c212ac0ae8745040607f43d5879103ea151c3a687b10b6e1d823a1c2ed05021d0c3aa81670942057c0b084ab02ba16243de8745040607f43b9879903ea151c3a685b710521d862cf8c368e9b057c0ae81910ad2362a3a2c15f02ba2b723a1c4990956164c0af815d0e6b2e143b08df9031a315a397c2bf093212ac2c9815f02ba1cd4397874517091cbe0b387488443040c78c82bf0942126411082e30e5e13e41b08089090e1da239ac2bf0e991cbe3978735093212ac0ae859302ce1d0c6f3422184421cd413d87a08f6b36c471981b51985088611087a185da129c24c815f02ba056c6d88e05031238ca110c2ed094e128424c84ab02b64024110878d811213e2110c013004a04043c6815d0e9a08741108de08f1b05743a68d211a6a087c68947798026006c01080b50055016e0b081630582354402d82ae8ee71eac2c488228e871d0c2c487348ec3065c0c48c468e1b11947fd46eb8e1a1bac3d6470d8b121c323aac77f0b121e323a2c74d0b121dba398c56903e91c362c6880e8dd7161c3d044ad8a8e17da17dcf5d10a22164287885a855b000415682fb039e15ac25646e7802e003405b46df88ee0cac29846ab821e09dc2d182c91e111906105827f047d17662e8845b0d1d0e2e22c8303071516ee22c90510dad16d62d685a7067116be1958dcc8a9b11d42fe82d70be5072e2a6854b067107260e481cb055d14fe12682491bf5092e6af824b1aa514ee0438081005112e66d68fd6802b0264021801480bb12e41e6805c89cf14042738338812f0aa414d8001012d14a623284848a37044c08b85968a3316ec60b85b4802b00546a34503802a261a27fc01513c9135600a853e89a300542d744ad802a1b9a223c0150a3510fe00a85188857005482b43fd802a3ec219cc015095900a600a802880b300cc19d80588093012466c422380d204d405c417388b63bca05cc70d04d605fa030cf230eb900d601a806112ce143c4b740618a2a14444f6403593de25c42898a04801300d4004806100022e845ac8199158d018600080611596065455f40618002065c0cd8b5c801300d4000829b055200243b9823c8013002401a82a305360b940018f07001200d40b982a305360b9439d856f087e11441c9856d088e0e9c00082ad0536002439d856f03a215b42ea860508a213840358d8d083e260405c8061119505ce151829b05ca000415685d7088e113410c900904460ce4215900102e604ec39d83fd0ade2a140e884d109aa01ac032840f0a76025226ad02f0445134601e8fc488570a8c14d82e500050ce60008ba116b2087c5dd42238002088c5ae8b7104422c8a111cbcf043e088c59642fd8976056a030c00100c22d6457c81bb176905ee19c8ba882e701a4817416989c629c20adc56f0a51025e11d859280c30004030815b16d501860db81b51611017e01d808e806b005400480010bb20ab42eb829b006a057c2718ad3095a13ec2958fdd095e12fc2b681d100be371403081a100de10fc228839302d22f645f081730172025c1c18afe82e700045b08197159d05a600a843f08a20e4c2eb85d902be12b42578ad302d22fe45ff8c030ae62ff4000800502b20bc427f84d10dc61bac36f8b03032e02e456b4169868a0d0c0b98c0902d22b7a0b9c06f00021144223837f012e2afc0db906b10a1025e00085410172025c0db815b83722bc204bc00105520a6c1218989131e3e4c4b3406180022eb45ac8bb7176a2e945dd8bbf02b200e427f837f05e213442b986d91eae2bac1858345165205cc563405f801213ec2b68dd6806b00240308d9b09c2114421f805f0dfe14ac7ee8393006a2ec45d68bb5174a2eec1bf8343079629aa01ac2ad054607d427084f9095e000414d81d1087e114437f8393012e01ac4c080b902b600d40028189171100d6000803516de06245ca4035800200d40ef818905fa2dac5b0837f138100d65c88b8115ea0d0c01a415b80022d9c0c48b8c812f0ab415181f50856056c04b817b17ea0d1456d417b868e0d0c56b4097812e00045a982fd03be26e20adc0010a062dba02fcf730652138400082ad05361bfc2958fdd09f20744257815b0a762dbc5a98b6b16e62d045b08b7103be135427f805f05e205ea29dc43f08a20e4c15482a304e217540c48b8917362e445c081b706fe26442cf897482b710fc228839305520a8c138800116f62eb45da8b59176e2efc5d28b451776056c26a84ff06fe00e4178824f0ae628b436c85871e5110ae5c08191159d0ce65bd8bad176a048c5d240978312065c561407780022dec5ac818d158d018600484fb0ada360a004c00116ee01dc5f98745167e00245f584b900c2303419c896b0d323e1c04b8b9d00c614ec7fe83df0f6a307204bc76100ee2fcc0308c0d0e8a2cfc0008b7700122fac25c833912d61a647c3809715d20f3437287790cae2d3c3988a6c812f00045bb818d0e722e745698c1c80c30024030875515d101863b0807700022ddc09f8bc303122e743bc8428801301dc3b0800116ee111c21f844d097e226c004809709c62e740c68ae90c8204fc2154009802a01dc5f98761097e226c60e84d70e8a2cfc0008b770bb2175c223844d181a10141f087cd00c2) (ReplayFast.packedGroup 6 0x30e200dc4871e8a0d5c332401380ba00ac1608d51036202940af80130036057400e815b15ba009409c808b0892034c02d856903c5017602e80630942126400e81fd09ea04043ca406380ba00740fe87e10fce1e5415d875104e21d74393871702c101763a8815b004a057c0ae813915b9009668e815f02ba2b740ad8dfd1b4e128424c801b004a13e4813833506c20d647238e5f1c9a017403184db0d323e1c07283271ffa35841ef8e6f0266049a167c2cf1e05058678287c8814b05840ae80a5005519162c387c88c6b3be4786462d884602fa283c6a50a0d18760ae802903560ff43f981828a7f084484740eb807a18b401480eb08110e2628a8388898b0a042dc42ab829610ac15544b9967a08ca17fc2ff1971025e2eb8096839300040e4404980020122256c0f90ed90c2e01b830a860b0d0c18244a985ba12b2253c2d30951114e2378ae68723000467742ad89822da2118c00116b108a616c8bf683c307fc655404d872201320efc2bd0451058e25d8634816f0004118402188f216d42f9401d803a114c0af8161004202dc14982c1150e1e5205bcd510a12016c3ca81010ea21f843f3861504e2018202dc013004a02dc77082d5055a016a05bc74b1aa2142408181630f361e6467581e10f262d0c3c84021803a114c01084490e6e077c399402182be058414982c10f2a07cc0668736803b114c010801d0fa901de0598a40803b114c03b802109421264009801b09561f842438751083e108c2c883330f921f0c81d8587003901de010816102ba1d443ea80770bf21f9c3f0846f016e1c9c38b86151e2a1424322879e816f0b3c2f38a830596166c3e7861d0f6501de10087da80430b046a884a70ade05740b082c11aa2073c253852300421424081816305da0bac16282d3097202dc16980770f7e2a0c3dc874f04aa1eda03bc15f02ba05e46c98569032e01dc0698c48897320a43de846f0ede0a0c53d87ac816f1c9c38b86148043004c01080b6894f0b0422482010e7d01de03b8d0303ba389a0b1c16102c6175416b82ae88a700ac3c14449894e12640b0815d039e11246a843938846121a080c15f02c2040202dc2d500b50bf619584b885c3107405f427182be058c2cd859f0b3a1ecc3e7811b05b209c2127c133027e1022125c32b011d040616e8100844314ac6a841df8582057c2528daf1aa105ee1d981a0824311d449741018a8e07d205ac3f9075500ae08080b500560b5416982d70526128400d8025095616dc0bd878f0f3607f40ef812103c30a0c50d41df82be0784141877482f712ac01582d705a612842db8101016a0b540bd828303be1d2c0fe874883bf167c0af8dfb02f21d2a0bdc4ab00560b5c16984a10b6e04040bd81de83c30784110824b1ab10886127853f1bd5078671b853f1abd077e2cf82791c6d05ee01584ab05ae0b4c25085b70202057c0ae859f04f238240c48db6820302d401582d302021e020adc15f02ba369c7a58e3882030b4c16a879303fa0b5c3df82930942057c00d84ab02c605742db817b02b608f4121810105c22b7473785410b7e16743dc8e5f083a1eda0bdc2d309560b5c25085b70932057c0ae8d7f1b4a369c1708d9509f2064c2e18c2906c236720adc2d309560b5c25085b705aa1e4c0fe87bf02be006c012815d02b6062c0bd8add1c7239bc141859d1fba04843db835906c2102a0bdc2d30942126427a85ff0f71056e25582d705a612842db849902be37f46fd82e11bd613e40cc85c318760d846f941018526058c0ae823d05c239b205ac02b05aa0b4c24c84ab02ba1bac2c980b50f021e743c981fd02ce368a05ac02b05aa0b5c08087b1016a1e3a080c4990956164c01582d705a612842db86eb05aa0574080877b0f22059c2cf8de482031264255859302be05e42cf8e28816b1e6c0af815d03fa05e40b38d7e80ef14cc0f181e103be33ca015c499095600ac14d80770b2602d417586eb094e05745b88bbb036e0bf460840b582ba01dc24c84ab0056164c3aa8b711776057c0c48b9880ef00ac14d82e5050609f401580770baa1dd203bc4ab0baa12842db849909ea057c0ae8077016a2e740c48b76816b129c24c815f02c205742b6815b03ea02d45b78b5316e6077c2cf8792816b057c0c48b9b1722167c0db878080ef128424c84f9094e057c0ae8b5900ee2f0c813835902b605ea015c49909561314398874300560afc17180b50b26040425084990dd613e48138361090e1e940ae81671a2a37747bd8dc0816b131401582bf0e86088437584990956164c250801302ba0084397878d016900ae262822102c2058c157850908a6006c01584410026008405e83930942409a3a1c7310e860a0c3a447438e62131424c815f0026058400d84ab02c61d0c157802b0ef2164c06981f30efa1d545dc8b9703ba2c6a080c013004a04e4080474385c612640af84ab02ba164c3aa87968e63128424c873109ea18cc3c44731898a0b9415f822102be0584255815d05da402439886330ada07d43a187ad0f32059c0fe827b1b291d0e3d2815d0942126427c801300421da404480b50b121cba398c4a1093213d2397c72f037606e46d1472f995e06dc65e44c582c2058c39782af02ba057c262472f857e12ac804815d02be1bac39a422182063c64110872f05c6129c24c815f02ba056c631472f857e)) (q (ReplayFast.packedGroup 6 0x1234178451984f6173a27fc0f100510bc617886d889a30bc431d44ab85e21b8a246c2f10c2111a622d858f0bc5111e2fe9082887f08244d4434d93aa14620b8c88d116e0d34785838d0a9a20742fe82bf09ca22ec42a82ed10e220f414089cd0ca216242ee816702e222e46d1812103fa21821a6c8bd117620f421f88711ba621f4825834d0e4d10fe45b8f150e2a3bf43248b43125621f429982d319d60a0414a82970c662c4445c80c11e4a07e4430434d8e2e3c0445642f78bfa04a217ac58710410bce16d85b1069900862a5802085e30bcc404845d05e60bc440f881b1e020bd438a42f185e6206c17987d705e60b5c3b5843f08c60bcc78a85890e361b1440482f105ee03e41ed443f9e361e9a1a6c47b06990bd617b82f50ba61cc221bcf9107b510be2f385e90b3614cc23443ef821a114a1a6c5f30bee1514304434b82f2095a179c48d087e10bc1f787f108320fbc1a6843f10320d2c246845d05e20bdc27f82f286971d04246843f01f21d8c45087a285e70fbc21f842f0fe210dc17882f30d620d2a1f7c34d095613443bb8741069a12ac268846d07de043c3e082d3021a123422e8447050236ac14a882b0e8609aa1f7c48d08ba0fbc2e8882a89a311b4246845d0e820bc417b82f30a9a166c1f6851b0d961744307877107aa228407c87ae89571054246434d885e0684255848d08ba104c1a644ab891a10fc21784aa888f123421f842f088e12ae39f87f0888f10dc223848d08ba1d12223c7410bfa123421f842f10321fdc41584131e0216d42234437891a10fc217843708b612ac268881689571d0421b84570ce6123422d882a886f1d04246843f085e10dc2fe84ab10321fdc399882a8957123421f842f0e8e1fc440b841909551d1e2468745882a0d3221bc43f085e121c20884370fe21d141a687f68e8b10fc21784370fe2121c20887410a9a1d143fa44379e8a123421f84370e7f1cfc40b4437890e10441a684368e8717442cd851a886f11943a1848708221d0421b8803100215343a2c5d10b361d1221bc4650e86121c20883b3091a1d1c21b882a8e8f1d042a68a210b3620942e8874588da146a3a1c741087e20643fd83b3144220523a0c7e3091a10fc3e8842f0f8a1cce209843788da10da2dac7170d61123624687ca8a370bdc1798732891b1234409854d0b36146c40885d1085e1fb421f880705ee0bcc20b846d0e65123621f8807085e12343f644d18fea123616885b4869b174c17b82f305ea11ac2ce834c887f10fc20f875f087e107c20884d10ee1111e17882f3069510fe7e0842f087e1d042238fc1087e1d0424c8803105610bc24687f68e831d0424385ff0bfa209a3a0c7dd207e1fa239fc41909a110fe7e0873f087d111e3e287c70766111c3f1443f8ba611bc21f87270c960b442378471017e10ec2f3892b0b3614cc204886b0e491cfe231846110010fbe17b82f307dd16d620b85b48e6f10640d04733887e3602398c46f0dad1bae1898311001a3622223c2f105ea111a246c50f05e20bd41d9848c8cc71074322c603090d16d617b82f30b3a19bc2358b008b2f082c13f889e8a771a3c5c7451b88c6117440843ef887e1b2c1f744ff8c1e0f52273c5ff207111a61958431a0522aea217c42f086211a424385ff0bf21fa423784fe88d310bc2188fc108e614ec23485d108620bdc17a848108ae1b5c28d8715057a139c382880c89ff13fc3e544698862121c234846d090210ec21e8597086211a4240843d087611b423784870eee20641958fd71576198c20380cd02363ee229dc431017e121c21d843d08ae14ec237846d0e8e165e2fe84490fa114ee2e882f705ea1b5c38a851b057a1c143a0451b8ff213fe15e84e78ba20bdc17a845b0dae2bda250c08901bd112655d85ed1fad10be2178431017e121c21d8457102210c417b82f50fc617f441584150ba611bc40b868f1fae1c9c522442f885e139c40b847108620bdc17a84490fc612842fe882b0ba611bc19580bf0d222c147dd44e7885e128425585d105ee0bd426887cb0bfa17fc1708813101a115c232846f0d221fe438f84d58a1e1852268c2f105ee161c22d83d30d8a1c6c37a44ab8fa2201c2fe843708de2062250c431090d111e287848c885f11b417b82f3088e174c2ce83ed0d9610bc21f444788da0bdc17982f5088e12842e8868f0d960fb42cd84370f96153440944a1886220ac3f184998bfa121a224c4570901111e22b8431017d10be223842e8863104420e8423086110de22d8436888f3ccc3948f0c886f0bc417b82f50ba2161c776843688630bdc17987630ebe11b421886cb07da166c2ce87770a9a1d4a218c2f705ea17643b843d9857e3e9a0e3c3d908620f7205bc1c7016d10fe17a82f70d1d10be218842f0b3a0fb2215c0710dd10ce66c38ac485ff333417f42ab88b609c613a904c8443063c61f40eb88e618da009c01301d5078e00982aa8043004c0104015802600520e5c0130a750586009851a82bf004c273415d8026072a0adc0130b69049e00985968203004c27f40e580261352052c01309a1022e009844680c7004c21f405d802610aa015c013067100a6014801380261d4400987370942126427c8089002600aa02dc617086d00ae24c815f095605742c887350c8a1f82009c013094200ac1608220804b065c624401d8322) (ReplayFast.packedGroup 6 0x3c1438e86b70e361b1438a8efd0a8e23342c3846108de0b44495875d085e14cc1b98917044a0c0c20c83d3038e10d4079814f01f204741c588f30a7e017428480c703a605ac01445478a2a029c48d82bd08c2161c219871b0e3a1b1435b8537122e0b8421e8abb0a66178229bc30308322bcc1c54535837e14d405a4023804619ba29ac91d124607dc492905f1235144e22f84330d2e232a268c6b51ba219920fbc5f91ff240fc2a285990d6a3eec0658f68816b06fc05a81f71069114639482298c2e171a0fbc9211246246422f850f057a08a4492846f0bc2185460285330e3e238430d80cd01b603747a485a1075607dc39280a3015e02ac14e806b09de0d5c0a8802907f603cc07842299246246428786150e3a186482d88e10452068410086868453416c47089190a1e185438e86190e361b1438f845f0ba2246c2c3832d123a08a42b3432d85c2107421d843d0892121a114c46d082a0ef4114428b83420ecc2b241f98766158205ac835016a24620e1c5390bc102d649081bf1246070c47088cd05761d8c22f86b90e2a1b2406680b50d6a14cc2a985e1124902d606680bf1e8a180c20880b50222154c48e859b075611b418d87ac838724843b188cd0576029c839866b0e3a1ae20dfc83f123e07e44aa81bf0c26255c49c845f03860cb4487904b0e4e1c5c39486850b3e1b8c14589ac865b1e0c47541c38c26255c16082d31ba60b9447e8273056e162434b86350e2a1c6c4a586491dfa185c3ae892b0b3614cc168846f08a208940f18775034218444a141bf9272247c0fc88d70576145419688fd0b1206fc3c3871b0e3a19e4335827b02ce06cc05381c2865b0afc6e98ff5065a243a0dfc5890f0e1c6c33c82bb037e0a3c226c27b20e1096616985fb0a8e1e7412c41bf8f0e1c7433582bb0a2a06fa0fcc83f123e07e449c844d12a6416c06689571f7e14cc49587270e2e13544aa444d91d6254c49c844d12ae11bc4aa850f08be25e439387170bb6161c4a1444d92a624e44aa850f09aa1c7430c856712a6080449c8953076607e448f895509aa1c7430c871b0c2e1c54340850f05820b5c172827308f61d9c2b185330a6e14d42fb859b0b9217342c485850b02161c47e84d11ba61b4c487841b021e0d2a0fcc83f11ae24e415c84610caa255c226891f05aa254c28980cd12aa1784299879903f11956226891f05aa154c066878c889b235c4a988eb1272144c15c80a720e619ac38e89530d722552047c42b075901960e780df01b6113482a803f00ca378c32a8029083a32ca00dc0db0f1203746ff800f0036023a3d8c59d129d133e2b884cf1f751ebe46e895d1206191c4a4442f883a10ba1d7c4df075d14ee2e983bd0a750cb65ed8956819303242a9832c8f5b3b2c48d47ab883a28f23d3c4e106c51e96053882c8f4705b414347a18e2e3c1449a40b58aa6044405f80cd01691e7e7f0877a837b07f40de479d9dc20bb414b826103e91a4618d83ec8453414434841f38582069c0f9822902fa078a1a6c4e506991e6e1528297047d1e6614b87ba8f2b032c3ca479782ce080c2888d9e837f059c0df479580fe03723c9c0cd0a922c62246c47909191e4606685490ec11e3e13e8d768f1b22643c4c0db01ba00ec05e478385aa1e060d383c88eff1a1c0d045678402159a3bdc2c70ef51df60ff82ce8ef705e45724779857a30123bac47706562aec51c8fbb0ee91dde13c834a8eeb112c0608be50e451dce07285708ee306940ff8b168edf17ec368476d8a4226fa3b5c4e913d11da646c843312b11d8e287851311b5149e49983031291131e2b68526806f00dc7af415f8eae057a010c02121110f6616983d8896f0d4c6e7430b896e0c2a111c13f04450bf651c84c709ca0bf23afc8ef09aa23b20eec1dd1c1514fe02e80da86e7167c48241af86e606ba0afcfc902bd097e202811b14fd01ce0398477015218f412f840e898f0cac674832b08ee28e429f8dad098d15f6296857c8d630cac3af45d78bae1ac23b0c571075612ec195832f09f10efe1df840a8aab18ec2d743fd87fa073a280c50109ba15a42aa475f88421d3a010c2d70041087e10f8d1e8eab12ec5ab475388723fba3a8c2a501e20ff23a7c363097e3e2a27ec49509f90efe1df85b68a7f0cac332411d823a14fa39fcb7903a9141639f8d3703361412110c221189914f67278e3d068e313a227c0411f6d02462488090842f113c10b45279f9214f217cc2d5034e0b04797844d05f2149a0bfc543011501ce36690791f3a05fc0c080728a0b063c62044c78a0a1552226c1d5098e073a10bc44d042e0aba228c451157600222d7c4210b5d13c6278808a8e9b283c506830314151d2e21d89828c6f03941978636809b0c44264804c8e930cac4f147478b823b7a3a2c14b15f909760a3825d028908ae115883a8e870d8c3a0c4bf06311cfe6308e03032238c2399c11f023a00a2292cfd313ba161c4eb451d8876341a015c5250a3a00aa1ebc58707ad1cc618b8dcc8afb0efc2be4723862e103a31dc1190c751b8e13c89a88dc309d4104817904a11b667ce81810e791ac604587a88ce72af4295463b822a00a2012c0251b25184620c858d0b9d006600c83328bd3297c2cf8a108aef13242bb45e380ce04aa2dac2091699152e2c4858713e1146e35c8fd50dc112362fd872285e3))))) (q (q (q (ReplayFast.packedGroup 6 0x3bf423782d112561d7482580230a66166c419806501462f8c3c7883080cb2104421850f02060b5403282c116ca069c2528f2f039e096c0e440659082210c287810308b2161c2ed871d0d6e1c6c36287150c921e94249853716121dd40d04035908221142fe88430a1e2fa401a402180422274208884300ca05c43198273107616745e8406594422112010c0211071017e2c482b70c69008e3bc882e804321040b88023004100d624980bb0f4a335a010c0211e8a115c0b888451076210c2a685870a1e166c2ed871b0c2e41a413982ec804305c44208021004720ec22c84150b3a210c28785870bb608a438d40218bfa211200dc0b5037e008400d80230bfe121c20e82ed04e610440d08035127a24d45978f00806b17fc243841d0df200d42ff8487083a11c424284e7053e0b4c02f82c108ae0bb426785330a860194284838c80cb07443d184f880bf40c416082ed11de251c48983030b3e05e421d8073099e38542b48b4703a100d62ff8471090a115c21d8487083a1be401a82bd099e14cc2a18fdd05ea234c28a85e0806b0bb43c888db11de251c181803505ce244c039817903fa37b201ac9470a5a0414480858d01f2349a011c5ff090e107437c82ed04e6008c49f893d126a2074090876f1fea174415e858711a2239448482bf059a069447b820901f241d2011c5ff08e2121421d8487083a0bb451087911292257429388f1006a161c27382d3122a01cc26781790a863f74709401b80be06fc05a80210bca008c00d81f2804717fc24384290f2a3d1421d82ed0582139c14e829f05a6019409285b900ba03c40828239046a083c0e8817f099d006e2ff8f4505da09cc243841100d20b9c267801b0a6603042378023129e2504746890c8047008c77f891280d30714480894f11b601a44a3409b8ba616741de8eef0bd5017e05a802100be06fa034c4ad144a3ac202fca21127e11cc2ff8f45087a41ac5108949087625744a882ed090e10a42c38795006a0b04273829d053e0b4c03281250b72245402e810f0b4603c480a8d7c806b23c44ae88dd0a2a07f40b54021816a06fc01a802100be251449d89590b0e026c0348f010e2a1c6c3248efd0d8a07e482581a1122210641818dd3038e03e447f409b92b225142c382d108de24ec22c88d90ed2145438a871b0e3a3bf436286b7085e068479f853680bf008401a80b5037e026c49e846f126a017c468806911ca2fec780405f927a24d422d8511057617842998539044a092c47280cd01b6017c06e409b804200d405a81bf03d201a404d850f11de3c9429c872b0e5a1864327828b03f31794238841d06560b8417e843b01820fbc203409b813607e43af846f05a21c5477e842f09f507e622f85390719026e2f2847111de251c79285390e5618640fc8931083a0cac04d82e10496163421d8757120210146e9870084970cac7dd82e083d300840df803508e207a406680db01ba00ec3c48dff013a092c1d441e98ec607a422f82bd0e0a1c5438d871d1dfa1b1435b8f251192239c23782d1014e161c2178537034107a63b188db11de0ae4053846f0be1008601a80b5037e008440e8069127e256c4ae894911e2117c2878587057a2bbc38d871d0d8a1adc04d81a10a4e106429b814f038d026e19582e11f763f243ab80c30b2208047304021804224ec4ad89590bfa04a42438f3f08220e2a010c493013624fc468893d126a17f401085110b0e12f4778409b83d20b5417b80cd0f5e036c3c48dd31bfe026c57041e983d217f43688f0b05120bb20f4c76312ba237447881ff02d7117c4a488dd11e2161c0d28a6e806b02d40df803502d607a40f9c937127a417c49a41e980d207a44a6895911da0b442ce866f08be0af439486350d0a162447f8dd31222043c3bb406985aa2d940668fbf05f218bc06e8551015e02ac03486f7200a00a46e981f304b604145e541e988e60dcc0f4850f08be14cc1c6c2bd0bc10dce4a78f0d0e4e1ca43078f33128e238c25689131ba624020f4c1e90bca11bc1c683d71ba604942dc8373021e16946b98d7b0aba357a1ebc46f08be0af460288df0b1218d21c6c77911d10dce82f890a83d31ec44a789470eba11ac1688461082a0ef429d872906ca3ccc34883a682d700d40b5893711a224f415d8f0d0f421c9a0b5c0b5006a05ac0e28035016a008c4a688d50d721c5477e904b1ba62432011c2d11e1a008c39386c711a5071616881c516be144a0e2c8d51282191c47d416b892617943d88959129e236c3b180a71e1a001c39385b90cd2374c0e28900806b02d40df8035103a256c49f895112ba135438a871b0d921b144a488e3095a24546e98902806b06fc05a81e9127624dc49f88d1127a0b5c2a685fd0d72118c2cd84870e3624d420886c5006a053c0b541e988e607a41b9895b11ba1d8c05382bd0d721c74335907311e2033406e80db0f1202746c683a886e717f424384290bfa121c208812906e60e2e1c5894511a6239c3b184d5057a41da1c5c54d0b3617f416b80358b0e124c3858f0104e61c7c174861b057e2f8c29680351de10dce2498f3f0ec63b641c0835b1d6907a64ac894f12ba236c3b180a705720e342a685fd025211b4299859b11de251c16681ff20e6199c33686c903d2054c833416b877a0f5a05ac835123202d40df853503ee249449182bd1236) (q (ReplayFast.packedGroup 6 0x1cd2178ca6301be0bc420f8a5d01ea13ea178c0cb0132019452180cd136a298c239905d0aca050c5278d7904fe0c0c50b908708322b620b5ca630846159413f8a17013201940a1810d04e618b421d82f10c9a1a141a5816b0b363f5c52e42f181320304531842300ca15940a1827f021a285c229816b14d20cb452e41f794c6119419a86f8837b12ec35040f79d3e1e7c617814f1a5903d653181f714d216742368a57077a105407b8a4f01ea0224211875d0e4e1ca43078f33095a238c1f889dd142e043413f814681ef298c52b8415077a07dc534859d08da1194841875d0e4e1ca43078f33095a238c1f883ed13ba285c086831b04fe1c4407580cb018e15ac032878b0ca503d65218a57082a07dc534859d06ea11643ae87270e523bf43078f330d1a238c4ee8a1704fe35040de409b88b210541de859d0fbe3eec29985eb01361c9c1b383690c1e0f541e980f701ea160c2c582f083ef0f7c5318ff9207e17e421185450b321ad41f78fba837b116418183bd0f4205941ef81f70cce0cd44bf8d5d014e15240de89b483ef0ef41818459066a0b0c0fb86c107aa0f4c3d080f30afe05b43208a170b4609e444d8e7883ef298c1de83df08b20cd477e86c908e615240fb8a690c2611b42e9859d0dae0fb42f5836506363f323d0c3d5164e0f4a3cfce9f1af2332a3cec20111211e6626084f48f1f0a4c589478d80d60cca3c4cb4313551e1e3da81b7037232921d0c3a107e502d652c89d914c63c5405a871a8ed706943b54251821e192434082508f0702fc06686650e4a314406e807d1ba11df604484fa8ef3020c3bbc05d01bd06be6ba815319fd056e2f681af02b51b365ef838a859f0b3c529438b8a5a0e2a2ecc97d02ce27621ebc6cd07ae3d3a2c7c56f0e7d11a60a98d7c87b721cc1ed88c0886f167450444139486104c52b42518df62e0c12843db9f9622ba146c59d05190df622d858f06f60df421b846886f3116c2c7860f0e2e17641ed837908d11dd60d28b1682e70ef420a81728e2712b4445428b819a11dc055836b0516036a2d7c0cd201e16bc05587128e170334385476f8c121b423b5cf1517661c523b4c4e304d910fe3cf827584ea10fa308c67f1fb90ace15986108ecf0a5472047638b3a168c50c45498a920bd40668dd887df13ac1f7475f8ba2163c68746e1859a1b823a4c30303411c8e17a80cd0a920eac62887028e170254807453f8e1614fa31cc0f30c711c2e00885548793069c2a480cd07920b6458c41bf806a06fa2aac3c10aa9035e01a80d68a4f12843ca805c87bb116c1ee42b58bca149a116c2b50459139e15d84e684530afc11441e5858e0792055c0cb112d00d605580348e0311dc3914013a05e004a17fc2ff00091a463488fae8dc7059c13d8db88a2f145c4f381b91959145e6ed85171cb115962b281488da7022462880df013202f40218047028628f40064691852e1a42358c837028109c607c82708d23033476b45398ab23982158c0f9056212b2112c53904491a362c68bc48c2306940fe86108d0f0acc0b3907a8cd30bcc302465584f6089a31cc42102850f762c78fcb1f220f72309c2d1059a26da308c20904ea1a3210dc1a5043517c60068dff1ea202f22f4cf3511c515de2c3863489db049c831802887d7030437d436d94ba043c50b430b8aee09020d5c6a509da4012062ce7b07d63a1a01bc30b0c7200da050c1ab018a0db405680a089db13b420545cd824e08ca2d7c0cd0dbd164675683eb1acd16161b084fa877f0efc20341d7821e075a2c0cf3b1ae9159e06e80db00fa049a04fc083013d159600a814680e7046c03941e5834a07f40f2453f884214fa2b1c0a904d9070e28882bb038515462a884fa8ac302cc0e9453f8656022436f83630196031c29f455181121ac456645478166128229fc30f005114ee13f811b0b6609b4277840a8a6f14e40d2877c8a6b240478088f88a5f09e42e6418182f20602293c59d0bd10a362d1888480ef02cc291828d00ed144e01d8fce897302cc29184b900ed13fe48789570b4a252a10dc4630ba20acc05384e708661c5438f868b0c36086a273c515014e2c1c21944cf810604e427f44358c02079a116cfcb0b1e03e4116442f8226249a06bc1bf01ad0fbe065833287af01bc1d5400d80220034095438d810a01fc014438b8af63a4205cc0b904cd0dce4d9820114c10c1e1de830711c50bf60a3823902850be623b863b081d0bd62a48496830337f40c08e6e859f106451f428b8e8a049a144c4df0a55096e62884fa846b165431880d4845709ec0fc422984fa082c67284f50736137c2534225834a07fc16780c1119e17c2107c95f028107e66de8d9483e7081c6df41e988de2e4a0e3c47b019a071a03dc33500f5071e2a990228217238c08586fa838b022450f41bf819600a20d4c11b0b5d05fe15c85f082d7168c13c810f11c63cc41a5412197c6289425640b58d8a12b4529409f80fa00a2039c4210e9101a616d8f6118261dac2fb406581fa03fc014403583524152011c0a712f900862e783e50b91006e0df80b5003620e401080230bfe20ec510889d1e8a14bc4228843082210740d083030b0e110478087150e363bf4362892b0eba412c0e385330b3620cc11586b507b2027c2534023907220ec01a802110861164420850f0b0e176c38f861b0e2a) (ReplayFast.packedGroup 6 0x20c04f839d0782004c248832f11360be2045c035009a03c40e28077005605046178467022a0f2406e80df0196017403281e3078203a42bd852d02323f0c3028701113e169c2d68187011607da08ccedd1932091475c4115809a03c410a814681e300d408a4077806a03c403b8115823218ec08a877880ef03c4160804d05ca0a7401a8077211e027c0a04077806a013416082e5053e0b5c176860100ee037406580650b1d01de02680f1038a0b04172847705460a84015803500fa027c03b813b020229dc197801281e30b0402682e505ae0a747d78f0f005600d456485b91c4603c413c8bbd1c6e38244e489c3139627140c88461057a2d0c63286351356022403e8101203503c651a8a371462417c517404d82ea088c119804d1e1e0a0c51084c51c462b240788a3513a228dc5cf8a3081e303c455589f916862ab2078c1e91782043c07889c90f12272a078c27302f20d2c6ab86890266193c42780dc809b08cc0ba80b504fe09cc02689b314262964163810f08da168c1a586890c9e055c0608c50809b03c411181c90a8a11ec0ba80b500560c0c057831d037e0c4c21583a708962e1c09b804d149606841338339032238ec29e833d1c7d0ce62588c6c863f2adc7ee431d81e20372189c303015e03c411181c90a8a11ec1198175016a09fc711802b037e10ac1d3844b170e04dc02683131496068418e8c41188a0dfc61e431d863a383c1a48e10863b0d1419d8e16862714842b7889b0b310c0e06f80f1844607242a2847b02ea02d401a808900fa020c04f85410266140c078844b1b1a0e9a178c9b302f2284a133c30314a50726119822302ea02d413f8e2305be181456485b91c5a306c73781910312326c6f48089045e02dc0e482f084670f24111c17504460c74133863d06263c3c0f38f9d04650c7682d860103ce296403489d9173e2992133c77d04cd0c4e3048373175d0aa64e3850f1385099e1118267097a13042bd873484cf088c0ba8f8b206a02d40f382338c0211ec123422382ea09fc141860904661df4540825b019a0dcc56e8e6f02da088c564423384fe00d43528233013e04cc4d88a71170e033427483b08467138c4ef80dc84473e2c4de417582ea046409981150eed085621084fa82eb05d401580df01ba02bc06680cb0eee078c1ce83c1042a04f4847811d0a5a15ec23382a90e02061c1198b6d044508ce0e68734842b05d406e80cb042a1ddc1e081e30056050c6e68233065e175a12ac0090e8908ce1e0813d08ce1cc2111c3c1211e1d4414a81d0842b05d406e80df015e00d406580290aaa13ea0bac035011201f4041809f0a8204fc1ce83c1211e1d446e68295042a0cbc0ba84fa802700d404f80830c760f0403e84fb0026423c3a88295042a05d6045873e802700d404f80830c7600ac23384fb079204c418983c100fa078c009813b01d237340ba87a908aa0e7c2b883090af607de1118293058207da111c58f053e0b940fbc267166e39dc7458e8503530dfc52541758a4213e20b5c6690d99035e1a181a080ef0f04009813b08ce0ffc6e6402b8a8e01dc0158495093a13da015c5470056411c04185470166124406b903b1ea5035e823808301ae12440ba807d01660dac01a843b02d602d416081cf054a0a7c17281858266133a0b5c32f05f2139455c402b805602cc0b5823281af02cc06f80b30112020c0d480d7209e07bc0c240d7806a02cc06d80cb0112027c1ce8333093a035c041850305860dac25b839508762e1c678898481af00d407f80fd013e035a0d4c0b3046612840b5c3f70ac104c603e8182825311d4244848081eb27d409480f513f504a64ed88ff13fe04a412a40f591fe276c4ff80f5090e108c27d412993fe17f4503846f140a11c447f841f1fd627d421d8f010e2a3bf4165875d14e6274a07bc42f021103d64ff85fd140a417c50340a58132034c5d1409b912601a653180f700d2297420f892280d303d41ef836914c6155c49181f701360294105827f0252420c301806905b61c0c759826682530da45218a570aae03dc5278d4107660c0c74987030652138427984c119aa0ce2052ca57142e11b41ef836d0351026e5318a5706d2290c22e8473077a11b418d809b07aa01a450b88e302161b2c060866507560ea42988f4506ca293c2f6868f0766300204dc36914860c7c18e831b14c611cc52b855708da29a430182d10a5212145278303013501a649181f704fe082c07b82db00d216a405285ed02ba04a465d81311641029613f8a6308e60eac1b780c7019602940328b208253298c23980f714ae12140948665044605aa1eac59b0b46285c034c92303ee09fc5318473022201a20fbc0f714ae277429284ad0c1e1c24208851881ef298c23980f714ba12040fb80f581ea299a0fbc0f714ba0da45218a6308ca293c52b841307660c0c0fb8e9e85e31db42b8854309f103de1b48a4314c611c482e8a4f14ae0c0c240843d01ee10640fb892320d626d4178839d0a4a14b475542f185e238fc04f803503fa25fa07bca6308e20da4521905d149e295c1818a670766106407b43d38b5a153a1b4c92314ae0224178c16b01b903d607a89228353168c20a90670e1e14ba0b5ca6301be028c06580cd136a0bc40b5862d084610ec2b289dd050a04840d48a5c85e3033406f82f11b8a2dd429683678a4a))) (q (q (ReplayFast.packedGroup 6 0x18cc5b281f103be03546e9816f04b20a5c147858905b2268a14bc67f1fd10a3e13d8db502ce26944d18b9f133509660b786330a5a08b413d8db51c6a06240b38e0711b2344413281c4845b162411641f984b20a5a0f8c259051e077c0778dd3052e2d9417681f11ba6077c147829716ca03542cd827b03f21d7439486170eb6096a0fcc20302ce07e214bc28100350a3e0ef80d50b36162412d8f1f0e11096e13d85c884b303bc06a80cd08e6403c7e0826f0a6108b62c68aa683bf03540ef82810b36374c11689030eba1c9c38b8534845b077c14080ef0bfa11d4294801a83bf03bc319822d03bd08d621184a1011203c406e422d819a096a0efcdd301de18cc07a82ed0bfa2d9406a859b1202240c18e88ca81df08b40ef8dd301aa166c0778a030eba1c9c38b8f0113e508b66e98259046a12e4077829703be0a3c4d08167045a2a92147c0d50b361d7439387171e2a077a11ac0ef03be03542cd823517162a6211ac1df1656096416a87810e2a3bf407780d50b3608d43ae89a0846b09642ab81df01aa166c6e9871b0cf21c5477e82b70b121d7411a8167051e139a1a1c96d086627aa12cc0ef1ba610d2077c34305da09641a180d52062374c1308c95004a18c481a84bb01dd0d0e06a85ed0686098424b434381aa17b4348433b8ada180214bc27316ca077c06a859b1ba609ec4b6829714061d74393871715da27ca14bc2d504e60b9414b82ed01aa17b483e433991ae255c18ec0610d710a6613d88fc83bf0a646e98a0103be0b044cf816701aa0c741308a010b7a09ec2bd8db4863b077c14b82d50cf90a660ef82c11ba636f20efcceb12a9035614c80d503be0a044aa4317886e27f216cc1670e1500966de801d804a2b740c4801c83bf077c6e980d50502006c841852d020a15ec47e8f8d1285077e6e980d50a5a0a04082827305b20b8c14c857b0dea1c6c33c88fd128608b407c81df02ce2ce459d82071ef2235a14cc0d50502006c0fbc0cd0b5e3f04388900f03ee24a20b7c16f0b2a00fc06f40d581aa1a42135c26b0bfe17f455a426b956617ec55742358456096422689a084572f3432a41f18bfa269c0b382030455035606a82ec82231e1c58640ef91fa255446b879712a5035618b831d05b2374c7d7829505320a6c160826904d607c408880a101de035411a80dd01b600ec3998095066f235c0b388fc81ab0584217809f01a903be06d812701de0c96232836b096504467d7829505b209a40f8811104d6037400d811b026a1e0a088c56d022240ca18ec2d914e90c5e0f686c286273eec7a2430d9ce639ec19d8c60860718142bd8ee685f3147c31b8062856b15ec37a42b18ba617445594025804a37f2151c605071509f60e78b7f0f1d099e27a87a709f508f631480e9188508ce170903a84430d6c27d42159cea3a0c1c08cc283ef01ac1ab8dd083d32a2451385a5151d078e3a78fba839b184c0ab41c9887a1112098c43d1e59047e28e8fea822b006c526813101ea045408f4131952a29340988a9b083e11c424c8feb153a10ec78a8b4305a211bc38a8a2b1dfa046c5a585e68263293454d8a93173e2a7479e8a8d026228ac6d582c1131a2a6c2c482b1152504c654986ab0d121b3c4718a8c823f2a544508a9d14562a3454d811997563c0208ac219152a09fc526811f11421d641698a9d15362a3482f8a93083e046c29d848f0262051a02fc841117e224408f811502e211b408c88c500be119445388b101f20ef4323837910b21a0c16090311b5621944408f6d0dc1017e2318119022a05c423688bf023e017c46384750906104445880f9077a04843af837d2106229a08cc11502e2224408f88bf0bfa231c5cf88c4822b210445f8891023e11c420f88c5022a120c2fe88c716863c54440871505a60a0408d81eb1dfa051c08c875c822b22fc4488841118a107c08f81c90bfa3c54463871516863bf4440875d023604520e4c11f117e224442088c511621194453864710b20b0407c8dab055622020a6c5fd0da1047e44881e3023e1c9c38b81c91189047e0e688c701ea0afc168866f20961d740b888810b36082c13e8b1d093e129c585823d01ce047c3998001029a18741ec41e39122073446380f503c607a43ae859b0b3e220424f811b108107a639387170afe1bd446241e38afe073446381711e1a231439387170de9073607a8891117e228442041c99e0222c20d4c20312f9061e30083b882eb257c0a4415f856a1d8c52f41379cd2157c76d41198b3600f42178f6a822b166c28e40f181a61592057c0471ded025e1b584730e22057c1d6407788ca41b2027c5dd117d00d620a894280570694148401380c61732008c077002602d400882c301e2004c03b804d005600d406e80df019a032c057805d00ca140c0a0823b02260c547118a3f0a0a0c3419b86e90c160d141104011858603c403b804d005600d419a8c510f2a149c25080cd00ca078c008820d0aca119c0a0823f0476132c2ba80ef02263edc04b81cd062e388c282830d009e155c1dd86bb1f0e0454525837f000e04640c78dc31cf9046670c8c4500ae0c9208ac1a91c5d013e03282c306b62c8402784f50a062adc11f404f815e013a080c279142503c6044807d006a01dc00980b502020b0c02680830a0608fc265808b956e13e2009c04d006a11dc07881c50116) (ReplayFast.packedGroup 6 0x6bc044888e8427077c44d41af826e0a0413f8273013627642c48f150e36185c16785ce826f04fc0268089026e05941418631035e14b42bd821302d2093a109c73705ee2a7a0d7c04d0426027c0d78fe6849f377471081891cb506be0268213013e04fc099813705060224069809d09f60bc4163840b049e1384221906b144216847ee857b098e3b7406b81ae85e301340448137058e04fc0268089026e0594141863100fa04cc0d58213024e35e420584e11fba15ec6e08e430312384a163c4fb1136288427e4213809a04dc04481330272423c1e08295053a0bac27d85fb0426093e23b824e826f0134008804d011204dc3c984fa826f013413980790136284c4be89b305e206040d281fd033e197433681e50ef614cc0608efd058e1744825868b14ca081c23d85a1075a0dc409b4333866a0eda193c33508350c8e19a83ba86430cd47c4431d866a0c9a186c33506410c1e19a832285f30cd41da41a1868e068217bc41703410ba61a081a085c70cf40d042dd88da0c1a08fc41f023d0b661ad86f885ab17b419d42c988ee0be215dc0d30a2506f62b481bc8567138c3cc42a98bf217ba14bc9d9142616d452941b3836626aa148cecd1d8e35bc20583e502e10a3e06e804c84671224119427589c20e84199426b8292006a12cc05d07f9088e11181a084af0e0c5114253827609042bd41a383462722128c67f1fd234ca116c28d02e108ae14381050a5a15ec14c81f91a4506d635e81b5195206dc66441b5836a06e46e342278d2a10b429681050af607e46984223861a182c62e833f1ce1085e10a8cbf06fe3302109c4fd113507ee50180f9154907e647e80f9128507ce1fb8d3a8387142461341b39366068e0d181b3144200aa0d9c8eb02ca17744b041a391d626cc4e58f150e2a3bf482589af05a60a046758295173e1d7410b89c4830b1c5c15a416785822df46d784bb03090596008804c809f0aa44e4404d9182013c43f82c9107e223c2e882bd02ca09e4176828310e62d0c2c488c305ae068c431903110ae17740b3805f009a12340b841a39686230c2e882b317d2215a0b2c04f10fe223c0b285fb118607e48254165857a1744027887f059220fc447802b0c020b5c0d9827305060b8c43982090b123c542ee87150e36215c340868b0cf21aac0d1822702e2059423c867303a106ce447860105ae0af4027887f05920b9401585d105820afc42b887307b6144410482770b121c6c39086930cf206cc261404f907e223c14082d303862d9442b8dd305da0b9443982951182088c02741c3911e20fc140821310ae070c02f88c103e60a5415f88730b1207ec111c2d3050217ec78a88c30e2a2e7c77e81710eba085e08d8dbe83e7223c41f828105a6084c0e1805f118217444318857034a0ae416682e90bf6230c457905f1e0a05c438a811b1dfa1a2c0f9875c8387218c42b8281044621cc46081ff034a0ae416685d108c6070c35c85890eea230c38a871b029e1a2c3628207113e085a111c8c10446161c457422385ce07fc2ab84630d7218043ba871b0b2e053c362821782e23c4c4574213907e3c3c44741fb836221cc13d8c150dc507e639387171e0222ba0fac5ff072507c611680f48047008c52541ed8b56084c2be4181857625f20bbca63118228d44aa8011133e06045008177155607b43558a3482ef255451a88c1030200ac0f8872902ee412c1354177946a05dc2cd859f15660b5c0fd4177940228d4008899f02ee07b6341867703d905de0bb8a3483e3255451a88c103022804008899f0cf207b62bd868682ef09d40bb41818022267c3ac8bd71e362724135829d058a11bc2cf85e70e4e1ca439586431e66185c33881ed15560e740c08567018207920f6c8e31545060654b8283057e267c15c80a708c205440798175047e10442bf85c682ef1e4c4e4402b92a622fc0f88a33030203d41048aaf057a00ac0bb85d103da096416e82c903ea068c3458b6283db08ac4e381f903e228cc0c080f5155e0af42e8876a830308ac1418a60805700ac2a98258809b082414886870346094433a402b8056013407a8fc90eae2ac455781f11466180453e85930b3e3bd2026c22b00562ac40f88a330506180453e837315a900ae4e38533045607c4519802b0b3617b402680f505060dcc0c0404d843208ac0f88a33050a10fc5f4899c805707b40f88a33138e08ac3048aaf050603d42c482b704120b1c2e88273009a26745e6802a83db11ec2f982d703d907e6111899c83db271c0bb81f114660dcc4dd417794c207c40f6825902ee28cc36c8aa9021e095a0f6c1f1045609641478a33059205dc13981ed0b36085c14180f50412094c341871703f1085e379825883f307e455741ed88f20f4c37b86a505ba17cc7b8840f0c120b8c0f68283042d0a3e0bb8aa9051e095e557822b04e607c451985a304ae298434182830e2e07e2147c1f1021e28ca12ccab1155e08ac0f88a3314c20a0c5a180f48457298412c81f114660b5c55782bd1e3a3c6c07a82091e2a162438d8679045507e60fc80f484b340cc53041f99f962a820f8caaf03e22984169895303f203d41729033052a227c78a8aa90e361b142568aa083f3374c53041f194c20a044a941858736129209bc07d030903be00381370ab6156472a40d581de0bdc06a41df892a1d9206ac0ef03f2)) (q (ReplayFast.packedGroup 6 0x4a46d285bf1b46170c6ca802f00f6189436a80fb025d04a60288c2902523664070801b06ea00bc09984bf206a00142ab8307026e1aa2099c05101260d8a094c02f00a230a40498d9d06a2365c1848da3108e0f2c34f86d5064d0146028835f00a20d64094412f8d363432094cd97005e001402880931b3a3664094830d0d4e3ce40978da30b7e0c146d28da70512367a097cd9900a204a4017830d0d521afc25e812f0aae0e5a097c00506460142094c0931b3a135c26984db1b4a36846bf86571b2a17146d1867b1b4d03ee1e6832680a3024c6ce80511b320b8c0024051800a024c6ce80d7081a365a017c0931b3a0bdc20a802f0252250c044804c805f024c6ce82f707be067401780511a7a0f8c6cc8359185203ec0974051812636740288c29026604be6ca85c50612368a017c19d0126367417b8da51a7e0f842e185bf1a7a36646ca8da3025e0d6427086e51a1a30a40028d7f005e015403d86230d7e0c8c2ab8f64833b024c0c9cfc1003504a60498d9d082a250c61480931b3a0bdc0708d9906a2365c00280330252369469f85c31a7a36546d386e51afe015403d804d0c46037435f83a507460c8c2ab82468253024c61483df00a2051c07dc0e11b32024c6ce80fb1b2e0d44083c1ad000903ee0288d3d00a603846cc84e1012636740d08033020e368c07d8846820f194413f85bc80a303846cc819d020e03846cc8f471b2e00cc002819d01263674028807b0c42188c79c86bf108e0c8c6a78da281c3024c6ce80e105d10146073805100aa35fc132812a820f03846cc83511b2e00cc2708079012636740a48f630dca368c6bf884700aa03ee351862700f5038603c80931b3a015c0838d9704a608141ef83e31a7a1bb46bf8193097e137c6ca8129206a098c7b18d0d0aae16e46d1802f021e0f3c026817700f6314406f8621013201b40238f590052038407d420584a6015c10286ed1afe064c26d8d95063a04a43578d0d0c4e00bc03d420580f2024c0a381430253094c0838d9701263674025812f040a34f46d183e3066612fc81a82330252121c2ff85b904fe1492199c253020e365c1998d950126367425f85c51e76368a199cda704a6041c6cb80570666368c2bd82830c0a18242f685571b420014269831d1f320c8a199c4c91e75094e02b80931b3a369439c86af0b8616fc3138d951b4608e603d852d005e08e4686410781260c6c03c830106c5024e0838c2906c2024c6cc800503b633846cb4107820e0012118c2310d39041e0498d990cb2041c211835b1b2e00cc32c805700f6006c311837504631afc19941078126366432c835b1b2e00cc02b8079009a0374083807b0c1a187a083c4d309b636840838d7e81270d540498c2906760012049cb5504a608c40358355012609d423e8da68127094c6c6806b06aa107c0494253800a0d541298c290677091437f8d9684a70d54270842d1fba04fc1298da2866b18246d343198cde1b1c39342f583be40d2178c45b0aed0bbe15c906485bb29643378a648047060421985150e3a19ac4d9802312c90a46015851112f907064be8a4b0046070213ec587013504de35f82f8819f04dc067813f0932033c0d58089010e0a0c0998281027e09f426281710a5a21d41168d7d1dca122c1f1829084fb04fc09981370356400c1ac8886835706ac27d4251853e09f20d5c0cf026e04fc44e4155869a17d209cd05f1115043e2fc8392819f0cec06780a501460bd41788087026604fc09c888b163e05c420a812110d209fc43c81ab021e075c6b38d09139a0f442c040cf86760bd41788087026e04cc09f8139019e0d4c801888702e20554434827f035721e40b8888b063210544e681d682ab113c445841501f21ffa067c2f511160cec17a888908c20bc409b8133027e04e406781ab01361744128887904fe264c434852d01f23f2c64f8d0b1a621c541bd8155078d094609f809b0ba211840998251065a05c2128c415021e0b741bd8ca283570bd444a81ab04fe21e42cf846f05a2398c04d41ab85ea21a407c8895019e0cec44482f1027e04e4142858d035605c420a859d04a234c20d5c8690b1a03e409c82ef014e0e140d5884c85df21a42c680f90a5a327a0d5c52d03da34d469c84f10c05033e09c813f066a0bd41788081026610540b880cf01f2053c1e78869198e09fc17781ab194e32c40c48cb4819f0bd409c813f066a04cc178841502e2020419e827f073a21e40d581cb1a2e05e4067885e867b0bd409c88690b1a14b469342f185ea0cec09f813905e201ac0468041007622244458749067a1cdc692433d829e1cdc66243359baa3312178c33b19da04fc099813706760bd4801888713260d140b88ab70a5a09fc32882f703ae1d3417842f5867604dc099813f0272022403e833d05ea400c19a809f06821494676852d068b0d141a38ea30dde3b4a1a3c2e303b63aaa1a2cec71d32035c76043419ba20d0217ac33d026e04cc17a82850b62047a17ac089026e04e4099813f1fd6121c801811f066a195c301809f05ea031c26386b48683031c39241b585fe145c17181b483ab0b0c0ea433d811204dc09f833d073a0cfe04f80bf090e031c6cd86b4867b01f40448137026604fc05f9003170e027c06384d0867704dc09f8fc0866b2e1c650828485e3164474a42c78f3a217a09bc1370502) (ReplayFast.packedGroup 6 0x3dc4368889009a053445588a10035053623788a9029a21ec16587270e2e3c04451414d81ee21b46e9888881ef222400d88a3009a082443d88a9056e0a04782871b0d8a1c5477e82d3043212b40b8814d083e046c0f588ab028e1d7401e859b01ed08261048277169a22a215ccec5043a3bdc14bc04701bd0a264448749111509c60e98263909a097642d826302e2214c02682711096053442e82d108de116c14b87151dfa179c2cd825d093e046c416425d809a214c138884b029a2174168846f08b60a5c38a8efd0bce166c144882d083e046c140842f04b90a5e34b8dd3109109c6138811910b909c622d804d105a2284138884885130b1416b82d310ba212c237859f0bce216c39387171e02214a131c84d10a6098c42e905f10b5098e1318849009a2284416426390b63c5438d86c5095a214a123c41f0b7208b443a852d1a0907760118bdf0c0a06cc71c81dd19ed08f6296857b04c5005e00b808c83cb0a5405c41c1883a108c01081c11236006c83f810720be248a0e0c021123906f61c6815c826728840998a5914a606f451080231e0217a450941578af6109c01a8156835f02240d74035806a252a0dfc749070d06f6099855702ee298c36d8c95004104ce2ab81330c7e05da099c133038e06fc09985870046284c0de891f073a223c231823d13663c0438a866d12fa06940fe81e5038203042b3423d837e04cc2c3802308f212a42cd8f010e36185c08085c8837f294c099c1bd05ae04ca0deca210c7e2cdc14b415d824e037a06cc15d0ada06f479580b310160c3c19280d9078606fa11dc2fb0926001a025c2bf009a352c0258247041a08f411d4247848e0afc7d2830a848f108c6a0404b9a96091c0258740848f0904227826a844b089412341a9835200aa13ac7371115094e1298ea2826f04dc753426585263cda131cc991d721984767425784ae3a7c63582e91d25095e12b81a10cc23af212bcc770dde320a123c2471d41094e64381a11da5091e75f8661190908e676681db1d6d089611281db0cb231ba112ce97048a31ea10ec21d03b6196463a421d9902091474e405580aa3b0464386611d45076667e815303b1085e2ce84510cdd085612281ad1d51022e590808b0481015602a8e990cb231c202ac24500a9081610a8257042d05560aa85f283b33b4475f83fb1ae103960728eaf1daa091464840e581ca3a9c0d68c7481cb035c0d08c8a80c735e467680de8027004c232801b0026107c13f839d0236018c19f8146806700cc51d40638026107c08d843b087209fc203814703d601ac8464013809a018c0fc85971a92181427d832f002607642b8401380c613ec0fc8205023609fc2b18331065e0e742d580e5097e004c233406383f235242cb860502360e7427d84390876103c2d985ab08ce018c3b980ab097e004a102c5df09f507e60fc8dd3004618120fcc2e7123d07de5298749149507864d981fd12f906ce0d989c8838f223c05ac011123d008e44781c7004618fc05a41c780461dbc05a402394c60b6c011905b12fa071c01586090a22080c5928e64838f008c48f85970e45068e5318f0114a5008e48f8023002205fa011c91f1496298c008802312f90676249898b1cc905fe7d5817f003e031c2b3417f80ca05fc0898161013e037a0bfc27f0416083c14980b882af14b40fc81051a6104de64586611d8904ce2fd83b8812f24a400d4021812e04cc4a5883f003602cc4aa86ad057a23ac1668137020e0b5c78e82730042192c38b89ac8043036c060846d12aa071c0ab88fd1e2a162438d8617004104de4aa8b9f1e1a23f4396864f038d04ce04b88d7033a23ac09b89551296068c0838a2101ea1ae409987150e36028c32486c5038e05fc47e41c79ba6036c1f5890e8347025c4aa88d70572252c1788942833b025c09b8955003603540e384ff06721e4c0154137907e025e00d8097210504a60388274812f006c23285ff0bfa041c0ce80bf085204a40fb80968253006c2fe8107033a119405f812f0166028c168846f0bfe03d406080d3019a04a40d181370a2214dc477413788de04dc23782bd044a417c47341a391b60c64469419d908605c415e82f1107505fe2568942826f05fc477412991aa253c0f088e881eb006c01580f5020e111c49040f5908200ac2398945124204a407a8dd3122204644ac4129928a03e400d802b20ba256478a871f0c36118c15e846502a2028c097409788e611942988097069e41b2083c925025223c4422895708e6006c294895d0bfe118c083895a826706940ff851a820f006c4ab847320ba11944a48587025e028c0598106825f3d4c37e8f8f01bd04a600d895703ee2112083c77111b903ee10e8d2e81c313f427c40d198e6076c63f40939d4a3b0c3308c8880ab31f40ed8c8680a711cc0298dd11f35014e23985311eee3e82028c1a3135500ce01981ad01ae312a019ca79189d00be0498d9d00a230a4083802f00a230a402980551a7a35fc01986e51b2900ce0288c2900aa35fc02b8d9909de014c69e80931b3a17142e18da301a23692017c0511852024c6ce81291b4a170c2df8d951b4600bc6cb83511b321ce43578627047100be0178375012636740948da50b7e368c25e805118520c04019800500f6188c35f82f90aae099a017c01b00a230a40708d9906a2365c01980931b3a)))) (q (q (q (ReplayFast.packedGroup 6 0x2460489020804b007c012898a80e7013403780df004a2782037c0df01662782028cc330322362a00fc1330aae007c0bb805100de28a454c904b0e4e1c5c7808a8a80df155c00f817700de041c4a18119121d01be0378073014e0132037c01f020201cc15f855702ee0134564802105063c6c14e80ab0e2a1bd42bf823f01fa01ba055cefd0d921d7451b8aa511c62ab2053c39d00dd01ce2ab801f02ee01cc0538165134225dc5a1896c814f013400d84b911ad01ce2ab801f02ee01cc0558f150e2a3bf407c80a7145d02ae2ab801f02ee280c4e8904b030a1c9a039c1b10aae05dc231804d00e6280c4e8904b0e4e190c38b84cd0c2a06ec0dc816f005d01ce2c489071e2901be7d58567018e13b2028c375004a155c00f817708c6014438f861b0e2a3bf403984cd01e601bc05389d112ee191c51740a7a09607ea039c0a71342412c4bb406f803e040415f8375009a006c1418f1b053a05d4107813501ba037c04c8b3480a30dd400f855702ee3c042198995004b059400d401f803e374c02880ab003e009401081ed0591014605c80258156142400f804d01aa0144099817900de185438a8efd004a04145014025809a035402882cd023a24ac337853313f2006c039802480df267c0378a00815704cc00f804d01aa0144166817902ba02ac082811d133e01be54b80a700360a040378aab02422a8a08ec01b050201bc08e821b173e2a4208ecb9f133101be037804c820b0b3455989a104362a62055c0ab02ae02e600f82d3009a03541408fab05ca0a5408280c709da044c05c410581b6058405c40ab809a02ac0b98227020a1b7c08e80c7037905ce026819f004901be037802482bb28040ae8715056905760bc801f009a0354028896d034a07f40ae8a01057a04cc50182cd05a60ac477e868b125619bc3ae82070a6627e42cd857102f62b341348173044d05764b68a0113d60d0c28a871d0cd60bba00fc91f0266057400f809b08c62994168804d035a028c06e80c103461c5438f86491dfa186c22982dd099a043431c8024803f2994168804d0112007c0c041ad8d5a01320c0c1a31e460b720aec1790266299404d818102ba29641788a5282bb0134012815d033e292a0aec17912fa26cc0d2809b09ce05742ec417982f205940fc417982ca013425c801a80df046c0e2404980de01220aec04d004a046c13f81c48203247c08081ad009a00442a88178820306b4302804d002204040ee8e39050a06bc1ce81e1015605720f0ca63142629945258bdb12f906b6302804d00222b242dc8e6f035a0776026879303c106b6564804d0c0a16e473780110351067e36f80c70a7d06766f6818d189505fe77b804180820a5a0bdc0a91b8a0eaa0b5c46506d611cc05582e104aa049a074c17b00bd004e01280e900263faa074c025083e007c08d80e9028e3d040f5411f84c6080c02f40e9804a107c7e0811b019e050c617801f023e09845a38309006621d403c8c30803f009420f84770236400c7e0811f110e018c2d8816b0152007c0678033168e02b66188027035a035c6158189187901e603c8252803f11dc012841f02363fac08f85b102d616cc0098fab090e051c0f580830212007c07480ac82d704c406a906b0c8902b67e080b905260a7c1698645015a163c05e40ad85263f04031825102de15bc04fc52d09f2027404f82ff01ae149439788a4813f25ec102827b12c5027628b823712f50096012816b111e0044179809d0c0a1e4404f80a1814205e204ec02502d605fc067888f00fa0bcc08d80b9053e027c82a80ad0139027e04f839d033d0276012816b111e0bcc00881790c0a020c03e80d30ec21c640ce809d0179067608d8025019e09b40b5817f111e01f405c82a100120bcc23b83a90802004c0cf417f819e223c00882f308ee0a941058211013e0dc40639055015a0ea40bc906b015207720bcc607035206720b5c025019e046c169817900990096026802502ca0a040f28477023635242518ceb028214b42bd829b0ece0fe41fa80df00aa0e3c3154025911e0044179860502d609fc296888f0af6326473681a9004a065c3c88db31bcd05ae0f282f30c0a002408d888f02fe1d9c0b5820b0026304c0f982a101ba0e84025417f83ca0bcc302811b028203cc20883f902fe08f418089d914a60f74531417f83ca0fe41798605111e046c0a08009002625f453181f7051605fa0fbcc2f1496087405381f7071107960f2811b028e1b4413f8281059e0c0a0f2c11b02e6051a0cfc0cf17be0a8a0bcc07d01aa07946754173850218240998604829b13e444d8768826f06b417180d718d101e60d680d718e1012e10e8136807b017c07b850f029a013401e82630176124c0538cd70bfa22d432388771ba60a0c4428279198500f602f80f709aa1c7430c871b0c2e197c287814d043222d42c3803d10ee374c3ac8283110a219c025820104f205e4788877f0b96067c208817100f228f201ec587009a03e40b98171083e0aac442803d0b36096a10cc81d0099053615e80f708c201340a6805f0bfe006c3198283090e107c0b888750c6908261408632829b0af407b84610a1e178429980f7057a1c1438a8efd0c921d740a6859d02e1053600d875d0b36013420f814d021a25cc229414d809a047c00d403d85a60a0408d842f03d6051c01e8f6a81ef) (ReplayFast.packedGroup 6 0x2046e680130876005c02640ad8316383200bc01709f502760e9809c802f102c26f809700e60efa007c00f002d0106019832b008100ce02084e109f2010404280970066033c0358b2100624232019c0410026021425f86a5098202b4019404182c6021404b81230192101c2028035061203fc6708d4b024e010428389930e6903fe04b80850246101402880ff02c6056c59084fd019e01cc1b184fa82b7025c0428123080a01441ce80f102ca01cc0ad84fb03960d8a0b2c097010a048c202830909be03fc0b185b70af213e41b180cf048208fc1618d9081ff058c042809701fe048c0288407080a04b426f812706c613ec070c07301c1049e25f812682c7021408d81231b9901e6296852504a601e464782451d5503c60428051019200d406dc56f0121031e250809901b9022603f803181e2036c09180310112020c6c684e1018e004c31d84fb081202e407040f180a202246cd80cf01e202a2000c20900010586123800080ef01dc000415d83820002087c10f000105660fa800080a7014c00041578c6600020a2c4250001050e154800082670c940004131846a0002097c3130001049e1198000824b07240004123a0060002090c1310001047632280008233126400041078f060002082c24b000104063d5800081fb0cb400040f98c5a000207ac89d000103b6331800081d703ac00040e9a0ba000206cc70d000103562a68000819b420c00040cb92520002064cfeb000102fe7fc8000817340fc00040b5a0a60002055cd11000102a63928000814f02fc00040a19eaa000204bc4710001021620f800080ff11cc000407b88460002039c5f9000101be23a800080b317fc00040578bfa0002028c4870001013e2408000809b11fc000403988fa000201ac465000100c6044802f8002121c6cd8fbc8043008407a4025828a033c0a1402380023f040118f55004a034c6e8892880573f040004025800211947a980d30e21008e0008465096e1c44069812e8043008401280df193a000400d8f550043000400d8465017e008c06e8557019a000400d80dd08ca032c841816b024e00840a5873b08520d6c1aa906d01d612ec06c8500804b064c00040238002006c011847320ba14a41b08d9a804700040698096803f25a4000401d845a08ea008c0e901ed000600f80110c02013400084e309f6007471180c92009007600084e3003a013406a8183003e1e5427d40118002138c00f90210566007447a801f0002138c27a84bf095e408427d82b3002200bc7328e47131600e41ba83210462395a008c00109c6004400e801f05663d948108023005608040128229057e3b847114025809a0a1c06a81b28047007c0158f17053238e4747855f1d11007648f8011809a007401280d5004609fc008801f0c1206a45d74023803e0004271801d004a13d40be804d01aa00c40118163164202840324031803e013400e8001004a035430482b3009e2f7c71c8db9032e319a012c04f003a000427180251a920a040c189e90d61009600f860900020acc027801d09c602a44f484f506e6358425f833518b63934723819900b238e41308e6e803b00040b48b51051d0006012801d003e01340288001055a00fc26082c3006205946e9803505ae3c7481a84fb1f1613d4560822f00161cf403f82a7088604943a882ae806b007402882ad0062374c012816519c6130400f84fb14fe3e2c1b08431003e180456480351dd10146012804d016a0144012801f05a60b040b282eb0c0211ec33981d3009a02cc00d4051803e00c4028843500a2009401882c1003e01340c3829f04ca073c05980a680a3009401881650582007400f804d05ae2fa478e84fb0b0a0a1c1ac808500fe09640108479078219cc20384051e9a40dc6134031838e0096012801d009e36a400f804d09f602e41ac835f00fe014409280ed1e9a015c017891f0062180416b8479158212f411582bf0485015e00e804f003e00ac10188d680a3007400f84fb06c20d7c1ac80b9009e006c48f87530e96101c01040319c8e37f47328e5702463932012c01d009e36a4012891f003e00ac02680d515f606cc1008337005d0096026801f004a1824300801d009e36a427d822906b202141b08b5b006215ec01a824e8063013423c85b10e6610140638dac804b007402780310049013e00f877d009900c600f82e703cd009e1698efb19d5009600f860912aa02e40d482911cc9007600f802b009a0074012803100de037c01380b30abe02e4622818900a100c600f802b0402029c0188c45031230cc2608f8b192615746424031814e007c015898b0062013c525850f14c5013e0d3801f0582059c25281d102da3e2a018c01f009d009600e801f0056066c0cb8191004a00c42ad855f000a007c2608f8b1c3900c6053801f1c4a38146c58609003605941418dbc804b00740c88197003e00ac026806f01be009c059855f0172362a00ec01f09f600ac0268073003a00bc012837501be009c05980b9015606340188df50ab237dc33d82d51f161cd46fd84bf0b7e0674607892d06aa1a8c6f7862700ae01ea055c0b90156314a05cc01f093502ae61d802f02b2007c00e84fb005612d42ac8c550cf60b547c5873518b212fc2b984d9033a24b434c84ab0a1614344cf4025814e01cc01780ab031a00946fa40ab814e009462940a7803e)) (q (ReplayFast.packedGroup 6 0x344042817100f601341448ea48047008c00f4021803e0084011c08500e601ec109402180f6021400f8005011a01cc09f815702e204d46c680210afe01340688411000e008c74d837f1111008e0ed85c71ad62f9c383870907d20f9c44580f70c1e16ea010c08500f636340688993013e08e200fc0851b1a007c002813f02ae008403d8085019a03440b8804d111603dc3a48eba8043007c002807b010a077c79d8f8f027e055c4c98048803f007c1378598803f1514097400580f6021404780471b1a008c031813f003e001405682131d121d1c0244005800a01ec042808f008e04ec09f80bf08820c7c037879b00420a5414e8154800b023c09f81570106007c2968b6d000a149472981951d09011e03d808f027e04ec09a801f010a01cc05580d300ba14b403382ad042601f404a8047062e02bc7428d65018a152a057c5c1032a394a03ec2ad0426025474381951ca9017604780ab027e01f409d80ad048200846d4820d00b902b603d831e815701ec046808f027e055c041813b01560c7c120879b03aa339a055c01f0a5a1494697814f199d008e047807d00f60214011408f80f60374042842b00f6023c04cc0cd1b3603aa047c07b010a018c033808f063e0152047c08f00f6018c042806700960164292408f810a01ec0318067009601ec031805900e601ec04280670426024c2e0822304fe057a040c36b00fe023c07540499d723b3c0ed8edc808f02047a1403d882a006c01e88b2805301fc1d34021847e09041618da8803f01ec042801f004200a40bf806d02ae026409d8169075e02ac02384dd009102ae0bf8e7902ae011c26f8e15031e3912023c4f91fba011a04cc02100da055c03d808500ce05fc0568029804201b40ab801f00f605fc014813b026a053425e8047964213042928dc11cee0654721402980f60214033817f0042007c02380af0052053426080aa805301ec0bf801f010a019c0238021015e037c06e8099022e044c01480450157066c0ca8c2a8043008403640498b36050c0af402180f604fc0248063010a019c055802104fe02b610e80730b72057c064402180f60124031813f010a019c0568021043902b6046821c815701ec0248063027e0214036805901f501b603d84fa809301ec27d804900f60214033856901d5012609f80df016201ec77b8076806f295450a810b14b5007e18080e100ee03fc03d808501c2019c12281db0602007c01b80df008e157c08a8049027a3084055806d0506035a055c301098201145a386dd16ea13e4064805504fe13741e8814303d101b6024813d00f6076c070808500ce03fc01b8245015a25ec06b831f184d012603d81db010a019c1808037008e091462f8049032a30b2024c0ff00f6076c070808500ce007c1808037008e157c08a8157048a317c52480df01ba0264568804500da050461180ab0e9a09240248c3e815701ec0ed80e1010a019c07f803701ba037c04c801f0602011c2af811502ae2924022806d09820532036ca47018201b4014811302161d3201bc13f026a00dc5a48d5b1ac606540c78d430722355201bc13f027600dc25e8b21098201ec09f80ab0a4a39fc6e481951c9500de03d813f015604d427c889b029a138c3a68037049a092470d4037978e380200fc07b003e04fc09d81351cfa34a46b680ab01c600dc13c8ec90e9a12f40a640ff80f60214070806703b60dfc1c0801f199204d40698d6d02a633ea07dc0670439038603d808d010a019c0f7812e81af01ec0ed80850042019c15c40af815e076c1228c5e815f317432c8e708043008406e817f015e10ac0428077003502be010817f09f6184402c852500a9011e02381db048a3132023cc4b0cb238ea010c07b02ba008200fc01f008e0892016cc2f04d5007e00f80af005a038464280d7191a00e464b40e1803e02bc01681a1048a3b4401c8ed8815f2b7c1228bf8805b029c194802d025202bc6128153183d02be01680a70252007c122841109c20c6c0ec401f81c2007c0578076803301dc1b5803507e60062070c6f901c23a8410a80fb01c23a842158cf9042a0ca40a98d6881f7021400d40e198de011e25f8311097e407c00f4019803e04cc023903b092a124400c83c481a30d7467640938126032606882450cb23a6a056cc4d18f606dc616407980fe01e4074806280f313ec09080510ade051400d805100b202240188067006601e204fc04d02e102362b784fa810f15bc028403184ae04dc12b803118da076c63c40679b1a10ac06e404d8b3a225201fc4dd01d500c612b8659048a3a52007c00f0636021404b81230232097c203401381ee222c3a48012802f06c424980bb0221004e29682750a4a3aaa007c00f010a005c09180970062013401f8ce3011a004c202404d810a005c67080f1019e025c018804d06b2122c270908d0076019a026c085012e048c67080cf080a101c7388dbb0dda02b2007c085012e014409180cf0062003c0438359080a101c184812d0236004c120808b14fe0464026408b8ada0412026c88b0a4a34ac1e68ec680272db4260804102b240d2007c085002e338404b803100260234846803f009a021409080f1028a025c018800f1746033c27080668103087c07d40678242051427d808b09f2055c3aa809e809b01440918097080a13ec26f80e0802f021404b806700d6) (ReplayFast.packedGroup 5 0x33c5b28d77001e0bb402b8001005618c417a8016803b015c2dc801c80330bec6684017892602ec12e823b0032170c00b40238046004c00081e3014d008e007800100260d4408c802303be099a011c4e1000240840078023028e01d4015814901ce007c0b88001005a33ac114802705821acc159803d003100b6007812a80470354009812100a20d44270800f00020a0c140852b1666099c35281450982008c1d28c0b18a218bc00e40238002008c39a85bf181d008e07781f10e69004e00084fa801f000427d8001001e004c08240218cb6047a00fc13100f1007602c80d50039004e27d8f8b097e0402000c01f0002004c0b88131004609fc01040238002004c0ac807b017229440b8806902be297c0308f00803f000403d80a70002007c03d8131004209fc009872304e6314406080b9011205640af80230afe0bf4086802d0e0e1722016c64908da0732011c00102b2007c098802104fe004c03d80b902be01a404480c7094200d4391802308ae314405180c10da600b4393864b0eba1bec50c402d857a190c38b81510c2a03cc0e14023806a110413f8045017a0b7c05b40218002128403d8c5101120564009852d0a4a1c8c6e28b750e69007e0008159013600040ac801f021e225200fc00102b204e200cc1d30041000600f80010032014401681ab006215bc06c8315004500b6000801300a210ac6cd80a8803f055c00f402380f206d4138401f800201e401180190026007c0b882f70142363427080e509f20234260809c8047008c00087850059008e011803f2021008e000802b00261baa00fc001005d0066000801900763bdc00f8035010e1d4c027401f803200ec00980790dce029402940198026007c011801900a1008e6bc8030803f004c01580790dce1ba2009c097010a03a4009801f0df1008628b82628027021407a80f100ee007c03c80330025007e03d808b00a1002605d8043018e02f2002c04105090006042800500f610440b88009003e049401080011326225416882168003007c092807b001202142158005065200840b8800102ae0a0c262828d02c20c7c43a8468804301fc2cc854509d60dda00fc00900f6007c042800502e20164039804d00e601640b8807f082210ac6cd8993075a03dc44588950b8e0d941de84590ba611ac02d401f810a01ec00c80cc801301ec04c8085000a05c4004807b05b2007c02c8073009a024c7b7899300a9007e004807b05b2012a00ccd9b01010026042807b0012007c01c802100461e3403584b700323d4c01d82a68047008403d8098803301ac6e884b700323d4c06585230575008600f8073000a04fc0ab80210046))) (q (q (ReplayFast.packedGroup 4 0x1e00386ff006a01dc003807f09c212ec201804e800f03ac0038daf00ed001e06680eb005615b41104005800e006a001c00f011201e406380dd0942001c0008005004a010c001806500e21d0c01a80b48007003c03c84a1000a009407980a3000e000c28480f908ae149403485db0e3e186c2664003801e0014012808900f2128402181090296014400380030246002c099800880170034007808900f2001400f802500161284021805101ba001c00080b304ca02d4301852d0a4a1d0c21c84e1074a17dc00982610e69004e0078107011203740608007000200dc1eb8012801b003c03c8121024601440038001089203b2002c00f003e001c006811b000900360078051024200040068f650cf61384014400d801e007c00b827f00f2128404480dd002a001c00080b5006a024400685f1184e1d0c26086f0802f003c044801f0dca01e4250800716ea0d9a009c013002e387c0c88c86802f157c2ae8eea8027394c29c8e66801f01ec0094007800201b40078023011200040b88017000e33ac160825d00be00ac07b849301760bec01380191cb207fc1cc4007802e0004011808900be003c06782ed02e2015c2dc822d005603dc00e80271cba00b477180c3162a001c5d3850f0bc6075c441402d8ab6036c0034027805600f200bc0230112) (ReplayFast.packedGroup 2 0x1c07b84d50e361b1438940098002000c41a809b00be001c07b84d50e36185c0008003001e001c07b805f0136143c2ea8103002621e4004800b1cb1004e00189931e210046445827d0002000c00380f708be017c2878011037d003607e817080170244000c0070002006a001c003000e006a004c021058d)) (q (ReplayFast.packedGroup 1 0xc44a80030012002c44584150019002e00182748013000c000809b00be001c07b84d50e3a1adc38d86c50022000c0048869001a0004001809b00be) (ReplayFast.packedGroup 0 0x1c00280070036000400780030bca0472001c007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25848 : (runProg 6 (evenMask 217) (s25848,get4 s25848 0) p25848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h20 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h116 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u16 (R u15 (R u14 Z778 14) 15) 16)
  have u8 := (R u16 (R u15 (R u14 Z779 14) 15) 16)
  have u32 := (R u16 (R u15 (R u14 Z780 14) 15) 16)
  have u48 := (R u16 (R u15 (R u14 Z781 14) 15) 16)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s25848 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4615 u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1208 20),(R (R Z5645 u48 48) u126 126),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2232,(R Z6623 u104 104),Z2232,Z2232⟩,⟨(R (R Z3311 u124 124) u126 126),Z7579,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z176,(R Z4845 u8 8),Z176,Z176⟩,⟨Z1445,(R Z5782 u48 48),Z1445,Z1445⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6855 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3572,Z7703,Z3572,Z3572⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4989 u12 12) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1712,(R Z6070 u104 104),Z1712,Z1712⟩,⟨(R u113 Z2708 113),Z7165,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3829⟩,⟨⟨(R Z984 u84 84),Z5464,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1937,Z6412,Z1937,Z1937⟩,⟨(R u60 Z2947 60),Z7490,(R u60 Z2947 60),(R u60 Z2947 60)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4708 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1323,Z5668,Z1323,Z1323⟩,⟨Z2277,Z6755,Z2277,Z2277⟩,⟨Z3352,Z7615,Z3352,Z3352⟩⟩,⟨⟨Z244,(R Z4867 u8 8),Z244,Z244⟩,⟨(R u93 Z1491 93),(R (R Z5843 u48 48) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),Z6918,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3639,(R Z7743 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z5008 u12 12) u32 32),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1786 u39 39),Z6178,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2773,Z7243,Z2773,Z2773⟩,Z3879⟩,⟨⟨(R (R u20 Z1015 20) u52 52),(R Z5502 u48 48),(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨(R u103 Z2016 103),(R Z6452 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z3007 60),(R Z7508 u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩,(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4747 u8 8) u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1357,(R Z5713 u32 32),Z1357,Z1357⟩,⟨(R u109 Z2317 109),(R Z6810 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3427,(R Z7647 u88 88),Z3427,Z3427⟩⟩,⟨⟨Z300,(R (R (R Z4896 u8 8) u48 48) u126 126),Z300,Z300⟩,⟨(R u93 Z1528 93),Z5978,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6984 u104 104),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3707,(R Z7773 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5036 u12 12) u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1827,Z6240,Z1827,Z1827⟩,⟨Z2817,Z7310,Z2817,Z2817⟩,(R Z4035 u8 8)⟩,⟨⟨Z1119,(R Z5552 u106 106),Z1119,Z1119⟩,⟨(R u109 Z2122 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3056 60),Z7528,(R u60 Z3056 60),(R u60 Z3056 60)⟩,Z4511⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4820 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1395,(R (R Z5743 u32 32) u48 48),Z1395,Z1395⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6831 u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3512,(R Z7679 u88 88),Z3512,Z3512⟩⟩,⟨⟨Z406,(R (R Z4968 u12 12) u32 32),Z406,Z406⟩,⟨Z1639,Z6014,Z1639,Z1639⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7084,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3763,Z7825,Z3763,Z3763⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5426 u48 48),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u116 Z1864 116),Z6364,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2861 u52 52) u64 64),(R (R Z7342 u64 64) u88 88),(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩,(R (R Z4096 u12 12) u106 106)⟩,⟨⟨Z1158,Z5611,Z1158,Z1158⟩,⟨Z2197,Z6552,Z2197,Z2197⟩,⟨(R Z3182 u64 64),Z7558,(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R (R Z4546 u32 32) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4655 u48 48) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u29 Z1255 29),(R Z5652 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2238,Z6636,Z2238,Z2238⟩,⟨(R (R Z3316 u124 124) u126 126),Z7586,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z185,(R (R Z4850 u8 8) u32 32),Z185,Z185⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5796 u106 106),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6861 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3578,(R (R Z7711 u64 64) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4993 u12 12),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1735,Z6084,Z1735,Z1735⟩,⟨Z2734,Z7181,Z2734,Z2734⟩,Z3859⟩,⟨⟨(R u20 Z990 20),(R Z5474 u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1947,(R Z6420 u104 104),Z1947,Z1947⟩,⟨(R u60 Z2959 60),Z7494,(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R Z4350 u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4730 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1330,(R Z5675 u48 48),Z1330,Z1330⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6794 u88 88),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3372,Z7630,Z3372,Z3372⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4874 u8 8) u126 126),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1495 93),(R Z5853 u48 48),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2518 113),Z6950,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3645,Z7749,Z3645,Z3645⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z5014 u12 12) u106 106),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R Z1791 u39 39),(R Z6188 u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2782 u126 126),Z7260,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3883⟩,⟨⟨(R u93 Z1076 93),Z5511,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6460 u88 88),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z3038,Z7512,Z3038,Z3038⟩,(R Z4452 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4800 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1368,(R Z5719 u32 32),Z1368,Z1368⟩,⟨(R u109 Z2321 109),(R Z6817 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,(R Z7655 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z332,(R Z4952 u12 12),Z332,Z332⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5986,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2556 113),Z7004,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3716,Z7788,Z3716,Z3716⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5041 u12 12) u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1836,Z6258,Z1836,Z1836⟩,⟨(R u103 Z2823 103),Z7315,(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R Z4062 u12 12)⟩,⟨⟨Z1128,(R (R Z5579 u48 48) u126 126),Z1128,Z1128⟩,⟨Z2145,(R Z6504 u104 104),Z2145,Z2145⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),Z7536,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩,(R (R Z4526 u32 32) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4827 u8 8) u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1408,(R (R Z5752 u32 32) u126 126),Z1408,Z1408⟩,⟨Z2382,Z6839,Z2382,Z2382⟩,⟨Z3528,(R Z7683 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z440 65),(R Z4973 u12 12),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1655 u80 80),(R Z6028 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2614 113),Z7090,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3774,(R Z7832 u64 64),Z3774,Z3774⟩⟩,⟨⟨Z908,(R Z5436 u106 106),Z908,Z908⟩,⟨(R u45 Z1880 45),Z6382,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u116 Z2867 116),Z7357,(R u116 Z2867 116),(R u116 Z2867 116)⟩,(R (R Z4102 u12 12) u48 48)⟩,⟨⟨Z1172,Z5616,Z1172,Z1172⟩,⟨Z2207,(R Z6566 u64 64),Z2207,Z2207⟩,⟨(R Z3235 u64 64),(R Z7566 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4551 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4667 u106 106) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1292 93),(R Z5657 u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2242,Z6680,Z2242,Z2242⟩,⟨Z3325,Z7590,Z3325,Z3325⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4855 u8 8) u32 32),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5802 u48 48),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2506 113),(R Z6868 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3594,(R Z7731 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R Z536 u12 12),(R Z4998 u12 12),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1759 u106 106),(R Z6098 u64 64),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2749,(R Z7207 u104 104),Z2749,Z2749⟩,Z3866⟩,⟨⟨(R u20 Z995 20),Z5480,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1968,Z6432,Z1968,Z1968⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7499,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4738 u8 8) u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1344,(R Z5693 u48 48),Z1344,Z1344⟩,⟨(R u45 Z2298 45),Z6799,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3384,(R (R Z7635 u88 88) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z286,(R (R Z4885 u8 8) u106 106),Z286,Z286⟩,⟨Z1500,(R Z5865 u48 48),Z1500,Z1500⟩,⟨(R u49 Z2527 49),Z6961,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3653,Z7760,Z3653,Z3653⟩⟩,⟨⟨Z595,(R (R Z5019 u12 12) u126 126),Z595,Z595⟩,⟨(R u103 Z1809 103),Z6196,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2786 u126 126),Z7275,(R Z2786 u126 126),(R Z2786 u126 126)⟩,(R Z3992 u8 8)⟩,⟨⟨Z1095,(R Z5532 u32 32),Z1095,Z1095⟩,⟨(R u103 Z2029 103),(R Z6468 u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3044,Z7517,Z3044,Z3044⟩,Z4466⟩⟩,⟨⟨⟨Z88,(R Z4804 u8 8),Z88,Z88⟩,⟨Z1381,(R (R Z5732 u32 32) u106 106),Z1381,Z1381⟩,⟨(R u109 Z2325 109),(R Z6822 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3496,(R (R Z7662 u88 88) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R Z347 u79 79),(R Z4957 u12 12),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5994,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2586 49),Z7017,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3725,(R Z7798 u104 104),Z3725,Z3725⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z5046 u12 12),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u116 Z1847 116),Z6350,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u103 Z2832 103),(R Z7319 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R (R Z4078 u12 12) u32 32)⟩,⟨⟨(R Z1143 u88 88),(R Z5593 u48 48),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2156,(R Z6530 u64 64),Z2156,Z2156⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7541 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R Z4531 u32 32)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4832 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1412,(R Z5770 u106 106),Z1412,Z1412⟩,⟨(R u109 Z2409 109),Z6845,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3540,Z7688,Z3540,Z3540⟩⟩,⟨⟨Z455,(R Z4978 u12 12),Z455,Z455⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6048,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 Z2660 116),(R Z7094 u64 64),(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨Z3817,(R Z7847 u64 64),Z3817,Z3817⟩⟩,⟨⟨(R Z931 u84 84),(R Z5441 u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6392,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7372 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,(R (R Z4115 u12 12) u126 126)⟩,⟨⟨Z1193,(R Z5632 u106 106),Z1193,Z1193⟩,⟨Z2212,Z6584,Z2212,Z2212⟩,⟨Z3259,(R (R Z7570 u88 88) u104 104),Z3259,Z3259⟩,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,(R Z5662 u32 32),Z1307,Z1307⟩,⟨(R u60 Z2256 60),(R Z6708 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3335,Z7600,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4861 u8 8) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1487 93),(R Z5810 u48 48),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2510 113),(R Z6882 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3632,Z7738,Z3632,Z3632⟩⟩,⟨⟨Z547,(R (R Z5003 u12 12) u32 32),Z547,Z547⟩,⟨(R Z1763 u106 106),Z6150,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2763,Z7224,Z2763,Z2763⟩,Z3875⟩,⟨⟨(R u20 Z1003 20),(R Z5494 u48 48),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1974 u104 104),Z6440,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7503 u88 88),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,(R Z4414 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4742 u8 8) u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1349,(R Z5708 u32 32),Z1349,Z1349⟩,⟨(R u109 Z2313 109),(R Z6805 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3417,(R (R Z7642 u64 64) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z296,(R Z4890 u8 8),Z296,Z296⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5962,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2532 49),(R (R Z6974 u88 88) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3677,(R Z7767 u64 64),Z3677,Z3677⟩⟩,⟨⟨Z605,(R (R Z5024 u12 12) u48 48),Z605,Z605⟩,⟨Z1820,Z6222,Z1820,Z1820⟩,⟨Z2796,(R Z7291 u64 64),Z2796,Z2796⟩,(R Z4009 u8 8)⟩,⟨⟨Z1111,(R Z5544 u106 106),Z1111,Z1111⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6482 u88 88),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z3048 u124 124),(R Z7521 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩,(R Z4494 u48 48)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4809 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1385,(R (R Z5738 u32 32) u48 48),Z1385,Z1385⟩,⟨(R u45 Z2334 45),(R Z6827 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3505,(R Z7668 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4962 u12 12),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1590 93),Z6002,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2590 49),Z7039,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3735,(R (R Z7811 u64 64) u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5052 u12 12) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u116 Z1854 116),(R Z6356 u88 88),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2843,(R Z7332 u88 88),Z2843,Z2843⟩,(R Z4084 u12 12)⟩,⟨⟨(R Z1147 u88 88),(R (R Z5603 u32 32) u48 48),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2160,(R Z6540 u104 104),Z2160,Z2160⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7545 u64 64) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R (R Z4536 u32 32) u48 48)⟩⟩,⟨⟨⟨Z141,(R (R Z4838 u8 8) u32 32),Z141,Z141⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5775,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2420 109),Z6849,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3566,Z7695,Z3566,Z3566⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4984 u12 12) u106 106),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6056 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R u116 (R Z2678 u84 84) 116) u124 124),Z7132,(R (R u116 (R Z2678 u84 84) 116) u124 124),(R (R u116 (R Z2678 u84 84) 116) u124 124)⟩,Z3822⟩,⟨⟨(R u20 Z941 20),(R Z5454 u32 32),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1930,(R Z6402 u88 88),Z1930,Z1930⟩,⟨(R u113 Z2934 113),Z7390,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4120 u12 12)⟩,⟨⟨(R Z1198 u88 88),(R Z5638 u48 48),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2223,(R Z6612 u104 104),Z2223,Z2223⟩,⟨Z3298,(R Z7575 u88 88),Z3298,Z3298⟩,(R Z4595 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4619,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1214 20),(R Z5646 u48 48),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2235,(R Z6624 u104 104),Z2235,Z2235⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7580 u104 104),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z178,(R (R Z4847 u8 8) u126 126),Z178,Z178⟩,⟨Z1451,(R Z5784 u126 126),Z1451,Z1451⟩,⟨(R Z2484 u80 80),(R Z6856 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3574,(R Z7707 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4990 u12 12),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1723,(R Z6072 u104 104),Z1723,Z1723⟩,⟨(R u113 Z2714 113),(R Z7169 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3830⟩,⟨⟨(R Z985 u84 84),Z5467,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1940,Z6414,Z1940,Z1940⟩,⟨(R u60 Z2949 60),Z7491,(R u60 Z2949 60),(R u60 Z2949 60)⟩,(R Z4326 u32 32)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4714 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1327,(R Z5670 u126 126),Z1327,Z1327⟩,⟨Z2286,Z6770,Z2286,Z2286⟩,⟨Z3353,Z7625,Z3353,Z3353⟩⟩,⟨⟨Z247,(R (R Z4869 u8 8) u106 106),Z247,Z247⟩,⟨(R u93 Z1492 93),(R (R (R Z5845 u48 48) u106 106) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),Z6925,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3641,(R Z7745 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R Z560 u79 79),(R (R (R Z5010 u12 12) u32 32) u126 126),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R Z1787 u39 39),Z6180,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2776,Z7245,Z2776,Z2776⟩,Z3880⟩,⟨⟨Z1042,(R Z5504 u126 126),Z1042,Z1042⟩,⟨(R u103 Z2021 103),(R Z6454 u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u60 Z3009 60),(R Z7509 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩,Z4447⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4749 u8 8) u12 12) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1358,(R (R Z5715 u32 32) u126 126),Z1358,Z1358⟩,⟨(R u109 Z2318 109),Z6811,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3452,(R Z7649 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4897 u8 8) u48 48),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1531 93),Z5980,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),Z6987,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3708,(R Z7774 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5037 u12 12) u48 48) u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1829,(R Z6246 u88 88),Z1829,Z1829⟩,⟨(R u103 Z2819 103),Z7311,(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R (R Z4042 u8 8) u126 126)⟩,⟨⟨Z1120,(R Z5554 u48 48),Z1120,Z1120⟩,⟨(R u109 Z2128 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3062 60),(R Z7531 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩,(R Z4514 u32 32)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4821 u8 8) u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1396,(R (R (R Z5745 u32 32) u48 48) u126 126),Z1396,Z1396⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6834,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3514,(R Z7680 u88 88),Z3514,Z3514⟩⟩,⟨⟨(R u1 Z408 1),(R Z4969 u12 12),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1645,Z6016,Z1645,Z1645⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7086,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3765,Z7828,Z3765,Z3765⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5432 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1866 u104 104),Z6366,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2862 u52 52) u64 64),Z7344,(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩,(R Z4099 u12 12)⟩,⟨⟨Z1167,(R Z5612 u48 48),Z1167,Z1167⟩,⟨Z2198,Z6554,Z2198,Z2198⟩,⟨Z3183,Z7559,Z3183,Z3183⟩,(R (R Z4547 u32 32) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4656 u48 48) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1281 93),(R Z5653 u32 32),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2239,Z6646,Z2239,Z2239⟩,⟨Z3317,(R Z7587 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z188 u84 84),(R (R (R Z4852 u8 8) u32 32) u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u29 Z1469 29),(R (R Z5797 u48 48) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2490 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3589,Z7724,Z3589,Z3589⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R Z4995 u12 12) u106 106),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1736,Z6086,Z1736,Z1736⟩,⟨Z2736,Z7185,Z2736,Z2736⟩,Z3860⟩,⟨⟨(R u20 Z991 20),(R Z5476 u48 48),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1949,Z6422,Z1949,Z1949⟩,⟨(R u60 Z2960 60),Z7496,(R u60 Z2960 60),(R u60 Z2960 60)⟩,(R Z4352 u48 48)⟩⟩,⟨⟨⟨Z35,(R Z4731 u126 126),Z35,Z35⟩,⟨Z1331,Z5676,Z1331,Z1331⟩,⟨(R Z2293 u124 124),Z6796,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3373,(R Z7631 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z276,(R Z4875 u8 8),Z276,Z276⟩,⟨(R u93 Z1496 93),(R (R Z5855 u48 48) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),(R Z6951 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3647,Z7751,Z3647,Z3647⟩⟩,⟨⟨(R Z564 u79 79),(R Z5015 u12 12),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u103 Z1796 103),Z6190,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2783,Z7262,Z2783,Z2783⟩,Z3884⟩,⟨⟨(R u93 Z1082 93),(R Z5516 u48 48),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6462 u88 88) u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z3041,Z7513,Z3041,Z3041⟩,Z4454⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4801 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1369,(R (R Z5720 u32 32) u48 48),Z1369,Z1369⟩,⟨(R u109 Z2322 109),(R Z6819 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3462,(R Z7657 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u103 Z333 103),(R Z4953 u12 12),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1566 29),Z5988,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2557 113),(R Z7009 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3718,Z7789,Z3718,Z3718⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5042 u12 12) u48 48),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1839 u52 52),Z6266,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u103 Z2827 103),Z7316,(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z4066 u12 12)⟩,⟨⟨Z1139,(R Z5580 u48 48),Z1139,Z1139⟩,⟨Z2150,Z6514,Z2150,Z2150⟩,⟨(R (R u60 Z3075 60) u64 64),Z7537,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩,(R (R Z4527 u32 32) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4828 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1409,(R Z5754 u106 106),Z1409,Z1409⟩,⟨(R u45 Z2394 45),(R Z6840 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3531,(R (R Z7684 u64 64) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4974 u12 12) u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6034,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),Z7091,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3810,Z7843,Z3810,Z3810⟩⟩,⟨⟨Z926,Z5437,Z926,Z926⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6384,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2868,Z7360,Z2868,Z2868⟩,(R (R Z4103 u12 12) u48 48)⟩,⟨⟨Z1186,(R Z5620 u48 48),Z1186,Z1186⟩,⟨Z2209,(R Z6568 u64 64),Z2209,Z2209⟩,⟨Z3237,(R Z7567 u88 88),Z3237,Z3237⟩,(R Z4552 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4671 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1293 93),(R (R Z5658 u32 32) u48 48),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2244,Z6682,Z2244,Z2244⟩,⟨Z3326,Z7594,Z3326,Z3326⟩⟩,⟨⟨(R Z193 u84 84),(R (R (R Z4857 u8 8) u32 32) u126 126),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1484 93),Z5803,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),Z6874,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3596,(R Z7733 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z541,(R (R Z5000 u12 12) u126 126),Z541,Z541⟩,⟨(R Z1760 u106 106),Z6114,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2750,Z7210,Z2750,Z2750⟩,Z3868⟩,⟨⟨(R u20 Z997 20),(R Z5488 u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1971 u104 104),Z6434,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7500 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩,Z4374⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4739 u8 8) u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1345,(R Z5698 u48 48),Z1345,Z1345⟩,⟨(R u45 Z2299 45),Z6801,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3385,(R Z7638 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z289,(R (R (R Z4887 u8 8) u106 106) u126 126),Z289,Z289⟩,⟨(R u29 Z1505 29),(R (R Z5868 u48 48) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),(R Z6971 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3658,Z7761,Z3658,Z3658⟩⟩,⟨⟨Z599,(R Z5020 u12 12),Z599,Z599⟩,⟨Z1815,(R Z6202 u104 104),Z1815,Z1815⟩,⟨Z2787,Z7276,Z2787,Z2787⟩,(R Z3994 u8 8)⟩,⟨⟨Z1096,(R (R Z5537 u32 32) u48 48),Z1096,Z1096⟩,⟨Z2042,(R Z6474 u88 88),Z2042,Z2042⟩,⟨Z3045,Z7518,Z3045,Z3045⟩,(R Z4470 u32 32)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4806 u8 8) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1382,(R (R (R Z5733 u32 32) u48 48) u106 106),Z1382,Z1382⟩,⟨(R u109 Z2326 109),(R Z6824 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3500,(R (R Z7664 u88 88) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z380,(R (R Z4959 u12 12) u106 106),Z380,Z380⟩,⟨(R u93 Z1580 93),Z5996,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2587 49),Z7028,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3726,(R Z7800 u104 104),Z3726,Z3726⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R (R Z5047 u12 12) u48 48),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1848,Z6352,Z1848,Z1848⟩,⟨(R u103 Z2833 103),(R Z7320 u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R (R Z4079 u12 12) u32 32)⟩,⟨⟨(R Z1144 u88 88),Z5594,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2157,(R Z6532 u64 64),Z2157,Z2157⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7542 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4532 u32 32)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4833 u8 8) u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1413,(R (R Z5772 u106 106) u126 126),Z1413,Z1413⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6846,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3550,(R Z7689 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z459,(R (R Z4980 u12 12) u32 32),Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6050,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R u116 Z2675 116) u124 124),(R Z7106 u64 64),(R (R u116 Z2675 116) u124 124),(R (R u116 Z2675 116) u124 124)⟩,⟨Z3818,(R Z7848 u64 64),Z3818,Z3818⟩⟩,⟨⟨(R Z932 u84 84),Z5444,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1917 109),Z6396,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2895 49),(R Z7375 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4116 u12 12) u126 126)⟩,⟨⟨(R Z1195 u88 88),(R (R Z5633 u48 48) u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2217,(R Z6600 u64 64),Z2217,Z2217⟩,⟨Z3260,(R Z7571 u88 88),Z3260,Z3260⟩,(R Z4572 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4703 u48 48) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1315,(R Z5665 u106 106),Z1315,Z1315⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6710 u64 64),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3337,Z7603,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4863 u8 8) u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1488 93),(R Z5812 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2511 113),(R Z6883 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3633,Z7739,Z3633,Z3633⟩⟩,⟨⟨Z548,(R (R (R Z5005 u12 12) u32 32) u106 106),Z548,Z548⟩,⟨Z1765,Z6158,Z1765,Z1765⟩,⟨Z2764,(R Z7235 u88 88),Z2764,Z2764⟩,Z3876⟩,⟨⟨(R u20 Z1006 20),Z5495,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1975,Z6444,Z1975,Z1975⟩,⟨Z2999,(R (R Z7504 u88 88) u104 104),Z2999,Z2999⟩,Z4418⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4744 u8 8) u12 12) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1354,(R (R Z5710 u32 32) u106 106),Z1354,Z1354⟩,⟨(R u109 Z2314 109),(R Z6806 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3422,(R Z7643 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4892 u8 8) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1509 29),Z5966,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6975 u88 88),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3689,(R Z7768 u64 64),Z3689,Z3689⟩⟩,⟨⟨Z606,(R Z5025 u12 12),Z606,Z606⟩,⟨Z1822,Z6224,Z1822,Z1822⟩,⟨(R Z2810 u39 39),Z7307,(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R Z4016 u8 8)⟩,⟨⟨Z1114,Z5545,Z1114,Z1114⟩,⟨(R (R (R Z2055 u8 8) u39 39) u48 48),(R Z6484 u88 88),(R (R (R Z2055 u8 8) u39 39) u48 48),(R (R (R Z2055 u8 8) u39 39) u48 48)⟩,⟨(R Z3049 u124 124),Z7522,(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R Z4496 u48 48)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4811 u8 8) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1388,(R Z5739 u32 32),Z1388,Z1388⟩,⟨(R u45 Z2335 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3506,(R Z7670 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4964 u12 12) u126 126),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1592 93),Z6004,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2591 49),Z7054,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3737,(R Z7813 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5053 u12 12),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u116 Z1858 116),Z6358,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2844,(R Z7334 u88 88),Z2844,Z2844⟩,(R Z4088 u12 12)⟩,⟨⟨Z1148,(R Z5604 u32 32),Z1148,Z1148⟩,⟨Z2161,Z6542,Z2161,Z2161⟩,⟨(R Z3179 u64 64),Z7547,(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R Z4538 u32 32)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4840 u8 8),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5777 u126 126),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6851,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3568,(R Z7697 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R Z483 u12 12),(R Z4985 u12 12),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6058,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u116 (R Z2679 u84 84) 116) u124 124),Z7140,(R (R u116 (R Z2679 u84 84) 116) u124 124),(R (R u116 (R Z2679 u84 84) 116) u124 124)⟩,Z3823⟩,⟨⟨Z962,(R Z5455 u32 32),Z962,Z962⟩,⟨Z1931,(R Z6404 u88 88),Z1931,Z1931⟩,⟨(R u113 Z2939 113),Z7393,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4314⟩,⟨⟨(R Z1199 u88 88),Z5639,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2224,(R Z6614 u104 104),Z2224,Z2224⟩,⟨Z3299,(R Z7576 u88 88),Z3299,Z3299⟩,Z4599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1225 u8 8) u32 32),(R Z5648 u126 126),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨Z2236,(R (R Z6626 u64 64) u104 104),Z2236,Z2236⟩,⟨(R (R Z3313 u124 124) u126 126),Z7583,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z180,(R Z4848 u8 8),Z180,Z180⟩,⟨(R (R Z1461 u84 84) u124 124),Z5785,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6858 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3575,(R Z7709 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R (R Z4991 u12 12) u32 32),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1733,Z6074,Z1733,Z1733⟩,⟨(R u113 Z2719 113),Z7170,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3854⟩,⟨⟨(R Z986 u84 84),(R Z5468 u48 48),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1943,Z6416,Z1943,Z1943⟩,⟨(R u60 Z2957 60),Z7492,(R u60 Z2957 60),(R u60 Z2957 60)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4715 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1328,Z5671,Z1328,Z1328⟩,⟨(R (R Z2289 u106 106) u124 124),Z6774,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3355,(R Z7626 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u14 Z256 14),(R Z4870 u8 8),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1493 93),(R (R Z5846 u48 48) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),Z6948,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3642,(R Z7746 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z5011 u12 12) u32 32),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R Z1788 u39 39),Z6182,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2779,Z7250,Z2779,Z2779⟩,Z3881⟩,⟨⟨(R u29 Z1044 29),Z5505,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2022 103),(R Z6456 u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3018,(R Z7510 u88 88),Z3018,Z3018⟩,(R Z4450 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4750 u8 8) u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1359,(R Z5716 u32 32),Z1359,Z1359⟩,⟨(R u109 Z2319 109),Z6813,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3456,(R Z7650 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z329,(R (R Z4899 u8 8) u126 126),Z329,Z329⟩,⟨Z1553,(R Z5982 u88 88),Z1553,Z1553⟩,⟨(R u113 Z2554 113),Z6994,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3710,(R (R Z7775 u64 64) u104 104),Z3710,Z3710⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5038 u12 12) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1831,(R Z6248 u88 88),Z1831,Z1831⟩,⟨(R u103 Z2821 103),(R Z7312 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R (R Z4044 u8 8) u126 126)⟩,⟨⟨Z1121,(R Z5572 u48 48),Z1121,Z1121⟩,⟨(R Z2133 u106 106),Z6494,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3068 60),Z7532,(R u60 Z3068 60),(R u60 Z3068 60)⟩,(R Z4515 u32 32)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4822 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1406,(R (R Z5746 u32 32) u48 48),Z1406,Z1406⟩,⟨(R u109 Z2357 109),Z6837,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3515,(R (R Z7681 u64 64) u88 88),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z420 1),(R Z4970 u12 12),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6022,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R Z7087 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3767,Z7830,Z3767,Z3767⟩⟩,⟨⟨Z883,Z5433,Z883,Z883⟩,⟨Z1871,(R Z6370 u104 104),Z1871,Z1871⟩,⟨(R (R Z2865 u52 52) u64 64),(R Z7345 u104 104),(R (R Z2865 u52 52) u64 64),(R (R Z2865 u52 52) u64 64)⟩,(R Z4100 u12 12)⟩,⟨⟨Z1169,Z5613,Z1169,Z1169⟩,⟨Z2199,Z6562,Z2199,Z2199⟩,⟨Z3211,Z7564,Z3211,Z3211⟩,(R (R Z4548 u32 32) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4659 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1286 93),(R Z5654 u32 32),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2240,(R Z6652 u64 64),Z2240,Z2240⟩,⟨Z3318,Z7588,Z3318,Z3318⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4853 u8 8) u32 32),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u29 Z1473 29),(R Z5798 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2495 49),Z6864,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3591,Z7725,Z3591,Z3591⟩⟩,⟨⟨Z512,(R Z4996 u12 12),Z512,Z512⟩,⟨Z1737,Z6090,Z1737,Z1737⟩,⟨Z2738,(R Z7203 u88 88),Z2738,Z2738⟩,Z3861⟩,⟨⟨(R u20 Z992 20),Z5477,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1950,Z6424,Z1950,Z1950⟩,⟨(R u60 Z2962 60),Z7497,(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R Z4362 u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4736 u8 8) u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1333,(R Z5678 u126 126),Z1333,Z1333⟩,⟨(R (R Z2294 u106 106) u124 124),Z6797,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3375,(R Z7632 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z277,(R (R Z4883 u8 8) u106 106),Z277,Z277⟩,⟨(R u93 Z1497 93),(R Z5856 u48 48),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2521 113),Z6952,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3649,Z7752,Z3649,Z3649⟩⟩,⟨⟨Z593,(R (R Z5016 u12 12) u48 48),Z593,Z593⟩,⟨(R u103 Z1798 103),Z6192,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2784 u126 126),(R Z7265 u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3885⟩,⟨⟨(R u93 Z1083 93),Z5522,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6464 u88 88) u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z3042,(R Z7514 u104 104),Z3042,Z3042⟩,(R Z4462 u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4802 u8 8) u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1370,(R Z5721 u32 32),Z1370,Z1370⟩,⟨(R u109 Z2323 109),(R Z6820 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3463,(R (R Z7659 u64 64) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4955 u12 12) u32 32),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5990,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2558 113),(R Z7011 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3719,Z7794,Z3719,Z3719⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5043 u12 12),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1843 u52 52),Z6286,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u103 Z2830 103),Z7317,(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R Z4070 u12 12)⟩,⟨⟨Z1140,Z5588,Z1140,Z1140⟩,⟨Z2151,Z6518,Z2151,Z2151⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z7538 u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩,(R (R Z4528 u32 32) u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4829 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1410,(R Z5768 u106 106),Z1410,Z1410⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6841,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3536,(R (R Z7686 u64 64) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z446 65),(R Z4975 u12 12),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6038,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),Z7092,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3811,Z7844,Z3811,Z3811⟩⟩,⟨⟨Z927,(R Z5438 u48 48),Z927,Z927⟩,⟨(R u109 Z1906 109),Z6386,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u116 Z2871 116),Z7365,(R u116 Z2871 116),(R u116 Z2871 116)⟩,(R (R Z4104 u12 12) u48 48)⟩,⟨⟨Z1187,Z5621,Z1187,Z1187⟩,⟨Z2210,(R Z6572 u104 104),Z2210,Z2210⟩,⟨Z3242,(R Z7568 u88 88),Z3242,Z3242⟩,(R Z4563 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4679,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1299 93),(R Z5659 u32 32),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2245 60),Z6684,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3328,Z7595,Z3328,Z3328⟩⟩,⟨⟨Z194,(R (R Z4858 u8 8) u32 32),Z194,Z194⟩,⟨(R u93 Z1485 93),(R Z5807 u48 48),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),Z6876,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3613,Z7734,Z3613,Z3613⟩⟩,⟨⟨Z542,(R Z5001 u12 12),Z542,Z542⟩,⟨Z1761,Z6116,Z1761,Z1761⟩,⟨Z2754,Z7212,Z2754,Z2754⟩,Z3873⟩,⟨⟨(R u20 Z1000 20),(R (R Z5489 u48 48) u106 106),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1972 u104 104),Z6436,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7501 u88 88),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,(R Z4378 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4740 u8 8) u12 12) u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1347,(R (R Z5700 u48 48) u126 126),Z1347,Z1347⟩,⟨(R u45 Z2306 45),Z6803,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3390,(R Z7640 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4888 u8 8) u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5871 u126 126),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2529 49),(R Z6972 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3660,(R Z7762 u64 64),Z3660,Z3660⟩⟩,⟨⟨Z600,(R (R Z5022 u12 12) u106 106),Z600,Z600⟩,⟨Z1818,Z6214,Z1818,Z1818⟩,⟨Z2791,Z7284,Z2791,Z2791⟩,(R Z3998 u8 8)⟩,⟨⟨Z1107,(R (R Z5540 u32 32) u126 126),Z1107,Z1107⟩,⟨(R (R Z2051 u39 39) u48 48),(R Z6476 u88 88),(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R Z3046 u124 124),Z7519,(R Z3046 u124 124),(R Z3046 u124 124)⟩,Z4480⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4807 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1383,(R (R Z5734 u32 32) u106 106),Z1383,Z1383⟩,⟨(R u109 Z2328 109),(R Z6825 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3501,(R (R Z7665 u88 88) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4960 u12 12),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1581 93),(R Z5998 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2588 49),Z7029,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3729,(R (R Z7802 u64 64) u104 104),Z3729,Z3729⟩⟩,⟨⟨(R u16 (R u15 Z731 15) 16),(R (R (R Z5049 u12 12) u48 48) u126 126),(R u16 (R u15 Z731 15) 16),(R u16 (R u15 Z731 15) 16)⟩,⟨(R u116 Z1852 116),(R Z6354 u88 88),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2835,Z7323,Z2835,Z2835⟩,(R (R Z4080 u12 12) u32 32)⟩,⟨⟨(R Z1145 u88 88),(R Z5598 u32 32),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2158,Z6536,Z2158,Z2158⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7543 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R (R Z4534 u32 32) u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4836 u8 8) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1415 20),(R Z5773 u106 106),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2411 109),(R Z6847 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3563,Z7692,Z3563,Z3563⟩⟩,⟨⟨(R u14 Z466 14),(R Z4981 u12 12),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6052,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u116 (R Z2676 u84 84) 116) u124 124),(R (R Z7117 u64 64) u88 88),(R (R u116 (R Z2676 u84 84) 116) u124 124),(R (R u116 (R Z2676 u84 84) 116) u124 124)⟩,⟨Z3820,(R Z7852 u64 64),Z3820,Z3820⟩⟩,⟨⟨(R Z933 u84 84),Z5445,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1924,(R Z6398 u64 64),Z1924,Z1924⟩,⟨(R u113 Z2921 113),Z7380,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4118 u12 12)⟩,⟨⟨(R Z1196 u88 88),(R Z5634 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2218,(R Z6604 u104 104),Z2218,Z2218⟩,⟨Z3261,(R Z7573 u88 88),Z3261,Z3261⟩,(R Z4583 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4704 u48 48) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1321,Z5666,Z1321,Z1321⟩,⟨Z2273,(R Z6712 u64 64),Z2273,Z2273⟩,⟨Z3339,(R Z7608 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z227 65),(R Z4864 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1489 93),Z5813,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),Z6887,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3635,(R Z7740 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z554,(R (R Z5006 u12 12) u32 32),Z554,Z554⟩,⟨Z1773,(R Z6168 u64 64),Z1773,Z1773⟩,⟨Z2770,(R (R Z7237 u64 64) u88 88),Z2770,Z2770⟩,Z3877⟩,⟨⟨(R (R u20 Z1013 20) u52 52),(R Z5499 u48 48),(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨(R Z1976 u104 104),(R Z6448 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u60 Z3005 60),(R Z7505 u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4745 u8 8) u12 12),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1355,(R Z5711 u32 32),Z1355,Z1355⟩,⟨(R u109 Z2315 109),Z6808,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3424,(R (R Z7644 u88 88) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R Z298 u78 78),(R Z4893 u8 8),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5974,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6979 u88 88),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3690,(R Z7769 u104 104),Z3690,Z3690⟩⟩,⟨⟨Z607,(R (R Z5027 u12 12) u126 126),Z607,Z607⟩,⟨Z1823,Z6226,Z1823,Z1823⟩,⟨(R Z2811 u39 39),(R Z7308 u88 88),(R Z2811 u39 39),(R Z2811 u39 39)⟩,(R (R Z4024 u8 8) u106 106)⟩,⟨⟨Z1116,(R Z5546 u48 48),Z1116,Z1116⟩,⟨(R u45 Z2084 45),(R Z6486 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3050 u124 124),(R Z7523 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩,(R Z4506 u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4812 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1390,(R (R Z5741 u32 32) u126 126),Z1390,Z1390⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6829,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3508,(R Z7671 u88 88),Z3508,Z3508⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4965 u12 12),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1594 93),Z6010,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7082,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3739,(R (R Z7816 u64 64) u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5056 u12 12) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1859,Z6360,Z1859,Z1859⟩,⟨Z2850,(R Z7340 u88 88),Z2850,Z2850⟩,(R (R Z4094 u12 12) u106 106)⟩,⟨⟨Z1154,(R (R Z5606 u32 32) u126 126),Z1154,Z1154⟩,⟨Z2162,Z6544,Z2162,Z2162⟩,⟨(R Z3180 u64 64),Z7549,(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R Z4539 u32 32)⟩⟩,⟨⟨⟨Z172,(R Z4843 u8 8),Z172,Z172⟩,⟨Z1440,(R Z5779 u48 48),Z1440,Z1440⟩,⟨Z2473,Z6853,Z2473,Z2473⟩,⟨Z3569,Z7700,Z3569,Z3569⟩⟩,⟨⟨Z488,(R (R Z4986 u12 12) u48 48),Z488,Z488⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6062,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R u116 (R Z2680 u84 84) 116) u124 124),(R Z7147 u104 104),(R (R u116 (R Z2680 u84 84) 116) u124 124),(R (R u116 (R Z2680 u84 84) 116) u124 124)⟩,Z3824⟩,⟨⟨Z979,(R (R Z5459 u32 32) u48 48),Z979,Z979⟩,⟨Z1934,Z6406,Z1934,Z1934⟩,⟨Z2942,Z7395,Z2942,Z2942⟩,Z4316⟩,⟨⟨(R u20 Z1202 20),(R Z5641 u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2225,(R Z6616 u104 104),Z2225,Z2225⟩,⟨Z3300,(R (R Z7577 u64 64) u88 88),Z3300,Z3300⟩,Z4600⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4651 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1254,Z5649,Z1254,Z1254⟩,⟨Z2237,(R (R Z6628 u64 64) u104 104),Z2237,Z2237⟩,⟨(R Z3314 u126 126),Z7585,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z182,(R (R Z4849 u8 8) u32 32),Z182,Z182⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5788 u126 126),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6860 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3577,(R Z7710 u104 104),Z3577,Z3577⟩⟩,⟨⟨(R Z509 u106 106),(R Z4992 u12 12),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1734,Z6082,Z1734,Z1734⟩,⟨Z2731,Z7174,Z2731,Z2731⟩,Z3858⟩,⟨⟨Z988,Z5469,Z988,Z988⟩,⟨Z1945,(R Z6418 u104 104),Z1945,Z1945⟩,⟨(R u60 Z2958 60),(R Z7493 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩,Z4336⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1329,(R Z5673 u106 106),Z1329,Z1329⟩,⟨(R (R Z2291 u106 106) u124 124),Z6776,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3359,(R Z7629 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u14 Z267 14),(R Z4872 u8 8),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1494 93),(R (R Z5848 u106 106) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2517 113),Z6949,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3644,(R (R Z7747 u64 64) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z562,(R Z5012 u12 12),Z562,Z562⟩,⟨Z1789,(R Z6186 u88 88),Z1789,Z1789⟩,⟨(R Z2781 u126 126),Z7254,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3882⟩,⟨⟨(R u93 Z1070 93),(R Z5508 u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6458 u88 88),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z3037,(R (R Z7511 u64 64) u88 88),Z3037,Z3037⟩,(R Z4451 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4799 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1360,(R (R Z5718 u32 32) u106 106),Z1360,Z1360⟩,⟨(R u109 Z2320 109),Z6815,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3458,(R (R Z7651 u64 64) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u103 Z330 103),(R Z4900 u8 8),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1564 29),(R Z5984 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),Z6998,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3715,Z7779,Z3715,Z3715⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5040 u12 12) u106 106) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1833,Z6254,Z1833,Z1833⟩,⟨Z2822,Z7313,Z2822,Z2822⟩,(R Z4047 u8 8)⟩,⟨⟨Z1127,(R Z5577 u48 48),Z1127,Z1127⟩,⟨Z2138,Z6500,Z2138,Z2138⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),Z7534,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩,(R Z4519 u32 32)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4825 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1407,(R (R Z5748 u32 32) u126 126),Z1407,Z1407⟩,⟨(R (R (R Z2381 u78 78) u106 106) u126 126),(R Z6838 u64 64),(R (R (R Z2381 u78 78) u106 106) u126 126),(R (R (R Z2381 u78 78) u106 106) u126 126)⟩,⟨Z3527,(R Z7682 u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4972 u12 12) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1654 u88 88),(R Z6026 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2613 113),Z7088,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3773,(R Z7831 u64 64),Z3773,Z3773⟩⟩,⟨⟨(R u20 Z894 20),Z5434,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u45 Z1879 45),Z6376,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2866 u52 52) u64 64),Z7355,(R (R Z2866 u52 52) u64 64),(R (R Z2866 u52 52) u64 64)⟩,(R (R Z4101 u12 12) u48 48)⟩,⟨⟨Z1170,(R Z5615 u126 126),Z1170,Z1170⟩,⟨Z2204,Z6563,Z2204,Z2204⟩,⟨(R Z3234 u64 64),(R Z7565 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4550 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4666 u106 106) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1287 93),(R (R Z5656 u32 32) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2241,Z6674,Z2241,Z2241⟩,⟨Z3319,(R Z7589 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4854 u8 8) u32 32) u48 48),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u29 Z1477 29),(R Z5801 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2505 49),Z6866,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3593,(R Z7726 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4997 u12 12) u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1751,Z6094,Z1751,Z1751⟩,⟨Z2748,Z7206,Z2748,Z2748⟩,Z3863⟩,⟨⟨(R u20 Z994 20),(R Z5479 u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1957,Z6430,Z1957,Z1957⟩,⟨Z2965,Z7498,Z2965,Z2965⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4737 u8 8) u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1335,(R (R Z5688 u48 48) u106 106),Z1335,Z1335⟩,⟨(R u45 Z2297 45),(R Z6798 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3382,(R Z7633 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z285,(R (R (R Z4884 u8 8) u48 48) u106 106),Z285,Z285⟩,⟨(R u93 Z1499 93),(R (R Z5864 u48 48) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,Z6956,Z2522,Z2522⟩,⟨Z3651,(R Z7753 u64 64),Z3651,Z3651⟩⟩,⟨⟨Z594,(R Z5017 u12 12),Z594,Z594⟩,⟨(R u103 Z1808 103),Z6194,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2785 u126 126),(R Z7269 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z3990 u8 8)⟩,⟨⟨(R u93 Z1088 93),(R Z5527 u48 48),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6466 u88 88),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z3043,Z7515,Z3043,Z3043⟩,(R Z4463 u126 126)⟩⟩,⟨⟨⟨Z87,(R Z4803 u8 8),Z87,Z87⟩,⟨Z1380,(R (R Z5723 u32 32) u126 126),Z1380,Z1380⟩,⟨(R u109 Z2324 109),(R (R Z6821 u88 88) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3465,(R (R Z7660 u88 88) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u103 Z342 103),(R Z4956 u12 12),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1568 29),Z5992,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2575,(R Z7013 u104 104),Z2575,Z2575⟩,⟨Z3722,(R Z7795 u64 64),Z3722,Z3722⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R Z5045 u12 12) u126 126),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1846,(R Z6292 u64 64),Z1846,Z1846⟩,⟨Z2831,Z7318,Z2831,Z2831⟩,(R Z4074 u12 12)⟩,⟨⟨(R Z1142 u88 88),(R Z5591 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2152,Z6524,Z2152,Z2152⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7539 u104 104),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩,(R Z4530 u32 32)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4831 u8 8) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1411,(R (R Z5769 u48 48) u106 106),Z1411,Z1411⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6843,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3538,(R (R Z7687 u64 64) u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4977 u12 12) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6046,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),Z7093,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3816,Z7846,Z3816,Z3816⟩⟩,⟨⟨(R Z930 u84 84),Z5439,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6388,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u116 Z2877 116),Z7367,(R u116 Z2877 116),(R u116 Z2877 116)⟩,(R (R Z4114 u12 12) u126 126)⟩,⟨⟨Z1192,(R Z5623 u126 126),Z1192,Z1192⟩,⟨Z2211,Z6576,Z2211,Z2211⟩,⟨Z3258,(R Z7569 u88 88),Z3258,Z3258⟩,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4687 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1304,(R (R Z5661 u32 32) u126 126),Z1304,Z1304⟩,⟨(R u60 Z2250 60),Z6694,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3333,(R Z7597 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z195 1),(R Z4859 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1486 93),(R (R Z5809 u48 48) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),(R Z6877 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3620,Z7736,Z3620,Z3620⟩⟩,⟨⟨Z546,(R (R Z5002 u12 12) u32 32),Z546,Z546⟩,⟨(R Z1762 u106 106),Z6126,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2757,Z7217,Z2757,Z2757⟩,Z3874⟩,⟨⟨(R u20 Z1001 20),(R (R Z5492 u106 106) u126 126),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1973 u104 104),Z6438,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7502 u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩,(R Z4404 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4741 u8 8) u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1348,(R Z5701 u48 48),Z1348,Z1348⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6804,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3413,(R Z7641 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4889 u8 8) u48 48),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1507 29),Z5954,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),(R Z6973 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3675,Z7766,Z3675,Z3675⟩⟩,⟨⟨Z601,(R Z5023 u12 12),Z601,Z601⟩,⟨Z1819,Z6218,Z1819,Z1819⟩,⟨Z2794,Z7285,Z2794,Z2794⟩,(R (R Z4006 u8 8) u32 32)⟩,⟨⟨Z1108,(R Z5541 u32 32),Z1108,Z1108⟩,⟨(R (R (R Z2052 u8 8) u39 39) u48 48),(R Z6480 u88 88),(R (R (R Z2052 u8 8) u39 39) u48 48),(R (R (R Z2052 u8 8) u39 39) u48 48)⟩,⟨(R Z3047 u124 124),Z7520,(R Z3047 u124 124),(R Z3047 u124 124)⟩,Z4490⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4808 u8 8) u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1384,(R (R (R Z5736 u32 32) u106 106) u126 126),Z1384,Z1384⟩,⟨Z2329,(R Z6826 u88 88),Z2329,Z2329⟩,⟨Z3503,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4961 u12 12) u48 48),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1583 93),(R Z6000 u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2589 49),(R Z7030 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3733,(R Z7810 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z5050 u12 12) u48 48),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1853,(R Z6355 u88 88),Z1853,Z1853⟩,⟨Z2840,Z7330,Z2840,Z2840⟩,(R Z4082 u12 12)⟩,⟨⟨Z1146,(R (R Z5601 u32 32) u106 106),Z1146,Z1146⟩,⟨Z2159,(R Z6538 u104 104),Z2159,Z2159⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7544 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R (R Z4535 u32 32) u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4837 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u60 Z1417 60),(R Z5774 u48 48),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6848 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3564,Z7694,Z3564,Z3564⟩⟩,⟨⟨(R u14 Z477 14),(R Z4982 u12 12),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6054 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R Z2677 u84 84) 116),(R Z7127 u64 64),(R u116 (R Z2677 u84 84) 116),(R u116 (R Z2677 u84 84) 116)⟩,Z3821⟩,⟨⟨Z936,(R Z5449 u48 48),Z936,Z936⟩,⟨Z1925,(R Z6400 u64 64),Z1925,Z1925⟩,⟨(R u113 Z2928 113),Z7381,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4119 u12 12)⟩,⟨⟨(R Z1197 u88 88),(R Z5637 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2220,(R Z6610 u104 104),Z2220,Z2220⟩,⟨Z3263,(R Z7574 u88 88),Z3263,Z3263⟩,Z4587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4707 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1322,(R Z5667 u48 48),Z1322,Z1322⟩,⟨Z2275,Z6743,Z2275,Z2275⟩,⟨Z3351,(R Z7609 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4866 u8 8) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1490 93),(R (R Z5838 u48 48) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),Z6914,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3637,(R Z7741 u104 104),Z3637,Z3637⟩⟩,⟨⟨Z558,(R (R (R Z5007 u12 12) u32 32) u48 48),Z558,Z558⟩,⟨Z1774,Z6170,Z1774,Z1774⟩,⟨Z2772,(R Z7240 u104 104),Z2772,Z2772⟩,Z3878⟩,⟨⟨(R (R u20 Z1014 20) u52 52),(R (R Z5501 u48 48) u126 126),(R (R u20 Z1014 20) u52 52),(R (R u20 Z1014 20) u52 52)⟩,⟨(R u103 Z2015 103),(R Z6450 u88 88),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u60 Z3006 60),(R Z7507 u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩,(R Z4426 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4746 u8 8) u12 12) u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1356,(R (R Z5712 u32 32) u48 48),Z1356,Z1356⟩,⟨(R u109 Z2316 109),Z6809,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3425,(R Z7645 u88 88),Z3425,Z3425⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4894 u8 8) u48 48),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1527 93),Z5976,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6982,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3691,(R Z7771 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z611,(R Z5028 u12 12),Z611,Z611⟩,⟨Z1825,(R Z6232 u64 64),Z1825,Z1825⟩,⟨(R u103 Z2816 103),Z7309,(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R Z4034 u8 8)⟩,⟨⟨Z1117,Z5547,Z1117,Z1117⟩,⟨(R u109 Z2121 109),(R Z6488 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3055 60),Z7524,(R u60 Z3055 60),(R u60 Z3055 60)⟩,Z4510⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4815 u8 8) u32 32),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1394,(R Z5742 u32 32),Z1394,Z1394⟩,⟨(R u45 Z2337 45),Z6830,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3510,(R (R Z7672 u64 64) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4966 u12 12),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R Z1604 u79 79),Z6012,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7083 u88 88),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3756,(R (R Z7817 u64 64) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5422,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u116 Z1860 116),Z6362,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2856,(R Z7341 u88 88),Z2856,Z2856⟩,(R (R Z4095 u12 12) u106 106)⟩,⟨⟨Z1155,(R Z5610 u106 106),Z1155,Z1155⟩,⟨Z2189,Z6550,Z2189,Z2189⟩,⟨(R Z3181 u64 64),Z7550,(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R (R Z4545 u32 32) u126 126)⟩⟩,⟨⟨⟨Z174,(R (R Z4844 u8 8) u48 48),Z174,Z174⟩,⟨Z1442,(R (R Z5781 u48 48) u126 126),Z1442,Z1442⟩,⟨(R Z2482 u104 104),Z6854,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3570,Z7702,Z3570,Z3570⟩⟩,⟨⟨Z499,(R Z4987 u12 12),Z499,Z499⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6064,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2682 49),Z7155,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3825⟩,⟨⟨(R Z983 u84 84),(R (R Z5462 u32 32) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1936,Z6410,Z1936,Z1936⟩,⟨Z2946,(R Z7489 u88 88),Z2946,Z2946⟩,Z4318⟩,⟨⟨Z1205,(R Z5643 u48 48),Z1205,Z1205⟩,⟨Z2229,(R Z6620 u104 104),Z2229,Z2229⟩,⟨Z3310,Z7578,Z3310,Z3310⟩,Z4608⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25848 ok25848)
