import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s24171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212987498526) (lf 57349) (lf 57349)) (node (lf 1035927981531652258) (lf 6715425585324827770924) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027664485213765386246) (lf 129752774836272) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 860233) (lf 1153049060304551992) (lf 860233) (lf 860233))) (node (node (lf 79174032212100) (lf 711647911599128592) (lf 79174032212100) (lf 79174032212100)) (node (lf 1071952929991475342) (lf 1080962874132299828) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510190665) (lf 972852292208689160) (lf 6510190665) (lf 6510190665)) (lf 2007157)) (node (node (lf 11745222791) (lf 98960878764056) (lf 11745222791) (lf 11745222791)) (node (lf 135802505339063) (lf 123159664394326) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401625) (lf 9002839851673342902292) (lf 5973401625) (lf 5973401625)) (lf 3277079)) (node (node (lf 13745439023113) (lf 7527091322972686172188) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575901) (lf 1130493676490096662) (lf 4362575901) (lf 4362575901)) (node (lf 141302345474265) (lf 17181491270) (lf 141302345474265) (lf 141302345474265)) (lf 3424599))) (node (node (node (lf 1335435) (lf 12885426211) (lf 1335435) (lf 1335435)) (node (lf 7046832165) (lf 11543314476) (lf 7046832165) (lf 7046832165)) (node (lf 57729259986953) (lf 1130533261996294212) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873101) (lf 1153049061244076102) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 42334217707533) (lf 7084369458605781860368) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416605713) (lf 7896125297933001785398) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704933395) (lf 8560262102494514708488) (lf 5704933395) (lf 5704933395)) (lf 135805928259766)) (node (node (lf 79724123619464) (lf 112155286896664) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772813337) (lf 1130512367248523272) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 8707908120375079010326) (lf 778333) (lf 778333)) (lf 3522847)) (node (node (lf 1286299) (lf 1008892084881096732) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 13288824902) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 8560036937906308562980) (lf 1990887) (lf 1990887)) (lf 3342691))) (node (node (node (lf 11074117765) (lf 1080976068271767619) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 7527136368864564609070) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663115) (lf 76974940848136) (lf 1663115) (lf 1663115)) (lf 13503521126143666995246)) (node (node (lf 112711552868493) (lf 774704900767711256) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 963875879145603136) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 6789140486433576091660) (lf 65426915254343) (lf 65426915254343)) (lf 1693417238545760312)) (node (node (lf 46731190542357) (lf 1080987063388209176) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288719541) (lf 1130494775330652172) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 118758396592166) (lf 1728715) (lf 1728715)) (lf 3506491)) (node (node (lf 10551960982613777399830) (lf 95668115193886) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047669808) (lf 1130504672546062372) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906709733) (lf 8560118003799113007142) (lf 15906709733) (lf 15906709733)) (lf 3359103))) (node (node (node (lf 11208302727) (lf 810727101253746704) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763625100) (lf 131953073193006) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 990904631520952460) (lf 127552476479496) (lf 990904631520952460) (lf 990904631520952460)) (lf 132507192107241)) (node (node (lf 9961376916589078724614) (lf 810742494416699416) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 9002857885867424759972) (lf 1008923970718318664) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1153040261392826382) (lf 135804116066455) (lf 135804116066455)) (lf 3219847)) (node (node (lf 47830836387863) (lf 8855211860285916020764) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 1044920335231418382) (lf 1548459) (lf 1548459)) (node (lf 123160135041180) (lf 127555697705016) (lf 123160135041180) (lf 123160135041180)) (lf 3227975)) (node (node (lf 1351717) (lf 86867056328734) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 1130511269750145062) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 140751984590896) (lf 6912794663) (lf 6912794663)) (lf 4832387096)))) (node (node (node (node (lf 548883) (lf 13087522846) (lf 548883) (lf 548883)) (node (lf 3288653861) (lf 8855247897879028072492) (lf 3288653861) (lf 3288653861)) (node (lf 15503909063) (lf 138005219033136) (lf 15503909063) (lf 15503909063)) (node (lf 15638249700) (lf 7969885260326791331908) (lf 15638249700) (lf 15638249700))) (node (node (lf 1006739467) (lf 6641602564839673528336) (lf 1006739467) (lf 1006739467)) (node (lf 3288719405) (lf 123157382692916) (lf 3288719405) (lf 3288719405)) (node (lf 6510190609) (lf 8560117987306438590472) (lf 6510190609) (lf 6510190609)) (lf 16443654324)) (node (node (lf 26939175854093) (lf 1008905279020367896) (lf 26939175854093) (lf 26939175854093)) (node (lf 135801968418983) (lf 10402988040) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 9003056024455457079316) (lf 5973385289) (lf 5973385289)) (lf 3473689)) (node (node (lf 48929945346057) (lf 864776895999770652) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559221) (lf 1107970730551590934) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668568) (lf 17181638744) (lf 140752589668568) (lf 140752589668568)) (lf 3440987))) (node (node (node (lf 1089541) (lf 112155286896707) (lf 1089541) (lf 1089541)) (node (lf 3825606665) (lf 963864884029325356) (lf 3825606665) (lf 3825606665)) (node (lf 48933166948361) (lf 1044943975603830854) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057823917) (lf 1153049062452035672) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81000834017446539126980612) (lf 7527136352371890192400) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446929) (lf 8265105215404137693238) (lf 62126769446929) (lf 62126769446929)) (node (lf 16309182611) (lf 9076842994153359736840) (lf 16309182611) (lf 16309182611)) (lf 7986913369)) (node (node (lf 1543675923) (lf 131948912115736) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 1130533257969762312) (lf 4362543159) (lf 4362543159)) (node (lf 778267) (lf 11006246948) (lf 778267) (lf 778267)) (lf 3457325)) (node (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (node (lf 516127) (lf 16846225512) (lf 516127) (lf 516127)) (node (lf 1925315) (lf 1062939679261065252) (lf 1925315) (lf 1925315)) (lf 3285391))) (node (node (node (lf 13221798021) (lf 117660831105108) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 918829986596061230) (lf 59926672416781) (lf 59926672416781)) (node (lf 7315497029) (lf 81372987424776) (lf 7315497029) (lf 7315497029)) (lf 132507192058031)) (node (node (lf 112711552966797) (lf 85767544340504) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 8265105220901695832128) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 140746883989516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 210014640652382)) (node (node (lf 46732801187861) (lf 6420178592157042720796) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416630964) (lf 882790748511567884) (lf 12416630964) (lf 12416630964)) (node (lf 1663131) (lf 12348489776) (lf 1663131) (lf 1663131)) (lf 3440961)) (node (node (lf 999886538786652302) (lf 810734799982854174) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624304824) (lf 1130512369127571492) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 1153049059096592422) (lf 16443613413) (lf 16443613413)) (lf 3506559))) (node (node (node (lf 13355835527) (lf 79170474541072) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 7896071253637961613364) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097415308) (lf 6125057697579801018376) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507124990184)) (node (node (lf 9731956875) (lf 1008900880973791256) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424645268) (lf 15033172040) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 107762072190996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3350935)) (node (node (lf 100615985488019) (lf 7895990175650529263644) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564843) (lf 738675560972320788) (lf 1564843) (lf 1564843)) (node (lf 778327) (lf 135252279214136) (lf 778327) (lf 778327)) (lf 3260747)) (node (node (lf 99517413499013) (lf 1080950779504394270) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 1130533259983028262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257831) (lf 8707746009480191049784) (lf 15638257831) (lf 15638257831)) (lf 548888)))) (node (node (node (node (lf 1204357) (lf 13087637548) (lf 1204357) (lf 1204357)) (node (lf 3825606695) (lf 8855256905078282829868) (lf 3825606695) (lf 3825606695)) (node (lf 4899528773) (lf 1130531062167699512) (lf 4899528773) (lf 4899528773)) (node (lf 7449960523) (lf 8707836088069808390212) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 94567664025616) (lf 11476787339) (lf 11476787339)) (node (lf 4362477615) (lf 7896071254737473241142) (lf 4362477615) (lf 4362477615)) (node (lf 7583899665) (lf 8707745983091911983112) (lf 7583899665) (lf 7583899665)) (lf 974951)) (node (node (lf 3288473615) (lf 100061195714584) (lf 3288473615) (lf 3288473615)) (node (lf 7010591510958326464662) (lf 747682759421771784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287234073) (lf 118757322850326) (lf 53332287234073) (lf 53332287234073)) (lf 3440925)) (node (node (lf 48932092846101) (lf 85767544700956) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685058205) (lf 11141341222) (lf 12685058205) (lf 12685058205)) (node (lf 843811) (lf 17181769832) (lf 843811) (lf 843811)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 13086916680) (lf 4630618117) (lf 4630618117)) (node (lf 10920724719606016802824) (lf 123156845821996) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 7047028745) (lf 1130531064315183192) (lf 7047028745) (lf 7047028745)) (node (lf 1080994218402152620) (lf 1153055660595642472) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95118293049483) (lf 9664266256) (lf 95118293049483) (lf 95118293049483)) (node (lf 7717953587) (lf 131953610063926) (lf 7717953587) (lf 7717953587)) (node (lf 48933972254741) (lf 9395634188) (lf 48933972254741) (lf 48933972254741)) (lf 7986683961)) (node (node (lf 14161191059) (lf 13690830872) (lf 14161191059) (lf 14161191059)) (node (lf 4362543157) (lf 140747891343368) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 127554355527716) (lf 1810643) (lf 1810643)) (lf 3326259)) (node (node (lf 10478164998020038606860) (lf 6641602572536254922782) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 16510050422) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 7969876235535350530084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375481))) (node (node (node (lf 1543626759) (lf 14362001475) (lf 1543626759) (lf 1543626759)) (node (lf 130303739125925) (lf 8265060175009817395246) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 7305586267904576503816) (lf 59928551661581) (lf 59928551661581)) (lf 1080995317913796782)) (node (node (lf 7527046286980976582794) (lf 783713199668314136) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973740181) (lf 123158187999296) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 8560262104693537964044) (lf 119311441748119) (lf 119311441748119)) (lf 141303419248833)) (node (node (lf 810733704834072708) (lf 7526983236581629083676) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 499763) (lf 1130531059214909452) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 15838576688) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 303139) (lf 819741998432305182) (lf 303139) (lf 303139)) (node (lf 140750441922744) (lf 1062939682415673380) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547813) (lf 1098979471933243440) (lf 16443547813) (lf 16443547813)) (lf 107212047974416))) (node (node (node (lf 1122313) (lf 7526974222785304559632) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 98961684234292) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040648847) (lf 1153011673687425032) (lf 16040648847) (lf 16040648847)) (lf 7986913395)) (node (node (lf 96217938927759) (lf 864786790262095896) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407855654) (lf 123158993305676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 129752305074196) (lf 53332287348821) (lf 53332287348821)) (lf 3211529)) (node (node (lf 118208171532423) (lf 810733699665920028) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466523) (lf 137998641790996) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 127556503011396) (lf 1843423) (lf 1843423)) (lf 3211601)) (node (node (lf 1026915284114751620) (lf 123155906297886) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311429) (lf 101165472088112) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781959) (lf 1153030368606601272) (lf 16577781959) (lf 16577781959)) (lf 85766739353628)))) (node (node (node (node (lf 1204359) (lf 98961684193332) (lf 1204359) (lf 1204359)) (node (lf 7046897703) (lf 8265006130714777223212) (lf 7046897703) (lf 7046897703)) (node (lf 5973286983) (lf 1130522266879852612) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 1153056757691367492) (lf 1941613) (lf 1941613))) (node (node (lf 24740957888523) (lf 95667175669776) (lf 24740957888523) (lf 24740957888523)) (node (lf 62126769446959) (lf 963870381587365942) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890715664) (lf 7969885227341442498568) (lf 1513271053890715664) (lf 1513271053890715664)) (lf 7986667575)) (node (node (lf 3288473609) (lf 105558753935384) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 828747552714588168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034163414) (lf 7305739397988488773654) (lf 15034163414) (lf 15034163414)) (lf 3359007)) (node (node (lf 10330573028832560971784) (lf 7896125283639350624284) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592303) (lf 16845832248) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 135256305746036) (lf 1990885) (lf 1990885)) (lf 3539297))) (node (node (node (lf 10000343173) (lf 589891) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 819750794525327406) (lf 11745468587) (lf 11745468587)) (node (lf 12175328511995280900106) (lf 1130538761970434152) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 1957999)) (node (node (lf 95117487743109) (lf 117657408552976) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308936883) (lf 918839882737614912) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 118756651761676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7047159865)) (node (node (lf 1220629) (lf 688152) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 10403020812) (lf 4362543129) (lf 4362543129)) (node (lf 1827027) (lf 11140464678) (lf 1827027) (lf 1827027)) (lf 3359031)) (node (node (lf 990895282651873428) (lf 6715398556030482104350) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806208975238779568176) (lf 1130494776941264932) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 8781695104366632828964) (lf 7315693637) (lf 7315693637)) (lf 3539321))) (node (node (node (lf 4764917767) (lf 16107724912) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674276) (lf 11677630510) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 101164197019656) (lf 121509793800333) (lf 121509793800333)) (lf 7584210993)) (node (node (lf 17043571204107) (lf 963857187447488536) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702591025317) (lf 13690830920) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 135249460641806) (lf 119311441649815) (lf 119311441649815)) (lf 141303352131776)) (node (node (lf 98966516703364) (lf 86871887822876) (lf 98966516703364) (lf 98966516703364)) (node (lf 417835) (lf 10403037198) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 2097200) (lf 6241755165) (lf 6241755165)) (lf 3293509)) (node (node (lf 1351843) (lf 7527136360068471586846) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 1130538757407031332) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 1098986069003108400) (lf 7986864231) (lf 7986864231)) (lf 13087408144))) (node (node (node (lf 4899151881) (lf 6641539514444890226704) (lf 4899151881) (lf 4899151881)) (node (lf 131403384938639) (lf 8855355988668131672116) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855441318030) (lf 8560036922513145774088) (lf 130855441318030) (lf 130855441318030)) (lf 16577880275)) (node (node (lf 10671480971) (lf 1008901980485435416) (lf 10671480971) (lf 10671480971)) (node (lf 101717107957927) (lf 14362001492) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 17181081620) (lf 53332287348809) (lf 53332287348809)) (lf 3211535)) (node (node (lf 963857191810515078) (lf 8855247889082935050268) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9224227824150015983770) (lf 1044920335634071572) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826975) (lf 17181474884) (lf 1826975) (lf 1826975)) (lf 3391829)) (node (node (lf 88859811120685952352403462) (lf 7527055302971760164908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125357547602052) (lf 138001997414448) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 1153040264211398712) (lf 1908841) (lf 1908841)) (lf 1008892084880957468))))) (node (node (node (node (node (lf 90117) (lf 86867056287774) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 7084360466799689891884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736542807803314182) (lf 138004547862576) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131957033582820) (lf 9076897063737167347768) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9195012228) (lf 8855148803294062952464) (lf 9195012228) (lf 9195012228)) (node (lf 1071961176664260750) (lf 12080283700) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583932489) (lf 1044909887320358920) (lf 7583932489) (lf 7583932489)) (lf 7852433461)) (node (node (lf 11745353871) (lf 918833285130780696) (lf 11745353871) (lf 11745353871)) (node (lf 101717107859607) (lf 131955757547606) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 9002893894868871446548) (lf 53332287332425) (lf 53332287332425)) (lf 3375385)) (node (node (lf 31337759301653) (lf 7896026204447548293148) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074925) (lf 85222217875478) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942040) (lf 127557845188696) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490135))) (node (node (node (lf 1597579) (lf 12885450816) (lf 1597579) (lf 1597579)) (node (lf 3825508361) (lf 918828887621337132) (lf 3825508361) (lf 3825508361)) (node (lf 5973286981) (lf 1071964473856475204) (lf 5973286981) (lf 5973286981)) (node (lf 132507057873069) (lf 8707908156658962727000) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 24740957888517) (lf 7527091316375616405520) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362477585) (lf 8855355989767643299894) (lf 4362477585) (lf 4362477585)) (node (lf 102158438002440724053245970) (lf 8707836055084459556872) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 135805928128694)) (node (node (lf 9731948684) (lf 5637734424) (lf 9731948684) (lf 9731948684)) (node (lf 3825655861) (lf 1130522262853320712) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 1153049058022850582) (lf 761939) (lf 761939)) (lf 3326245)) (node (node (lf 1302683) (lf 1080949679992766492) (lf 1302683) (lf 1302683)) (node (lf 516151) (lf 16845946950) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 828752495148138532) (lf 1892547) (lf 1892547)) (lf 3195245))) (node (node (node (lf 13221601413) (lf 1080976073842098252) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 864786791604420654) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 6789032397843495747592) (lf 1679437) (lf 1679437)) (lf 16175194347)) (node (node (lf 95118293049477) (lf 783712100156669976) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638464533) (lf 1008911876090396736) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 7969732107153134878732) (lf 48934106488855) (lf 48934106488855)) (lf 2056435)) (node (node (lf 46730922074117) (lf 15033171992) (lf 46730922074117) (lf 46730922074117)) (node (lf 105565532897460) (lf 85221546786828) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056403) (lf 127554489745446) (lf 2056403) (lf 2056403)) (lf 3350935)) (node (node (lf 10551960982613777399822) (lf 6715425577628246376478) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187618913452080) (lf 882795697320525860) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443580645) (lf 1153029267886997542) (lf 16443580645) (lf 16443580645)) (lf 3383707))) (node (node (node (lf 13355786375) (lf 819734300642705424) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 7084369478396991160372) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 129751499767816) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 141303419363565)) (node (node (lf 9961448974183116652550) (lf 819749693805658136) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759956) (lf 1080981565829988424) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 82473304375316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227907)) (node (node (lf 47832447000599) (lf 94568469331996) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548443) (lf 1130531059349127182) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 129754720993336) (lf 6510338135) (lf 6510338135)) (lf 3342663)) (node (node (lf 3557138469) (lf 963857187447832606) (lf 3557138469) (lf 3557138469)) (node (lf 1728707) (lf 1130522264866586662) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 1062977062656868400) (lf 16040927463) (lf 16040927463)) (lf 5637693464)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828892922937388) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825524773) (lf 98967589650476) (lf 3825524773) (lf 3825524773)) (node (lf 14430036103) (lf 17181925424) (lf 14430036103) (lf 14430036103)) (node (lf 16108036326) (lf 8707755023276515573828) (lf 16108036326) (lf 16108036326))) (node (node (lf 9597722763) (lf 7084324422609508073488) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622125) (lf 131953475846196) (lf 35737416622125) (lf 35737416622125)) (node (lf 7583932433) (lf 1153022668803866632) (lf 7583932433) (lf 7583932433)) (lf 16443539636)) (node (node (lf 1140973581) (lf 1080962874132037656) (lf 1140973581) (lf 1140973581)) (node (lf 135801968418967) (lf 16845438984) (lf 135801968418967) (lf 135801968418967)) (node (lf 48933972287513) (lf 1153049057888632852) (lf 48933972287513) (lf 48933972287513)) (lf 3490073)) (node (node (lf 48932092846103) (lf 8855301932278463594524) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559213) (lf 1130538756467507222) (lf 12953559213) (lf 12953559213)) (node (lf 140752589652184) (lf 129757942218856) (lf 140752589652184) (lf 140752589652184)) (lf 3539291))) (node (node (node (lf 872488965) (lf 112163272884296) (lf 872488965) (lf 872488965)) (node (lf 7046897713) (lf 11543412780) (lf 7046897713) (lf 7046897713)) (node (lf 57729259970569) (lf 1130533262130511942) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057627309) (lf 9076897081329353392216) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86321394720907) (lf 864770298930003984) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 8855401025763917086774) (lf 1466419) (lf 1466419)) (node (lf 1089988771729391762) (lf 1153049057083326472) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7986913337)) (node (node (lf 3422724115) (lf 589848) (lf 3422724115) (lf 3422724115)) (node (lf 466999) (lf 1130534357481406472) (lf 466999) (lf 466999)) (node (lf 680011) (lf 101166076067876) (lf 680011) (lf 680011)) (lf 3359023)) (node (node (lf 10478020865789331144716) (lf 8855446047466539712540) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575607) (lf 15838961772) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 140748494602276) (lf 1925283) (lf 1925283)) (lf 3309935))) (node (node (node (lf 1543577607) (lf 688195) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 95663149350958) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167947789) (lf 6789068426640514777096) (lf 5167947789) (lf 5167947789)) (lf 16175194287)) (node (node (lf 6346382602072256233604) (lf 963856087935844376) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568007182266614972436) (lf 8855401031261475225664) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038939215151126) (lf 7231952416195958210572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 210014640652350)) (node (node (lf 83417800140907063963435012) (lf 6641539521041959993372) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12886417590) (lf 1130511268005314572) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956932425629850) (lf 13153894448) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473729)) (node (node (lf 999903581552459926) (lf 8855247890182446678046) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 1130522264732368932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 882806686598234160) (lf 15906676933) (lf 15906676933)) (lf 3539327))) (node (node (node (lf 11208417415) (lf 9663873040) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 8265006135112823734324) (lf 61026049810471) (lf 61026049810471)) (node (lf 13624729743) (lf 6789140484234552836104) (lf 13624729743) (lf 13624729743)) (lf 140753663541484)) (node (node (lf 87420906365063) (lf 1080958476085461016) (lf 87420906365063) (lf 87420906365063)) (node (lf 1499191) (lf 16107044936) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 108861583835156) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3449251)) (node (node (lf 118208171532435) (lf 8264925057125391384604) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564827) (lf 1130493676355878932) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 17181376568) (lf 6376054815) (lf 6376054815)) (lf 3293515)) (node (node (lf 125906229502117) (lf 10603888670) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 1130534359494672422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 1153029269094957112) (lf 16577847527) (lf 16577847527)) (lf 711654507528044572)))) (node (node (node (node (lf 1335429) (lf 11677491246) (lf 1335429) (lf 1335429)) (node (lf 3288653833) (lf 100067101294636) (lf 3288653833) (lf 3288653833)) (node (lf 48933166964805) (lf 1130537659237564472) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 1153040265016705092) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 7084333429808762830864) (lf 13624270987) (lf 13624270987)) (node (lf 3288719377) (lf 8855301946572114755638) (lf 3288719377) (lf 3288719377)) (node (lf 7584096273) (lf 9002893888271801679880) (lf 7584096273) (lf 7584096273)) (lf 974935)) (node (node (lf 26939175837705) (lf 963870381587218456) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651925158) (lf 1130494775062216712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 129752439291926) (lf 6510288921) (lf 6510288921)) (lf 3473693)) (node (node (lf 48932092846089) (lf 1080949679992668188) (lf 48932092846089) (lf 48932092846089)) (node (lf 12684992669) (lf 1269808) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 134156257230956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440993))) (node (node (node (lf 4630683653) (lf 117660831105096) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786848202760) (lf 131952938975276) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57730333745161) (lf 1130533264412213352) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080994218401956012) (lf 1153056760107286632) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 112710479093899) (lf 918813494458548240) (lf 112710479093899) (lf 112710479093899)) (node (lf 92487031301390908245950482) (lf 918839882200711232) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 101164465455116) (lf 64327135043605) (lf 64327135043605)) (lf 7852597337)) (node (node (lf 12013723795) (lf 117653516222488) (lf 12013723795) (lf 12013723795)) (node (lf 3825639449) (lf 140754333794312) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 129753378816036) (lf 1810635) (lf 1810635)) (lf 3391797)) (node (node (lf 121506572181645) (lf 7084324430306089467934) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292319) (lf 2097307) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 1153029267752779812) (lf 1876069) (lf 1876069)) (lf 3408249))) (node (node (node (lf 2617368583) (lf 15033172035) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884133) (lf 8855355985369596788782) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 90169080578056) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1974385)) (node (node (lf 7527046286980775231620) (lf 819741997224149016) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 131954281152576) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 8707836057283482812428) (lf 122610110881991) (lf 122610110881991)) (lf 17248944352)) (node (node (lf 85771907383428) (lf 711654508668895260) (lf 85771907383428) (lf 85771907383428)) (node (lf 499739) (lf 1062934733606715404) (lf 499739) (lf 499739)) (node (lf 6510321693) (lf 15972810800) (lf 6510321693) (lf 6510321693)) (lf 3178821)) (node (node (lf 319523) (lf 7527091324072197799966) (lf 319523) (lf 319523)) (node (lf 140750441906360) (lf 1130533259848810532) (lf 140750441906360) (lf 140750441906360)) (node (lf 15369543845) (lf 891820483057057840) (lf 15369543845) (lf 15369543845)) (lf 918841536031588368))) (node (node (node (lf 1677860873) (lf 702640712344371216) (lf 1677860873) (lf 1677860873)) (node (lf 96218744414351) (lf 1080962874132201524) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040845455) (lf 6789149491433807593480) (lf 16040845455) (lf 16040845455)) (lf 16577896691)) (node (node (lf 10671497359) (lf 95662343831576) (lf 10671497359) (lf 10671497359)) (node (lf 93696104730989123407855638) (lf 131955086458956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 130851816718356) (lf 48934106603593) (lf 48934106603593)) (lf 3326217)) (node (node (lf 118209782210711) (lf 7527082315773431414812) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056371) (lf 1130504671472320532) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 129755526299716) (lf 15101321375) (lf 15101321375)) (lf 3244369)) (node (node (lf 1026919682161262724) (lf 131951999451166) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125358017388738) (lf 138001057775664) (lf 125358017388738) (lf 125358017388738)) (node (lf 16577781927) (lf 8560262128882793775160) (lf 16577781927) (lf 16577781927)) (lf 85767544659996)))) (node (node (node (node (lf 1335431) (lf 12080144436) (lf 1335431) (lf 1335431)) (node (lf 7046750217) (lf 8855301941074556616748) (lf 7046750217) (lf 7046750217)) (node (lf 7047028807) (lf 1044942876092203076) (lf 7047028807) (lf 7047028807)) (node (lf 62129722466349) (lf 8560262136579375169606) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42333143932939) (lf 7084360451406527102992) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362477613) (lf 1080963973643829302) (lf 4362477613) (lf 4362477613)) (node (lf 1513271053890682896) (lf 8560181037701221892104) (lf 1513271053890682896) (lf 1513271053890682896)) (lf 135805995245751)) (node (node (lf 79724190736521) (lf 1008911876090232856) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 1130504670667014152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777878) (lf 7969822184643240591382) (lf 1777878) (lf 1777878)) (lf 3408159)) (node (node (lf 237595) (lf 8855355975473992138780) (lf 237595) (lf 237595)) (node (lf 4362592287) (lf 13153894427) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 17181868148) (lf 1876163) (lf 1876163)) (lf 3195235))) (node (node (node (lf 11074084997) (lf 1597512) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 7896026214343152943150) (lf 11611234443) (lf 11611234443)) (node (lf 1679563) (lf 140753058881640) (lf 1679563) (lf 1679563)) (lf 7584210991)) (node (node (lf 112709673787525) (lf 123154966773776) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282388627) (lf 7896125303430559924288) (lf 12282388627) (lf 12282388627)) (node (lf 102762974708232082422267924) (lf 129751768203276) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1693418338862825528)) (node (node (lf 29139004465171) (lf 1008923970718318616) (lf 29139004465171) (lf 29139004465171)) (node (lf 532537) (lf 738675560435449868) (lf 532537) (lf 532537)) (node (lf 1827019) (lf 101166210285606) (lf 1827019) (lf 1827019)) (lf 3424567)) (node (node (lf 990895282651873420) (lf 7084333437505344225310) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806208975238779568176) (lf 90170355744804) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 1153049058962374692) (lf 7315693605) (lf 7315693605)) (lf 3187075))) (node (node (node (lf 4765048839) (lf 702640708586242064) (lf 4765048839) (lf 4765048839)) (node (lf 1062944631225090188) (lf 117659421818926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 107761266884616) (lf 130305886822541) (lf 130305886822541)) (lf 7584194665)) (node (node (lf 17043571204103) (lf 1080950779503951896) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702591025301) (lf 123151745450056) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 828740400520232974) (lf 135804250415255) (lf 135804250415255)) (lf 141303352131776)) (node (node (lf 1237015) (lf 6715389547731715719196) (lf 1237015) (lf 1237015)) (node (lf 11584834534455200006170) (lf 1130494775464869902) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101305037) (lf 107764488110136) (lf 15101305037) (lf 15101305037)) (lf 3342661)) (node (node (lf 1368227) (lf 7896071241543333707806) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 91269867372582) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 140750642249776) (lf 7449927751) (lf 7449927751)) (lf 85766403489816))) (node (node (node (lf 79791760533807327459983364) (lf 6715326490739862650896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131404458745999) (lf 112162266251316) (lf 131404458745999) (lf 131404458745999)) (node (lf 130856783528078) (lf 828737101985349640) (lf 130856783528078) (lf 130856783528078)) (lf 16577880243)) (node (node (lf 11745222795) (lf 11677319192) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 1080987063388209236) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288983) (lf 1098959680723877908) (lf 6510288983) (lf 6510288983)) (lf 3244303)) (node (node (lf 963870386419851410) (lf 98966515908636) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548349) (lf 1130531059751780372) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 118760544075846) (lf 1843297) (lf 1843297)) (lf 3424597)) (node (node (lf 100617059360903) (lf 783720898799976492) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878448541828) (lf 138003205521456) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258185) (lf 8781695115361749106744) (lf 7047258185) (lf 7047258185)) (lf 10469531676))))) (node (node (node (node (node (lf 548869) (lf 963877533244899358) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 7527082324569524437036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 138004682096688) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131957033582820) (lf 1153055657374416952) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9664798854) (lf 86871082516496) (lf 9664798854) (lf 9664798854)) (node (lf 1071961176664227982) (lf 8855401024664405458996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5167980561) (lf 140746615554056) (lf 5167980561) (lf 5167980561)) (lf 16443654372)) (node (node (lf 6420178585566483398790) (lf 98961684070424) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669479) (lf 131956428636256) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 9002983966861419020308) (lf 6510288981) (lf 6510288981)) (lf 3408153)) (node (node (lf 48929945346069) (lf 100066027552796) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074909) (lf 137998776008726) (lf 4094074909) (lf 4094074909)) (node (lf 123709958095064) (lf 129756868477016) (lf 123709958095064) (lf 123709958095064)) (lf 3359067))) (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (node (lf 7046897701) (lf 8855355984270085161004) (lf 7046897701) (lf 7046897701)) (node (lf 7047028805) (lf 1130537660042870852) (lf 7047028805) (lf 7047028805)) (node (lf 130307900154029) (lf 9003056061838852423768) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42333143932933) (lf 100065222246416) (lf 42333143932933) (lf 42333143932933)) (node (lf 7583834161) (lf 112162400469046) (lf 7583834161) (lf 7583834161)) (node (lf 16309215443) (lf 1153040260990173192) (lf 16309215443) (lf 16309215443)) (lf 135805122822326)) (node (node (lf 9731948680) (lf 117653516124184) (lf 9731948680) (lf 9731948680)) (node (lf 4362543159) (lf 1044920334828765192) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 1153056754604359702) (lf 761931) (lf 761931)) (lf 3326247)) (node (node (lf 1269907) (lf 10469670940) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 14496784472) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 972867685371478052) (lf 1892515) (lf 1892515)) (lf 3309933))) (node (node (node (lf 11074183301) (lf 13690830915) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 8265006131814288850990) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996997) (lf 7969624018563054534664) (lf 5167996997) (lf 5167996997)) (lf 132507192090799)) (node (node (lf 112710479093893) (lf 819740897712504856) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864357) (lf 1080969471202066496) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 828739301008605196) (lf 65426915254295) (lf 65426915254295)) (lf 2056427)) (node (node (lf 46732801155093) (lf 16107044888) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565532897460) (lf 137998104920076) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728667) (lf 130853024677926) (lf 1728667) (lf 1728667)) (lf 3375425)) (node (node (lf 105014031999119) (lf 7084360459103108497438) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197744825) (lf 1130511269615927332) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241477) (lf 8560262118987189125158) (lf 15638241477) (lf 15638241477)) (lf 3408255))) (node (node (node (lf 10134610055) (lf 864770297587499024) (lf 10134610055) (lf 10134610055)) (node (lf 26941189316623) (lf 100067638165556) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097464460) (lf 135249057988616) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 141303419363561)) (node (node (lf 87420906365067) (lf 864785690750451736) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002839869819446395028) (lf 14362001480) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 9932505108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260675)) (node (node (lf 47832447049751) (lf 6641611578635998052380) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 140754333843470) (lf 2056381) (lf 2056381)) (node (lf 794719) (lf 130854232637496) (lf 794719) (lf 794719)) (lf 3375433)) (node (node (lf 3020201989) (lf 10603790366) (lf 3020201989) (lf 3020201989)) (node (lf 1613893) (lf 1044926383417786406) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 140753058463792) (lf 16577798375) (lf 16577798375)) (lf 117653516083224)))) (node (node (node (node (lf 1106053) (lf 918841537910636588) (lf 1106053) (lf 1106053)) (node (lf 2617548809) (lf 7084369473998944649260) (lf 2617548809) (lf 2617548809)) (node (lf 15503777927) (lf 1130511270958104632) (lf 15503777927) (lf 15503777927)) (node (lf 16108036324) (lf 1153030369411907652) (lf 16108036324) (lf 16108036324))) (node (node (lf 11476770955) (lf 7527046280379342618640) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365777) (lf 864791188845625398) (lf 26941189365777) (lf 26941189365777)) (node (lf 7584096329) (lf 7969876220142187741192) (lf 7584096329) (lf 7584096329)) (lf 2023543)) (node (node (lf 26939175854089) (lf 12080021528) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802505322663) (lf 738675560167014408) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 90170020102166) (lf 5973385241) (lf 5973385241)) (lf 3375389)) (node (node (lf 31337759285257) (lf 105563585773596) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559197) (lf 11007123492) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 134155988795496) (lf 843877) (lf 843877)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 10939433032) (lf 4630585349) (lf 4630585349)) (node (lf 7046832137) (lf 117659287601196) (lf 7046832137) (lf 7046832137)) (node (lf 7047159881) (lf 140750777180230) (lf 7047159881) (lf 7047159881)) (node (lf 130307497500845) (lf 1153055659521900632) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95117487743115) (lf 8265006115321614434320) (lf 95117487743115) (lf 95117487743115)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 78074720927756) (lf 46734814781461) (lf 46734814781461)) (lf 7986815065)) (node (node (lf 10134659219) (lf 112155823800344) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 1130537656016338952) (lf 3825655833) (lf 3825655833)) (node (lf 12765570287955020955674) (lf 108862657576996) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3277107)) (node (node (lf 10478164980977407000588) (lf 123155772080156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575599) (lf 16846258284) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 8560118002699601379364) (lf 1990851) (lf 1990851)) (lf 3482023))) (node (node (node (lf 2617319431) (lf 1597524) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238059478307651596) (lf 11677532206) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6241755149) (lf 82472499068936) (lf 6241755149) (lf 6241755149)) (lf 16040943791)) (node (node (lf 7526974222789667537028) (lf 1008892084880637976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025198314593222676) (lf 117660629778496) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038389123694614) (lf 8707691942095406694412) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 210014640521278)) (node (node (lf 99516339626131) (lf 6715326497336932417564) (lf 99516339626131) (lf 99516339626131)) (node (lf 12886417588) (lf 891797947766325260) (lf 12886417588) (lf 12886417588)) (node (lf 1810525) (lf 14496235568) (lf 1810525) (lf 1810525)) (lf 3506497)) (node (node (lf 999903581552459918) (lf 98966650126366) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 1044925283906158628) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 1044936275599491120) (lf 15906676901) (lf 15906676901)) (lf 107212047581200))) (node (node (node (lf 13355901063) (lf 6641530507245635469328) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 105565196386356) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681615) (lf 7969732104954111623176) (lf 16040681615) (lf 16040681615)) (lf 140753663541480)) (node (node (lf 96216999387271) (lf 11543085080) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424767508503) (lf 13690896460) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 118757188632596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3514795)) (node (node (lf 118209782145171) (lf 8855220867485170778140) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056383) (lf 747682760227078164) (lf 2056383) (lf 2056383)) (node (lf 778271) (lf 108864805060676) (lf 778271) (lf 778271)) (lf 3391821)) (node (node (lf 810742502000967812) (lf 8855401012569777553438) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 1130538757541249062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 7969885253729721565240) (lf 16040911047) (lf 16040911047)) (lf 878288799225069596)))) (node (node (node (node (lf 1597573) (lf 13087653934) (lf 1597573) (lf 1597573)) (node (lf 7046832167) (lf 7527136367765052981292) (lf 7046832167) (lf 7046832167)) (node (lf 57729259987013) (lf 891820488761327684) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 9076843027138708570180) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 783705504831881232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 105565330604086) (lf 7583703087) (lf 7583703087)) (node (lf 1513271053890715720) (lf 9076680864566774104072) (lf 1513271053890715720) (lf 1513271053890715720)) (lf 974903)) (node (node (lf 1140957193) (lf 12214255640) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 85221278351368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 135249997512726) (lf 5973286937) (lf 5973286937)) (lf 3490077)) (node (node (lf 10330573028832560988180) (lf 10469572636) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 2056240) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 135255768875116) (lf 1892581) (lf 1892581)) (lf 3490145))) (node (node (node (lf 4630814725) (lf 131954482479176) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 98967723868206) (lf 1400875) (lf 1400875)) (node (lf 99135754527523827993837576) (lf 1130534363923857512) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1067481769849749676) (lf 1153056760912593012) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552835723) (lf 112159850332176) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282405043) (lf 105558754000960) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 107761535320076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852597305)) (node (node (lf 14161207443) (lf 123151745450008) (lf 14161207443) (lf 14161207443)) (node (lf 466997) (lf 1130481581190922252) (lf 466997) (lf 466997)) (node (lf 2056413) (lf 135250937036836) (lf 2056413) (lf 2056413)) (lf 3424565)) (node (node (lf 846763051944411276) (lf 7527046288075924013086) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 2097403) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 8560262117887677497380) (lf 7315726437) (lf 7315726437)) (lf 3424633))) (node (node (node (lf 4764852231) (lf 15033983072) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 112161863598126) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 91268592222216) (lf 112713566560397) (lf 112713566560397)) (lf 7584211053)) (node (node (lf 7527046286980976582788) (lf 86866250678296) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103916265447573) (lf 112155823800392) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 90169483231246) (lf 122610110881943) (lf 122610110881943)) (lf 17248944320)) (node (node (lf 98966516703378) (lf 7895918118056491204636) (lf 98966516703378) (lf 98966516703378)) (node (lf 516147) (lf 1130533258238197772) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 16375513136) (lf 6241820749) (lf 6241820749)) (lf 3195205)) (node (node (lf 352291) (lf 7896026205547059920926) (lf 352291) (lf 352291)) (node (lf 565315) (lf 1130534359360454692) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 972885277557686320) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 963877532305375248))) (node (node (node (lf 40133852274697) (lf 85771570872336) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403384971431) (lf 12080185396) (lf 131403384971431) (lf 131403384971431)) (node (lf 130856783528134) (lf 7305658325498614562824) (lf 130856783528134) (lf 130856783528134)) (lf 16443662547)) (node (node (lf 11745239183) (lf 95663149137944) (lf 11745239183) (lf 11745239183)) (node (lf 93696104703966975552176150) (lf 1008923970718318676) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401685) (lf 134150351650836) (lf 5973401685) (lf 5973401685)) (lf 3195149)) (node (node (lf 118209782145159) (lf 7896017197248293535772) (lf 118209782145159) (lf 118209782145159)) (node (lf 1400987) (lf 972862741596012564) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 134153572876356) (lf 1827031) (lf 1827031)) (lf 3342675)) (node (node (lf 1368103) (lf 7084333445201925619756) (lf 1368103) (lf 1368103)) (node (lf 112163408068740) (lf 138001863180336) (lf 112163408068740) (lf 112163408068740)) (node (lf 15503777959) (lf 9002983986652628320312) (lf 15503777959) (lf 15503777959)) (lf 963856087936163868)))) (node (node (node (node (lf 1597575) (lf 12214362166) (lf 1597575) (lf 1597575)) (node (lf 3825606693) (lf 105564659515436) (lf 3825606693) (lf 3825606693)) (node (lf 4899528713) (lf 1130531062973005892) (lf 4899528713) (lf 4899528713)) (node (lf 59930162339885) (lf 1153040265150922822) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 24740957921293) (lf 810727103401459728) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 12214403126) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 8707754990291166740488) (lf 1728595) (lf 1728595)) (lf 135805189939383)) (node (node (lf 79724123619464) (lf 1080969471201902616) (lf 79724123619464) (lf 79724123619464)) (node (lf 1515577) (lf 882790748243132424) (lf 1515577) (lf 1515577)) (node (lf 15034163414) (lf 9076626829067826954262) (lf 15034163414) (lf 15034163414)) (lf 3440927)) (node (node (lf 253979) (lf 112160655638556) (lf 253979) (lf 253979)) (node (lf 532543) (lf 13154607172) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 6789149506826970382372) (lf 1876131) (lf 1876131)) (lf 3260771))) (node (node (node (lf 13221568645) (lf 112155823800387) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 100067235512366) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 140754334580840) (lf 13758980235) (lf 13758980235)) (lf 7449960495)) (node (node (lf 95118293082253) (lf 131951059927056) (lf 95118293082253) (lf 95118293082253)) (node (lf 16308953267) (lf 8265060184905422045248) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400518164) (lf 135249326424076) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1693418338862694456)) (node (node (lf 46731190509587) (lf 1080981565829988376) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543129) (lf 1130493675819008012) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 107763280150566) (lf 2056415) (lf 2056415)) (lf 3359035)) (node (node (lf 8117414155484147122316) (lf 783713201413275678) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702584) (lf 137999715532836) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 828753594659766310) (lf 7852564549) (lf 7852564549)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 711647907975200784) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674252) (lf 8855446057362144362542) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629901) (lf 108860778528776) (lf 130306960629901) (lf 130306960629901)) (lf 7584194609)) (node (node (lf 25840603766799) (lf 10603446296) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322458773) (lf 131948912214088) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 9002893891570336563214) (lf 135804116164807) (lf 135804116164807)) (lf 141303352131776)) (node (node (lf 17044108140563) (lf 7084324429206577840156) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564861) (lf 137998239137806) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 108863999754296) (lf 15101304989) (lf 15101304989)) (lf 3162439)) (node (node (lf 1400995) (lf 8855301933377975222302) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 137999849750566) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 1044953867785797680) (lf 7449927719) (lf 7449927719)) (lf 107212852920344))) (node (node (node (lf 79174032212100) (lf 7084261372214724771856) (lf 79174032212100) (lf 79174032212100)) (node (lf 855780147877691534) (lf 963869282075836468) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130856783495310) (lf 882780298319101960) (lf 130856783495310) (lf 130856783495310)) (lf 16309182643)) (node (node (lf 96217938911367) (lf 819754091852234776) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669491) (lf 15033172052) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348761) (lf 7231952420594004721684) (lf 53332287348761) (lf 53332287348761)) (lf 3195157)) (node (node (lf 963870385950048390) (lf 7084369465202851627036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 1130537656821645332) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348696) (lf 127556637229126) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3539285)) (node (node (lf 127005875364007) (lf 8264925065921484406828) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 127553751547952) (lf 1630279) (lf 1630279)) (node (lf 7584161865) (lf 9003056044246666379320) (lf 7584161865) (lf 7584161865)) (lf 13087506460))))) (node (node (node (node (node (lf 548871) (lf 10603749406) (lf 548871) (lf 548871)) (node (lf 8486322024707295297670) (lf 810742496564248620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 138005084799024) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131957033582820) (lf 1153056756886061112) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9664798852) (lf 6420241635954756255760) (lf 9664798852) (lf 9664798852)) (node (lf 8781505959233624260750) (lf 117659824472116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7584096333) (lf 7231952413996934955016) (lf 7584096333) (lf 7584096333)) (lf 134706416615604)) (node (node (lf 1187857) (lf 963869282075574296) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 698134917183275016) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 8707908119275567382548) (lf 53332287332377) (lf 53332287332377)) (lf 3424537)) (node (node (lf 31337759301641) (lf 7527136358968959959068) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094009373) (lf 1044920335768289302) (lf 4094009373) (lf 4094009373)) (node (lf 140752589668572) (lf 134154915053656) (lf 140752589668572) (lf 140752589668572)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 112155286896675) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046733833) (lf 112161729380396) (lf 7046733833) (lf 7046733833)) (node (lf 4899512329) (lf 1130538759554515012) (lf 4899512329) (lf 4899512329)) (node (lf 132507057823949) (lf 9076843038133824847960) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 42334217805837) (lf 864770298124697616) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 12214501430) (lf 7583703057) (lf 7583703057)) (node (lf 14430134419) (lf 8707908112678497615880) (lf 14430134419) (lf 14430134419)) (lf 7986913385)) (node (node (lf 9731932296) (lf 123151745351704) (lf 9731932296) (lf 9731932296)) (node (lf 35737953558553) (lf 1130531058946473992) (lf 35737953558553) (lf 35737953558553)) (node (lf 778323) (lf 91270471270436) (lf 778323) (lf 778323)) (lf 3457321)) (node (node (lf 1269899) (lf 8855401011470265925660) (lf 1269899) (lf 1269899)) (node (lf 516143) (lf 15570526312) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 1044925280483147812) (lf 1990891) (lf 1990891)) (lf 3342701))) (node (node (node (lf 13221666949) (lf 117653516222531) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 105564793733166) (lf 59926672416805) (lf 59926672416805)) (node (lf 5167996941) (lf 78074452492296) (lf 5167996941) (lf 5167996941)) (lf 16175194343)) (node (node (lf 112711552835717) (lf 85766739034136) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864341) (lf 12885590080) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 972854491231944716) (lf 65426780905495) (lf 65426780905495)) (lf 7986864191)) (node (node (lf 29139004465157) (lf 6346391615862070296604) (lf 29139004465157) (lf 29139004465157)) (node (lf 105565532897460) (lf 828747552983023628) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056395) (lf 135251071254566) (lf 2056395) (lf 2056395)) (lf 3408193)) (node (node (lf 855771350710796430) (lf 7527082316872943042590) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197728441) (lf 891802896575283236) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241445) (lf 1153040263003439142) (lf 15638241445) (lf 15638241445)) (lf 3441023))) (node (node (node (lf 11208351879) (lf 918813493921251344) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060967) (lf 7527136372163099492404) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854107422429315212) (lf 17180983304) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303419347177)) (node (node (lf 96216999387275) (lf 918828887084204056) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857884217955877012) (lf 1080987063388209224) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 101165002326036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293443)) (node (node (lf 84023517546404981246148614) (lf 783712102706954268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564851) (lf 10403086356) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 134152767569976) (lf 6510338079) (lf 6510338079)) (lf 3457353)) (node (node (lf 88255274414894044026257412) (lf 112160789856286) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 1130531060959739942) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 8560172056890246201400) (lf 15638257863) (lf 15638257863)) (lf 286744)))) (node (node (node (node (lf 1138821) (lf 11543273516) (lf 1138821) (lf 1138821)) (node (lf 7046750245) (lf 7527091331768779194412) (lf 7046750245) (lf 7046750245)) (node (lf 1035945575395639430) (lf 1044936279022436408) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 8560262135479863541828) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 774698306382430224) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 7527136373262611120182) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510157841) (lf 8560172030501967134728) (lf 6510157841) (lf 6510157841)) (lf 974963)) (node (node (lf 1140973577) (lf 864791188308672536) (lf 1140973577) (lf 1140973577)) (node (lf 135801968320663) (lf 1130493675550572552) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 101165136543766) (lf 6510288969) (lf 6510288969)) (lf 3391773)) (node (node (lf 48929945329673) (lf 918820090991411228) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058221) (lf 16845668388) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 135255500439656) (lf 876647) (lf 876647)) (lf 3375457))) (node (node (node (lf 1409392645) (lf 5637734467) (lf 1409392645) (lf 1409392645)) (node (lf 7046897673) (lf 8855446056262632734764) (lf 7046897673) (lf 7046897673)) (node (lf 5973286921) (lf 140754334302278) (lf 5973286921) (lf 5973286921)) (node (lf 1080994218402152652) (lf 9076897090125446414440) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112709673787531) (lf 105562780467216) (lf 112709673787531) (lf 112709673787531)) (node (lf 3557187603) (lf 123157516910646) (lf 3557187603) (lf 3557187603)) (node (lf 64327403610181) (lf 90169349013516) (lf 64327403610181) (lf 64327403610181)) (lf 7986815033)) (node (node (lf 12013707411) (lf 963882476215304216) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 1130538755527983112) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 118758262374436) (lf 1827037) (lf 1827037)) (lf 3309875)) (node (node (lf 10478164998020038606868) (lf 131951865233436) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575583) (lf 15973179502) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 8707691955289546227748) (lf 1990819) (lf 1990819)) (lf 3252619))) (node (node (node (lf 4764803079) (lf 14362001443) (lf 4764803079) (lf 4764803079)) (node (lf 95119232770189) (lf 918829987132964910) (lf 95119232770189) (lf 95119232770189)) (node (lf 7315496973) (lf 6124994647185017716744) (lf 7315496973) (lf 7315496973)) (lf 16040911023)) (node (node (lf 7527046280383705464964) (lf 10469212184) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740197) (lf 8855446067257749012544) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 7969876222341210996748) (lf 119311441748167) (lf 119311441748167)) (lf 210014103650366)) (node (node (lf 99516339626117) (lf 7084261378811794538524) (lf 99516339626117) (lf 99516339626117)) (node (lf 516157) (lf 1044920335097200652) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 15570108464) (lf 6510321749) (lf 6510321749)) (lf 3522881)) (node (node (lf 8191210140077751713934) (lf 7084369466302363254814) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922748) (lf 1130531060825522212) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 1062950674377408560) (lf 16443547845) (lf 16443547845)) (lf 878288798419763216))) (node (node (node (lf 13356032135) (lf 6715317483540607893520) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169894) (lf 918833285130944564) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966907023) (lf 8560027915313891016712) (lf 14966907023) (lf 14966907023)) (lf 140753663525096)) (node (node (lf 9731956871) (lf 810743593928343576) (lf 9731956871) (lf 9731956871)) (node (lf 65424633159703) (lf 117661435084876) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 127553281785876) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 100615985488007) (lf 95667980976156) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466539) (lf 85222083657748) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 118760409858116) (lf 15101321431) (lf 15101321431)) (lf 3178833)) (node (node (lf 1026919682631049378) (lf 117658348077086) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115943859833552900) (lf 140754334040102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 9076689898154307928120) (lf 16040911015) (lf 16040911015)) (lf 819740898585133084)))) (node (node (node (node (lf 1138823) (lf 98960878886964) (lf 1138823) (lf 1138823)) (node (lf 3825524745) (lf 7896071249239915102252) (lf 3825524745) (lf 3825524745)) (node (lf 40136939708425) (lf 1130512371275055172) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 1153049061109858372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 783705505637187600) (lf 1155085) (lf 1155085)) (node (lf 35737416622097) (lf 918834384642572342) (lf 35737416622097) (lf 35737416622097)) (node (lf 1513271052548505616) (lf 1153029265873731592) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 7986798679)) (node (node (lf 3288473613) (lf 918839882200645656) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 137997836484616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15034163414) (lf 7305658333195195957270) (lf 15034163414) (lf 15034163414)) (lf 3522845)) (node (node (lf 10330573028832560988168) (lf 918820091528314908) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592311) (lf 12349300792) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 135255903092846) (lf 1925349) (lf 1925349)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 589859) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 7084369475098456277038) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1130537662458789992) (lf 1663051) (lf 1663051)) (lf 1080994217999302828)) (node (node (lf 86321394720901) (lf 9664364560) (lf 86321394720901) (lf 86321394720901)) (node (lf 12148170899) (lf 12885491776) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 108861046964236) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7852466233)) (node (node (lf 7748434236364146507923) (lf 131948912214040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639449) (lf 698139315498287116) (lf 3825639449) (lf 3825639449)) (node (lf 1810587) (lf 17181212708) (lf 1810587) (lf 1810587)) (lf 3522869)) (node (node (lf 990878240020267148) (lf 94568603549726) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 747687708499165220) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 8707836070477622345764) (lf 7047258181) (lf 7047258181)) (lf 3449251))) (node (node (node (lf 2617434119) (lf 16107044931) (lf 2617434119) (lf 2617434119)) (node (lf 846771849111306380) (lf 1008901980485746734) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 9127198728) (lf 130306960629957) (lf 130306960629957)) (lf 62129856946225)) (node (node (lf 1171471) (lf 86867055984664) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 1080976068271767624) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 9529851918) (lf 135804250415303) (lf 135804250415303)) (lf 17248813248)) (node (node (lf 98966046916740) (lf 8855148809891132719132) (lf 98966046916740) (lf 98966046916740)) (node (lf 516123) (lf 1098963530625744908) (lf 516123) (lf 516123)) (node (lf 6241820701) (lf 16509747248) (lf 6241820701) (lf 6241820701)) (lf 3227973)) (node (node (lf 417827) (lf 100066161770526) (lf 417827) (lf 417827)) (node (lf 581699) (lf 1130537657895387172) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1044942872669356080) (lf 7047274567) (lf 7047274567)) (lf 9664225296))) (node (node (node (lf 4899086345) (lf 6420178585559972954128) (lf 4899086345) (lf 4899086345)) (node (lf 131403384971407) (lf 918833285667848244) (lf 131403384971407) (lf 131403384971407)) (node (lf 122059348295822) (lf 7969741112153366380552) (lf 122059348295822) (lf 122059348295822)) (lf 16443662515)) (node (node (lf 96217938911371) (lf 963865983540641816) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407757334) (lf 1080981565829988436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603545) (lf 135249863294996) (lf 48934106603545) (lf 48934106603545)) (lf 3162383)) (node (node (lf 819742003734659206) (lf 8264952078723155656732) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056363) (lf 1130522263658627092) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 135253084520516) (lf 14967038111) (lf 14967038111)) (lf 3375445)) (node (node (lf 3691372583) (lf 783720897994670124) (lf 3691372583) (lf 3691372583)) (node (lf 1026932878448541828) (lf 108862053597232) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266164902) (lf 9076770962947600744504) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 963877533110681628)))) (node (node (node (node (lf 1204363) (lf 105558753960000) (lf 1204363) (lf 1204363)) (node (lf 3288637449) (lf 918828887084433452) (lf 3288637449) (lf 3288637449)) (node (lf 48933166964745) (lf 1062957274601717828) (lf 48933166964745) (lf 48933166964745)) (node (lf 110016382146554406048989228) (lf 8707908146763358076998) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42333143965709) (lf 98965710602256) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703085) (lf 918834385179476022) (lf 7583703085) (lf 7583703085)) (node (lf 5839167571) (lf 1153030365385375752) (lf 5839167571) (lf 5839167571)) (lf 135805928259798)) (node (node (lf 79724123619464) (lf 12885426200) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558581) (lf 1130511267736879112) (lf 35737953558581) (lf 35737953558581)) (node (lf 1835225) (lf 7969876227838769135638) (lf 1835225) (lf 1835225)) (lf 3490079)) (node (node (lf 221203) (lf 963856087936303132) (lf 221203) (lf 221203)) (node (lf 4228309039) (lf 16845930564) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 7969741127546529169444) (lf 1925351) (lf 1925351)) (lf 3309923))) (node (node (node (lf 10000375941) (lf 112163272949836) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 864786790799114286) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 140754334679156) (lf 1925323) (lf 1925323)) (lf 7449927727)) (node (node (lf 112710479126669) (lf 711654505045000216) (lf 112710479126669) (lf 112710479126669)) (node (lf 8929043885775664726162) (lf 112163071557696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 17181016076) (lf 1761367) (lf 1761367)) (lf 1693418338057388088)) (node (node (lf 29139004497941) (lf 14362001432) (lf 29139004497941) (lf 29139004497941)) (node (lf 466969) (lf 747682759690207244) (lf 466969) (lf 466969)) (node (lf 1826971) (lf 108862791794726) (lf 1826971) (lf 1826971)) (lf 3391803)) (node (node (lf 1302559) (lf 783713202218582046) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702576) (lf 828752501791981604) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 140748628820006) (lf 6778560549) (lf 6778560549)) (lf 3416479))) (node (node (node (lf 10134560903) (lf 774698303697911824) (lf 10134560903) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 123156980039726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464516) (lf 118756383326216) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7584161841)) (node (node (lf 25840603750407) (lf 783720896249823256) (lf 25840603750407) (lf 25840603750407)) (node (lf 6936804533563976614036) (lf 688200) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1153029266276384782) (lf 118211661586583) (lf 118211661586583)) (lf 3195139)) (node (node (lf 30238650343447) (lf 7527046286976412385308) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548467) (lf 882790748645785614) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 118759604551736) (lf 14832738461) (lf 14832738461)) (lf 3211591)) (node (node (lf 1466531) (lf 105563719991326) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 882796796832153638) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 1062968266563715120) (lf 7986798663) (lf 7986798663)) (lf 100059182293016))) (node (node (node (lf 79174032212100) (lf 7526983229984559317008) (lf 79174032212100) (lf 79174032212100)) (node (lf 1071961176664260774) (lf 1008905279020630068) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1071978770662473870) (lf 891787497708060680) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 9224480056519836713138)) (node (node (lf 10671480967) (lf 864790088797028376) (lf 10671480967) (lf 10671480967)) (node (lf 105015777091751) (lf 16107044948) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 7305739396888977145876) (lf 5973401673) (lf 5973401673)) (lf 3211543)) (node (node (lf 963870386419851398) (lf 819740898920677404) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575917) (lf 10403102742) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490649) (lf 135253218738246) (lf 141302345490649) (lf 141302345490649)) (lf 3359063)) (node (node (lf 819750800901554310) (lf 95669054717996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504451858498) (lf 138004279394352) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 925801) (lf 9076843020541638803512) (lf 925801) (lf 925801)) (lf 878297595452440606))))))
set_option maxRecDepth 524288 in
private def p24171 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14cc23b43fb8b960fea72cc3b11cb11c963a187249ea70be41bc4f51887611922f5c5eb0d3d3d3e01e8f1c9e9b15042764f4b83b60c142f982009e9310ec23a46338abe18ca792c1db1e493d1e26c851a9e8b1e443bcc7bf0ef10ee673283b887db0f541f64ef380d6076c1878ef29d0b076c7424f4381f6009a3dbc4c90f0314b43c087b70f113a161818e849e4b17cc792447d8ab611f222cc06d08b11eee237854a89c30f7c03684e1081d1e8e3de87a288fb10ec2a5447988f214ec23e46f78f761bda78bc2490b72114478b4f418072020a791c5c51e450fe61ee804307f13cfe07a80848e7b1f0c39e835a9d53179c7544f3d8192054a2c6c58d080510061eb84009e77076c7424f39807201f279bc3dd07f13cd620180e30df61d82799c5e50c093cc62a0853b09c53cbe2f48f269e5b150427143fb87ba0fea16ac2d505a20de2795c43b08f53c5e307861e88b3179c1ef8f1685f70bec1bc43fb80860fea22ac45908aa152a754c5c50c05176e1ef85e51d510c362ed840286130c2418683788f371ef43cd8592840b076c1024f298bce3c9e2e286089e4b0c141024f2387ba3c8a768c0f502491d5676887549e47011c1fc4f218bd23aaa78fc3dd0b8a0fe23afce870ebd169e2d3865089ab1354268c4d10a953b362d3868489d70f7c76644e989d214e42754e4f87ba393a78ec05f01050c662f88063081d0c5e18b836706313c6e01b811b0d493c662e186088df71ebc37d4f1789b2103a78ac011001a05da380c00d02f10ba63d4870085cb0ba41af82e49d0b01bc7424f138ae2161a788ca6d1e1f0df41bf8a0a82ff05fc673818f1abd05fe0c6819319d905ee0bf801902f53c367868f0f1a62088c6b04f0f844e08bc6954f0d98c231641128c529e17076402081ec9e130e6c2b383d28d170cfc19d88fe8d1310ec23b4151825a054231bc68b0b321a22319c01f0166394a2cbc6370b2e18ca394c7ad0e513c1e3418ac6812711f423a809302093c1611b82709e07022c06541cd86c60d742b981cc9e0303e40134eff86020bf41bc420787660ed41034efd825a05e277dc5950b2e194277cc53d08ed3bde09681569deb022c0824e618aea152a352c08b019d1a8e35185a10d49116e0d18e610a950fee22d83fa9de717cc1034ef18ab63af2777c3ad1d1d3bae2978eea9ddb15c42c28eeb8a6611d22c5c3dd0ab60fea2c4c58b0a5e1622774c55d1d790bce17987c70e771edc39d4ee784b2098411d80cc9d1b0ed47464ee5860e13920ddc1a103753b8e2b985849dc3022c0664edf83ba08ec0134edd875a0f2276dc0ef024938ae00d85b09c071784201c3d708050fce1ee83f28d731ae435a86b31bed1ae670186b91c5510161eb805b080937ce15a83788d531aac3548df29db3076c2f785b09daf04d426884aa9dab15c423b4ed3913e1a0c45b4ed18f7a1bc2767cc0718271a9c6044b7d847209f2161cc1305862df23bdc7b70ef53b3601e83f89d970cb419e8a8c9d931e442be47b587020ef2375c6eb0f690fae1ea83ea87ff0f5c1ff475d8f761d72763cec71d92350c1048d309d93088410a8d269d8f34a46a7820f1a713b1602f807e9d87017403184769d83178c3014ebb8d0a1b0c75d45b787aa16dc21283ea9d7f08e41bc4ebd8ae2161275dc6750a953ae611c809102090356096815281a3034400780d487a70f4c2be4eb7833a0e840af81c09d6b1a4c36443d3877e072e3ca87970e9905660d181ca82ab0554008815887a3076401d85d105b207ca043c3d306ba0f42042c087001a0212759c05f01091b8602383f48dbf002c37086de9d631b3c757c7c10f1d1c1e3db87069d5b17141f94eab83b60c0c1024ea989ae103a753c09104e60412752c2bd06f13a8e15a83129d4304b40be4e9f87ba0764024802688af172c22b83f28dfb1ef437e47598ba601241fb47238f1a1d62258c4b1124504be09783788dd31ba43914095834e025274ec55b1d2310ec23047199d221c6274dc63905053a660ed82069d2f04cc0bb4e95825a05da376c55d0dd93a4e08182829d231f0c3c74e8f84720a0a746c5790346040c0e64e7f834239fa745c1db0bea081a744c38d079d39f60d08e7c8e6f156c23046ef8dde1cda743c7bd0ea93a162fa82048eff1f0c3bf4e838e1e1e423c1c7970f053a0637587809cff157c73ec38d037539ee1c58e6a8e2b157c38a47358e6a1edc3884da78bfe078c6d34e79847209fa73bc5950d41183630686b30d6a357a306cd610d6e360a305c60b0b2a183273acd671b0e1ae46c64e738bd61a82738c38b07910a1e18d836f050d39be06281ba9cdb07740ef83789cd708e412e4e69887a152a733c6a90d4e360a732c7470e1f1efc3874e6386fe2882730c13503951cce3df87329cbf0f841f1854a9cbb127c2654e5b818e07a412f4e59856a395272bc3811329395611c838f06f1394e0dd81b70722055a728c399072e28e2727c5cf07f139363e583bb0e9f1bbc3a7472b8f861caa725c12d004d39260d181cc9c8f1d14722c7c30e31390e3e4871f8f2e1c7a3e0c7c30f8139061c483c89c7f0e3c12c4e3d877e1f043e187448e2b068406486ed872606ea1e1c6ed0e2906e60d081b887830f0c1a783c09c77066c2a98381035d38e60ce85670736070271bc327072e0f0230bc61706ea152a21fc43f08e9) (q (ReplayFast.packedGroup 6 0x7fa820cf3b08f140fe31d903d875215b4367503b8706078c19a82cca073110404a45a78b42169a6d3c29f1b4d40de0fd83488cf319e425550358a0a248a819c6bd1fc21b3274dc0d71d3540c62e681eea05f1574789502d8c761b2a815c0bf1cfd40a628284b8a04f10ec22f50258c9603d423d502382b6132e24f84f5099540862b785868ddf1bbc3dc500f8882403a80fc6290c4616c27ffc5691ffd4076349901b873a1b3280cc0f504f9405e3c184caa02b15947eb50118ab6161205cc0b92021404e31d86cea02302b4013500f81d20252806c6d50b11402e2e58f36a01315b47eb50078e761c72802c5ef0401400e2ae81b89f9b0e4c7e6477d83f603b413e47178e2e1df2800c74f0f713ffe34986cc9f9b15747e64ffd8a0a26427fdc5cd03e53fe61c58fde95331a5454c4ff78d062b7a7fac067004d3fce2ae8fee9fe318ac060825c9fdf1b4478949bd874e0ea44de4fd5876a3f527f6c3a90d9a390c0e14feb827e06ba7f4c2e71fcf0dbc12c4fe586d209627f1c6bd1fc31bac3e34fdf875a0f3a7eec3ad05053f6e2ae8f729fb31a643664fd787461a543664fd581e21eb27e9c0f105053f462f482009f9f00ec04147838f061f227e6c0bd03751c1638787049c830eac1a08e409a2f01140f64c7582b61a3418a4c518b8e07ba627c55d1cf9016e2ae81ba80b3345c628805b00b2313a628cd1718ea015c6284d17809601340278d169f9700ec0f84e4b80ca392a7e4c12d09cd3e0e0338f829f8f15dc0ac43ed89660fb23cec0670f393f163a283be9f7701147dd4fc38aee3922755c06b1d550b7602285d105ba07ca7e0c04307e9185630a82408ba7174c0248f369f7f134c267854a9f7b093c1bc4e4f808e393a3ddc46b0f753eee2e38fb985ae07ca7dbc5bf07d53ed615a83149f67179c78c4fb18bd218227d7c5f504053eb61c881b49f5701747d4c11b00fd3e9e01d8f1c8ed31dec3b44fa5856a0ec418a4fa38a5e139a7d0c38f1cd53e7e2e38f9d8bce18227cdc5c703e13e662f485c7040a080c0f98e5903e13e5e2e981f29f2b0e2c1e48f9386d209727c8c5d303e13e3e01e83f49f1b00ec0f64f8b8aea3caa7c4c57902b111a61c8855f0371118e231853308d13e1e31586689f0b3a4421d852f08e93e0e13c8e998bde3a623cec2790f390f2e1d583ca9f0300c4225858c9eff15f439f87908b1b125c3b8876f1d0e1d742c645398a72150423d475f8a7e152423b430d8ebe0c327b3c59f0c5d023630a808d04813d863df844b1a593ad61d783ce927b144c27d893c8c0f178c30345b78b6e34b67b384969a1b1c3c71d4cd5875a0f3254dc55b08bd0bae1758061010a278e0418925806e048a3dfc03115350bae66a8d271a5a3ad43df8d0d1c061d8c39285e100aa249478b89e305d63d821f6c5bd07d924964928f7f02ca3d860fc82651a5134b67638f611a59278e7c089e302be2a627c0c16302c227427bfcf1711a91b8e37180e29efb00f47bdc5c507ed3de632584788f7f146c3df4f778a76161a729c5e50c111efe3df80630f16394a7bac64b04053dce1c681b89ee30ebc0e34f6f845634a27b6c3b3038d3dae15b81368dfb1bf437f46e38df61b8a7b4c53b0b093d9e3b987569ecb15cc0e44f638b963d427b0c0630f153d7e01e8f1e979310f404a4bc7978e2f242a5428787620a1a78bc579039116362c683ea8c0f170433086069d6b017c78e80110f2914762b8851c9ceb13ec28989249cdf17b42074e539a6210b46974db98cbe19646dc4a9b889616da539ca9b12520c8453947c38a72150423b47bf9a5e106469647bd8156009a3d7c6d1010d1eb62b98e488f5315740db47a18cca182a3cfcebd0ae23d6a3cec5ef04051e5e2b886888f2b05e40be83b30af239223c6c5f5081d1e2e2f3840e8f13068472946178d8a185a306c60d1ce91e1e32b8f168d531a9c35447858ad23ad20d7c19b035d070e0ce81c28ea3157c73741e783a2079a0d8c19b036106ae0cd81aa835b066c0d643e987aa0fa21f7c3d507dd07060ce81c083f3074c0fc440787ae101a390c7510e411c5e3a887168e871e5c3ca470b8f2e1c2a396c7430e591bce3a186f28e631e3439846e78f1a1b9a3b3c7ad0ecd1c9e3d687268e7f1efc39f472f8f7e1cba3b6c7bf0ed91d063e187408e731f0c39c46e58f521b923b9c7af0ee51bd63de86f48b271e842c947758f3e164a3b5c79d0b2514b63c5852c8ed31e2429647418f0a14b239fc7870a59128e3ba84a288731da421c47318ed610e21adc74106b51cbe39f835a85671cbc159472d8e620aca372c72d0565002e372800a8dc71b8c00546e78dce002a186c05506193b8e2ae8ee2840f076c1034ed787c63b5a701c05b1c051b861ee86e09ebb0eb4738445787ba115a756c3dd1d593a9e0338ea68ddb06843764137834a04da33fc6c30cfd09060ee82408407076c101420183b608020dac1a1036906de0d081b6837b06840de41f383b207ca0f7c1d903dd07c60ec81f083ff076c0ff43f587ba0fd2207c3df081d0afe0ef82be89570f8c25541ed83b207b20e4c1a30391073e0d181ce838f068c0e343f787ba0fda270c5f109c13c860358f209d1701bc745475987ba1d62130c36f06d20c4a12dc25b06c209827adc53308f53d6632586689eaf03d4091431987be135c18c4f558a5e) (ReplayFast.packedGroup 6 0x76c5ab846106ea0d8c1b582570dd23ebc1418b3b168e03d40f74b47983608845e1475b804e16de1ef84748053090c014803b210d00a60ed8b57168e00a42128b4f048a2f32014c1db16ae2d1c0d281a70eb62d341ef802700522cec08b824508962f346dc85b696772cec1108b4e9693288c00985c11f612d1e5a38b4894472e4c0098a232106119e2e084670c112d362a4853f0a6e15145a68245178d2d5e0d281a707ba00f40134b53807a402a5a3c2451785288e0d381a51d3e152429b846103b20fa401d802714462ce40d381a503b200ec0138e9f173a112c8444a2387be2e823adc3fd0dd10fa651185490a7e11d45118b930eb60fa43038012967f1984317482781ea04823d3cc2316be1e745ef47558bd218121f4c549034a068429b81a703462d3c5928c290056046420e83d7009e2cfc3aa8245179a076474f84611836263c413882b0132009c0228b7907d21bc403d8213045206045f287a7181d0fa674386df027a0fa23aacb4f164a30a408c8b3f009e10740158549034a068429b81a7043e2f340ec8e9f08c2306c4c78a1f1056009c02281e916f229bc09f814900f61d541f44b3f834a069c2258c1b1d3e087c5e64a238eb6288c5d34b378ada3fb258ec36b06e2176c22c83149633199c3014b078b821822511c013140b17047ce49f98eb62e4c592821317c9257e1148c0e8f4f1e9c5c348e781123cd2405c27d0ca11d6e5c9822d16111ba62a4853f08e9185e0d281a309b205e22ddc1e904ad0136027804d00962fdc5ed8e851705167e117822717e23ee45dd44678a9214fc2f185e708e90f962cf86348027004c5c941ef822e112c446401380262eaa054c089021202a2009c36306ea0974405801307ca2c242dd803d173a14dc2a4803d08ce00e401d82490b7211440f38b690cba28941048b6d0bde3dd20f3c1ef143e00ec0d0895f0052239c09f814107de1d6c374860103ce2f320f7c03b007207bc2f18f1883df06844af836306e20b9c0f78a048b772c1c01e803b00722d4c59d8221169e178c78c8b3716762d241b1837116ad0f9659c85490a6e1194089824900e20d8c1ba825d089e049c44641ef8292288a009c80b002600541b1837504ba152429f836b0a6e151430b85bb04fe0f9410f822d045227e41b8854516762d3c5a385c70bd23c940f749f98a6e1524405853f0a8a185c1ba836b0b7609fc1f2821f045a08a44fc846705060d8c12e81132102092407a888c8f4b1e9439183ea83df16c40f7867e93f3004c00a83710a8a01245e68bbf0bd2171479285b11e3219fa1f2c37506d616ec13f85370a7e15242a286171016004c00a8371175e2c741f289f9044208745928b190bd2171479285b10cfe3ecc23a4b1d975e2c1c124836306ea09741b585bb0506152429b8467163a114407a8b3f11192ebe1ba836b0b763cfc1414b5796ae0b9c25982c9140d2cfe08b8b0693f327e4024803d161927e658e803b17851e9e1818f148b772cfc5c685bb167e421410f8221040617a459246578ace41822ddcb390a6e1524405803d08ce0d8c1ba825d167e2ebc5a9803d0cae16ec5e1845113f228941338c01176d16ee01e8221041216ec2288c1b17a22f7a2ddc2090b7600e432b860f005206844af861f144a1e9c3748c0103ce239c09f8b6c967f2cfc5d74bd18bd2080a59fc5370a92069c0d28e9f08ce202c01d802906c60dd412e8bd1160e084c59f82030bd208b45a74bd18cae09245e884510b721e1c4fc8a250f4a099c39183eb1802109c5884c01840617a43344bd1963a084c5ef82030bd208b460d4b5397a241f45a94bd1848a09245e8480b86c60dd412e85490a6e307c6008b4320fe11945dd824b101541fe1b1837504ba421a60fc36306ea097460f907f0a9214dc84684652115421e0d281a7210d423659f8209042a2cec7cd8b4ea1170924405c44f10154226208882aa10f07c40ec859b004d20361cd83bc901706940d3880b101a009a842d0850412087c5885085976e084c5865083a106088410a8bb6a1072f341048be4983f06940d39083004e421460f859d0a9214dc23283f6a10b0d8c1ba825d03b22f445a982450a9214dc1f284670896202a841c36306ea09745a985490a6e0f742338c1f210a420c5e850858b3607c283fc549034a14dc0d381db004e0f742cd846720fe2d4c84281f117a142161ee8c1f21070914225880ca0ff14dc2a483dd08ce41fc29b854907ba119c123880d2103113c2248b48a0ff166c83f8249089e203283fc1f1167541f61238b3a83df0b640f7507b814e06c2310c6210c4e16c283cc5531fd541de0b58171004d41d628f84e8a0e708fc141507187ba0f8422f506f8aca4054757857ca0db0ecc2bb817302b141ae1d9816f038d41a62a9905ca0cf154c82e8e830af941962e78e4f1e6e418e06281bc8a77150429d84e6a0c3070c38cc7190af9417e3e08e45075240f40e1863901ae11fa7a6c5751e9a11fa82ec387013a06c282dc0ef081611e282cc5950b3e18d43345057812e035c09150559f7e11da829c49f09ee12e21ddc7470775413e1b090508a570dfc145904e888b01a427642858a56111425b4281850a0da4140505181ea192c141504f846e0932265c6930995413634a8a8ca09702fc0db50498da21622823c5f3040104de2538136a08b102c344504380ce))) (q (ReplayFast.packedGroup 6 0x42de0b98314a16b056c0ac50a7a00a429a859c56d1d6d42c67a590051d1607fc82190af80d63d32856c00d03fd42ae06490a98abe3d42853ce8b208611e2852c2a32129428e1cb83270779426684c8aaea1431b5c5da4e938c963a4a84fc3591c91425e31c9096a05b1a54816426b84d61b2a12fc38f04be0b7a7d9c62b04b514ae7d984e486d70dac295459fa052167a84ecf2908c5426e1c0859ea13307dc52f509781ae3caa84ac6d71ab1306e60d87caa127390c0e04c7596da31d40e0508d8af2192c84650918e1e0a84847c747077d42360818f2aa117077c7f5508983fa39e274dd03d1d361d6a842c6d91ab1420e362823d06f13b662b68ed8a0c70bb460d4f0180ba02021acc0ff1e0109ae1ac826b05e13d0e1d281c2856f04047a140fd834a0adc72a40f781fa03da6dec14f20c5336e66d90431b791ca63948712a10307a4770507f9dea0034352507d8d0a0b8283dc68505c541960a6814f004d40a673283bea027391c1df50099c8e070a803d07702b13cf601f8f3c9feb0dbc1b082e081ef03dc0134fed85c20b8c02281f08e171c2c3a64feb856e009a5a4c06116913f6621d82f69f6f05340134fb38a8211d27d8c27f1eda0a0a3d3c5370a921e9c2324faf83723d8c0dd4f9180823e6a7c0c0411e053dd60338f249edb019c1024f63807e033a79ac1bb037200fc35242f5a00e0bd215cc2b906f13b6606e81c29d87097c1734eab86f239b411e85b08b6f0f842db4db9871e36e274fc1eb04b53a163748eb69ceb007c0be4e2b98ae34e403081fe848302441204df5976639626dcc25918530b3c1bc4c2384da08ca60fc33d1ad5306e3a783bc982b0e4c064825c981f0ecc1bc4c01867a0ef212fc36f04bd2ff632186470b612fde1c881b897e315d423d4be5871e07ac11c82588c8b191432485b08a4b10447c040a9885202a2142c52505092f7e2a790288c67003c3194b618b9e2d825edc3a720252d3621d8b4c8de7158c3794bcd870a3faa5e3c50f1ce9128e1ed84a28567075c159472d83ae1cb2372c1d70dc91cc61ec873088730f6421c4b87870e2e1a5b6c56d16d92da61d18b68978715c47954ae18ae22b825dfc55b1ea12eee01a8fb68c2f01b430b43ed80660fb25dbc3af0f591ae635c86a70d5e1ab46fa475183421d425afc57916bd16462e7859091cf0f7c4734baf80923e423c6c06f0f192e361d48e450f8215b45b681c10d1a056c2734b878ab241ea5c1c559077a399483d4b798aa60e14289857d1d0641e25b7c75907f6095a5b6c3a90d992da62b48fd896c30fcc2af906485db15b472287c103820bb4366459f8ab2167a5afc3b50206073a5acc5f109ba103a5a7c5650af92d367b18460969301741404b438ac6154c2be4b3b867a0f02592c1731ed92b862ad8582956b0da41ae8258944715ac0b081c092bf15cc36885868ec715e437dc0f31c911bd62be8eaf0d991bce2788e5c8cc309fc141808b1fe9197e1c78fe705c10bde17b847a8bdf157c0dd45d78ba6118a2cfc09f03610d562828ab485ef3bd4034847485eb0bdc1aa82f4840f081c0ac4591808e0fda258c05f1d41119e28a85130a022b82026c1a5034e01321b8c4d70d45090e02e8b4883cf0074715410d8cc21942054c18f0961013e0278861028221b2027c149028a216a026c1d90082009a015cbab08ce2cec0f38b591632004c037846716762d6458c801303ce019c59d85490a7e11fc309846706e215140f385ef12be3aac026822d043e30a45b08b87179a0f5c027810d0b9a2c640098b4f003a003401580891db207cc0f882d705b2090c5bc867f02523d2c13180e30df21bec37a86df0ec202a42c88a2308861d6460d404d88ce257c32f8b8317ee2ff402682270bae2eec20185cd16321d8c009810916861bcc006802b00f6167c0c08b6e92bf257c117822d17e1257e4af8bfc963301045a64b158b822c62588d08517b62eec1068b14961b2c445868b24823f00fc08f4b3b96762c225accb8d044e2e9a588cb1117ca08345e64b118436089c5db4b0d9622083c5864b578b960fca5a6c5cd04aa07c25a4c11b00252d1e01b808296772cec0068037002500a60d281a700512cee04185490a7e3b0a59cc37506c606840d380cd01a2010412c4a23882e100a473c1a5034e076c03780268f4f15240d08537034e0344065804308bd1d7e06b84768eb715b40e146e99c8e0ef232fcbfd08422fda1f4c06f1f5d0dae394874a83df2e4c5d382151721079e0f38bdb045a2f920f3c21304362ff2089c56d2012390c75b410980262e4c59c810902262d6402e8b088053166c2ce802680270fa451181db16ae079c1b580130836109460a401386d6079c51180290bde080c1318b931672045c31c83e903b62d5c0fa8013182a1e9c2eb805511cd004e0d381a51446076c0098027172600a43ce8b39022e152429b83e916ae118422581230fa5004e5c981e70cbe004c51183e903b62d5c01486071672045c7b081ee8b7f34b43df436b9726079c51183e903b606940d383df004e00ec1108b8c83df00ec5a341e78026288c2a4853707d2076c5ab84610052181c3ce8b9316720dd40d28363034e306c225875f07be009c01d803904ae2f345bc82450b7e079a014c3e91446076c2a481a50a7e069c014803b0eb500a65c983e914462d2401485490a6e) (q (ReplayFast.packedGroup 6 0x369628289ea8bdf02fc2f745af8b5e167483e4cc79442144447649f7998e092c6d248df93ee144446f519d8dd2070a8cdc3a50cad273e19589ce86ab143c1aa51998aa22bb62a78aeca32f02f409351958ace0e6c830507b85c619cc83d488785220a6c44351938a261afa431c32910c544061bf8890a0f7440483d5191865a228273ac0171ce9222e14982891115463e1c8817d218605340da4e9b8f82391411c83b11d3539965c38e65221139361ce8e4d1ffd46361d98762a3170e945114ffb84ba01147fd51898692021a818cbaf20623c2c23151878a0205848838a228df715e41d786faa2eb3c2c68b81b485f30de417c827c8d0f17443434023a2ea2a2200dc01b004616c2185d0ef0e7104ce1858132a30b00ec03e50ef803e0064082402383ce008c0824133826619ec15f50e586463812803c577200d0a9e15390ef1ab10a9e1538d591ff243928c1c3af1f113b661d38ed8934304fc4d042a7854e35628c0c1e31a5145fe6598f0b1a5545f60b98b5e8a53112456b426b8f8209ac2948fd6a2f712942a55053828a414a60ac62b182943e61d490f91ffd3ad61c68eb4a2f32bc4518861b160945de09a854a80431734317401b8042006c08246778cee1a1a8bac68315f919f633e84a7057d449e1d491269eb714bc7ad5173876239e288ec39d223912a6254867ea2e332cc08b8d48a2df356408c8c66a2db007c066516b9c8a1f0474d516982b62d7a8b3c37d22a909ae156826aa2cb0a5c2cfc3810b3d458e387913e934305144d05161865e43c45e6515f806e0332179c16305e545761d7915b87160f3a135c69504d5456606b9157a2861d128aac39d0c29454e3a291518f823ffa8a7c5e70b61453609f815519c931d61d88c749f6f3edc388461586620ef213bc2770c290bce1d1869905e62da28a5c1fb04f9452631c8784a28f08e4735914584b201040f9c5c703e5450e722875a98eb39143e08c7506de3a6a8a0c5e91ed944fe1c28557029206ba1cbc39707793a6e1d48e9aa27b1c3c0d7513b80923e5a89cc5c30d0d44de008801900f944d6020803f05bd44ce0688cbea26313546a64aa98d2a2aa2897c10f18ad44b63948744a25714340ca50c3a252430c0675129802e0034067510f8d46381a176c3a305da1c32721c56d0752070256dc3a905d91d6e1d4875a85eb0bd47468adb221e041c36b808518cd2b6e72089f1155e0e844a1856d21661a547214927924e14542868ada924f24d42848926a24f0ef472390b2a24b0e2476e51238c963caa5e4c23f01662f22890c5c70b860b9288fc63901ae0a02820d0410501447660d86cea23707740ed827e945f0adc5174177894e05da721ce430d9944666e78da3049633120f8c2df220207c2326c64d0c9e16c288bc16f02d2009a88ac36f050528be140907303f6009a15cc6c305710a9e14e82a7145d314e6308c55041e314a888c53321e711047d746158122185217ac2f521e644540389110a22b0bd487981072227021462b511198ae443e039894295eb143457a436b86d644226dec55f072236f2564c6731cee1a1248dc91b0a022b22886c7830991442e253854aa16f0ad41d990b6a13f15e472f909ea2130dfc1df51078e3a3ede38381948c670e440d0855f0ea218cc7db8bf6a20b390436b510381ae18e47c54c758ada0ea472287c118e9440616f85d105c543fe34684ec981f0ad460750fd85c217347f650fb8072054a87cc7c90e3e288a394c7c116d90936394824c8e7301940bb439f867e01cc0cc426b873e1f0439c826b0e7943de77a800d1e052eee2248bbaa1eb0ebc7244c798af23caa639c3c30f9131a66398c69044a31e2749ce9318b234ec10d8d60a1e70a4c14e89fca1e339941de47058e0a0662875c55721d543be15182a7159d43b62ab838121d705040d750e98d2a1af2816c39f2059434e1c782cf21a5431e1c781e9218d439e00b81fea1cb0a4c1538a5ca1c702c404a50e186b23c5a86fc62b0cd543763698086a1270ea42b69093207931c6655822118e1436e29a8bf695531a4c55450d98c961b4a862c3a92189435e15a8310a1ab1c1c0cb50d384a20de2868c579219f05640328e48a19b0e3c0a780c30369354e03e90bf007206d2136cd3919ae09b46a950cb98ae0454658422ba1922c6c1158b26a1932c5c5f9822f17fd430675c8ef504b942fe01b807e8a5715d429550a58bca1a82040c05d0102003c08241658ad60ea45b481652125426684c8223042e349a84ccc550416314a749ce930432085c6304e939a8608bc62a4e55874e3ffa715c3a5217d336e02f817c85eb42945688cdb0682250c03982f5075a38aa17ad099214a2b4466d8341155e250c18e8e5513e2057c1d090c521661a540fa82f49cab426411c8e55054e3a4c5824e558346426411c8cdb128601cc1c7810721822e5462b8e5500c201f416790c7806e095a860d0990472040c13e5099a14a2b4466d8341128601cc715ca5f21320a4c7154ea79d4e0de266dccdb214a39045684cdba18227c48528ad11eba336a862c23904fa39e406b8639217a1d6a32fc1eb0cbd336e5578a5f21320374149832b19b5430e008817ca1834294568838f075e0f2274cc0611d3142961db90a4a17f18ec76c90bd9c8640f285dc56917b542e611c8e9297cb18a45f24e93876a3a4a72ec4f71cb9) (ReplayFast.packedGroup 6 0x3406546438bea16c22eac5670e1a391408881c289532fc4207447388f23cec8d5888b05c730a47968119188d09de76183f483d73824646912f194106ce2ca840e82ef159480d4091803e0044067401b84ee0e3c04884730c86191c238864b0cca198c73681b302ee1e741e48f9506ce0da41d7808b1b3e096487790c103d6019400d838f1e7a0b8c83d867509da146c5e391aa85b704c40a94177871e11cc238857b078a0d047c182db0a3e46dc0bb888b03d607bc865801b049e0ae216dc3410af603fc0ac851f05b612a476342db804a47140be41b3836607763ce8e92836742ac0d0838f08e611c4236857b078a0d047de8f8304b2096c1bb82db03ba32b40d9854b0dc2147c2ea801b094a31b216dc57b05b62b245fb85310a3e138c636cbc718d928fe0ec91bc83bb43340d0838f1f7a096412d8cad06ee07740a681b3213d0b461c782592102097213bc277012219947368e411f063a4a13bc277012211c4236864b0cca198c73683411f0628fc16890f708c62ebc76342d18af60b445d78c318a3e432251fc0d720fe432c51f427781fe03e40d1809104ee11cc238846d0cca198c2bd8e6d07120f141a0815905723e0c7398c310a3e3e04864c177216130c62bd90c901a2432c76382170a3e222c61850c99f5e463c51cc5310a3e138a054c0a9219127468da8a39233641bc4e851c18a7a151c23a51b58aa626527f3c489091e263a6cfc0cd03d23f9c89a4177978e05dc763487ba0de21ea254c1eb071e03e40d181d903d20b3c16c907706b2420c35184a8981f068c60747d39dd641c2115c7d309021f42054c22b045208b4608409181220e3c73691b51b3e02a408091c69b3f3e1c315843b0af203e407f83af02b216dc23a91c1018e367a8e3cf870c5610ec08290c1236201a477551c587c616b42d186a109c53ef61c782cf05ae2fdc0da85351f7946d68da80a900ca01a48e284ef0a562f1a8e2d1b50152019c8e140a9812239b4720857b01523d741d68e791e76147c0bb8bc7236d434e83281b88153024475c8e6d1c820e3c2bd90c11dea199c82190cb0026095c4458e93078a434c28f8b2301522fea8dace6d1c82040c82191b5238715ec28f91aaa3831e2c2f390770b3a18228dfc381036138267048e0f082e386a8dec1dd04b146ee387874723730e741de51b5905a222a897c41519313826210842b1c112a368378a8c947341bc51c51118b9a18d27c0c5d305a23e0423150b198be360c10d8d409fdb0dfc1ce828b077d28fe8cc888b1fda120451f4feda13a21fa7d8c75907e61b842e782e498632fec591822d18610246048857b1f621b5c1c483c906ce0ebc1d6810521de44ba6e2c6d7071237127d8c0910af60e447d88dbd0876157c8d881bb0cd22c6436b8e4107920eb48218ec69f630e446e2c6d707920d9c6e286691d9a43f2781cb570cd13b362e48ecd0c69371663586091fda16843424c6b8b86171c17048df914622cc2a7906e905b12242478ad50a0e24820bbc57500ce3dd485884e309d2040c0bb40a9842608b46e24091a36a15d42bd851f012202a423a85410876138c0688f752196222c8d540a9812246d47368341078a0e242048f3b0af6147c8d5888b21963c0c021803f00823b1c78c82e706de3ec40548293053a237a054cce518ae02a46a54091a36a15d47368389012211d421d9110812339b41e2809101160d0479d91b5081201a42ba85b7071215ec28f91ab105a222c8328bf70abe1a940208ec71e3231ac1738293053a0dbc7d888dea34b46941fa51b5978e46d48dbc57b0a3e353462f8d7b0232107445851b5978e15ec28f80690f161e348d9cd4d1a8208546c151b18cce3c7c22f51af8a9e2b1a8d6c3ab075a3a2a761c0491d8546ae62f8d4d04263502621cc43022e31ea41fc5510a9e20fa5c1c38717051bd62b286f4a34b0e440a780430369432e8d290caa353154c2a78872a25f054c0f844a9895216c2736c57b0dad0b462af845e81230e440d0806907be06d40dd82d10a6a0de4736809120c942761d48656a1330e9438c4ef383620e1c66342078be63bcc10349b3a26a034a4a7c9b3170e253a7f4c0bb004d16ae2ce85ab0c693f2e2e68fca87cb16541f24d399a9e315c10d8d389e5b04446144eab8aa615444ce4dc18aa222d2082c00f001a04126dac489156528fe458848915b1225644a82a3052628fa44ac8a7052222526d6c38f1d55368684c8c591a56087c6a44d9fa13a19a26cec5530a9e2692416c50f0a0a20b266bc50f1ff932b61c78fe898ef3cb423a4c6f80720b9a635cd391a52083462b49cf8676273a634c38106fe258a620cc690216043c6204c69995a04546234c29a25e335a38cc5670e320702169c39b201108be01d8f00842f0b4c614420b841608bc10b820f044e31a2117c20b045e0864634421798d6086c6ce420b842e31bc105822318d131be6e0820d1911085e6d68da1042e31ba636cdb518da083c1138c7698db31b410d8d9e9b6b36d4650820d1b89469e2e786849d870e3c02180471d85469608b811918812b0627d85051581468e3ac82e6a343171c72950d780ca019c86b48878aa2279a2d7c5af110d467e2a88abe9fd7123c56c4d459cda3fac1bc49f584d209946a2488b8a0a22da443c88b13ea0a7444945af8546221a0efc1d903be16ba83ec62b2155)))) (q (q (ReplayFast.packedGroup 6 0x2ffc5a8800116c61e745f38213164e046c11740018b720154088849701761dc43b780030f463a1c3ae86f70002038c2c782890c3d16fe7c880310a4b0ff42a3853d08ee10163ce8405008214945ee822d1f562c4a292c041043608547d58b16880b2d1410a8b4084330ff42a3853d0ebd00c67c88b9f16f616fc329852516421b0c6018bff16ba16e4018879d0ea62f743ae821b0432101458b8bf3097e0f442f58ece8b7f2dec5cf86530a4a3e4459081170b7e1b0c6198b630b7200c43ce875317ce1d7420284bf0d2617ac61c4b7b9f22198c2e68f911f2a2fbc5bd821b187d2dee5f78c0b042a2c9c5908215042230441e88c27186e30645bd8ebb18713ee608b8b948a4b0154085852496b72d8c5ae821516b53e561fe85470a7a3e52010c6c500413ede1fe8ef98a8e3be27cac79d08ed114633291c0806300c42284f9187fa470275dcebb18393e0636185f3060a1a8275dc3ed0ea61d7475d85f31c062f9a75dc6c30d3e1a8425f8305080a2f9a61fc21317fd30f689b8156984f01147dc4c19987a1a9c61f4c0d97de084c6054b219832309c3ac8b21083a104458f4b219832309c3ac8c0d1642109c60b4c278ba630962a3853508c22c6422f4c199f9e017429e8c0d0a8e11da606cc0d0e4a3e42606cc0d1e863e042e98c1c981b3e0421985d30d8630646068ebb184d303635786a7181a1a1c6124f919f02174c58f4f838d4e2cb27c0c4251f011c9601d859380c6020a0fcc1d30ce20bbc2c9872503f13e065d48f4383b2171c74a46438d8a1b0c1ef86429de71b0c2f9869e9db71b0c75dc5f109ae1a7a343c6c305b21a1a758c4db0d3d3a5636286c307be453a228c45107d528ee3498a3a9d271b0c8524cc3848e330a201c38d0369000620884490b72100c00083ea9a4f314c113821b1a4d047e01c811e9cdb05047db90ea9b8b14142a78b4e872f0ca41cb47a58ae60ebc0ac45e182be3adc1909106880b1784202478788a200c43d28786995b108c20c8e0c98ef40a471d4c31926e25042818928947f0ebc80349d182be0e8438c42f3855a0bca4d9d157078120c61d48ffe8c2b0df430a46618ac613ec2be465f870a06ba31ac06717a112a625484788b6f0e9c37a45ab8e9e0f0200dc01b1cd916361c08f82878b0e1483c42d786ea00ac30c836304b907c688d866083d715d482a41dd8ada417a05dc4110b19006e05d81dd003640ac72083c5024e04948cb80f5208607ac332808d08e207c42bd8c3083e3068416b90db042d07ae0939197015602dc09280ef03e219a47c881eb0b3a169430441eb83d614bc77585b70bce3c6429541eb87222fdc86981eb0b3618220f8cb190b563b340f8852b8722419484582e6849f0e047c040bb8af61b5c0ee801b07120d041e28127024a03bc05d865f0c6a077400d86650cce28fc277852b178e093c2cc859b0b2a170c2ba86a1017232b42538fc88c6b006c09280f52086049c31a81dc849f171c12786090bce470232fc01b03ba049c05d80c11d560d0432f81248a7f1e445a7424f859e093c1bc853f0b6e013231acec703de34e41278217161608b45d440bb906218d433281dd0682006c09280f5208603a40778127012e1bec4d980bb09de2f1c2ba8c770b6e16742e28027094e3a524d9c01b024e049406b80970df63aac6d2875b0e361c3c7798cd69063006c0ee8341024a03d482191c28c6b07741a0801b024a03d482180e901de049c1e283890c6a19a40468ec7059e2ebc020908706f2034c29a90268c6b2c6476341df81e604920eec01b03ba1994323864b1db6080c74941dd803607748cb857b0dae006c0ee838f0c6a199c51f81df106203bc7ca89b30a5713bc3048bc70b46179c2f285750a5602e409a84e29367077400d88311f2a03047558e410cbf035c37d909d20de275a31ac01b106203d472090431d25077e2e1865e83bb077c332801b03ba0492237c5651d6215f21fdc4d91851077e0ef8e6c83e3166c2d4863483d7168c2d2906483bf006c1c4883101de03a40ef8619005607ac1ef846b08de049c1e48367226a07c487e85c907f6117475d43fb8b5641944d941eb83be199c00d883101ea035c37d82010af6049c72083fb1b8a40ac21d84750aea2f1c0f589d0991b32342128ca09d2b36748d58da5171a1c347798ffd085e108c62d41df83be0e2410083c9235a46ac727c50f09f3141456f41df8cd23bac0ef843b1ea2409c02191b085bf0b8472782de83bf006c775883101d203bc07a80d70df60e241008f95079239041b38395226a26cc5fb814d1d2a077c8cc80270a5613e47a14ff5a0de26127dec38703613e56093801a98e731cc71d4f83870e2872418c125003513e627c883309e220c2424c017001a034a27cc4f90a062122506cb87141931de2ba86091ca6179c63b4f81a1e206c27a1c5650afa41843c788050ffe1f0472a4f3d966e2562796c5670afa1e3c3e0903c9d8703748cd4d9f8736288a3dac39b0f6911ce06e8f428037006c100c57b0a3d006e00d8d9f1cda390489284730cca191c1008ec288e739b4720801b08e5382629e854708f5367e00d8e0918da367c3258e6d06824014761c2e31d853826704801b05c639b41a08f3b1d87222c8584e098cca367e00d857b0dae0d042394c6d8cca11e2623c57509c916462c88ff4985301b42074675802e) (q (ReplayFast.packedGroup 6 0x154c5a781cb0d3d1f4668687908f9f0df43e745bf9c8a1f0471c85bf20351f3e19783bc8f9b0ed47e9475fa32a3c24134846e8d6b15dc292469f870246e2318c01b0db516e6602821f165509b606b826c86d70eac1b545a986823a8a2d1c56517b5145e2b28b78892f0eb473c426d93ea09b222ec0bd04ad0f862b2822487bf144c83743dd870e43aa1b5c3411f6908ae1d48a22804b03d4140401d803a00941ef87d3003a08ac30c836b107600ac24b801d0b52117472f85750a2d08ae01283df07ba3e12112c5130af900761b58855045620fc2d1801d07c2009425480d707be11d42ba80f5044a28944de8801106613ec32b45ad8aca419a2d4c02507be47022cdc00117962f142578bd687c70ddc59a4025804a21541b5c3e310750a1624f8141050a1d02012c36b107e0092115c22b0912123c41543cb87120f2a230c38b1fca456a1b5c3e107ba0dac230845e8a4b03c429244618a9a00960128639109a192c40a83a70a0a11ba1b5c36b0b361ff43af802508c21f2438f88090fb23b64325881488c315940128639207a1b3c1d3864b0ffd0dae11283dd07c2009430c862b0b361ff42af8461012e198c75a88110fb2192c40a8825073a0a841b5459b8b3620ec24782250fb1166e2a980250cc618e41ef83dd10120ea42378cad107512ce225844919750bfe17f84b31c661aac70044b38d4e1ad470342ff9c0a38d43578e3084f70e641df402590b21f442d185a90ca22cb42cd83df07c200942b884b308ee09ec13c8631218a2022012c02509262152012c7d10b4616a432885b90c722cb427783df07c20f7401280f51eaa11dc23085750ae202fc42a85ad07520bfc23785530fb916b63f688050f0a3abc5a142ff875243e423785530fed00963e7903d0f921c7c3e783df07c200942ba847701ae1d6a012c7cd0f9e168c012801d0b5a1a7c3ea81790d2605845c48d2517160bfc36947d18b4616a432883df07c22ccc2b8847701ea1f4442187d88fa320d4415848b0fa1210e242849110852cd600082589667215441f85a30b52194459685b909de18e47968808965f00041bb836504b12cb61ef83e10af2040c23b4b21871a0f22573cd9f1c8e2032382d0eb02821c1256bc1e305d5294e14d91089493072c1de4a258a2e125a3dfc5191b1117860a285e08f4746ec0d74717a27e1c5c25c47718a1601e40cc475f87c20f742af80bf08c11d5e0ab81b48ea717fc6fd465d873a19721e5c34107951c962af904a8def084c6ab46b3882e3182343cc591ab6105c6ae465d86fa454c8aa42a78db60a9a32dc2b506820eac188461f874e11ba2e8c39d0de916fe0ad868d09d116e624b883a8b1f0ebc7e14529875a2df224bc52908320f7424b83df1ad914a61ef8d7b0b46166c30483dd0a5115fe1228cd28a53106c2088e0e8a4b0ed472444b38ab641c2202c5710a950f8e1ef84b3080a0f8c2088ba0880b0f7c2088ba287c7101425983e107c6125c2bf85810a95125e1ef849689670f7c1ee8b9f1af235b45ce841905fe35ba24bc423082235ea202c3df07ba35e42088d8087df050467642ff8b0215fc72f422587be0f842bc8224845f1c443bd84b6844b03cc23b421987120f3a0f3c44f1ae5044625983ee81c70bfc7a940bb80c23d02054cd2f1a9a087c62f4031871a3f7a010c0211a9e08946a44021844208746b040158bfe180457340038af61b4a000c5d303b2005401086430b66000c7a18001164200c460e8bff005a11241f581190cba34b2018c1d9002a008432185d11e763d0c0008071045a301c05483051825008600080151e86008410d822d17b900865ff821317cd000e00180151e8600040ec8bff1806086c2e6864317b9000e00a8f4307be000461286c303b208b41098c3317ce008400185f5203d0006612800103b200c42e38f43182e02ec0718c2b0892470436286c30bc616c44218665185d038e0008f43184a00843338c2e817700040188f4317f23094329865d004230aa018c0011746076401880bb0e4a2ca42e68643162e085458940bb80620f7c6128b210d8a0ddc361836d03b230cc60e8b190b9a2d4432185b117fe112c5f385ed186a09fc1338a4880631c9401883df0d8a1b0c0ec8b27165617b42d885d1165a1a9c3598b2f1db62c8a018c0bb162e02ec58f8449164e195431c8619184a0ddc1b680310cd2294c0f3827f015201a479286871f062cba05dc6550c7218646128b21007602ec07186690a5204420f3c63906ee0db414183e914a609a45ad411180c6195431c837706da04447d4828307d208545f041118c320ddc1b2825d1696113c1248a2481c7195431c8619184a2c845fa86690a5102ee32a8619183a112431c8c25164219a456b403184c6099c1f48b12802b00045d140038d8a4442000cb9f184a2c8436286c303b23e4400185c70bc6079c2d880151f3600c4760837706ca194c332825d01c61124605800116ca1e7460680bb1665038e6018fb70f3a2fa41098b290177046c85f40318d8a2cfa001cb9f00061124225803118662c645a840319f222e7c001844b0a49000e6128b21000600840188c3317fe197456b4031984a000c0108f91173e0ff45908ef90f3a10143df87530eae1d743b98fb91c06125c32d8be880073e44018800316322d4410c84051669000e01886531f222e7c59085bf1866) (ReplayFast.packedGroup 6 0x33522d4c3ab0b51190e0ed8642971f00045e742f987620be22d8d11b0b612e2e73a90c284ef2d5c13b4633872218ca10bc001042d2e262ba9122970b08e460a4a49949215f25c0c0c11f6511761c9845c96472c8c3ad4b7d8ab2093a107cb7d1b7e083c6f24b7d841208846e4410b87020e6c2b383bf021640225bdc38118ed2dce00d82f496e30cec5c14b4b81ba2d12125cb431976092c5a58cae8e2f0e0438b4b6b8eb6447c81e4b658a1a39b25b1c5650d9d2d76283868496b70ef480086be96ab03c413e42459b5e373c1228ccc87df141c1f7472f8ab63c4a106cd2718a6350c1068d3087771cbc1dd4b51870a45825a5c2471961072e0e583c0968b0b4c1e04b43849634cc1228d508497092c1248d28968301940368f54967f0a0c88d80f6819b005c00680cc8dd31ba40e04b3d9ad2357c3568d60966b15cc3264b3387320a2c7324b2d87360a5c809847296570ed43d64b2384d240f258fc16109fa1c6258dc0f31e2d2c4e1da80f1038d2c3e1f3850b1add2c2e1da885495cf12dc09c8bf695ab14143424ac18a3e3622525c78f044928fe27e857c94470e342ae805b144606e2517c5630d0912e634184b8944b13f45a141cb839615f2511c7a510762eda50fc56708e528061c0809d21223ef24fac39d0f9d26f611c80b101f640e248dc78f10b31f0441847a387021e8a385c1990e160ef21f1c6d50b0d09fe7228e3884cf00045ca83e3171e09fc13348558ae61eb400e8158909b0e6c421d107038120fe1c0833d0e2f43c487542538aae052438b425184a2094c1bc483b811600fc00e480b9c921e1e1ae81ba8e47184c2f682c6821f33640878c648d0b153c2be46718ada0ea472287c10eb61b3c06b8639178519362ad8586803b00747254645803a28fa319c01d21a514ae00e852a8c4300746d645dd803a35122e1c01d20c916e600e91168b67007487045b1803a28ba2cdc01d0c9914d600e8632895f00745fe42b7803a0ada1acc01d06b103de00e80f683e300740f8445f803a407a228c01d0c890dde00e907685df007431040b9803a02e2170c01d1dbd0b1e00e85b0804f007401342c3808a3e62111c0371f5500d601a8001172a08845c7411194f6282c30d8a8a806b00d408882c300022fcc5de8223162d0b0e00082c31636087458742c38002087c1148bc082232ea401a800106ca0dcc08885c305c104465da803517520db41b283c90a8e14f408882c70daa1164332847482232ed401a836d06ca0f2408882c284ff1b142e0862e82233d7c5da803504fe0db41b283c90daa199c29a854708be199429e815908ea00041bb8365176a1b5433382591e22199401a854706da0dcc2f3806306320c542548f1b022223845008a0313620b16193912684ff0db41b283c900020ddc361853d0a860b0489c827f058a0b1c79180bb0daa1a143338e9304b20b24177806300ba13b442182ea85df3d0413f42c980723bda163c36d06ca0f2416142c580022fcc5de82c5180d0b0e29e85350b0a1b5a13fc00104fe2f045eb82c716d509fe16182c505922dca088c00102222ef45a2824b180500d601a8b9484cf08845d441d1807a020a088c00103a204445e941d1848e09145aa4035806a2ea411081d083f308b40008221161d07460008b8e80af01845a34035803a2ed400086c506ee151c36183650a6a015c0ed85e91f0216c43058b151e3216cc2e2866504b2117c0fc8635006a07445cf8bad00022e3c1238449143d074629a854708be099c610827f1e3607442278b4a84ff00045e2821f163d099e29a854708be109c1338f3f1651099e2248b0b03a3000478d8a27048e04461248b3c806b00045de8c0518062fd46038c0903a200d4307844907aa176433887750e462eec088842716e202ec58b41f9976a182c3328e0880af2ed4362837706da114402b85e708e2199440540578bce151c29a80571e522c5478c845f03f22fec6018bf5180e112421184af15a907e61bb836d04fe179c30485b300020d9412c85350a8e3ca422f81f900c612a478d82ef0002099c5ea820917d5099e00085b904ce08242cd8bd3178a112452745b997d22f845a084230f0d0bbe0008bcb04122f8a0fcc37706da09fc41f81f905de108c2138b2285df20ec0008bb90b36099c52541f9800216e45ea40579db611642f3800106ee0d947948b151e32182412c85b305de210c5ea8bb917a62f645c08bc517ae099c2ee860f00ae0f540fc48438a6a151c22f837306da0c6c1048bed17d22f8412384490d2a283a177c5350a8e117c1b9836d06362f746018c0917ea2e1422482ef154920fe5f08213163d11462288bb49077082410f8b1288a3114430548358d0628aa342c6c306da0dcc18983110bca3ac22e1c6c30b861a12419c0391d8920ae7fb8a7488b704c422d835d037113460d1855d1dc613440ac45d587360e042a981b10e1e17548474825865e2b9a40ac1410359204600e83b104720ad472c80fd034e0b5c89a802721ae452a024c049175e3e847cb4809803a02bc7f447bd803a02dc3de48059a1e31640c08ce690032b0448d404d803a0134009470180221c023ffc7ff089e112466747ff99a6112c70847fd9a721ff463082131a851ff6116821518a90d461a883bc8fef0cec3f6c2a307811f762b2901c8fb3029c65a439787020e5a3eac33d0fa7))) (q (ReplayFast.packedGroup 6 0x1440f84cd0e4a066c1eb8839100e13fc2648644899b1c942b4819b0f4a056c39f84cd0a9a3a043e388390eca1f5c248895f10ad1d967ea8e5510251cfe1ed83d90ad21e0426647258012211a322c3db07ae0f642b486930f6d002632287d710961c942198bb503360f6c1ec80090eee1d042b686fb100d1c963fd84330e7e1c9481588448e7f19143eb4725886615bc3fd855d0b0e1b445e288568c8b191441c8485108900262ab800909de0f541ed84b702821fa2322c55b086615bc2c386d11072124442b452d89b600b2004c009086700144114009907200241ea8645088610cc36885fd0a5a142442544339b1235e475683f51b2200f42198c668c8b162436886451de21b4441485fd0a5a1cfc414452d87aa0f5c5dd40098b121b4442b4005800a2f0441c40058012001225dc6830975002638a855d1072203c1ce837f109614b43f4833d0e4a04e400487d7017e049c038870a8e4b1c54407837f17ee1c9440d87d7028a0022002c00510891cfe284883c8dfb0ddc7b246ab8876156c0d1857116be040c5e186890c9e30a426f86a7806a152a322cef1108112d627f8bb6845f0e4c37680b10372030c32240058d4e08bc25a80051dc512d625a86a7909614b6284850d0fc112d64258839100e15541ce83d507b60f5c1ec819d0ada1d0439f87e90eca1ddc3e284b5096e2db4353852c86e31a0c6c341b38d4600b20a5c3f507e600340d9400980ea1c2a002c00509de110c1db83d507ae146c40387e9045e0cf4836881d0d2a00b41b88d6d1aba46941a340078ed212da002c56d033a0e7427783d507b60f643f886ab17961d04480852d0e8a1ddc3e28b6d0fc612dc0d484ef0012001c00287e5097e459c34a814b0dfa059a355c6ab0ab215543f946ab8fe215b40ce83db07b21d0448087450eee1f145b684ef07aa0f6c3f187db096a1aac34f47f18ada06741ed83d9102e1fc42ac87410e8a1c823f8cbc10fe1205e2b6819d073a13bc1ea83db07ae0f645738bcb0e82240429687450eca1ddc3e287cf16da206440b84b5096e1a9e353818108692b9e5e5856d10960f641ed819d0e821ddc2ae84ef07aa2b9a5ddcd6f1b063aa46bd47e597761f925e5c55510952f1624188389783212c3f4850b045f1fec425822f0fd12ef62ae83930dda1bc40dc4bbb873a2eda129c68304a508be1ea83db0aae050411790ec977304e40a28bf710352ede1ed83d70d263ffc2b4910c976b155c4254bb18bde1fea5d6c6d122b644ca5d4c6d122b513361ed83d70d261332390c33d0d3d14b60ce83db07b214b439081c0964715742c2483183c608c2264c4c91d021f1c4184b0b80e60ccc0cc44bd871237ca25dc4bb0a4612f2511c2f511750eee1ce823706fe0eea4c8c23906be0aec12c8e6b0082009a4b8cfeb15e1248e72287c1164524061ec83db0e7d132629185210d261322463c329065a0c8c47f421580d21e2a0f3c1e70429054e01f916d02a514d62b9853502b121562bc843b0abe0d6422d836d06ca056400e81b888b7068422d854a898b18ac73d44c1898a130468c483b872606ea408c0f1050120262b88f488f7b346468e84c11a351c8e67386f78dee1c8c463814912451c8e09f814513211bde4b88901028229c20ecc1d917511bc60ec883a8dc70764391464583b22c2a319c1d910a917be0ec8a228b87076440845bd83b21ef22dcc1d9101100760ec801c8b67076432245a583b23a522cec1d90c6514ae0ec852a8b3707642e1453583b216e2259c1d90b6512be0ec859a88bf076429a445183b212ba15bc1d9056d0d660ec835881ef076407b43ed83b2117a1f5c1d908a10dde0ec837685df076417740b983b202e2163c1d9058d009e0ec802683b714bc0ac41d98b4a16740ed81d90c123b1a1e8c57b21290c363c78b5c85bb0e442f742c39d6e391c71b4215896632d2108c0bf0abe15e4079880a841f02fc85441e78966079a0c6c20f1a6d061e19a868a821f1a54016407b8d2600b202bc15b21fd00ce02880890dc500b66ab803318ca00b41168d8e806700cc6a38061005a363c6ab8221010600ec69a404b857604da019c02d1b1e08546ab402d805a351c5da8033009631945db8d770b8e00ec7cf8d7f00f633dc02b83d1010618246cc805d0bc60fb466c830d1b2d015e01680571a8d01ee0168d471f76015e02b8d68806700cc69a85c700f63e746bf407b976e2eb202bc2111aad012e01686f71a8d00ce5dc802d80ae3194019802d177900ce63281191aad00b602b8c651e4234540258bb71aee109c0c3802d19ee00cc2f4807b0de23a1c1f6810e830f015c632802d19ee06340c08d691e42345202bc057030e048c042418780c23cfc5e8410f9e323662016c02d01763192016cbb71aee2ec4038802d084e2f0468a804b177634d47dd82c305ba35a40338d99030e043c2de807b0de23a1c1f584490896365458c8cbc97833c845decd690452355a5ddc21f1aad2ed65da8d3497732ed46a34bb79aae174c69a8bb70442363a5dbcbb70ba634d25dbcbb51e5e351a5dac2091aad2eb62088d768f0f07240e3852f0f0d05f6008800d02f92ea60d280b905ad2e8e1e28e8314492e8689d8462973f0e043a287471c8a1c3c71c8185035d16c61d885b084a30004128482586fa209240ac55710290b0e00082c285e70c841794b9d8716) (q (ReplayFast.packedGroup 6 0x20ec420878f0aea212e28f8b8c9073123c6da45bf8aea159c5c685bf0a62129c2058838908f0d546c4483b872614c4253883b0372030c0ab483190621c544238da5110e2d3c3cc874f11ba0a8c59d48478e2a12244ec48319062211c3b2906d0af60d1c36b8c1f1219211e418906d0af60b041a386d71ad60cbc18f8914906341b438a87650af61b5c1a38637106121161978507149121062b284890afa2ae42838916907b40544e14839804e02c441d476586ae4334259835902e20ddc170876490632a54418848914cd20c678390e4905f00640068156905300e461e4823978e2bd449d481f873a280240ec5090d831a0c360481ba1e611ea157c019081d067e0cf82af077520665e387be8fab144c3ea4817867a0a5c5a542e98186009a005c16705d2002a25cc50d0971201e1ce8553140106560a281948fdb1a0c0a28bde8fd701cc19981968f0f2f1c28c8de0872f44b41cb4721870a06c2311c239100e2a42245c0b31cfd0b0e3698e8885671a5451d42318a5e3cd206ec0dd0e7e0b120f2c64b0cd6188c33640dd9172122c56682a309162b3439089ef0736067449f88b915de213c2cf89a9034203742b682c3155a0ec43c38a2d06fe44243a2874b1c8a1f04393875b1c8640f45b680d701b603640ad815d0c721a3414381f51c1201cc19c823103c6079454386e707220ad41bc868f046a0acc39e4787927e22e42b682c3155a0ec411c833909fe1fb206ec9ef14b6037419e89b28e4324fc45c848b159a2bbc162878705420a5c5168a5b045e1c844d4478791720b1449f8aef09162b343f58573086626a477184ef067a2cec3a487070e260ecc32281590722056c5438195028a2be2245caef103624fc16288b90f0e0eb440c8aef0062122a3c3c9ef14b61e1c76c871b0e1e3fcc4d4809f102d206e57782c5117217bc1d788199352027c5d6848b89162c0a40bc81515f1082e042820a902712dc489480f8d863a92403c3b122d508be2ae822e90070aa436a8d5880671b547894005800a00ca005c00500151dd600287748f3700143cd476b800a1daa373c0050dcd1b7e00286de8e43426c38787470e411fee1c9864485f70eb41c5823905f63d723fccbbf20163a72311c619005617041c58b9d04723bbc24b86230bd23db416386c301c51f6e09f814114f90ae61da81a30c560e3c11c8be51f420ae459780c707d603f459f473f8a363bc2392cfc10dc21ea21b8c3910c890b1658082c511721fe41b8873f0e491d9622090e28e7f2b3449f87db073a159414b87650e7e28b23fcc37111720b1456689a90e4a22e43fc87db8fb6296a3fcc553073a15941c08297178e0f4a1b8c37116011fd631b8d868fcb15943f247f39c8241bc55047f1950a0f144d347efa1a2117a3f5ce8d14b51fa62a78af88fb712248468aee86e324fc3eb8513150e18dc57c851906e11f5e7208713896e2ab2162c2c5160117561938e84858b27bc38988b90baa2b3449f87db145a1f5c11c839b058a2ab41d8916b05463f123edcacd0736159c49f82a10e7f44243a687430e7d1f5e1c089a90e2a1f5a2eac7db1171042e2ea811702151f6e2b289ef159a296c596878707020dfc4d48a2d0ecb41f43eb4713960222e43b289ef0e2622e4392c49316051c4e49f87130fb61c943f1cbc70fc51c4e1d687130472159c4d4855322d6292a3f2c51320cd1c4e4d48a2d20d21c343898e450e4e42cc3ad8aad01ae39043258281150e07d41998073053a20c23f1c5191a991d9649f88b913de159452d8ed91c8a1d923f0d06f13a91f6e5c287d789122bba3dbcb5d15ed1e1e4f78a5b1c562c0a3c0c3410ed331d43c747658f1e1cfe5ae8af88e4b0a7451646f18d2a2752322c55d00b606e401f8535876614d404587ac8b670fb44c844b9828a12e22c7c39d053238f45ed453b867a292227fd16b0e8913260f191751a5100c63688030896f1a8c08742ed8ab20ea45be82ed237d0f6e38d87c516da390c346815b06d50f6627780c4800b12dc00284c90aa60f6c1ec819b0aca3dfc28787e0896f13242b280050aa60f6c1ec819b0a263dfa25ac57901e63caa127c39b049d10ce1cc916487af023c0134005800a13221eac3af0aee19142c741cf8aee0ddc0e7400587aa0012062c53b17e102ce05980c5004d0f56282884a86a703e442a4005896a21440028353099215941ea88070e4a13fa1eac3d50aee0ebc1eb858f02b204e442586f1096e39fc3708b9a86a713242b2800510461fa421988450aa20d4a219c5651096157c5dc843286a70cf41a9443387aa0f6c21943d78aee0f541eb858f075e100c04581590b66010c6b784d91ad91c962a7884a8c8b1bc40ac44ff87b60f640ce85671efd0d5e253816b029a3daa002c0050ff213fc00287f90aca0f6c1ec8357096a1fd400287f90fd641b483787ee89ff153c3f940eb8f0e039607580e5004d12de1ea83db07b2153c00344338a9e10cc25b44cd81d641aa1abc19d1efd0d4e1ed83d90afa0d5c3c783530e810d5e1ed83d914920d5c7bf44b5909612d4264c00510a512d625a854f0c8912ee1d781db1ee510ce3bc8ec88013051425d40058866001400484cd0aae1fec42885ef099113360048851000a13d432284b586ae2eda002c009108e001441784b51005132641c8807096b0ea425a400589922ec4002881e8993) (ReplayFast.packedGroup 6 0x467c24088a701e62c9442847c38aea1f0a59fc57b0a262cee52786570e3216dc31c80d702b61a344184a4f8a2611ba506c3e70011280e1c08e3b03062032475c683028a40ea473c9171d6e2a3a44ac16b02e216f243dc28b11d521068378a8e8dcf40542ee46e3970e2f3450145dd941a25f2262c2911675125e0728a4e83930ddc0ac41178246049c077808281d702e409140e58aee0d5c07580b7015603941bb81c881d715dc1ab849701d60ddc0728116892f0e440a781b4822f39241b488411015020677d86e28037045c00d80811ff104ce11c81328103045c001801b0af602043158b2f098a031c2ba864b092e3d2479d88e70bb9020604081170006370400d867d0af6192c85c8eef0aca222c01a80d70bba15f43c7914310f519f6015867d05ad006e040888b00361b1e2bd8ac0879b410c373401b879a1b1c042801a8d8f020444588470c6e1594769857d112a1e3c3e08b73167e1b1c4428657113209a46aa4b73822e0e2c5cd4b6f911615ec31b8ed31697147c6c34b3f88de40f41d3887694771ae471248958b6e22621e6c0030102045c1c5889503fe0eac1e68921068220ec51d496d844e36aa490c1ff0aea0fa47a5830309d92256040857b1116147c30591b28dcf2c948738b4a8d4318ec30f41098eb22dbc12c4081822e04247fc80808c4b08b410f8dba8b6708e40fe862501c507e60fc8b168103042408b85b322ba020459f45b3821245ba17cc66d0cd611e42e08894821b184c2f1810c857b0eac40740db81b60364373413383f60af402683788213045c49083ad04720e2c2bd8f5d1d1a04242d98e7b165e031c350837902660aec15b82f882670eb42d98b2f04721a841c581328d4316cc73d80c704720eb40d290d903e104ce1bc8db9026516ce31586d28213045c49081090af600d42ee85b2821300ac084867d8c322ce22eecf5d04720e2c77f82fb05f2038c83a8471092d16ce49081170b663aac41641338a3e04ca2d9c0351d1a0eb411c838b0af606844de83790da6192c77781010a3e04cc00d90c70bb90af615e81fd0b6519ee0fd8528826715d44b6867d0cf604cc350840909c90b2e46e89cd13d60cdc0a28683059525c610b82568b231d642c84921967e045c1c5857b010a1b4c5b98b9b21963bd40338105091215d43fe8667124242ac4b849218cce19940f9825b1fb23b9a28bc48f0912263c490851714dd2e6e1d7906d06920f225afc5991ced2d2e59290ad039d2cfe04282e2809705b40254af5891e24aa573c57502b205ac1ac44e989d21294739482d8912123c416906f152d2b768a2825c8c4b1b0c3128b2e82ff05fc6248c590322317a56ac5951ecd2a862838adc825f06940974a8d80e6314a533c551126107fe7459043200a07fc82390ae83f307e4593450391ea140c4794a63a0163a424f4c4d91ea91946877810502ad173612e85cd04ad08f62d386510c4a08f24b6c57512da00d41bc467d8a8619f41bc496d8cfa138c273840b1d2d0afe0b582be822f045c457811714c521461aa8a8c8db3124c5694615871e396a2dfc8db056d045e08b885087a711442048f4884ef0fcc2e78276822f045c3fb43c18a4e2b520bbc7c116c504de1bb8136822f15ec36b81770aa61d1c3878117237d0aa62498afe82ef16fc0bb83c10c2a1e3c1e9857505521b643258be51e923e1c44ac4090c111b6644a896e855315ec85087c10db21b6c5d98e591b3a335c7fa4177878218543cc874f0f1e1f041e985bf05520ae46ce8cd702ed1b6636c89ae878316fc7f342a98af616fc74682a9210905de0bb868d12de0a5c1e0831d20de42dc4c242a985520a5c4b648958f1e391450f89588db3168c4b746158b7e37144d2427b852e09ea29fc5051491108644a8d4887a70f4c2df8d9d13d218544458b4e87a716fc6ce83d30842222c29f43d38db242e42df83d314c7123c55b43d38af61b5c31b8e4f07a60cc46cd86830fa626921e9cd9d12f60e0451a8565073a0a5c1e94a4fa0da0d1c4638d6a93d3123c4f48ab6947705540278cf893d3279408589948d6715ec2448970885739143e0875b212e40f2210c70f10ea22dc89f889e882b108421584150d6510ae6be842b18b910866b68d710842316a4eac5d304b5270e1ae8f92822f045c6ac48db834a442a439c8db0a0e27a236cc57b0a3e16fc0aa857b0db2362467c86f70a06144449c404f809e21cc434813f1139185630a8884847b08f412e46158f321d3c457839b0c2a227a4d9ced31acd218e4318864934f0cf48c842e184ba096c02282e093230e4c0dc47c38f8613b225cc779097124ee0388198918f231c48048fd90ce38b2463c8c711f9244e0ba816d004d23f619e833111f92406463890f066e298a433cf0714d9215e289886690ab0e743c790630f31214e2988fa28b7f16fc428c88b109f15ec36b8ac090970ad418d46258c5a189416348478a9e22da420c533012920c628f80c48c631eec27642e981620ba22dfc8310e2a18c44209199219a159c2bd88470afa1e3c28f85be908f1c5441648418e2a21042a785510ace29dc496837d22ce044c5968745153e3a6c52748418aea159c38a857b107620b42be884b0f1d18c641883a90af61c5442090cd06aa467c37a846f0e32195c346863902b6035c7a6851f0816211c03f863090831c548cf87150af6))))) (q (q (q (ReplayFast.packedGroup 6 0x14e40898aa3091a2a5a29cc3210a26159405d826d0a72123441685530bba1e042be482d8176263a2eec56501762de453745398a2615944cd855316f215f43c08a788a2f254429c85531c8221ba27cc29f23010c8605d893104da3a3419089470176144c46f882d0a9e214a190d199128e159419085130bba15f2190c26d01763aac19086b509f245f441643219d5609b405d8873064213e4720851690e73aac4378113154921be1ef89d286433aac5ce85650642292a429c88702262a7a2eec78f017609b445a85dd13cd214605d8930864315945d68e9b0a7106561908194907b12743a040bb84da3a3405d427f8aca0e7429d40bb817609fc46e4831853e078c6d4427f8ace15442bd827f0f1e393c2be462f876237ca2eec7c11c8a1d6c06b8b6b071a07ec6a982e28b9b21bc050895a890331a429d40bb817612021f0c0f51ef102ee05d855107c111761c980bd1cd6078431740bb817617744d141e1872608e405e85cc830708e422e40bb817607842ee818304da1e643a7878f0f820e743e7883d01ea15d432590251eb6416c220859c83c307842ee85511b4a2d3a165c12f02ad0aae1d881a1072608e405e8e6b0b9a203c1f683eb2111078605d87910e6617740c1826d0aa20784128c565073a21444db41e1876206841c98239017a117473581e10002094472c82ab059502ee2ee80bb13bd1f4e07380ed004d04ce00081328bbb159c2a882250f1e15ec13fc7c116da1a3481e86391c8a390c0ad875b01ae20c2025c7c116da1a3481e86391c8a390c0ad875b01ae2dac1d88c7503f645ac839834d06c2166c02585bd037a147c429418b8702177448b880d0e1a062c13f47698ace1e3c3c887991c8a1c3c3a78eb7152a38e450189848bbb38ec1c08917032220320c1c97d0176060c3b487d30bba2e7a3b4c18312fa02ec3b487d38fa6159443947d38f221c3c4a7833d0fa51da61368183017625f45cf87990e9e1e44387857b0db61da46ac831d14362574406837f054a25824aec95d053e262a50dcb870d3e121c50d4183817625f456d81830af61b6c6d28ac0939f0d2c4e78d6a90e7154443941838af6154436d8b9f069635ac3c78e450eb6415c0c14b9f8ace15441124adb84da02ec2bd90a112fa1b6c5d98e590d1521ce24388730af9034e13680f50aea409409181250882034a2eec7910e1e144c08985dd067a2e7a4bec0bb1769060e3c787911c8a2b6c3878e43030606b419e897c976b09b42bd86d717612e7e2b3855113a215f43c887990e1e1d3c2ee869f23720dfc4ad4947942209b23e9c5130aca15442be87910f321c3c3a7894f073a0ef43e9837f128d284607a864b024a048c82d8b468d170d346b581dd86661a2a05dc0bb04da0eb40ee80031d1102ee13681dd01ea192c7ad8125050202ec7b944978472125c05e89708bc3159c2f04a0981ea192c82041dd973e07744d1c48713e5264e5bc89cc83bb28242b38b9f04da0eb44c981dd0f1e1e447228eb71346121c55849a38f822db43468e451c86056c399836b090e08e44b0897911d6268a504cb9f04da159c1d6855103ba1e3c3c88e450f8245ac3878eb71c862db411c8bcd170e056c3468a0906d6121c5084a09890e28220eec5670aa207742be49938ace15448b5878f090e15f42888992976303d432582f8975b0d048924b9f84da2cec5cec3ad01ea192c8398b3f82460494069c03701a52cee1d6823920a1210e1c680e51735057e0af832d108509365c380a70499229e14491808bc3141c2f04497871a02f422e8ffb080509b61368a55233209b4498851304da125c76189e720da41bc552449784da125c45a485796ba3a0c1ee44f9914e215c43885650afa1e4438784f8954305cc1b544f987ba22ca24bc26d14aa125c136919909f1271e8ba8ec689f31bec27c89e68a73271c5bc895089f324c41d38b3e84db09b4240c489090222c2136caa1092e120437d855109f227941d3892b149e044c2898639153a195c1d580d704da2c8429c89209543120452644f989f215942be87910e1e41bc55089d712b223741e28e4113992a862b2857d0f221c3c2db868d2132265454e892b02b60f141b58a748e3718a474f46b38c3626da2d3c57b1862144455045038a26140a0eec481090e144c49440578f8239142ba81dd1c862db42a080568a1f143c81a4497892e1c6c2d389310a26279c8cc8b4f14aa0cf42d544978b4e2cec2bd86d7092e1acc45a4b7386fe289a3e8c1830fa12cee2d3899d0e361f542d38930931f266c246898e941b142c50649178aa62e7a2d3c443122d02062d3808083cb1b440f24a2f89e228ba004c50d001112f61d584bc80c301840414ab3803603724b8cf5d04720eb416b838b12e11ba61cd86e889a315bc26845c3871e170a520c7d512a1245e240871b122e29042a88513067a27942b3857d0b562932520c9170912120438d857b0dae2acc0798497164a39442408e570aa22902559c55100360e748808a418aca14ea48bc4811255229e00d888c8b571e3c3cc89230b5521461bf853a90830e044ce453b8a2614ea41cc32f06fa292238dc839108229044ec8917156614441d2919f0af62cea1ecc5670f8a1c6c3c88b6d207a390c3ad857d0d1a18e40ad80d707b121062408ab6907320e4428891711522acc288919f01e62c9442048519072) (q (ReplayFast.packedGroup 6 0x447437487490562037c31f863d0dd6059c49589390dfe20742fd879a863f0a2c18f82ad077519de60d901a8bbb03442ee8cbe89ff0e6c1ae837b06c213fc1df46499c861d6c5b6812901be1a54005462381e6048a1cbc695072d184e1a6862f06950cae195890e8bbb1774050809f1181177642d80a710bd175637d88dc8ba325144988483125516c689f89388aa30ba43764165927e059448a453d8a7a25cc0a289968a7b04fc0a08a768397144c19e81ca8a4713f42b283a30d320b0c29186f485ff154c0f040d3a332034a161cb6902c60b0a069c0d30176012c17f8aee832f1f1c7408e5c81a714f406980bb0096065c55f804b1c820aca0cbcabb0a261fca069c0bb14f6012c05d8aef0a2e1e3c3e08b69154a02ec0258aef03c2279c28b87930e0e1e3c3e084fd066e395455f819714aa034c03988b48a7b3aac29e80bb0096154417f89988aa31f5429eceab0a790276451809d141d14f605d853d0aa22afc28b878f0f822da472a8aa5175a29522a8c5170f221c3c4ce8bcd14f514f602580bb15dd001e2258447000d0a1638682850e2101b60798b1b1eb611e473a8bf700da166a29cc64b0b610a163bd819b0509149614c82971179145e2b18a3e89930a644b044bb871e303a246c04b08bb15ec40c43098fb625d40a2899e83171b943b540bb8176012c28983b703150bfe27e86930ba10b9e1be827e85571b6c3df418b8af6062a05dc0bb05550b0e34c9016832f065c0cc42ab89120aaa0cbc1970272056c25d42ab809603742a8856509fa15f40f088851d1a1e3c3e08e55113102ee05d804b0aca0aac161848715622b2c5b4869902c61f1c7408e5d15890b0e15580bb009646342a8848713ba078456542ab855602ec37d82c281a703c406942c380960b0c24382e685f71b7c37c42e78aa22ac41d182e709fa1a6437a42e78aa227b449e89d0858715ec1d582c285570b9c15580bb0df613f42b185510afa1e3c3e08b69231a2a4c2d18e8d146d0b9e05d804b05ce1bec155c04b0aca02ec2a882ab03c2277c2a881e109fa15f43c787c116d2275c2a884fd0afa1e4438781e1090e255c5e68e4113950aae15582e7890e2b2a155c2ab0a2615443f0855113a2121c55542ab8a2615942a8857d0f1e1e4438789ef0f8239147218b6d02b61a341b584870fe1034e1d98e49038e14bc06941b796261f34408836106063b72069c4cd02d216f43c4811d007206da05dc0d31d1a012c05d80d305ce2b342a882aa85cf0b9c0788525162614bc7b98e7d025a16f402f812485cf0eb459084970aa2159417384fd0afa1e3c3c987c10dd615445b481e113ae0c741c68e410d26464c01685f9060a271a173c56505ce1e443998713092e39045168a8711d62be2069c57b0096034c289818b8dae1efa069c0bb00961bec0c585510aca13f42be878f0f82078406942b38d4601ea0c5c5650aa2062c15982e78aa215ec411857c85671c4c3c7838d1c82296c51689ef150e248c264418b8aca15ec41187e30afa1e3c3c98707031602f4201813907562c8418e893b024d062e351802d0566248c37840bb809602ec4c686fb0aa226a40f08958817702ec025818b05f615442b285130afa1e443878b87179a1e4c375878f0f8203c41da81a305fe0c2437186e70d263ffc3c282b5069e18e40d781b10f9a04e404b8361067e464c35e85f90d020b9c3348fcb02410c268a48e8e85ff29a450b906f17ca0e3c11c8e8f1522203c1f542fb8df6062a136cb130a4a14f407883b5034614a474782fb00d61924102418b8176154402585650316144c2be878f0f221c3c5c385130aa209b4155c1e113bd09b64ed8a1720de188a0c5c18b144a1e443878b870aa2078459d89b68317012c2b285511676144c2be87910e1e062a0f0c3a9163d02ee02580bb0d4615440f0851320de01ec37d8a9083c315942a8851320de15f43c787c1155a43e472a89b883172e1c51640bb809602ec2a8818b074e1bec523418b8aca144c2be878f0f823ffc37d8acc8177154402580bb031625544a4850103831a4c2db418b87522c7c4d440bb809615942a880bb044a1e3c3e089ef01a739544e040bb8aa20ea458f851316f21bd438c868d02b62a1c1b58acc809702ec498818b009602ec00d81c0809709b435a80bb0096034a0c1c39b0ba9034e552811313cd012e0c580d30176012c0c181c196e62bb413f4183864215ec36e826d0762068411c8393017a060c0f0845d04ba000484186131cb219dc73c830901c61d5417f404b8316034c19080bb04da15ec1558b73067a09fc8dc888700961d120c5c32101762afa069c0d30176062c7f38870831702ec06981c104da062c7468553003621fc40f89b483830c84069801b017609b44548a15130e154c82e870f0f223a3429c89d883170e042a985670736062c2be8a490fa21c62069ceab01a609b40788b2501760c840e087d5133907061ef8a8e81a70c8405d851707520c84069857b0db6159413680bb1d5614e43c78799091a39143e0874f03822db40ad868d0d163e9418e8abf0d3e267229cc567044912363cc874f0f1e391419080bb0ace239c420833d1019034e24680d28a2f29044ec448d84da42e47558565044a0c84136857b0dae2ecc850868b1cb21da44e7432190a209b4746826d06420eb42bd82c30aca02ec28b83210176) (ReplayFast.packedGroup 6 0x6c60d8857b0dae1174457801b143a0a341e841b1871206c40e083210256233a0e0c3af01ba07040e5886b075e159472a87c71d0212244968579216a132a0e5c3af0fdd070606e83a70aca3ffc3e38e810af205640ad84cb119106c61d780d30fde06c20dfc3af0682435c83541b18af6064416288750a2615942478d9d0afa16dc3c7868d0f822a847eb897e83230e9c14b8d9d0a2d04ae2af8f7307aa06ea036c06d00a604ac0698190825701b4029812b03231bec48f412b80da0e9c2a984b50c72293a036c06d01a6012c2a9812b117221a427881c08257012c0958489125d01b603680dd025713ec2a981c080db014c00d806d198e154c2db906f0d1a28745508a1280db110c11b8387097e154c0cd8565074e393c23785b720de15f4833863d0d1e1e3c3c8873d0e1e06c40d7809902561b9439684391efe128c1ee886a80a7014c03681cb11de034c0c8821112c906461c081cb00a601b447780d3027b0e740c886390969014e03681cb00a604f405d405380da154c029804b01a6241c0bbc4fb038102ee53d80bb121904f6108897a80a70e64029806d039603cc2bc8f2b0c720e042a9819108de2414278890680a715dc1c0806d0396041c0df80f30d123cac31c805314160304044813d1df607dc2314089818218ac2eb8b8080db072c03681770096034c47b88f50ac61a4c04487dc82ef0b744b787d511f501b603681ca81131f1c7409023163501b6036832900da08f41db857b0dae123416e8c69011209bc0bb406d876e15ec36b806d04ca4664069804b127e067c27d85b684cb030431590df08c619bc2f18f2680db0edc2bd86d7090e012c0698271119e14645e380f3231a01b40928ce10f0e3a641328dc6890f0b7424386ef0516258a243cc690732154c0bb828b01e631e431c8cc708dd05de1cc80f318f218e40bb432981a624c4243894484e324c459988ec84df0a2c264423d81820e3c07985791e561a242f6823d018218ac231871b03ef13ac09041d3919e039449c893f231a2c6c48a832902b61ba2044c57901e60e641db843b08f618e40bb819103ed014e2a98399051608dc7f68b7b0e8a1d1c395812b0e1e3c148df8089005e014a0c8c5530aca11bc88e8b63032231ca0bbc3bf02ee1d12029c26f04e2074c029412b833604ac39e41cb8e26072c44c471383961c4c55984fb073a1a4c37a87298a9e2962389c9ff05421bba37fc55312f51be62a78a828de713ec06e45258cc20a5e8a8878e83971bcc14b86f91566158c43580d320fa211c29281ca8df30a5c1db889105160f42379c297073221d443586f1907e22da14bc2970ddf0edc1e846e996d21e0c37946e78a9e24e20a8c0c10c562e845c0411f823e0542371cc8d0963108c216842f191d0bee6c28c63031e33c20c4cced19c6062462442a589622c6a070c0e1054a0a4452e40e1948a0a54567405380a60bec07046df8dde2072324c7290e1900963258024899b416c1dd424d870e09320e3c3b3099a071c3248122823b3c2c7c6811c8d830cfc3a9460586820ad463586050eaa17942d4469f8a1a1b02324c1690b7117ee3418149227e1cd481d45dd9b9a31446d145d5865a2d9209ec0f30af23cac0408688801704f400541cf8882073a2e8c55916a114b63498fe31ca913fe3518aa9005902e605c811c8477182c6a741d78476403a0eac1d503ae1cf2178cb1b01e62d047ad8e6f1ea903ae58d80f303be017c075428f8aba15cc3b18b1b01e646341ae880b037202dc055812d06ee336c0ef41f783ee21ec48e41f785320a3c47241c98aee0722075c16b01d5026e2e8894301360bc40f281f712610d4610a847a8653245434c893e864b1b448ae41f787161b448ad83690756429c47d8939122a07dc084892b07ce34f2178c09b1286174449886d105e23fcc2ee42f18baa3fcc1d4856d0da23c4c06f863905e2035c85e81c285e3048c59f81251092003c041419f8d2624fa06fc66b0cda2814775409b9286174406f809b033e247a140c56d033a20f45c6419fa17223740cf864b047221ac1408915076245ac3a287f6850315b41cd869506522cdc80d80d70f8e1f2c140873b0e9e07d41a882f0833f42e411c8fcd20a20ec446e88cf072e245204dc931123e067c4a1809b01bd0ac6192891481373f3404d88fb119e23741c0829106763524726834b20da24fa04dc8fb0fce233c19d809a814b0e74386870f1246423a04dc559073a2df4052809b0d3e1e8c3a28e450f82395432440df9286174406f89310562247a176c361047e3eba158c8ed056213fc176839d1cca233a27fc39d056214b47ff80dd05da0e7429691090e8a391474688dd0ade157427f875b207a035c31c881a8a5b1f2c3a7910905db0a8443542b19262247c47682b11faa0e7446788dd170e029c5c182ed0e1a0c7463a891487770e445fb814d0b7a06ea158c64b01ea0a040918479024a01bc05b808281bf037c498819f90d6121449541678e8a3fb206fc94301be247c47688fb12620a2c1cc8fed1cca1d14467918d16361f0477189151caa1a54296893e81bf250c49880df123e23b447d88dd121a0e6c1bf828b0ada0efc7328745119e1f042ae83911caa1b3c5fb805b127e18e40a7814d0156416c01340df8582247c47688fb0fce2374787828b033a0cc432e856d22ce0eec18f819f168a))) (q (ReplayFast.packedGroup 6 0x11762b18b5d0a9e1a0c7a29052865305dc5d1834f065240ac87c86fb12b10ca625f857b0dae11720dbd0f913bd05de0bb834f094640ac19484fb0a4a198483783a90f1e245446e87c1229206da0bbc34f094640ac194817711f5128e001890d0cba247a240c211069d07c646781f112710d3e240804b069d1206240832181a60c84036448d86fa163a240c0d311ba012c069918d015d11ce2bd918d0db60d1c4638693221d11a67568d90887b0ec4820409d820e02721f5c3370d3d0f061c48604858715a4161437f8ad2132a0a8c15120610cae7278926813303bc04c432194ce026a0ebc2c1064102b605681d685b315d4318426786ca099a12bc2571db90b3e1c282ce83ab36742b381d513490b3e2a7814904c90ac64a585ad10f10a362e6898084e709cc4fb8249198509ce6db857f1bbd095e1b0825684cb159c2f6857c84af03d47ee42538d060cd430086df207504a62a7839b0ace04a2128c6110c821cc43d5421790b21d120ead05d20ce1c3c1ec86f282530cc429f40a38f1e391472187910e1e154c1c384c91f7a028c0948e45033a00161d481d5000907ee846805283e344fc38787910a0a0f0412941658d2a1afa073c553074a1492002ce43000a1d6a04fc6d71bf1027604f809c8007000c16083210af6039c5d686d7175a42846fa40e781fa000c160832101ce123411c838f1fe2012c028816511b9039e073857b0dba01441a58d6b033f0ac419540e780060b0419080fd00a20e3c11c861f1fe2039a07ec00300360b04190857b01fa42840cf8e590af614645e38ba4833f000c2758ab281fb000c55982c106422eb4275405181a6000c1c782c1064208e42bd80511fe218ac559801b0c2a39ac71f8b2f01fa1b5c0cf40fd97ca08e41d69125175a03f410b82d9059e1a8c0f885450cfe0faa028c003071e0b0419082390af61b4c7fc8051156642840cfc4eb176618ba028c51300a215ec16083210006034c3698ff9071e08e406082d704ae0004317819f0c26147c19c8df8833f46bc1aa89d1152901462bd82c10642123400180d30da63fe41c7823900a22acc8508bb30c5e128a028c2c1064212340018ff9071e08e406082d704ae000431789ce8007000c069848d00962f1c028400b80960a3444385248007393c001848d0016014637388dd0752067c37a400b897e000c373848d05820c8446e85670afa1e3c72287c11c861d6c5b6815b01ae1a34128891f001611a45e4859b03f61b9c837891480171b9c2b3857d0f1e3914721875b00a20ea43c8870f18d2292442a831d18ea002a128c003091a237437382c10642159c2be878f0f8239141d6916b16d609d41398f8a8017231448887df0016238a001c51304a2044c00182c10642099421e8dbd08d204e40a6837f0a9e14e4342437f8ace0cf4426815b1b7a044c1d486570dea14ec06b868d06fe2f2401381fb142510f61288d9d0752159c240426584a210f413291af08d205346de83a905820c8438c86570dea056c06b868d1792009c54a81fb876207ec425426584a2159c21e826484a31234137843d091a09444ef443d887a11cc72082c106421a142a785070c491a160898aa68c4b159c1d6857d0f1e39143e0916b21f21d6c5b583d101ae09d47c544739c8210f42898472887b123472089d704de0f7a073c04b015f13ac40940039c9e000c3634095847e039c21e80af0129187e1608321075a0e2400183ce8b7f15d421d85be8bdb44f43c845e3883a386a2ebc229045a35822dbc5b70c4a31c22dbcde512da321228bc03b18dd13ae25f82b289930e1c2a981ae891b0b0474683208653154c4674321891a0c84095805311ba12fc2bd8519178e13241948d4c899328bc49c448d864204ac029848c8947148c4eb448da1f212261378176890f1c7c3e48e5487ab42ec562434f81a624fa190c321069e1f5a1e8d02b01b90d3e1a783d100960c848158e4f009636742ba856707a911ce2b38d9d0afa1e4438789d1154e284c1ee898488bf10ec2ba8f4905ee102421cc2ef1ea10f46025812b0ace15d41e8884711160f56162857c87a3159c2398e450f1e393c3428353891e2b7a1a7c32100a60d3c025902b052e23741ef8e4113ad0d3e02988dd00a604ac025851300360e2444289b70aca419c4ac81a104de0f7c2db861f13ae1a3431c83ab056a16a47c580351d4d0ca6491878e841f157c10780bf14c50c86727884e858b10ac3c742978aa6153c4a9428d81a62362138c54f15fd09be2a789ea84cb287448f8ac710ae263211ec3a50ebd06462a786a0813315d4822406d92361982017c55300d9002e1c38fbd013206bc017800a825728d402981910255072e79691030cad06fe06b8f8a832323ec4e081131c8228f2095c503109d01b62a7896680a701b437d805280db01b40298a350256034c47d412b8af604ac16288fb0a4628f40c8896f0aa628942928791069e1c3c8758a58832306fc22f412b8712006c095889912de23ec3f289fe80a701b40298a4680db064437d806d00a629b20c8c06d039608f45598191121908f611e81f710c108f60fb87150912240a0fbc71501a5072e03681cb113e2434289856503a725ec8338a0a839701b4486805300da29b406981b18af20e343a8835321e901b6029806d03621bec0e980d305ba26320d8c06d00a606c20e0c32d21d1) (q (ReplayFast.packedGroup 6 0x2094017c02f01b9036602b856700a60cbc1be911d0c72034c1cd81bf233902a60298057076e01442bd86db0d15015e005805700a6034c01780d90016015c1c6805309f6037427e80d3170a157c028857b0a323dcc41481bd015100be0d0802e80af014c289800b1d1a015c4f984930251015e09480d900a6034c09583d10aca014c02b878f16ba0aa202bc57500a6034c21d855f00ae00d420588db091504ae11581610e3a1c1c3f5412981b204a427d888a8253002c74680d909f6211c02980d30abe068421d803501b213ec09483d10aea152c24e85650afa1e443bc87ed116d04a622e90f91101039e0fb805281b3014c2b28ac70a0e05145ae87930e0e036458588ae81b3002c02980d301b205dc2658acc81b31b6409480e700a6002c09581330aca002c45088ab0a0e03645ae412b825211cc4ef412981ce014c028800b025604a2099c6b5159904ae2bd86db06aa04ac35a84c8825745f445c412993be014c02880d306aa15ec36d83a9099246bc0e540e780a613f425f857b055503663c9870722d20652017c64b005d014e57a805281673a34005406d872606844de864b04720ec44078e7903fa04cc1f6825880a721ac001890d09f61594373891f06fa0e74198850f149100be2ba8f8b020202ca005c00b00a600bc2b28b7901b201b44b740d9801600bc06981b100da014c39482e7148d01b6017851301b200bc00580d303623674036856500a615f43c8870f078a123c4ca40d9805e03642b2800b00a6367411287910f321c3c3a783c513ea263206cc02f0aca03645ae835300d903662b283a70f1e1f043678639001600bc069857900da041c0d180d91e5603fc05980e701b902ce7a4855f087600d446d84090a9602cc252843881cf0e9c017800b00a61e643a789f5235e149206cc78f0f82002c029802f0f321d3c4fa85a315a501b601780d30aca002c029806d03621bec8d48875078a1c3c3c8888b0af901b601780d3074e1594005805301b201b425a863916c61f143e487cb0e1e1d0c3a783c516ba27d44c4406d805e0e9c2b2800b00da014a06cc02f01a60e9c2b2800b00a60844036c88b115e211c41c402f805e002c0f88052809716c4467402f95ea002c240886a801700bc025812b11a215940058b791291002e017804b0aca002c468812b09f626ec4fa874d0e862d744df404b809600bc0eb806d12b227342b283c50e1e1e445ae89ea80db012c017800b03ae273427d83a70aca09bc4ef80d913d5012e46e802f80da04ac2b3804b16f2002c036804b0e520ea40178567069e039c4b389690a0e072a073c12b09f6291c06c8a58805f04ac58f88250a9e00bc27d8a42809701b4005804b118604ac47a8503059d012e47a812b09f6012c478406d801601b40b380e703ae04a40bb834f0ace064454382c5150506462a98385078a04fc132870f07b22f1a094c17703a9039e2a981d701ce07540c883d90e1e2f345418129151507562a9893f127224348b183d88323154c184819114fa04a454241918aa60e141e282650e1a141c3e0903f15ed059e036800b02ce0d3c0bb88cf0ace269416289a882cf01b446789a51b3a04a44d740d986fa2112036c567074a002c03681d701b2059c0c8834f20fa15d421587451fda27d45054191801605dc1a781d720fa3c3c57c87e9108a2a1a0b3c06d01b205dc1a7893f20fa15d4476842b02cd03660bb84fb01b22b342b3834f0aea2b1c215830c80db13ec2b381d700da06440ea823d04a22a2c0eb85a30f921d0c5ae8a8284a30e942b3834f06fa0cbc88e9103233908f611e8a7d150a153c094423d8ace0df4197858f0b561eda0eac567128a1234486419189f603645698ac7235e04a628386a081b313ec48f406d80da03640f0882502c2153c849863b1501036606c837d121903662b3858f126e153c278823c80db12fc2bd880100da07848c5854f0e3e1f241ea406d923a064448c404b86fa04a2005c00b00962702005c1d70016012c2b2895913262372005c04b001601b406e8da5009609bc2af8251074e068423786390a7d01b6025848880170e9c005404b81b201b4190804b04e207544fd4271875209c4559404b890e03742a2804a890f04ac296896e864301b406c8d9d1c9e3b0a06cc25100da0c842438a590886194c06c80dd0a8b159c47d82c596ba15d4162448784a201b41d483210abe06842b38a1f0e3e1f243678639090e037429fc43b0aea00d48bd845e890f121c50f432180960c8406e406d80da0ea429f88b90752211c44581ca8a7f211c58f886a80db211c025806d01b909c6017852484a309444f984930aca0944441887717b61f243a1885d16ba2202128c2710a7e298206cc3a90ace06742a784f1093e1bd432b846f1efe1a5c06c82508a7f124c29f42718a7e38ac138853f1d8638ac2d3453f9132211c45e888b0d4114ee1c982e91cd514e644f810b12f514b627882ce8a0b399c01644fba0560d3a07ec0fd10c106f67858d17037913ae33a90be851b1c3c390409d813a0a32265c0f5171111ce54a8ac70bc2247a17fc2c10df60bfa194c0f1038d0bfe0bb84bf08e505de0bb8329099601441a782ff205613ac87c89c489d705dc19484cb00a20e74292854f21f2272217fc1770652132c02889cd05fe25ea265c34f065207ea264c6370a3223f2251c3370a59) (ReplayFast.packedGroup 6 0x18fc31e868f0c3a062a069c007159a247c5088a47158e2adc004898d0282022455f83e701a61c344918d4b0dc23392069cab7158e022455f83e7001226342ab891f02822f340d68a6d012e09dc069812719d200347a041618ade2c6c07989e90b0d034e0018ad1000e2b3455b8009131a1fe40cc40618ae60bc41f14007897e01840b081b7159a2b1c069800682c3056c0db8acd1636277c0b0891e800f000c55b8009131a2b442b881b72022161455f81d305e20f9c68f8b410006247c0a089df15a215c45668efd02f22ddc5ba8135000e11f455f41c3867e1dc20cccabf07ea070c55b8ac707ce06643ec8a1c83872adc2418ad283332afc1fa800315a206dc55b8ac707ce06a448f814103860b5c27780eb015a277c0cc8581006a33a40f3812301aa0b6c0ea82d88387055443386371a05066648f84ef156e07c42b683a902be2a544898079067e18040cc87030e1239143b381c3086a035c1fe87c283e31c6c48f84ef03aa394c33741d58ada0ea40af8a950d361a741f641cb8dc2011c3fc41b780062adc568856f158e161428481d30395001e0a0855709ee127c2b5819d050a001c40a4061959a13bc563891f093e0b0c54a918d036d00260018ad10aba2b1c0fb8abf00c2291c7e68a1d03e20fd41f3848315a63af4817851b006a13bc0ea89df034200241dd840b01de31b430082891bad002648f856d074a2b1c433863714da376419b8009028a40cc3bb8d030d1a1f040ab8ef7207a129c13482d919b907de0f8820e80c307c455f848315a603d40128061024907c60018ad103e2053c0b341f1958e247c53688670c6e05140018ad10aba33d455b8047007200fc0f88c9307ce3a4455f41f1884e35d20eac00315a23b8c0ea8acd158e127c0f884ef00062b440fb8535152a075456682c3123d07de2b9855d10161ea402d80f906ba18ca0f8c00303aa2b345688e8d148e3b8c277855d001e00342ce8a6d10ce128c48f41e18a363b8a0eac00315a215cc2ae81a103aa3bc421d803509a2075e22d81eb06ba1d441ac41d580062afc5688ab7051e121445741d380062b442ad87590aba263455f83f51f823ab45ab803d04b628740538cd1086231120e5c003123e2b1c568856f20222c3c55f41bf8d861b1416341bd87020ee4876409d820e02720cac063081d06461228247049233020bbc46b1f7d059e2ae8bf682a3000c4d6414780062a2205dc597157e2b1c05d8ab707ce35ca09ec13d14761ae46fe86b11c5d04f634086a90d72389c35b8dfe8277361c6c686ad005904ce0018a3082571b8c2588431084e383a094cc7b022a3312085cc7b084e372a07ec66715b903de00188ba81cf000c31b80230dae366a06cc6d5205d034e55b84f3158d02ee5698a1d0c362afa05ac00309fd02ce34983a9206502be1ce86768153000c51140a380062bf202bc00305e9014e0018ac280a3000c53f404b9eca05641ae8f34805f0c8c135401b80060a9a005c00315a1001607a8ed10132278a001c003001600bc37d801b005e015c005834f000a29b41c0813c805f00144e6801b000a00bc283851114e100be01780570aa60ea4028800a805f015c2a9801b03c20014543401b800a2432005c565001600140178b6f121a144c0e9400b805e0014025801b00161bfc559890d01760784291862b139a299459780528097015c00d80050096028c05480d3015e042c40381fb136102be0028a6c815323fc40388e08147015c00280fd0faa226a02bc02f000a25ea025c01b000a00bc0058a6d0a7242e44e6401b800a006c025889d09262a02025c0050a0e015a00dc04b000a00bc05480a3016605542bd82b1139226c41f7801b0a31028e054802f02aa012c2a985650afa00140f08ab30146419c503820107dd028e002800b04c6028c44440a9800a015e485849301f9012e002802f10da124c4bc4005800a144c01781f0800b015c2a985650afa1e44387913f078a1e3c1c2819b000a02a4025800b015e0e8c156846f0e7a18e411a87cd11ad02be46986b5015d015e02580a9000a00bc00580e7016a015c35a829680af12dc02b40b5801600bc1ef8057929a1ad41598982800b02a4025802f1b3a041c00280b5005e27440f08057130502d608380b5000b159c0ce800b04c6154c1c282650afa051c09d878f0f22001414640a98096002c13181070aca02a40cd8553070a15f43c787910e1e1c8489f865f028e04ec00283c511ae0bfc35a8932800b391400240a9809602a406c40e7805e002c45f82ff0d6a232a06cc34f00160ca40178958815300bc02580a91352367402b40b5805e233a054c02f21f2233a02bc3a900a3072c1a7404b805e36742b2857d0f221c3c02883c50095014601780511349014e0d183b104720e2c73d8379018e02d415d80f70cf6009a028c02f1b3a15942be87930e0e1e44387804b10ea0514585402f8152014c01784fb00ae014437c80e71e2209fa054c02f09f6015c029805114d900be059805300ae01444e680a900a6034c00590f9005d02fe21d8e60815302a402b805300a2124c54540a980ae014c028889e80af02a402980d300164234029856500ae27d43a6874316ba27ac005805301a602a45c2856700ae0cbc1be880d0e9a1d0c5ae839b233a035c4128051025202fc09080d91452054456b412980ae014c00580d30152)))) (q (q (ReplayFast.packedGroup 6 0x42e36a80c907120e2c1e3859702d6066408588bc82d7055437b8ce719e633c432a8a7282072b6430d8a20817304fc4b140419f8e05c40b58173008202b4404809b0aee11e4775843f01e6040c1ac8241031602e404283cd0386074c20a85d30415074e1e48ecb0841070e1a5834904ee070a085c483116902e6404847901e603e405c810304820d641b7809b010a182c5d486670696042c0e981ff83ba066c0f4c07318b1074e89a81e904bd042e0a982e08083470405688090aee1d8c3d6815901f22b9c05c8041021604240e1c0ad064a41b4746809b173602140ff860b03d2105454688b082173bac05688090ec61eb42bb815901f202e4020895f02162bcc56c8809092222d2085c0ad10121d8c3d6857702b203e405c804112be042c45e84831161062e78980ac821702b43b187ad0aee056407c80b912be165c0688ae70316079a05cc55d177a3eba020c0ad0f5a15dc0ac8ae70ec641b474681a306f2202404d84bf03863bac7768f1309b61b5432980b900823b2c0168d651aba356c2ec83ff0ec21dcc0e9844b089232cc6b180d1001209543338f0c81730fcc7d885990171010636a809b0492010401d84150cce432c12e810a84931b54042809b082a199c12c80d12196042e4d385af0215070e836834a837b3bac78941b7890a01d429e8cff1896104401e8cfc833718dc0aa804f1da634020ccc48509222bca04ec33d065a027445040b982e60afa056c0b9019202b4073418b807a432a0c4c62707a60bba05cc0b902a105862868683066e0e8c34a81c120661ecc29084b8817302e405681fb229a051a05cc0b9015a07ec0a3838501460cdc286816080a30504028416182321c1205cc0ad01ee058407986fb164a02e40c58251047a07ec0a3818902a2066c0cc85d104990666265808904c60c7c099418b81ee1bec1ce80b8831303cc58d8895024502b605480ad015205840de818904ca026c265820e831302a437d828f037a02a437d810701720e7407281610386062c8468189036d062e0cc87170315070e054816104a206f405480f3164a1bec08380b9073a039450481b704d22dc40e141bd8152039437d8107017203cc592839d02a208f40fd8133064e0a2c0de80a28173001c12440ad815a03cc3b18b1b06d205ac0b88377218e02e20b0ce8d0df6194c0b0908485b7348c65581811a150b6616b841b19410b5e167842d0832326a167c431085e178a163c6551b150b161a681dd10090b0e2608dee855b344c1568c628567102c28d42b18c2e05ba156c18119e108d66f4844b1999063e0318e6e83131c5c11a4015802a38a20c2c189030a06040c78d10830b317c0c28c4c855714cc7bb42998a663da2118c2dd0135055e2538156828b14340a28683065e0e6c1be91670e8e1d2438587330dd60b3411383ea82c3002c14c826280c304ec37d86530daa05840304219843246220edcb5713a905860b0858881b3194c06c41978ad2065c80d41c98da21932040c43b0ae202020d8cfbf095502063cb808108f503b62ad902680cf1acc4f3404d834a0d8c0d183ad00ce1f4c076824300260f2401f85b9013605bc39c8341060601320b7cb67161206045bf406782d2019c02e8b091726084c5c8404d962205bc006804c82fb1b447ef4169802601341ba8363005618640b4416f962207cc4fc4169967209643d340c98bde05a407b8843019105a6064838d173617bc02b40c98df605a48c18e75019205f41c681b10af22e2c0e481b481930e341d7816902de1bec2f780c901ed05f60b486fb075e0e340be87511ee208c40ac41bb89ea08da0b7c1bb03b614bc8674169875e3e240b4816f0f2a05a40b7848b013617bc155840305d23c6c28c817f06820aa2155c16f02d2122c04d85ef01f2166c15441db836a06ec75081da83930ebc87a801d02b1032606480b1075e030c0e4809b00ae0aa628c846700461fd2153c28f03f50a5e05480e6851f0cf419b8211051e015c124428f867a001a146c5c50b9619ba142c6dd050909f611c80f50a5209f41d88344850b182c00a8d9084ff00d446d4271828233e2001c0031341038600180e08137000c04d401580060052011c003004509be001917884d7000c4744269800627f2132c00311f1098e0018a5e84a3000c582424d80062bc2124c00311590916001849a847b000c5574237800624d211ac00314ad08ae0018b00844b000c55e422180062422108c00314d5083e00189408403000c46641fb8006250a0fbc003143107c6001897683ab000c24c41d3800612520e1c00314a106de001896a835b000c5224199800626aa0c5c00315f5057600189f08277000c57440eb8a0a04ea069c00d00321d5a05dc0bb0442089c58b40bb964e087c5ff408b99de106c67540098116046c8af400780062b4455b800915a61b5400389df166a120c55f400780062b4456380071f9a263448f8141156e02ec38181c281770024569891f02262a542b680070f823a6c5ed8a46800f000c55b8ad1000e2b340048ad30bfa1b542b7864d08d202ea004c007159a247c5638ab70012263406989df20da2c6c0758a9502b616342ea40d380062b440038acd156e00244c6819b123e2b1c410856d0752044c5088a4701a628742c683dd046e1c3438883c306b639143e0867112461dec72186cf0d9a2afc1268a0d02ba) (q (ReplayFast.packedGroup 6 0x10ec0eb81e0821710ec26881e081ff0cec54e80351cb206844ca80ff0f6a1d1407f8e9b153903fe54e80351cb206844ca82390976235419c871713c103f609c8fdb0ded014619c83330421000e00182010442052411b4003800601440f840f38ca60edc40140f18ba60b7a05cc5690d260cf405740b58c72133204ec10f1539021e28688b280cf06cc3498a988017002c0fd4021815a02d2005c0670042057411e800b015a08ac0b18699032e028a033c021047a057437d80a9028e0bcc056822a8043044c11e400585ae0b3c16c8c98800300040028067004239043d78637010e0cd46b34005800a3904182827d0002019c04e80211faa001434680b912c60e1451980fd136e042c09f854d01fd02e601083831c82000403380b9000a02747ea868d03c603f407880f30da234da079caf3135e03cc4f9410b9fde000207ec001013625142ad8fee80cf03c472080010042019c7ae80050d1a3f542ff8335021626dc5b687c70dd620d407e410b853e078c2ee40f3827e156407f4067813a026c01080011faa001434685ff00ce25645b687c70dd60fac4d2406781360014182865300420eb43468e41070a04fc0338b6d01fe1f1459b90c50ab21c3c06b8597144e06ac08e8b4280cf17fc32980011faa39040858597136e03cc033829f18a2378a085c005060a390413e40ff96da44f43e240fd8bfe0cd435d40f18002001407a85711da23bc418c8688813b0274815809b000206a4720810a813b00047ed8139075a2c8418e8497006200847ea80050d1a28cc4f9838303c62db43e28733059a021e3418afe804339040438a8b004225ec81584970b2e044450585ff053e182c6f1408780420004720803112f50086720802100023f544e640219c822434002868d1c82021c5b687c1070e0082043ce41010e08e45054087800a02741828086813b00047208f5d0f5e282c545829f0bfe08ea010c70d21d62a0a000ce41028e0eb40008361071604cc01084f920a20942043c3ad20310086000838b1c82051c0028c511a2e3e343fe830f060a07ec1998804800300840a88e41028e00141d683c9079e07ec182830705fa04fc589815d010e000404e87fd03de3afc7c6409d98a2171c11c80fd1e65021e1d683cf028e0e143468ec70bca2c548a38133168619240d540219c82051c00283ad20560e34590849722ea0c14012813304a2165c1378830800b39040028147010e0944010815120560e3424b91750b2e09bc41881328043001404380211c8203c4099838b0472027407f40f1828e17ec0514087800a00840fd8e41028e0c7404380f102a2057409f83a9230e047a043c005010d047e508822a800b3904002811f026a26bc54584971fb628cc09c8aff04a62baa09ac3ad209e05f208fce41000a047c0168135026e1a4c5814137875a2ea43498a2d0bf62be209ac693150d047e0d4856f0c6e055408f89450392026a08fc11f15162a0c3688270823f04fc67a868319f21b4457f40f38ca6165c4e680f3136d03fe0ec827d047216cc071c26701c50016720800501fe042e2ff86530c1618dc085897b14ea01e481584971fb6165c088882f1e82329a085c5ff02161a0c6c6410b934a0e3424b91751b4e28aa07fc1a90bfe194c3058e4102aa33bc09f8141150503c607880ff04da071c11f8b3e81ff0ec40788f7106062d52002c005013503ce0338830800b03d400287971da2063c5e140b983da3c2c01d8126812b1c0404140879c8240ac04d8a110551008612b8021010d022e0c891188043022c04e83b11642390476e835f06c60d941c58313062a09e408e80f3012a03fc08f80210216051c1998d2b19ce078c05c410b844209ac27c820e804304743328125024600dc489802105d503fe09185b9026a03e62ad843b080903ce1d88edd06be0c4c13c838b01e60ec45908571024a048c59f8037011e164c23b40f3a1ba3b741c58e4107620d7c1898279023a19940108d311ede34aa04ec3b10ef9022e13a826080ff041c14b40598bce4162020cead1e0500e623c807f00820ecc1d7839506d20d741b380ad1012026c2bb80f3038a00e423a854109da016476580850696201202cc8091dd606e4079809b00b2202404d8eeb03722b245af83f3090a027420a808b0a2e14f204ecb5f1ca5016640489a7116a22bc43a883f170617445be888f113a025c2dd4039815a010403f803f008e00e40e280f3001a0ebc1da8577097e11d42a084ed040e016203fc04106ce03e403f809c81f302b42bb847f08821bf203fc04107660ebc1da857701e603fc0e28359094e01fc276820701f20d5c1a388c71a7631641098d4881f315dc02081c506b2129c27680ad01fe0ed410388090dc203cc03f83af097e3b8402cc059101206f436a80f90216105207cc0f90217199c86581e7116903e607c8d3f1afa086c62e40f988021d843b9865321960912020c04115ce01042bb81cf08fd027607c813706b1010602080ad101215dc746906d0ec605647758f131dda136c08586d1013a0e443928637068e231c6b38d5d1ab61044415409d89de056c1bd809b02d60e3c04e89a7116a21d473688ab112e2ccc447409d871e13bc0ad837b013600b41a580d11f6202748268ecb073a0ef46598749022a435204ec0d122e2027465b8411196905ae04d8155068e231c39181b70335) (ReplayFast.packedGroup 6 0x5c020cee509c5005e6f08409002e209c0908ca501c211c40c880411c25005e01e85171c263c640c78e28801f003c00b80ab01d2020c09040c1825606b414481f6803702941ce801b02a204cc0ae80c10aea07641318fed16661d14215824c83b303040548381076203d414d8b71077e09343a28f8b1c8a1f048b5827516d503061c0822b0536085c1df401b80fe006a052d18d015101fe8c682968037054400d80a502ba01fc07b80c10246035c0a381fb0ada0cbc0ec40a582ba05441c080a901823d5c13181fb014a43ac051401b83c205741ce815104c60ec411c801b01ee4144142401b8702006c151864b1d1e45641df41e182ba05441c0824d0ab210cc2b680a501ee46fc04b81fb0246035c19c81d883b70a4413141d985a61ed2001c63700060554682410f80d2043a0ebc1fb0e7e026a0e9c1a522ed073e11c83b11cb20b2a0e4c2a3053a28720e3ce8d038b0a8c1498a46823302bc0e2834b023231620e2c107010905ae62e816b18b5070e0168b3d0d621abc6c141c1820e432c87b82e28243310409080f6837f062c09a8c7c836f35c409a8d8283671ef40d98ded098e37da0d9c4c3058506ae19580230c6e2d2a0adc15d04c60e64529833b0e8a1d2c04d8e450f821c9c3ad903d00f2056c61141a99b423f44786419f93863a3a0cec18f02be35ba017c429005d01de03b802e8337121401741998a2a00ba0cbc491005d0646213802e831f1094017418b885e00ba0c4c41f005d060e20e802e82fb106c0174173883200ba0b8c417005d05ae209802e82c710440174161886200ba0afc42d005d056e300802e82af17f401740d38726034a0a4c23905d9050e2ba8188827f10947b0413b9f82076a09cc007115d04de0df8620826b108c017412b85360a4413441298a1600ba08fc065088901d603a802e823b04a408c8c42821f179c081c177081d03fe19e88a881fb00bc0ee834d010a1a1a04ac05f012903ce0578e5903b9036e343802e81b304ac01740c5890600ba05cd18d054a077a05ac693117102ce195851f0c6e055401180031a0902be19f819e813b269c431407980f200ba002c005005d023611a84491995019e20a802e80c30f9c01740398ad602ca017c02f011a04ec0338061007226544958adf07ba20545108097064a25c45758a4d0bfe182c14a8d4e811b02bc09d406780c200e44ca8067227e2b7a033ca75125627940308039132a044c54e83ab068239c456f83dd14410186030892b016a1c3c53a808d13c9018609d8061013a1622030c13b12561e940ad87110e0e00e44ca806120da2a741968adf028244aa030c70d0efe04ec36880610f4a056c033409d82761e9428d906d09b6027205ac13b058202be01c80fd02aa18dc4158cf480cf0dfc56f406181ba0184571403980ce00bc09d8039006a3bc428d80a18ade0eac1c687511fb6157c0d0843b01f2236c0f5815709160d0486b4067805e03244f28a9d074200e4017813b00ce15bc80884ef1fb604e42b6815f125500e6017803915d604ec2ae86d11d1240841d58066807300e409d408d82260f6c54e4039814203640648c4f007200d432981a1116227947e68597015e08c40898a9d000212f41a083c10bfe023416386c0815f18dc4158d928143041c329809b0c1617fc042807318c100e630c81031f9a00bc7ed80c9072600d40d088b113ca38ac52683ad04723d7409790c50a760b5481b402f956e00e452680b5116200bc51082a11cc60e741df87450f8202845b68e8d13c902860798aeb00722934325813b016a0e74458802f14420a8473183bf0e8a1f047ff80dd0ade1d24383874b0e4e1d1c3b68e45106e1a3434886950d1e2a748be89e5033a15b43ad8e43207a10ac56f80d702b62b645f880c5050e02842aa833b086e13bc0fa8741125612841cf8073028612b411980db08a616d43078774807302d41ce88b1005e28841508e63077e1d143e08fff01ba391476c89e500721a548368a9c807300bc51080b511620a84731839d077e1d147228ed913ca1f047ff80dd0d9602bc31c8038815f02d41ce88b1005e28841508e63077e1d143e08fff01ba391476c89e512560cf409d80af0a4228044ca8ee309ae00b2017c02f021e0e7453a811d13ca15b405c89951cae2cb4526839701fd02e608e89e5005e29d40798aeb006a068408f8a4d170a396405c8a9c823f24ac08e89e50ada205c087411d805e29d41c7813b023a2654322876500cd047608e8ad9021e0e74151859e823b00bc53a80f315d6043c09d855b0e2a18ac15c89951cae293413d87470e1e3d4404b91bf0aae2b7a088c64506863162017c111132a00bc1be810f01e6047457589e50ada2cb40c18a4d00da2a7208ec10f01e624a404d88d5170a15b459688f282230444495402f86fa0e7409d892b0f9e1d140888995045e1fec526802f153904461ce832f0e2e2b7a085c035021503ce079810f816a22c205cc113013502d605a813b017215bc25f839d13ca24ac8368a9d15be20fc4ca8b2301ca20ac08740b58ada02e409d892b022215747e68e6315be0cf40a2911d016a29d2088c39d132a20fc56f40b98222146c09d8ae513ca24ac05c8ee31cad044657290f91255043e19684ef15ca1a540e090330f72149c56f874f107e0584851899514ea1d94731410b9dc615c42ae81a10216))) (q (q (ReplayFast.packedGroup 6 0x20a40dc40a39dd2000a02ec0030726400a02bc0dd02f61a8c0d940318c9e17da00ec0030726157400e81b8805f05d405388b480431bb4001401d8006007406186ec803b3bdc00d834d03420ec41c9831106e6073a00dc003072608e40d08fdb189e0eb405880c300420af401791730a520074236801b0bd60c6c15d82b6805f000c01883930e2a08e40108f5d0342038a010c3491eb9006e001855d034215bc41d86a6801700bc62f8d7b02e235ba001c00b000639040598057000603dc000826300360e348ba8147114e04ca00dc01b1c82000a00dc00301660e2c02b80f7017a06d409380d31e81001e3c5800d1ef5000e02b80f70036051c001815d000e07ec0a280a280370a1436b805701ee07ec00180070016057400d90f9045615d416e8bb1049a098c01080bd03b633242628447089a1d1428f82808043000c099812b02b5000e0018020807b00f402e40b587d218d423c405780ae06aa056c55b087615c404c827f0b7102a61f98066814f03140ba88bc814b320c0c58ddc812f0694013408f849605aa03fc2730ffe289a035c4d700cd01760218126805b1a8c05a802c804722d443a80a71121000e052802320da000a011c0c900fd000e01185190006119c0dd882280a3064462f404b8096014402e82dd0151017602880c901cd0146085804b80a2012c0c480a8809701440b3809700a2059c0a7814d06e20e4402d809b015a012c17484b300ba0324035808f0232269c69d821318b1023e06480af1a91012e056805d00a2059c0a783710722016c2ae809b0192068408a804b019e2e2c6a48b9518ae023c0c99130815b01441b8817e812f039405c40518136025c0288073020e017406481c718ad0146005809b0192014404b8107015a02dc0f4822320d642fa05bc0c90699025e04b809b01920d340908d48812f02b405b8111012e03da08ac5af0d4a2caa04bc0970192087c1148115018604d208ac229043e14d41a185d703e634aa088c0b700e2077a05bc0ad022202f474680b70256061205bc0bd1e1602dc74680c90aba14d40c683430351044604d80c901ee017408a83930ff6044419c8900822b03240ac40ad815a188c04d80c90c6e0d340ee89b2815b02b4311805d013603240e38c57069a077408a8cb2815b026c05682a8831b088c0e68f65059206e20acce8d0b5d048606481dc809715742b9804a80bf0d34090405d80ba017c41990bf0f5101762b98f6502b201741ae8d528313463400541858192001a0bfc0c9069505d60cb819b15e505ae0f38a26805f05ac01781891ad905be6af8c59005e356a0b6c4d30a39054e62d81831ad905460c88c62828305040b18183192105067058191193904d61a6917e81eb03d4645818302c237c47948e00811b023462d818f18c102360b0808c824304840c8818f191103fe07f8c588243321c0b08de681ff06446ad40f5991606446f540eb82de05da046c1911ae1022606c814b0009021e6338d7902e23602030c235089e0232020c1611c51005600a8e130322329200ac1350316325a007c0150ab602240078581010a0102022cf8f01c1010609b80f4801f00542ad809b001e3ab4075400f811202142988015011201841db8589001e156c04d8017033a14bc020818509ce054c34690cb0daa199c0f3839d108203fc0438b5a808300540448061076e1624007855b002e014c836853302ea011402081510c161e842f386670952048475c82d082430edc06881c901ab092c44840458b12026c0bf815301aa432c022900d0cce092c0f3825b1119018604480150ab6026c0308e41024216040a084570dc23f047c782fb03322afc2278cb8828335bc09488ab03362ae2090c06102420052030ce41002a156c55f8061158d03ae1f986e11f1e3ec42e78185060e03aa09bc19118cd04862ad80f59af23ab47c78d91018305846334089818200542ad8089013e1604070cd7901af058c6c040c18112135c26c80c11f4a0fa418b40c1811200542c085310182018c7e78083006e048c23880df01ea182c490818c8183022400a855b013e1604092847101be02ae3058d79031e3642044c0150ab6003c044816d013e005c0558d4d1ade06440b18c5f1af643ec7cf84091a5e030418182091a8103068908608815700542ad81990135027e7e08f8f024d022600a906d001e14bc29884e70d1a022406b8e410ab6026c2a68f3d013e050459b89ea813f026c003839d070206bc387874718010226720900d0b12156c3cf81250cca3e3c00b4053837e37540c88c80802f06740db401581520054299852f204a005c1f480890dae014a044c65b09c216a2029c015001e0f2c2b0832b0a3e02240608de0808314bc2988040802f44142978531002e014c183851f09c9014e2978a38804b00946b881631af900960c7817d1ad9005600a86d3002f0f2c04f401586820a12007c55d1c820cac28f86d7001e182c00a400f8abe15740558e4101c20cac28f82b5024206b402986d71bc214dc00783010d3a1a6c1828017004a04aa00bc0bd0e3604da007c0e10abe15740558e410a3e0c741c8852f0a62139c0ba816d0b7a003c00b8912835b1b5c70941518a5e14c48d085c71f3a138a090c39116c21b848d140e18aba390404fc2a70656147c04f40ab8aba02a2029c05300c2089200bc6d7056a15d4195851f1bf2) (ReplayFast.packedGroup 6 0x3fc0958f8e802f0214003c0c1002a32ac0038ead026e325a003c0151956001c5988035002e021c2e28040802f005c0034015802a00dc0c88d78806f060c00380350b8a3ab401b8c2d0083051c07c860b024e114201bcead002f02dc0b680e2802b0644032801501361b840384015800e146c61d807f006a040a003c017002a001c01b815f031632aa01bc017002a001c0208ca4800f001c07f80c3016e3ab2003c119000d00ae08480f9013206942dc400b8a36002a000cf0d1b4217a405280b5005600dc0378f3b0762000405e85db08b22c7401a831501de4452000c0371e1a3ca46d0800101360cfc0b740379e1a36840528479228202d477591c107c200ac07386670002026c01b81ff0b8603440cb4037820203ec1f0809b00da16740c3805d006e03f202ec6a500ba3c8c03040a59b423c34332879d0c960fa40be402b9b423c342f48b070cd5007e1d880508023004400f8f29006a004400f8001087603dc05b80d30056146c2e98b0d1f7d018e0b080a48057018c0e8401f802202dc748814b003e00040bb820c803f000c5028011828e007c00186070021007e09681470f42051400f80010ff9007e05b822316a63d42008c145016e3a441118066800305fc0378001034a004c2dc8168800302dc07b80d302fe01bc00081d10bea06540c083e9087602dc05d8fbf02e5000605b80f702fe034c001861900560004321843b1f7e1e32000c0030c5a172431385990c3200ac05b8e9102fe17d40c7819507d201bc79d81810336007c0088593017603e409881210196000436a85b682430484295834c8337000c30c802b016e3a440bf85f5032a0604037843b0b7242fc05d81b101f102ee05d81f91a5208b45c741959f3a3c9c2e08002831f05fc0c78f29031e05fc2fa8b070005063e0c08f0d016e05fc03781d1168e3a420c0c5d302ed05fe0a2879d028d05f60b8817e82c3057c0b08c8082ef000c58c810880332d6400c867882e71e340a28279028d04fe06890ca824f129428d401b8b3a006a06acc41033e0352045c51b0011018612d808b00c104966598d61027e356a088c8b5004621d444281390ab2093a067c0e70cd9025603c812d0f42051a03cc173030605846be40778322063c6554065992e058470b405d9322033c0884047887603dc1a88146806f010c0238110805300a401b8f4f0a3613640b94029805201e403b886a805300dc7a7812700863cdc2cc8ed71f82049401a8065005203e201bc0371e8e019a01bc05d1e3a00dc311809509b2009202eceb300ce136406e84e10d2601720b9cc6102fa317203fc07f02e6060c655417382fa01fa0a9ce0d02fa385a0a8c1250247048c0a5c063168d03b60a9816301d901860308a26811f118c0474141805e19a209ac0e7025903b60c88c5c816702cc0b1819118fd02ce63e81831ba5029e053851a803b02cc00e8173028102ce00e80b3193a05f465340b382c2060c70f401d82a22eac09a81770302052c00e8003008603b478f80b281db000c21d80b71f7e03b20c0cc33184217142d2414b9ae6052c0bb8135081206541fd86e101363ab468381811a41065675680b282ef04d46488ca702e717141f985c507f2007209ac161192204d40af8ca2826b04d426c81730dc20ab404d4173826a133c5948bab01f104d65948bab01da052a081c4cf01f103b600e80f900863cdc2cc8595055e12aa03fce2102c2327a028c34d10960d2a004c0f7001204d404f4017802e062c0b98c9e802f32940c18e1c8013005c305801702d603943338189013606640728667001201446b7400982d6039433281850312018c2f38f9f0952028c004807e80e301c40b082da80bf061c02f40838562026a017c195005e03b405e866716ae040c0128619005600d40bb8409010506565ab802f0cce021404641038a3603b2017cb57005e182c012402f95aa00ba077c069020500be07680bd0c3200d4017802b01de020e041812481df03bc081408380c606540418177124903b65ab80ed002d06362748c4680ff096c03f409781fe063404b80be811f096c0474197a19603520c6c0b7034e39a2076c6670b822b54301400381da000a050c0a10005062654d8002830b3bb4001417f9daa000a07cc0f9000505ee0de800282e30aac001416b8532000a040c0810005059e0b3800282bb072c00140338066000a0adc1e5000505663fc8002829f4124001414d8d56000a0a3c809000505163cb8002826b404400141339fe6000a097d02f000504b639780028257193400141219fb6000a08ccae10005016e02d8002822b1e7c00141118f52000a085c58b0005042674e800281ff15bc00140f78ae2000a073c6d1000503962c4800281c7161c00140d38b0a000a061c583000502f62c080028173157400140b78ab6000a059c18b1c4502b67788002814f000c21d80ad007b000c2ad873708ca00f4805405d80ba06440c78ca880bb38540b08c94803b2efc001401b800615741c981b90006006c02e83930472029c1d8812f0aa1006e001801b069a08bc059805d1dfa00741b9836d1de60c544638b9880bb20bc02e40b380060e4c2ae81b9105e000c2a8801d072606840088019094e04b405980030ade17cc2fa84ec8167081401a81ce803b0074053c01b068e231c053839304721c5408480fe814f000c7e683930aba)) (q (ReplayFast.packedGroup 6 0x4e0008032801f02dc2df400d816e02fa005c4dd0031001e000860a800b10ec0c480670286182a001c0090059000600880010c96000c002843d1d1d00160048001000608e40ad809b01f60404003803b0016003433382d100090036000864b01ee037c071400b800202e400d40078002192c336802f1eb100161a680428007002404280090002000c3258005019e002c1a5834d000e026c00680dd0ffa3dd403d400d811a00a401a8079001e1b84075400b8012001400580d1013600343298f0d175e432c19f8124801b002404d80010c96001406780070016003408091851e720b947668668801b00240428042801700043258005028204ba003c03b00120004001864b08f20acc07b847b0882001406780071ec60344015816700bd001e00480011d1a192c7ad8005019e001c02d814906ba0a0a003c0090136310419f8110800b0024000864b007600147ad84790bce18242e385c120820ec4141814901a20352002c0030002192c07d8101000a001c005800d002e05ea006c009039200ec04d80bd219600f42ce80d08017002400380050002040407d80030076192c1a5834d001602f42ce813e801703dc071817b001e0852003c00900060004002810101f600ec2fc864b112222d4003834d001605ec63384590029002e0048001017a199c2ce80d1049601240f340078136000c19f803b172e001c05e80351d5a043c06d4007807603d2002c0e70002192c3358023160d000e00480e501ce0014000864b000e08e40018b49230a01f485f90c704b60d3433383ed0c1a19cc0e14003800e000c072802f0002001c3258f59030a002407280e70002000c33e8035013603cc0028f290c1205bc5f2834c8007000432580f71f0e18ac0018f291e91001e056809b0332001c01d80d9175e317c6c182271a5d001e000864b030a0024042800901ca199c79480030136039c00286090332007402985c70392224445a8247089236c2002c0e50002192c00285e70309001600480070be2021400240078012039c00380010c9603dc005803108ea07f4798834b015e015a005c00901ce001c2ca85a101ee000432585f508121034042803501b204542358027234e04f400f834a800f3a34000c001000e039c1d780e5043241b428d4007804a002400381c500ea444a003c139001200040258875001200941ce86f08003000405680090002001c31580b7204e03dc21d8f5105ee002c01a80c70076146c03c840b099e025a005c6471e4d0006009800700160034000810d01ce18242e384608027001c00680e7007604ec009400d800e00ec04d803f00420104021838f001a0002021c00903fd0106010803f0002001c01d834d071e0036006804104ee0232020c00901ee199408680e32182005c7aa400d8012003415980cd21961c6c45a83f700ce04340f34021807e0004003803b0172008409780b10cca01041a6859d056601e2020c001025e198c3328007004202c405c8991072600fc04d803b0082167415980670eb2164412c4041801200ec31b81dd0ca20b8c4d9403f800200ec0728665000e04ec06c40018012000401f800b000e03dc0728609005e171c12d816b05ed000601f80b50016001c01d851b0c12171c314804108b20acc26b8043156a014400040438012001c073838b21820be2020c00b007e3c9c01d80ec807f001c01d803f011a00a4067809b0dc209dc162403f807603641fa8009020a0452005c03b0b2a191c00580a90812146c044400b801203dc2f285e708ea11e40498541020a047c7bd800a800f002401d80070c8e008c2d7803f07ca01643348479020a3dec059403f8012001c01185af0c8e168401d80f7016e3d2422f85e70a36018a011c6470b42039c067866b07ca050c0234007804604d40048023000e00fc4488289113100fe004813301a200ec86540078076008c0a780e7007e02cc1fd8006807f039c14683f28047008c008802f001200ec2d780230022026c07b803f017a010489480d10406010c2ce844105ee19943fe4043869a00f2020c009219622d46a8844f196100fe004809b0b5e00ec01f80430082070462b8d4d03260442021c009069a18dc0ee8dd1023a3b4a020cfad02ba014a01fc00901460342011c12d001216bc01d812f01a207040118cb0807b002431b81dd1ba231ec0398ed280770024042402b8012151c2a4854108aa024402183d6804f1c040bc810b03a50096008809a802f1164003401380ee0192004c0250c1600240098017004e046c6364027804a182c00980170cce00f408b803b011d004e01e80ed001300d400480250c16146c01e80410bce0544267860900d211c42e0802b01d211ac33580bd11b6043c0138013048600fc04140258012011400b80bd006a146c01e802502a2133c12187ba808b023401ec03d013d010607f808a807b029c004403781fe150c3618e7309d9005e07280070082035c0038041002e00dc0a94017806e001c0208017007a041c7068cdf00aa01140ea876f0eba022c25f84db080e177c70c40458ca6182a00bc0071f4e01042218f7d1bb636cc022821d002d011600384431efa3e9c6d98ddb1e4208246e1404189b2022a01ec22302e200f402240179be2058c6f54007802e01740038471008219b4502866a808301040554007800e048c02ec0e10083001c00b80378116) (ReplayFast.packedGroup 4 0x8800102ea000400488bd0006031445a400380060edc05b80128007000407b8003000a02dc36a80e2800b002400281d7117214043498569000e0c741a08ed30c6e00e435e87b10f821b2400580c91109002e0008009117a0554027865919f5001e00483ab1c822c84769863702aa013c67a40058002002445e80ad006a055c00580a10012001c042800507120ad41a0836b01e201aa002c009009e0012005c007005100160048ed30c6e055468440038012000c43288a1000a044c43e4005800200240018865115604a445088bd029a224c00c8fe12059000e00d8003001e002c0a38145031a00dc0028016801700040048003117a182c01a8157003a002c5d3800c8017002400088bd02ae133c005801f0332389a007cf15001e102c26f80350029003e0048f15028a0c2c01a800e803f0024435401b8012068c8c1801b0059007600486951149006e01a80b70876135405640198002002445088bd013a055c0b24017801203dc21d80ad002e0414780815905ee11c404a401781ee0004004843b016e11dc04081eb099e0acc7a887a7018e0052002c0f70012005c21d80b711b60adc02680f91f7e12940a384af169a0fc406384eb0009005e07b843b016e236c0d0848b020207aa00ac0b7012d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24171 : (runProg 6 (evenMask 217) (s24171,get4 s24171 0) p24171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h40 h60 h62 h63 h64 h76 h80 h88 h100 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s24171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4216 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z984 u84 84),Z5431,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1787 u39 39),(R Z6474 u88 88),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z7722 u64 64),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4777 u106 106),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1197 u88 88),(R Z5634 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2041 40),(R Z6822 u88 88),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2946⟩,⟨⟨(R u103 Z345 103),(R (R Z4981 u76 76) u100 100),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1393,(R (R Z5855 u62 62) u126 126),Z1393,Z1393⟩,⟨(R u60 Z2252 60),Z7245,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3427⟩,⟨⟨Z567,Z5129,Z567,Z567⟩,⟨(R u29 Z1503 29),Z6240,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2473,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2473,Z2473⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4545 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1002 20),(R (R (R Z5471 u62 62) u100 100) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1828,Z6552,Z1828,Z1828⟩,⟨Z2763,(R Z7786 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z263,Z4838,Z263,Z263⟩,⟨Z1215,Z5674,Z1215,Z1215⟩,⟨(R u45 Z2090 45),Z6863,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5012 u76 76) u100 100),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1416,Z5996,Z1416,Z1416⟩,⟨(R u45 Z2297 45),Z7383,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3467⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5173 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z7495,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4607,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1091,Z5533,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2810 u39 39)⟩,⟨⟨Z289,(R Z4906 u76 76),Z289,Z289⟩,⟨Z1307,(R Z5732 u106 106),Z1307,Z1307⟩,⟨Z2197,Z6948,Z2197,Z2197⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z472,(R Z5047 u76 76),Z472,Z472⟩,⟨Z1440,Z6052,Z1440,Z1440⟩,⟨(R u109 Z2322 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3595⟩,⟨⟨(R Z747 u16 16),(R (R Z5233 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6360,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),Z7582,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4738 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),(R (R Z5582 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1972 u104 104),(R (R Z6787 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2867⟩,⟨⟨(R Z322 u39 39),(R Z4953 u76 76),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1355,(R Z5774 u100 100),Z1355,Z1355⟩,⟨Z2235,(R Z7157 u64 64),Z2235,Z2235⟩,Z3320⟩,⟨⟨Z519,Z5098,Z519,Z519⟩,⟨(R u93 Z1486 93),Z6146,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R Z7438 u16 16) u80 80),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,Z3645⟩,⟨⟨Z883,(R (R Z5270 u100 100) u106 106),Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6412,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z7672 u64 64) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4083 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4248 u62 62) u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z990 20),Z5439,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u103 Z1808 103),(R Z6488 u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z7734,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1202 20),(R (R Z5645 u62 62) u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u40 Z2045 40),Z6833,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z356,(R Z4986 u76 76),Z356,Z356⟩,⟨Z1401,(R (R Z5970 u16 16) u80 80),Z1401,Z1401⟩,⟨(R u60 Z2256 60),Z7280,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3436⟩,⟨⟨Z574,(R Z5141 u106 106),Z574,Z574⟩,⟨(R u93 Z1527 93),Z6286,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3737⟩⟩,⟨⟨⟨Z35,(R Z4555 u100 100),Z35,Z35⟩,⟨(R u20 Z1006 20),(R Z5488 u106 106),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1833,Z6578,Z1833,Z1833⟩,⟨Z2773,(R Z7822 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z270,Z4850,Z270,Z270⟩,⟨Z1221,Z5693,Z1221,Z1221⟩,⟨(R u109 Z2128 109),Z6872,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u1 Z408 1),(R (R Z5017 u76 76) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1420 60),Z6012,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2305 45),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3531⟩,⟨⟨Z671,(R (R Z5181 u62 62) u126 126),Z671,Z671⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6328 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2516 113),(R Z7507 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4652 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,(R Z5542 u100 100),Z1111,Z1111⟩,⟨(R u40 Z1936 40),(R (R Z6749 u16 16) u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2820⟩,⟨⟨Z293,(R (R Z4914 u76 76) u106 106),Z293,Z293⟩,⟨Z1327,Z5738,Z1327,Z1327⟩,⟨Z2210,(R (R Z6981 u64 64) u88 88),Z2210,Z2210⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z478,Z5059,Z478,Z478⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6062,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2326 109),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3616⟩,⟨⟨(R Z772 u80 80),(R Z5240 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6368,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R Z7622 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4744 u76 76) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,Z5602,Z1158,Z1158⟩,⟨(R Z1976 u104 104),Z6793,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u103 Z330 103),(R Z4961 u76 76),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1359,(R (R (R Z5781 u62 62) u100 100) u126 126),Z1359,Z1359⟩,⟨Z2239,(R (R Z7192 u16 16) u80 80),Z2239,Z2239⟩,Z3328⟩,⟨⟨Z550,Z5109,Z550,Z550⟩,⟨(R u93 Z1490 93),Z6178,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7442 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3666⟩,⟨⟨Z926,(R Z5294 u106 106),Z926,Z926⟩,⟨Z1734,Z6432,Z1734,Z1734⟩,⟨(R u113 Z2605 113),Z7692,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R (R Z4115 u62 62) u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4364 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z994 20),Z5450,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u40 Z1819 40),Z6512,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2693 49),Z7749,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4811 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1206 20),Z5657,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u40 Z2049 40),Z6843,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R u40 Z363 40),(R (R Z4995 u76 76) u106 106),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1407,Z5978,Z1407,Z1407⟩,⟨Z2260,(R (R Z7300 u16 16) u80 80),Z2260,Z2260⟩,Z3454⟩,⟨⟨Z581,(R (R Z5150 u100 100) u106 106),Z581,Z581⟩,⟨(R u93 Z1532 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2498 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4564 u100 100) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1010 20),(R (R Z5501 u62 62) u126 126),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u40 Z1837 40),Z6632,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2782 u126 126),(R Z7841 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z281,(R (R (R Z4866 u62 62) u100 100) u126 126),Z281,Z281⟩,⟨(R u29 Z1261 29),(R (R Z5703 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2151,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2151,Z2151⟩,(R u60 Z3062 60)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5027 u62 62) u76 76) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1426 60),(R Z6026 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3561⟩,⟨⟨(R Z695 u16 16),Z5209,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z7524,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4687 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1128,Z5554,Z1128,Z1128⟩,⟨Z1943,Z6770,Z1943,Z1943⟩,(R Z2835 u127 127)⟩,⟨⟨Z297,(R Z4923 u76 76),Z297,Z297⟩,⟨Z1336,(R (R Z5745 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2219,Z7016,Z2219,Z2219⟩,Z3310⟩,⟨⟨(R Z506 u76 76),Z5064,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1469 29),Z6080,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5248 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6382,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z7640 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4012 u100 100)⟩⟩,⟨⟨⟨Z141,Z4759,Z141,Z141⟩,⟨Z1172,(R (R Z5610 u100 100) u106 106),Z1172,Z1172⟩,⟨(R u103 Z2022 103),(R Z6805 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u49 Z2895 49)⟩,⟨⟨Z334,(R Z4968 u76 76),Z334,Z334⟩,⟨Z1382,(R (R Z5809 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2243,(R (R Z7197 u16 16) u80 80),Z2243,Z2243⟩,Z3352⟩,⟨⟨Z556,(R Z5117 u100 100),Z556,Z556⟩,⟨(R u93 Z1494 93),(R Z6188 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7447 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3690⟩,⟨⟨(R Z932 u84 84),(R (R Z5305 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1757,(R Z6450 u88 88),Z1757,Z1757⟩,⟨(R u113 Z2615 113),(R Z7704 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4151 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4443 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z998 20),Z5459,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u40 Z1823 40),Z6544,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2734,(R Z7768 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z255,(R (R Z4824 u62 62) u126 126),Z255,Z255⟩,⟨Z1210,(R Z5666 u100 100),Z1210,Z1210⟩,⟨(R u40 (R Z2054 u39 39) 40),Z6849,(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,(R u63 Z3018 63)⟩,⟨⟨(R u40 Z372 40),(R (R Z5005 u76 76) u106 106),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1411,Z5986,Z1411,Z1411⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z7344,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3460⟩,⟨⟨(R Z591 u16 16),Z5159,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z6308 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4583 u62 62) u100 100) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),(R Z5522 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1894 u39 39),Z6668,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2787⟩,⟨⟨Z285,(R (R Z4892 u62 62) u126 126),Z285,Z285⟩,⟨(R u93 Z1287 93),(R Z5718 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,(R (R Z6939 u16 16) u80 80),Z2159,Z2159⟩,(R u60 Z3072 60)⟩,⟨⟨Z459,(R (R (R (R Z5040 u62 62) u76 76) u106 106) u126 126),Z459,Z459⟩,⟨(R u20 Z1430 20),(R (R Z6042 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2318 109),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3572⟩,⟨⟨(R Z720 u80 80),Z5223,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1627 u16 16),Z6352,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2528 49),Z7553,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4716 u62 62) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z5570 u62 62) u106 106) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1968,(R (R Z6782 u16 16) u80 80),Z1968,Z1968⟩,(R u40 Z2850 40)⟩,⟨⟨Z302,(R Z4931 u76 76),Z302,Z302⟩,⟨Z1348,(R (R (R Z5759 u62 62) u100 100) u126 126),Z1348,Z1348⟩,⟨Z2224,(R (R Z7080 u16 16) u80 80),Z2224,Z2224⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5071 u62 62) u126 126),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1477 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5259,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6396,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),(R Z7649 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R (R Z4044 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4771,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1193,Z5621,Z1193,Z1193⟩,⟨(R (R u103 Z2026 103) u104 104),Z6812,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u103 Z341 103),(R Z4974 u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1388,(R (R (R Z5841 u62 62) u106 106) u126 126),Z1388,Z1388⟩,⟨Z2247,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2247,Z2247⟩,Z3384⟩,⟨⟨(R Z560 u76 76),Z5123,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1499 93),Z6210,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3708⟩,⟨⟨Z962,Z5422,Z962,Z962⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6460 u88 88),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2628,(R Z7717 u64 64),Z2628,Z2628⟩,Z4171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4227 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z985 u84 84),Z5432,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1788 u39 39),(R Z6476 u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2675 u100 100) u124 124),Z7730,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4780,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1198 u88 88),(R (R (R Z5636 u62 62) u106 106) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2042 40),(R Z6823 u88 88),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u103 Z346 103),(R Z4982 u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1394,(R (R Z5858 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2253,Z7254,Z2253,Z2253⟩,Z3432⟩,⟨⟨Z568,Z5132,Z568,Z568⟩,⟨(R u29 Z1505 29),(R Z6246 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2482 u104 104),(R (R Z7468 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4547 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1003 20),(R Z5474 u106 106),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u40 Z1829 40),Z6554,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2764,Z7818,Z2764,Z2764⟩⟩,⟨⟨Z264,Z4840,Z264,Z264⟩,⟨(R u20 Z1218 20),Z5676,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2107,Z6864,Z2107,Z2107⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z5014 u76 76) u100 100) u106 106),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1417 60),Z6004,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2298 45),(R Z7387 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3496⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5174 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6316 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2513 113),(R Z7501 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4608,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R Z5535 u106 106),Z1095,Z1095⟩,⟨Z1924,Z6720,Z1924,Z1924⟩,(R u103 Z2816 103)⟩,⟨⟨Z290,(R Z4907 u76 76),Z290,Z290⟩,⟨Z1321,(R Z5733 u106 106),Z1321,Z1321⟩,⟨Z2198,Z6952,Z2198,Z2198⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z474,(R (R (R Z5049 u62 62) u76 76) u126 126),Z474,Z474⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z6054 u88 88),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2323 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3613⟩,⟨⟨(R Z748 u16 16),Z5235,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6362,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R Z7596 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4739 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z5587,Z1148,Z1148⟩,⟨(R Z1973 u104 104),(R (R Z6788 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2868⟩,⟨⟨(R Z323 u39 39),(R Z4954 u76 76),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1356,(R Z5775 u100 100),Z1356,Z1356⟩,⟨Z2236,(R (R Z7173 u16 16) u80 80),Z2236,Z2236⟩,Z3321⟩,⟨⟨Z522,(R (R Z5100 u62 62) u126 126),Z522,Z522⟩,⟨(R u93 Z1487 93),Z6148,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R (R Z7439 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3651⟩,⟨⟨(R u20 Z894 20),(R Z5271 u100 100),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6424,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7673 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z4095 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4334,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z991 20),(R (R Z5441 u62 62) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u103 Z1809 103),(R (R Z6492 u64 64) u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z7736,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4802,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1203,(R (R Z5648 u62 62) u126 126),Z1203,Z1203⟩,⟨(R u40 Z2046 40),(R Z6838 u64 64),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R u40 Z357 40),(R Z4987 u76 76),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1402,(R (R Z5972 u16 16) u80 80),Z1402,Z1402⟩,⟨Z2257,(R Z7282 u64 64),Z2257,Z2257⟩,Z3437⟩,⟨⟨Z575,Z5144,Z575,Z575⟩,⟨(R u93 Z1528 93),Z6288,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7474 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4556 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1007 20),(R (R (R Z5492 u62 62) u106 106) u126 126),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1834,Z6584,Z1834,Z1834⟩,⟨Z2776,Z7830,Z2776,Z2776⟩⟩,⟨⟨Z275,(R Z4852 u106 106),Z275,Z275⟩,⟨Z1254,Z5694,Z1254,Z1254⟩,⟨(R Z2133 u106 106),(R Z6873 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5019 u62 62) u76 76) u100 100) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6016,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2306 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3536⟩,⟨⟨(R Z692 u16 16),Z5183,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4667 u62 62) u106 106) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,(R (R Z5544 u100 100) u106 106),Z1114,Z1114⟩,⟨(R u40 Z1937 40),Z6753,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u103 Z2823 103)⟩,⟨⟨Z294,(R Z4915 u76 76),Z294,Z294⟩,⟨Z1331,Z5739,Z1331,Z1331⟩,⟨Z2212,Z6982,Z2212,Z2212⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z480,Z5060,Z480,Z480⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6064,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2328 109),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3617⟩,⟨⟨(R Z773 u80 80),Z5243,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1654 u88 88),Z6376,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2554 113),(R Z7633 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4749 u62 62) u76 76) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1161,Z5603,Z1161,Z1161⟩,⟨(R u103 Z2016 103),Z6795,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z331,(R Z4962 u76 76),Z331,Z331⟩,⟨Z1360,(R (R (R Z5784 u62 62) u100 100) u126 126),Z1360,Z1360⟩,⟨Z2240,(R (R Z7193 u16 16) u80 80),Z2240,Z2240⟩,Z3333⟩,⟨⟨Z551,Z5110,Z551,Z551⟩,⟨(R u93 Z1491 93),Z6180,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3668⟩,⟨⟨Z927,(R (R (R Z5296 u62 62) u106 106) u126 126),Z927,Z927⟩,⟨Z1735,Z6436,Z1735,Z1735⟩,⟨(R u113 Z2612 113),(R Z7696 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4415 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z995 20),(R (R Z5452 u62 62) u126 126),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1820,Z6524,Z1820,Z1820⟩,⟨(R u113 Z2708 113),(R Z7753 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4815,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1207 20),Z5659,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u40 Z2050 40),Z6845,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z365,(R Z4996 u76 76),Z365,Z365⟩,⟨Z1408,Z5980,Z1408,Z1408⟩,⟨(R u60 Z2261 60),(R (R Z7302 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3455⟩,⟨⟨Z585,(R Z5153 u100 100),Z585,Z585⟩,⟨(R u93 Z1534 93),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4568 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1014 20),(R (R Z5504 u62 62) u126 126),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1838,Z6656,Z1838,Z1838⟩,⟨(R Z2784 u126 126),(R Z7842 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z282,(R Z4869 u106 106),Z282,Z282⟩,⟨Z1278,(R Z5708 u100 100),Z1278,Z1278⟩,⟨Z2156,(R (R Z6935 u16 16) u80 80),Z2156,Z2156⟩,(R u60 Z3066 60)⟩,⟨⟨(R u65 Z446 65),(R (R Z5036 u76 76) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1427 20),(R Z6028 u64 64),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2315 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3564⟩,⟨⟨Z715,Z5211,Z715,Z715⟩,⟨(R u93 Z1591 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,(R Z7530 u64 64),Z2522,Z2522⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4703 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1139,Z5555,Z1139,Z1139⟩,⟨Z1949,(R (R Z6779 u16 16) u80 80),Z1949,Z1949⟩,Z2840⟩,⟨⟨Z298,(R Z4925 u76 76),Z298,Z298⟩,⟨Z1344,(R (R Z5748 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2220,Z7017,Z2220,Z2220⟩,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5066 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1471 29),Z6082,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2333 45),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5249,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6384,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R Z7643 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4016⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4761 u106 106),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1186,(R Z5613 u100 100),Z1186,Z1186⟩,⟨(R u103 Z2023 103),Z6807,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u103 Z335 103),(R (R Z4969 u76 76) u100 100),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1383,(R (R Z5812 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2244,(R (R Z7198 u16 16) u80 80),Z2244,Z2244⟩,Z3359⟩,⟨⟨Z557,Z5118,Z557,Z557⟩,⟨(R u93 Z1495 93),Z6192,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3691⟩,⟨⟨(R Z933 u84 84),(R (R Z5308 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z6452 u88 88),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2616 113),Z7712,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4163 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4463 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z999 20),Z5460,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u40 Z1824 40),Z6546,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2750,Z7776,Z2750,Z2750⟩⟩,⟨⟨Z256,Z4827,Z256,Z256⟩,⟨(R u20 Z1212 20),(R Z5668 u100 100),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u40 (R Z2055 u39 39) 40),Z6850,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,Z3041⟩,⟨⟨Z380,(R Z5007 u76 76),Z380,Z380⟩,⟨Z1412,Z5988,Z1412,Z1412⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),Z7346,(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124)⟩,Z3462⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5161,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z6309 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4584 u62 62) u100 100) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z5526,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6670 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u63 Z2796 63)⟩,⟨⟨Z286,(R (R Z4896 u62 62) u126 126),Z286,Z286⟩,⟨(R u93 Z1292 93),Z5719,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2160,(R (R Z6941 u16 16) u80 80),Z2160,Z2160⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z465,(R Z5042 u76 76),Z465,Z465⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6046,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2319 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3575⟩,⟨⟨(R Z721 u80 80),Z5224,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1628 u64 64),(R Z6354 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2529 49),(R Z7556 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4733 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),(R (R Z5575 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,(R (R Z6783 u16 16) u80 80),Z1969,Z1969⟩,(R u40 Z2852 40)⟩,⟨⟨Z305,(R Z4933 u76 76),Z305,Z305⟩,⟨Z1349,(R (R Z5769 u100 100) u106 106),Z1349,Z1349⟩,⟨Z2225,(R Z7107 u88 88),Z2225,Z2225⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z512,Z5090,Z512,Z512⟩,⟨(R (R u29 Z1483 29) u61 61),Z6120,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2357 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5262,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6402 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z7651 u64 64) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z4051 u76 76)⟩⟩,⟨⟨⟨Z163,Z4772,Z163,Z163⟩,⟨Z1194,(R (R Z5623 u62 62) u126 126),Z1194,Z1194⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6818 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4977 u62 62) u76 76) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1389,(R Z5843 u106 106),Z1389,Z1389⟩,⟨(R u60 Z2248 60),(R Z7235 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3385⟩,⟨⟨(R Z561 u76 76),(R (R Z5125 u62 62) u126 126),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1500,Z6212,Z1500,Z1500⟩,⟨Z2435,(R (R Z7454 u16 16) u80 80),Z2435,Z2435⟩,Z3710⟩,⟨⟨Z979,(R Z5424 u106 106),Z979,Z979⟩,⟨(R Z1763 u106 106),(R Z6468 u88 88),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u60 Z2642 60),Z7719,(R u60 Z2642 60),(R u60 Z2642 60)⟩,(R (R Z4183 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4232,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z986 u84 84),Z5434,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1789,(R Z6480 u88 88),Z1789,Z1789⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7731 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4782 u62 62) u126 126),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1199 u88 88),Z5639,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2043 40),(R (R Z6828 u64 64) u88 88),(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z347,(R (R Z4984 u76 76) u106 106),Z347,Z347⟩,⟨Z1395,(R (R Z5864 u62 62) u126 126),Z1395,Z1395⟩,⟨(R u60 Z2254 60),Z7275,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3433⟩,⟨⟨Z569,(R (R Z5136 u62 62) u126 126),Z569,Z569⟩,⟨(R u29 Z1506 29),(R Z6248 u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7469 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4548 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1004 20),Z5477,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u40 Z1830 40),Z6560,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2770,Z7820,Z2770,Z2770⟩⟩,⟨⟨Z265,(R (R Z4847 u62 62) u126 126),Z265,Z265⟩,⟨(R u20 Z1219 20),(R (R Z5678 u62 62) u126 126),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z2121 109),(R Z6868 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5015 u76 76) u100 100),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1418 20),Z6006,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2299 45),(R Z7397 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3506⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5176 u62 62) u106 106) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z6322 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),(R Z7505 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4615 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,Z5537,Z1107,Z1107⟩,⟨(R u40 Z1925 40),Z6724,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2817⟩,⟨⟨Z291,(R Z4909 u76 76),Z291,Z291⟩,⟨Z1322,(R Z5734 u106 106),Z1322,Z1322⟩,⟨Z2199,(R Z6971 u88 88),Z2199,Z2199⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z475,(R (R (R Z5052 u62 62) u76 76) u126 126),Z475,Z475⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6056 u88 88),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2324 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3614⟩,⟨⟨Z767,Z5236,Z767,Z767⟩,⟨Z1639,Z6364,Z1639,Z1639⟩,⟨(R u113 Z2551 113),Z7612,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4740 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1154,(R (R Z5596 u62 62) u126 126),Z1154,Z1154⟩,⟨(R Z1974 u104 104),(R (R Z6791 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2871⟩,⟨⟨Z328,(R Z4955 u76 76),Z328,Z328⟩,⟨Z1357,(R (R (R Z5777 u62 62) u100 100) u126 126),Z1357,Z1357⟩,⟨Z2237,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2237,Z2237⟩,Z3323⟩,⟨⟨Z531,Z5102,Z531,Z531⟩,⟨(R u93 Z1488 93),(R Z6168 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7440 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3652⟩,⟨⟨(R u20 Z895 20),(R (R (R Z5275 u62 62) u100 100) u126 126),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1712,Z6426,Z1712,Z1712⟩,⟨(R u113 Z2603 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4099 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4336,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z992 20),Z5443,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u103 Z1810 103),Z6496,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R Z7740 u64 64),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4804,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1204,(R Z5653 u100 100),Z1204,Z1204⟩,⟨(R u40 Z2047 40),Z6841,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z2999⟩,⟨⟨Z359,(R (R (R Z4989 u62 62) u76 76) u126 126),Z359,Z359⟩,⟨Z1404,Z5974,Z1404,Z1404⟩,⟨(R u60 Z2258 60),(R (R Z7293 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3451⟩,⟨⟨Z579,(R (R Z5146 u62 62) u126 126),Z579,Z579⟩,⟨(R u93 Z1529 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4562 u100 100) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1008 20),(R (R Z5497 u62 62) u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u40 Z1835 40),(R Z6598 u64 64),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2779,(R Z7831 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z276,Z4854,Z276,Z276⟩,⟨(R u29 Z1255 29),(R (R Z5696 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2145,(R (R Z6886 u16 16) u80 80),Z2145,Z2145⟩,(R u60 Z3060 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z5022 u76 76) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1423 60),Z6020,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7402 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3559⟩,⟨⟨(R Z693 u16 16),(R (R Z5185 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),Z7516,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4668 u62 62) u106 106) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1119,(R (R (R Z5549 u62 62) u100 100) u126 126),Z1119,Z1119⟩,⟨(R u40 Z1939 40),(R (R Z6764 u16 16) u80 80),(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R u103 Z2829 103)⟩,⟨⟨Z295,(R Z4916 u76 76),Z295,Z295⟩,⟨Z1333,(R (R Z5741 u62 62) u126 126),Z1333,Z1333⟩,⟨Z2215,Z6987,Z2215,Z2215⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z491,Z5061,Z491,Z491⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z6066,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2329,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2329,Z2329⟩,Z3618⟩,⟨⟨(R Z774 u80 80),(R (R Z5245 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1655 u80 80),Z6378,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),(R Z7637 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4755,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R (R Z5606 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u103 Z2019 103),Z6799,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z332,(R (R (R Z4964 u62 62) u76 76) u126 126),Z332,Z332⟩,⟨Z1370,(R (R (R Z5800 u62 62) u106 106) u126 126),Z1370,Z1370⟩,⟨Z2241,(R (R Z7195 u16 16) u80 80),Z2241,Z2241⟩,Z3337⟩,⟨⟨Z554,Z5111,Z554,Z554⟩,⟨(R u93 Z1492 93),Z6182,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7444 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3672⟩,⟨⟨(R Z930 u84 84),Z5299,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1736,Z6444,Z1736,Z1736⟩,⟨(R u113 Z2613 113),Z7698,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4416 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z996 20),Z5455,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1821,Z6534,Z1821,Z1821⟩,⟨(R u113 Z2720 113),Z7757,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z244,(R Z4816 u100 100),Z244,Z244⟩,⟨(R u20 Z1208 20),(R (R Z5661 u62 62) u126 126),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u40 (R Z2051 u39 39) 40),Z6846,(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u40 Z366 40),(R (R (R Z5000 u62 62) u76 76) u126 126),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1409,(R Z5982 u88 88),Z1409,Z1409⟩,⟨(R u60 Z2262 60),(R (R Z7305 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3456⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5155 u62 62) u100 100) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1553,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4576 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R (R Z5519 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1842,Z6660,Z1842,Z1842⟩,⟨(R Z2785 u126 126),(R Z7852 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z283,(R (R Z4874 u62 62) u126 126),Z283,Z283⟩,⟨(R u93 Z1281 93),(R (R Z5710 u100 100) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,(R (R Z6936 u16 16) u80 80),Z2157,Z2157⟩,(R u60 Z3067 60)⟩,⟨⟨(R u65 Z447 65),(R (R Z5037 u76 76) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6032,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2316 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3566⟩,⟨⟨(R Z718 u80 80),Z5213,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1593 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z7546,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4704 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,(R (R Z5557 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1957,(R (R Z6780 u16 16) u80 80),Z1957,Z1957⟩,(R u40 Z2843 40)⟩,⟨⟨Z299,(R (R Z4927 u76 76) u100 100),Z299,Z299⟩,⟨Z1345,(R (R Z5754 u100 100) u106 106),Z1345,Z1345⟩,⟨Z2222,(R (R Z7068 u16 16) u80 80),Z2222,Z2222⟩,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5067,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1473 29),Z6084,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5252,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6388,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,(R Z7645 u88 88),Z2574,Z2574⟩,Z4028⟩⟩,⟨⟨⟨Z159,(R (R Z4766 u62 62) u126 126),Z159,Z159⟩,⟨Z1187,(R (R (R Z5615 u62 62) u100 100) u126 126),Z1187,Z1187⟩,⟨(R (R u103 Z2024 103) u104 104),Z6809,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u103 Z336 103),(R (R Z4972 u76 76) u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1384,(R Z5838 u106 106),Z1384,Z1384⟩,⟨(R u60 Z2245 60),(R (R Z7199 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3373⟩,⟨⟨Z558,Z5121,Z558,Z558⟩,⟨(R u93 Z1496 93),Z6206,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7450 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3706⟩,⟨⟨Z936,Z5420,Z936,Z936⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6456 u88 88),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2617 113),Z7715,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4507 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1000 20),(R (R Z5462 u62 62) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u40 Z1825 40),Z6548,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2753,(R Z7781 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z261,(R Z4831 u106 106),Z261,Z261⟩,⟨(R u20 Z1213 20),(R (R (R Z5670 u62 62) u100 100) u126 126),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2083,Z6851,Z2083,Z2083⟩,Z3045⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5008 u76 76),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1413,Z5990,Z1413,Z1413⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z7351,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,Z3463⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5163 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6310 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2510 113),Z7490,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4595 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),(R Z6672 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u63 Z2802 63)⟩,⟨⟨Z287,(R (R Z4899 u62 62) u126 126),Z287,Z287⟩,⟨(R u93 Z1293 93),Z5720,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2162,(R (R Z6944 u16 16) u80 80),Z2162,Z2162⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z466,(R Z5043 u76 76),Z466,Z466⟩,⟨(R u60 Z1432 60),Z6048,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2320 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3589⟩,⟨⟨Z722,(R Z5225 u100 100),Z722,Z722⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6356 u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R Z7567 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4734 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1145 u88 88),Z5577,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1970,(R (R Z6784 u16 16) u80 80),Z1970,Z1970⟩,(R u40 Z2856 40)⟩,⟨⟨Z308,(R (R (R Z4935 u62 62) u76 76) u126 126),Z308,Z308⟩,⟨Z1353,(R (R Z5770 u100 100) u106 106),Z1353,Z1353⟩,⟨Z2229,Z7134,Z2229,Z2229⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z513,Z5091,Z513,Z513⟩,⟨(R u93 Z1484 93),(R Z6124 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5264,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6404 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),(R Z7667 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4773,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1195 u88 88),(R Z5632 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6819 u88 88),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u113 Z2939 113)⟩,⟨⟨Z343,(R Z4979 u76 76),Z343,Z343⟩,⟨Z1390,(R (R (R Z5845 u62 62) u106 106) u126 126),Z1390,Z1390⟩,⟨Z2249,Z7238,Z2249,Z2249⟩,Z3413⟩,⟨⟨(R Z562 u76 76),Z5127,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),Z6224,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7455 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3715⟩,⟨⟨Z980,Z5426,Z980,Z980⟩,⟨Z1765,(R Z6470 u88 88),Z1765,Z1765⟩,⟨(R u60 Z2645 60),Z7720,(R u60 Z2645 60),(R u60 Z2645 60)⟩,(R (R Z4184 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4247 u62 62) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z988,(R Z5436 u106 106),Z988,Z988⟩,⟨(R Z1791 u39 39),(R Z6484 u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z7732 u64 64),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4799,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1200,(R (R Z5641 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u40 Z2044 40),Z6829,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z353,(R Z4985 u76 76),Z353,Z353⟩,⟨Z1396,Z5954,Z1396,Z1396⟩,⟨Z2255,Z7278,Z2255,Z2255⟩,Z3434⟩,⟨⟨Z573,Z5139,Z573,Z573⟩,⟨(R u29 Z1508 29),Z6270,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7471 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4553 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1005 20),(R (R Z5479 u62 62) u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u40 Z1831 40),Z6564,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2772,Z7821,Z2772,Z2772⟩⟩,⟨⟨Z267,(R Z4849 u100 100),Z267,Z267⟩,⟨(R u20 Z1220 20),(R (R (R Z5691 u62 62) u106 106) u126 126),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u109 Z2122 109),Z6869,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3054 60)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z5016 u76 76) u100 100),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1419,Z6008,Z1419,Z1419⟩,⟨(R u45 Z2302 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3512⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5179,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6326 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2515 113),(R Z7506 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4651 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R (R Z5540 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u40 Z1928 40),(R (R Z6733 u16 16) u80 80),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u103 Z2819 103)⟩,⟨⟨Z292,(R (R Z4911 u76 76) u100 100),Z292,Z292⟩,⟨Z1323,(R (R (R Z5736 u62 62) u106 106) u126 126),Z1323,Z1323⟩,⟨Z2209,(R Z6975 u88 88),Z2209,Z2209⟩,(R u63 Z3229 63)⟩,⟨⟨Z476,Z5058,Z476,Z476⟩,⟨(R (R Z1462 u76 76) u124 124),Z6058,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2325 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3615⟩,⟨⟨(R Z771 u80 80),Z5238,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1645,Z6366,Z1645,Z1645⟩,⟨(R u113 Z2552 113),(R Z7617 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4742 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,Z5599,Z1155,Z1155⟩,⟨Z1975,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1975,Z1975⟩,Z2877⟩,⟨⟨Z329,(R Z4957 u76 76),Z329,Z329⟩,⟨Z1358,(R Z5779 u100 100),Z1358,Z1358⟩,⟨Z2238,(R (R Z7191 u16 16) u80 80),Z2238,Z2238⟩,Z3325⟩,⟨⟨Z536,(R Z5108 u106 106),Z536,Z536⟩,⟨(R u93 Z1489 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),(R (R Z7441 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3656⟩,⟨⟨Z908,(R (R Z5283 u62 62) u126 126),Z908,Z908⟩,⟨Z1723,Z6428,Z1723,Z1723⟩,⟨(R u113 Z2604 113),Z7691,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R (R Z4113 u62 62) u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4363 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z993 20),Z5445,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1815 u100 100),Z6510,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2682 49),Z7748,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4806 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1205,Z5654,Z1205,Z1205⟩,⟨(R u40 Z2048 40),Z6842,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u40 Z360 40),(R Z4991 u76 76),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1406,Z5976,Z1406,Z1406⟩,⟨(R u60 Z2259 60),(R (R Z7296 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3452⟩,⟨⟨Z580,(R Z5148 u100 100),Z580,Z580⟩,⟨(R u93 Z1531 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4563 u100 100) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1009 20),Z5499,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u40 Z1836 40),(R Z6600 u64 64),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2781 u126 126),Z7840,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z277,(R (R Z4857 u62 62) u126 126),Z277,Z277⟩,⟨(R u29 Z1260 29),(R (R Z5700 u62 62) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2150,(R (R Z6932 u16 16) u80 80),Z2150,Z2150⟩,(R u60 Z3061 60)⟩,⟨⟨(R u65 Z440 65),(R Z5023 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1425,Z6024,Z1425,Z1425⟩,⟨(R u109 Z2313 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3560⟩,⟨⟨(R Z694 u16 16),(R (R Z5188 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),Z7517,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4685 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1127,(R Z5552 u106 106),Z1127,Z1127⟩,⟨(R u40 Z1940 40),Z6766,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u103 Z2832 103)⟩,⟨⟨Z296,(R (R (R Z4919 u62 62) u76 76) u126 126),Z296,Z296⟩,⟨Z1335,Z5743,Z1335,Z1335⟩,⟨Z2217,Z6994,Z2217,Z2217⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z502,Z5062,Z502,Z502⟩,⟨(R u29 Z1468 29),Z6078,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3619⟩,⟨⟨Z776,Z5247,Z776,Z776⟩,⟨(R (R Z1656 u80 80) u88 88),Z6380,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R Z7638 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1170,(R Z5608 u100 100),Z1170,Z1170⟩,⟨(R u103 Z2021 103),Z6800,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R u103 Z333 103),(R Z4966 u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1380,(R (R Z5805 u62 62) u126 126),Z1380,Z1380⟩,⟨Z2242,(R (R Z7196 u16 16) u80 80),Z2242,Z2242⟩,Z3339⟩,⟨⟨Z555,(R (R Z5113 u62 62) u126 126),Z555,Z555⟩,⟨(R u93 Z1493 93),(R Z6186 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R (R Z7446 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3689⟩,⟨⟨(R Z931 u84 84),(R (R Z5301 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1737,(R Z6448 u64 64),Z1737,Z1737⟩,⟨(R u113 Z2614 113),Z7703,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4431 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z997 20),Z5458,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1822,Z6536,Z1822,Z1822⟩,⟨Z2731,(R Z7758 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z247,(R Z4819 u106 106),Z247,Z247⟩,⟨Z1209,(R Z5663 u100 100),Z1209,Z1209⟩,⟨(R u40 (R Z2053 u39 39) 40),(R Z6847 u64 64),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,(R u63 Z3016 63)⟩,⟨⟨(R u40 Z369 40),(R Z5003 u76 76),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1410,(R Z5984 u88 88),Z1410,Z1410⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z7323,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,Z3458⟩,⟨⟨(R Z590 u16 16),(R Z5158 u106 106),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4581 u62 62) u100 100) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z5521,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,Z6664,Z1871,Z1871⟩,(R Z2786 u126 126)⟩,⟨⟨Z284,(R (R (R Z4887 u62 62) u106 106) u126 126),Z284,Z284⟩,⟨(R u93 Z1286 93),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,(R (R Z6937 u16 16) u80 80),Z2158,Z2158⟩,(R u60 Z3068 60)⟩,⟨⟨Z455,(R (R Z5038 u76 76) u106 106),Z455,Z455⟩,⟨(R u60 Z1429 60),Z6034,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2317 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3570⟩,⟨⟨(R Z719 u80 80),(R (R Z5220 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1606,Z6350,Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z7547,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4715 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1142 u88 88),(R Z5567 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1967,Z1967⟩,Z2844⟩,⟨⟨Z300,(R (R Z4930 u76 76) u106 106),Z300,Z300⟩,⟨Z1347,(R Z5757 u100 100),Z1347,Z1347⟩,⟨Z2223,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2223,Z2223⟩,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5069,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1475 29),Z6090,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2336 45),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5256 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6392,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),(R Z7646 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z4043 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4770,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1190,(R Z5618 u106 106),Z1190,Z1190⟩,⟨(R (R u103 Z2025 103) u104 104),Z6811,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z340,(R Z4973 u76 76),Z340,Z340⟩,⟨Z1385,(R Z5839 u106 106),Z1385,Z1385⟩,⟨Z2246,(R (R Z7200 u16 16) u80 80),Z2246,Z2246⟩,Z3382⟩,⟨⟨(R Z559 u76 76),Z5122,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1497 93),Z6208,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3707⟩,⟨⟨(R u20 Z941 20),(R Z5421 u100 100),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1761 u100 100),(R Z6458 u88 88),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2626,Z7716,Z2626,Z2626⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4527 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1001 20),(R Z5464 u100 100),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1827,Z6550,Z1827,Z1827⟩,⟨Z2757,Z7782,Z2757,Z2757⟩⟩,⟨⟨Z262,(R (R Z4836 u62 62) u126 126),Z262,Z262⟩,⟨(R u20 Z1214 20),(R Z5673 u106 106),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u45 Z2084 45),(R Z6855 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R Z5010 u62 62) u76 76) u126 126),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1414,Z5992,Z1414,Z1414⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),Z7355,(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124)⟩,Z3465⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5172 u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1564 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z7494,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4596 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R Z5532 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6708 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u63 Z2805 63)⟩,⟨⟨Z288,(R Z4904 u76 76),Z288,Z288⟩,⟨Z1304,(R (R Z5723 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2189,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2189,Z2189⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z471,(R (R (R Z5045 u62 62) u76 76) u126 126),Z471,Z471⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6050,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2321 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3591⟩,⟨⟨Z724,(R Z5228 u106 106),Z724,Z724⟩,⟨(R (R Z1630 u16 16) u64 64),Z6358,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7577 u64 64) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4736 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1146,(R (R Z5579 u62 62) u126 126),Z1146,Z1146⟩,⟨(R Z1971 u104 104),(R (R Z6786 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u40 Z2859 40)⟩,⟨⟨Z317,(R Z4952 u76 76),Z317,Z317⟩,⟨Z1354,(R (R (R (R Z5772 u62 62) u100 100) u106 106) u126 126),Z1354,Z1354⟩,⟨Z2230,(R Z7136 u64 64),Z2230,Z2230⟩,Z3319⟩,⟨⟨Z518,Z5093,Z518,Z518⟩,⟨(R u93 Z1485 93),Z6130,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5266 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6410,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),(R Z7668 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z4073 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4775,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1196 u88 88),(R Z5633 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2029 103),(R Z6820 u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2942⟩,⟨⟨(R u103 Z344 103),(R Z4980 u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1391,(R (R (R Z5848 u62 62) u106 106) u126 126),Z1391,Z1391⟩,⟨(R u60 Z2250 60),Z7239,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3424⟩,⟨⟨(R Z563 u76 76),(R Z5128 u100 100),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2467,(R (R Z7459 u16 16) u80 80),Z2467,Z2467⟩,Z3716⟩,⟨⟨(R Z983 u84 84),(R (R Z5429 u62 62) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1786 u39 39),(R Z6472 u88 88),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7721,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z4200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24171 ok24171)
