import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s22877 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 123158389325854) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674276) (lf 864786790262095902) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309215443) (lf 140754334449752) (lf 16309215443) (lf 16309215443)) (node (lf 1135041811574325428) (lf 1107994367903711280) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5167751181) (lf 1135019264605519939) (lf 5167751181) (lf 5167751181)) (node (lf 101716973740197) (lf 810742498443296812) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106505241) (lf 1153055654421626892) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293453) (lf 9076861041537218084932) (lf 3293453) (lf 3293453))) (node (node (lf 954862087250813074) (lf 8264952072126085890064) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1548467) (lf 918834387058524214) (lf 1548467) (lf 1548467)) (node (lf 17248821471) (lf 1153022669609173012) (lf 17248821471) (lf 17248821471)) (lf 3440973)) (node (node (lf 532497) (lf 7895990173451506008088) (lf 532497) (lf 532497)) (node (lf 46734412128261) (lf 127553751859214) (lf 46734412128261) (lf 46734412128261)) (node (lf 68727060930605) (lf 8707691955289546227748) (lf 68727060930605) (lf 68727060930605)) (lf 783715955024183312))) (node (node (node (lf 1089541) (lf 94568939372588) (lf 1089541) (lf 1089541)) (node (lf 91277957880799342247591950) (lf 100060390408222) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 134704738771155) (lf 6789041407241773760524) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986683961) (lf 1108016358136594480) (lf 7986683961) (lf 7986683961))) (node (node (lf 43433863667727) (lf 6641512492847125954576) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772796951) (lf 9298113870836938735660) (lf 31339772796951) (lf 31339772796951)) (node (lf 761939) (lf 972855590743572494) (lf 761939) (lf 761939)) (node (lf 3244321) (lf 9076861042636729712710) (lf 3244321) (lf 3244321))) (node (node (lf 118209782161559) (lf 864770300809052176) (lf 118209782161559) (lf 118209782161559)) (node (lf 532541) (lf 954868679756595264) (lf 532541) (lf 532541)) (node (lf 1990891) (lf 1153055654958497812) (lf 1990891) (lf 1990891)) (lf 3490135)) (node (node (lf 12148121765) (lf 7896026202248525037592) (lf 12148121765) (lf 12148121765)) (node (lf 126457193447558) (lf 140754333892628) (lf 126457193447558) (lf 126457193447558)) (node (lf 1135037413527748780) (lf 1153052357497307172) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 79172353941520))) (node (node (node (lf 2617368583) (lf 95668451278894) (lf 2617368583) (lf 2617368583)) (node (lf 62125695688721) (lf 116553870278686) (lf 62125695688721) (lf 62125695688721)) (node (lf 9003002018649834291348) (lf 828739301008605196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304224719085) (lf 9076689898154307928120) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3288473613) (lf 79170071937040) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322647) (lf 7822338317239982850094) (lf 135802505322647) (lf 135802505322647)) (node (lf 2056395) (lf 1044943974731137038) (lf 2056395) (lf 2056395)) (node (lf 3359023) (lf 1153052360986968152) (lf 3359023) (lf 3359023))) (node (node (lf 3825410069) (lf 8265105194513416765456) (lf 3825410069) (lf 3825410069)) (node (lf 4228309039) (lf 112157702864972) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 8781478923887937257494) (lf 16443613413) (lf 16443613413)) (lf 3408241)) (node (node (lf 1515687) (lf 7896125281440327368728) (lf 1515687) (lf 1515687)) (node (lf 12249124504285601153036) (lf 138004279902246) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 131407344877742) (lf 1044943976341749798) (lf 131407344877742) (lf 131407344877742)) (lf 918817891968114712))) (node (node (node (lf 1187973) (lf 105557948653632) (lf 1187973) (lf 1187973)) (node (lf 16308953267) (lf 116555749425182) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 9002902897670079692812) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304157438144) (lf 1044943978355015748) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1220629) (lf 9297933711458680799248) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 918833285130944564) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 1153052356020912142) (lf 14832804045) (lf 14832804045)) (lf 3506491)) (node (node (lf 761869) (lf 1008889885857398808) (lf 761869) (lf 761869)) (node (lf 1153027620231151800) (lf 85221546786828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577847527) (lf 140753058840598) (lf 16577847527) (lf 16577847527)) (lf 3506557)) (node (node (lf 26941055131685) (lf 9298167903037351002136) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322848423038629232654) (lf 140754334187576) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679221) (lf 1071957873766367280) (lf 7852679221) (lf 7852679221)) (lf 100060054863902)))) (node (node (node (node (lf 1335429) (lf 13087146014) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 963865983540641822) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 138004683096174) (lf 1744981) (lf 1744981)) (node (lf 974935) (lf 1071975465952673840) (lf 974935) (lf 974935))) (node (node (lf 95117487743109) (lf 7516831811) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025301) (lf 7527136367765052981292) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385289) (lf 7969669057857863204878) (lf 5973385289) (lf 5973385289)) (node (lf 3277079) (lf 1044953874094030918) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 819734301850910736) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 1008906379606097974) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942040) (lf 7969885233938512265236) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359055)) (node (node (lf 10625756967207314849808) (lf 6715425574329711493144) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1026937276964839618) (lf 1130534357884059662) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 110016382146554406048989228) (lf 7969885242734605287460) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 864780748316999696))) (node (node (node (lf 4630683653) (lf 1008900885470511148) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 100063074762782) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007239381) (lf 1152999579327774732) (lf 134705007239381) (lf 134705007239381)) (node (lf 1693418338862694456) (lf 7305793459875714990136) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 96216999387275) (lf 7822104113566684741648) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424767508503) (lf 1135001672419770412) (lf 65424767508503) (lf 65424767508503)) (node (lf 680011) (lf 140747018207246) (lf 680011) (lf 680011)) (node (lf 3260709) (lf 9076897071433748742214) (lf 3260709) (lf 3260709))) (node (node (lf 963853893275631750) (lf 79172353982480) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107765) (lf 9298122889031309770816) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 747680004737122326) (lf 1990819) (lf 1990819)) (lf 3473755)) (node (node (lf 1368103) (lf 7527136356769936703512) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1062934734277804054) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 891803990382477350) (lf 7584210991) (lf 7584210991)) (lf 83567380250648))) (node (node (node (lf 1171591) (lf 98966985883700) (lf 1171591) (lf 1171591)) (node (lf 62126769446929) (lf 138546787188766) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106488855) (lf 1062926485121531916) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513900345000124) (lf 8781623057767711047736) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1187981) (lf 79172353638416) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925142) (lf 95665028448302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 8707836058382994440206) (lf 6510321741) (lf 6510321741)) (node (lf 3211569) (lf 1099009166532313198) (lf 3211569) (lf 3211569))) (node (node (lf 12416393367) (lf 9298167898639304491024) (lf 12416393367) (lf 12416393367)) (node (lf 516143) (lf 116555749425230) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 7969876227838769135638) (lf 16443547813) (lf 16443547813)) (lf 3252619)) (node (node (lf 1908921) (lf 954846689524039704) (lf 1908921) (lf 1908921)) (node (lf 13758980237) (lf 140748629696550) (lf 13758980237) (lf 13758980237)) (node (lf 1657386792662171696) (lf 8781713119864653971494) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1008913529116033048))) (node (node (node (lf 1006739467) (lf 107215269249088) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 1135024762163740702) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 8781623033578455236620) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 1044953873959813188) (lf 3227907) (lf 3227907))) (node (node (lf 3556941829) (lf 783705505234534416) (lf 3556941829) (lf 3556941829)) (node (lf 12416639129) (lf 954862082686828596) (lf 12416639129) (lf 12416639129)) (node (lf 794719) (lf 9002749779680795328532) (lf 794719) (lf 794719)) (lf 3547567)) (node (node (lf 10551960982613777367054) (lf 774702703623634968) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140750441906360) (lf 127553751842828) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577781927) (lf 1153056754604359702) (lf 16577781927) (lf 16577781927)) (lf 3408255)) (node (node (lf 26941055082509) (lf 819749693805658142) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644899552838074382) (lf 138004280148036) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852433461) (lf 891820483057057840) (lf 7852433461) (lf 7852433461)) (lf 4832387102)))) (node (node (node (node (lf 1335431) (lf 783720904101576748) (lf 1335431) (lf 1335431)) (node (lf 61026184060967) (lf 864790088797028382) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327403610133) (lf 1071986464089030764) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805995245751) (lf 129757942218800) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7527046280383705464964) (lf 1008923977362178134) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936804533563976614036) (lf 94565516771372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288921) (lf 7969732108252646506510) (lf 6510288921) (lf 6510288921)) (node (lf 3473693) (lf 1153040265150922822) (lf 3473693) (lf 3473693))) (node (node (lf 30238650327059) (lf 8264961079325340647440) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466539) (lf 954868679756546112) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 8781623037976501747732) (lf 1925349) (lf 1925349)) (lf 3375445)) (node (node (lf 1368227) (lf 810731501045317656) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 85222083657748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127590605) (lf 9076689887159191650340) (lf 139104127590605) (lf 139104127590605)) (lf 79170072240144))) (node (node (node (lf 1351813) (lf 1135001675037114412) (lf 1351813) (lf 1351813)) (node (lf 1071961176664260750) (lf 105558351282206) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206597) (lf 6789140486433576091660) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056435) (lf 8781532985775163473976) (lf 2056435) (lf 2056435))) (node (node (lf 783705509597364358) (lf 9297843639466133225488) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104703966975552176150) (lf 7896026214343152943150) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056413) (lf 8707691943194918322190) (lf 2056413) (lf 2056413)) (node (lf 3211559) (lf 1099005866923688024) (lf 3211559) (lf 3211559))) (node (node (lf 963870385950048390) (lf 9298077826646756917264) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559221) (lf 112157702848584) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 891795194289455126) (lf 7315693605) (lf 7315693605)) (lf 3408225)) (node (node (lf 10847144912192639614982) (lf 9298023787849274884120) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772246155) (lf 882795697320525860) (lf 15772246155) (lf 15772246155)) (node (lf 7449927759) (lf 140748628820006) (lf 7449927759) (lf 7449927759)) (lf 783715955561054232))) (node (node (node (lf 11208351879) (lf 98966986162228) (lf 11208351879) (lf 11208351879)) (node (lf 11216124835161333678096) (lf 112157702848542) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103367511432038939215151174) (lf 7231952416195958210572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640652350) (lf 1099005864776204344) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5570224147) (lf 6715389541134645952528) (lf 5570224147) (lf 5570224147)) (node (lf 31339772813337) (lf 1008901981559586862) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369941) (lf 1099005861957632014) (lf 8389369941) (lf 8389369941)) (node (lf 3424565) (lf 140753999036534) (lf 3424565) (lf 3424565))) (node (node (lf 119309428007061) (lf 810731499300306968) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292335) (lf 1008922872280514644) (lf 12819292335) (lf 12819292335)) (node (lf 7449927751) (lf 1044943975268007958) (lf 7449927751) (lf 7449927751)) (lf 3449251)) (node (node (lf 3020251147) (lf 1134990677303214104) (lf 3020251147) (lf 3020251147)) (node (lf 15906611405) (lf 15570526256) (lf 15906611405) (lf 15906611405)) (node (lf 16577896691) (lf 1153052357631524902) (lf 16577896691) (lf 16577896691)) (lf 94568939094046))) (node (node (node (lf 11476787339) (lf 1008913531800387648) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 7084333445201925619756) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076770979996205891734) (lf 1108013061078171660) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3449251) (lf 9076770969544670511172) (lf 3449251) (lf 3449251))) (node (node (lf 99516071190675) (lf 783705507516235792) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526425) (lf 963869283820683316) (lf 12953526425) (lf 12953526425)) (node (lf 778319) (lf 1098959680723877908) (lf 778319) (lf 778319)) (lf 3211591)) (node (node (lf 794655) (lf 7895981166252251250712) (lf 794655) (lf 794655)) (node (lf 680003) (lf 1098963530625744908) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 891802890870849572) (lf 7449976939) (lf 7449976939)) (lf 3539327)) (node (node (lf 59926403915789) (lf 94563234840606) (lf 59926403915789) (lf 59926403915789)) (node (lf 15034056848) (lf 127556637646918) (lf 15034056848) (lf 15034056848)) (node (lf 139104664461525) (lf 1071964470836232240) (lf 139104664461525) (lf 139104664461525)) (lf 5235040286)))) (node (node (node (node (lf 1597579) (lf 864785697394393132) (lf 1597579) (lf 1597579)) (node (lf 61026049810471) (lf 1008905279020367902) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762089264516544363790356) (lf 140753864188020) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805928128694) (lf 1099008059235991600) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 43432789811215) (lf 138549404860528) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857884217955877012) (lf 9298077842039919706156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509721) (lf 7969741115451901263886) (lf 123709622509721) (lf 123709622509721)) (node (lf 3440927) (lf 1108013064970485830) (lf 3440927) (lf 3440927))) (node (node (lf 100615582834835) (lf 864770298527350800) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056363) (lf 1135012667535720512) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 140753058824212) (lf 1925351) (lf 1925351)) (lf 3539285)) (node (node (lf 10773132750418740527108) (lf 819738699897421848) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821732469624815622) (lf 1062934734143586324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135037413930598572) (lf 1153040262869221412) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 1008895936393117712))) (node (node (node (lf 11074183301) (lf 107214061289518) (lf 11074183301) (lf 11074183301)) (node (lf 26941189365777) (lf 105560632983582) (lf 26941189365777) (lf 26941189365777)) (node (lf 8117540287063797563540) (lf 9002749775282748817420) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1711436585663037500) (lf 1044943977549709368) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1187857) (lf 819734300642754576) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 864786793483468846) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826971) (lf 7969876223440722624526) (lf 1826971) (lf 1826971)) (node (lf 3326247) (lf 9003074076237361938520) (lf 3326247) (lf 3326247))) (node (node (lf 48929945346069) (lf 7896161305839299887120) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980091061) (lf 117655261069384) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 140747555078166) (lf 15906709733) (lf 15906709733)) (lf 3195245)) (node (node (lf 8486322024707295297670) (lf 83570400493592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 1071946881670430756) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 1153022670817132582) (lf 131407344877742) (lf 131407344877742)) (lf 864780748853870616))) (node (node (node (lf 10268844167) (lf 963870386754863158) (lf 10268844167) (lf 10268844167)) (node (lf 12282405043) (lf 123151745400862) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415315) (lf 1044942875085275148) (lf 135804250415315) (lf 135804250415315)) (node (lf 141304224555201) (lf 1153051259327840312) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 12013723795) (lf 774698305979777040) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 819754095744565300) (lf 4362543157) (lf 4362543157)) (node (lf 1024093) (lf 9076861011850404134926) (lf 1024093) (lf 1024093)) (node (lf 3424567) (lf 1153055660864077932) (lf 3424567) (lf 3424567))) (node (node (lf 1269899) (lf 918817891967811608) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779568176) (lf 698136016963354636) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040927463) (lf 8781623039076013375510) (lf 16040927463) (lf 16040927463)) (lf 3391869)) (node (node (lf 15772000427) (lf 8265105198911463276568) (lf 15772000427) (lf 15772000427)) (node (lf 43435743043599) (lf 134150821412912) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 891813885987192880) (lf 16309182643) (lf 16309182643)) (lf 107214061027358))) (node (node (node (lf 1155085) (lf 138546787188803) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 783720900679024684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106603593) (lf 9076861010750892507148) (lf 48934106603593) (lf 48934106603593)) (node (lf 3383707) (lf 1108013064836268100) (lf 3383707) (lf 3383707))) (node (node (lf 117108257235077) (lf 7527082309176361648144) (lf 117108257235077) (lf 117108257235077)) (node (lf 516139) (lf 864791189248278582) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 7305739396888977145876) (lf 1843297) (lf 1843297)) (lf 3457353)) (node (node (lf 6510092319) (lf 7084333434206809341976) (lf 6510092319) (lf 6510092319)) (node (lf 1728707) (lf 747682759824424974) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 1107975676205858852) (lf 15772246187) (lf 15772246187)) (lf 79169333739536)) (node (node (lf 95119232770189) (lf 94565516541982) (lf 95119232770189) (lf 95119232770189)) (node (lf 7718215763) (lf 140750777180230) (lf 7718215763) (lf 7718215763)) (node (lf 1135041812513980596) (lf 127556636950576) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 117653516083230))))) (node (node (node (node (node (lf 1106053) (lf 7516479518) (lf 1106053) (lf 1106053)) (node (lf 1062944631225090188) (lf 95662343831582) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 129757942603884) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 140750776483888) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 117653516173379) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 9297969755648862617644) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401625) (lf 6124994650483552600078) (lf 5973401625) (lf 5973401625)) (node (lf 3162383) (lf 1153051260133146692) (lf 3162383) (lf 3162383))) (node (node (lf 7822230218758660702340) (lf 810727105280507920) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548459) (lf 100063074959414) (lf 1548459) (lf 1548459)) (node (lf 15101305049) (lf 7969876226739257507860) (lf 15101305049) (lf 15101305049)) (lf 3457357)) (node (node (lf 794641) (lf 8264925054926368129048) (lf 794641) (lf 794641)) (node (lf 97926681115941660810297348) (lf 138004279705614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129722466349) (lf 9076626836764408348708) (lf 62129722466349) (lf 62129722466349)) (lf 878297594512916496))) (node (node (node (lf 2483134469) (lf 107213927071788) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122169870) (lf 100060793061406) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470319301) (lf 7969633027961332547596) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852466233) (lf 140753461166128) (lf 7852466233) (lf 7852466233))) (node (node (lf 81604190059559036492267526) (lf 7084234350616960499728) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 65424767508531) (lf 963864885774172204) (lf 65424767508531) (lf 65424767508531)) (node (lf 761931) (lf 127552878673934) (lf 761931) (lf 761931)) (node (lf 3178789) (lf 1153051260267364422) (lf 3178789) (lf 3178789))) (node (node (lf 118209782145171) (lf 79170072281104) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389140541) (lf 105560633098304) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 7305649325995941199894) (lf 1925315) (lf 1925315)) (lf 3359067)) (node (node (lf 11611185285) (lf 8264961083723387158552) (lf 11611185285) (lf 11611185285)) (node (lf 1035945575395639430) (lf 85222217875478) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 1153055656032239652) (lf 1957999) (lf 1957999)) (lf 1134996725959720976))) (node (node (node (lf 4764852231) (lf 107214061568046) (lf 4764852231) (lf 4764852231)) (node (lf 35737416605713) (lf 117653516124190) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761367) (lf 891789696731316236) (lf 1761367) (lf 1761367)) (node (lf 141304224719037) (lf 1153030368606601272) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9731956877) (lf 954842291477135376) (lf 9731956877) (lf 9731956877)) (node (lf 135801968320663) (lf 918829989012013102) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 9076689875064563744782) (lf 1663131) (lf 1663131)) (node (lf 3457327) (lf 1153056759033544792) (lf 3457327) (lf 3457327))) (node (node (lf 5972893717) (lf 963849492611383312) (lf 5972893717) (lf 5972893717)) (node (lf 4228309023) (lf 954875278705459276) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 9076626829067826954262) (lf 15906676933) (lf 15906676933)) (lf 3457393)) (node (node (lf 1908903) (lf 8265060162915189489688) (lf 1908903) (lf 1908903)) (node (lf 12249124504285601103884) (lf 1062940781927301158) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129856946225) (lf 8707836071577133973542) (lf 62129856946225) (lf 62129856946225)) (lf 107212584894488))) (node (node (node (lf 1253509) (lf 107215269199936) (lf 1253509) (lf 1253509)) (node (lf 16308920467) (lf 1135023662652096542) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 1153030365653811212) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248813248) (lf 9002902928456405270596) (lf 17248813248) (lf 17248813248))) (node (node (lf 5704425491) (lf 6715398548333900709904) (lf 5704425491) (lf 5704425491)) (node (lf 101717107974297) (lf 1008905279020531764) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353237) (lf 1044917586854330388) (lf 16980353237) (lf 16980353237)) (lf 3522875)) (node (node (lf 1279072875734794252) (lf 83570400149528) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1153027620231151800) (lf 828747552983023628) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 9076861016248450646038) (lf 16040911047) (lf 16040911047)) (lf 3539325)) (node (node (lf 59926672416811) (lf 1134990677303492632) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322920480632667160590) (lf 972885282054144068) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389566549) (lf 1098979471933243440) (lf 8389566549) (lf 8389566549)) (lf 105564055535646)))) (node (node (node (node (lf 1597573) (lf 138549404860446) (lf 1597573) (lf 1597573)) (node (lf 26941189349415) (lf 1008901980485435422) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158341) (lf 138005219967094) (lf 64327135158341) (lf 64327135158341)) (node (lf 974903) (lf 1098997064119550000) (lf 974903) (lf 974903))) (node (node (lf 112711552868493) (lf 13087146062) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996881045) (lf 8265006130714777223212) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972287513) (lf 8781325797102559870990) (lf 48933972287513) (lf 48933972287513)) (node (lf 3375389) (lf 8707836089169320017990) (lf 3375389) (lf 3375389))) (node (node (lf 30238650343447) (lf 7527091316375616405520) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564843) (lf 1135007169977909302) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 1044943975133790228) (lf 843877) (lf 843877)) (lf 3408207)) (node (node (lf 303139) (lf 7084360455804573614104) (lf 303139) (lf 303139)) (node (lf 954875284410613892) (lf 1098963530759962638) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 139104127639757) (lf 1044943976207532068) (lf 139104127639757) (lf 139104127639757)) (lf 864770297789153296))) (node (node (node (lf 4630814725) (lf 1008913530458210348) (lf 4630814725) (lf 4630814725)) (node (lf 855780147877691534) (lf 1135007169977434142) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771141) (lf 8707529812508821061644) (lf 134704738771141) (lf 134704738771141)) (node (lf 206716105588792) (lf 7969876246530466807864) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 96216999387271) (lf 7895891089861657165840) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424633159703) (lf 810743597954924590) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154291384394) (lf 7231952417295469838350) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3309861) (lf 1153056757825585222) (lf 3309861) (lf 3309861))) (node (node (lf 963870386017198226) (lf 1134986279256653840) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 499757) (lf 1008911877164236864) (lf 499757) (lf 499757)) (node (lf 8929278100447367282850) (lf 7969741119849947774998) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490139)) (node (node (lf 10846928735012479320070) (lf 864774696573861912) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302231115) (lf 1107970730551590934) (lf 5302231115) (lf 5302231115)) (node (lf 62129856700463) (lf 972868784883105830) (lf 62129856700463) (lf 62129856700463)) (lf 107212584501272))) (node (node (node (lf 1237127) (lf 954870335466537012) (lf 1237127) (lf 1237127)) (node (lf 11215908654132681342992) (lf 112155421147166) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65426915254295) (lf 1098955282677366796) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445872513899808129212) (lf 9002983986652628320312) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1204243) (lf 1134986279256309776) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1135002771931119662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 8781623034677966864398) (lf 8389402717) (lf 8389402717)) (node (lf 3244337) (lf 140753462165614) (lf 3244337) (lf 3244337))) (node (node (lf 14563877015) (lf 1134986279256981520) (lf 14563877015) (lf 14563877015)) (node (lf 516127) (lf 117655261069390) (lf 516127) (lf 516127)) (node (lf 15369543845) (lf 1044942875756363798) (lf 15369543845) (lf 15369543845)) (lf 3375481)) (node (node (lf 127555698213028) (lf 963853888912998424) (lf 127555698213028) (lf 127555698213028)) (node (lf 14832738501) (lf 140754334040102) (lf 14832738501) (lf 14832738501)) (node (lf 202317723713584) (lf 9076861025044543668262) (lf 202317723713584) (lf 202317723713584)) (lf 89620399128600))) (node (node (node (lf 9597722763) (lf 954870336271843392) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 123152819290142) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571270) (lf 9002983962463372509196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293443) (lf 8707836088069808390212) (lf 3293443) (lf 3293443))) (node (node (lf 5704425477) (lf 7822203192758487072784) (lf 5704425477) (lf 5704425477)) (node (lf 12953526453) (lf 98963563331636) (lf 12953526453) (lf 12953526453)) (node (lf 6376054863) (lf 882786895388868628) (lf 6376054863) (lf 6376054863)) (lf 3227973)) (node (node (lf 253977) (lf 7527046284777389129752) (lf 253977) (lf 253977)) (node (lf 565315) (lf 138004279689228) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1153012775078117412) (lf 15503777959) (lf 15503777959)) (lf 3441023)) (node (node (lf 59926672416805) (lf 864785690750451742) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101173905) (lf 1071964473856475204) (lf 15101173905) (lf 15101173905)) (node (lf 68727329169461) (lf 972885277557686320) (lf 68727329169461) (lf 68727329169461)) (lf 112155286593566)))) (node (node (node (node (lf 1597575) (lf 878297596391964716) (lf 1597575) (lf 1597575)) (node (lf 34637904994319) (lf 98960878764062) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132995510293) (lf 140754334613612) (lf 51132995510293) (lf 51132995510293)) (node (lf 135805189939383) (lf 130857453862960) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 918828891447050372) (lf 117655261069379) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 7822338316140471222316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973286937) (lf 1153011674090078222) (lf 5973286937) (lf 5973286937)) (node (lf 3490077) (lf 1062977068696698950) (lf 3490077) (lf 3490077))) (node (node (lf 47832447049751) (lf 819734304535265296) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 963875879145504832) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 9002983966861419020308) (lf 1990885) (lf 1990885)) (lf 3391829)) (node (node (lf 1400995) (lf 8264952076524132401176) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 882790749048438804) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 8707836070477622345764) (lf 139104127590573) (lf 139104127590573)) (lf 107212048023568))) (node (node (node (lf 1613957) (lf 810743601377476654) (lf 1613957) (lf 1613957)) (node (lf 1071961176664227982) (lf 954868679756480542) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330671253) (lf 7231862344203410636812) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056427) (lf 9002893914660080746552) (lf 2056427) (lf 2056427))) (node (node (lf 95667176464522) (lf 774698303697960976) (lf 95667176464522) (lf 95667176464522)) (node (lf 93696104730989123407757334) (lf 819750797209681966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810587) (lf 8781478919489890746382) (lf 1810587) (lf 1810587)) (node (lf 3227943) (lf 1108013066178445400) (lf 3227943) (lf 3227943))) (node (node (lf 1253401) (lf 954842291477528592) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 7516831816) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 972859988790083606) (lf 7852564549) (lf 7852564549)) (lf 3514795)) (node (node (lf 12282355879) (lf 918817891968155672) (lf 12282355879) (lf 12282355879)) (node (lf 1053954476615417994) (lf 127554355945508) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927727) (lf 7231952430489609371686) (lf 7449927727) (lf 7449927727)) (lf 878297595049787416))) (node (node (node (lf 13355835527) (lf 1135006073083625524) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 1135019264605519902) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 7969822179145682452492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014640521278) (lf 1108013064030961720) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10134659219) (lf 7084324422609508073488) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 1135002771931398190) (lf 3825655861) (lf 3825655861)) (node (lf 761941) (lf 1108013061212389390) (lf 761941) (lf 761941)) (node (lf 3522869) (lf 9076870070726705397868) (lf 3522869) (lf 3522869))) (node (node (lf 14564139161) (lf 819738698689265688) (lf 14564139161) (lf 14564139161)) (node (lf 105565935550638) (lf 1135023662652325972) (lf 105565935550638) (lf 105565935550638)) (node (lf 7449927719) (lf 1153030366324899862) (lf 7449927719) (lf 7449927719)) (lf 3187075)) (node (node (lf 90068884478223274941366282) (lf 8265096191712208519192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480269) (lf 16846225456) (lf 15906480269) (lf 15906480269)) (node (lf 16443662547) (lf 9076897053841562697766) (lf 16443662547) (lf 16443662547)) (lf 107213926793246))) (node (node (node (lf 13624270987) (lf 105564055928896) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299813) (lf 7527055302971760164908) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798002144061472918) (lf 140753058758668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3482023) (lf 1153040265016705092) (lf 3482023) (lf 3482023))) (node (node (lf 117108257235091) (lf 9297942718657935556624) (lf 117108257235091) (lf 117108257235091)) (node (lf 864792845495992472) (lf 1008905280094470196) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6375989279) (lf 1107966880112836628) (lf 6375989279) (lf 6375989279)) (lf 3227975)) (node (node (lf 2080579601) (lf 8264916047727113371672) (lf 2080579601) (lf 2080579601)) (node (lf 1614019) (lf 140747891376140) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 972867685371478052) (lf 16040960235) (lf 16040960235)) (lf 734170311808974864)) (node (node (lf 90673421238059478307651620) (lf 954857684640038942) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1835152) (lf 138004280164422) (lf 1835152) (lf 1835152)) (node (lf 139104664461493) (lf 1098986069003108400) (lf 139104664461493) (lf 139104664461493)) (lf 13086867486)))) (node (node (node (node (lf 1335443) (lf 878307491996762156) (lf 1335443) (lf 1335443)) (node (lf 61026049810447) (lf 98963563118622) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762974726248130400632852) (lf 140754334679156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805122822326) (lf 1108015258624950320) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 43433863553039) (lf 684626310210977808) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002857885867424645268) (lf 94565516820524) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622493337) (lf 1153012773601722382) (lf 123709622493337) (lf 123709622493337)) (node (lf 3473695) (lf 140753059233862) (lf 3473695) (lf 3473695))) (node (node (lf 118207768879251) (lf 7822284257551779889168) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150015983770) (lf 918839882334961728) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 9076861015148939018260) (lf 1990887) (lf 1990887)) (lf 3359063)) (node (node (lf 10773348927599370608674) (lf 7527091320773662916632) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217821735768159698950) (lf 1071941933398343700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1067481769849749676) (lf 8781713118765142343716) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1008913528579162128))) (node (node (node (lf 13221666949) (lf 954858789453594670) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688749) (lf 1135012667535654942) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834406036) (lf 1153011673955860492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436585662906428) (lf 8707755016679445807160) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1140973581) (lf 864770297587548176) (lf 1140973581) (lf 1140973581)) (node (lf 135801968418967) (lf 95662746697774) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 1044942875219492878) (lf 1728715) (lf 1728715)) (node (lf 3326251) (lf 9076861052532334362712) (lf 3326251) (lf 3326251))) (node (node (lf 3825410071) (lf 8265096187314162008080) (lf 3825410071) (lf 3825410071)) (node (lf 16980091053) (lf 123152819290184) (lf 16980091053) (lf 16980091053)) (node (lf 16443580645) (lf 7305739397988488773654) (lf 16443580645) (lf 16443580645)) (lf 3244397)) (node (node (lf 12416508069) (lf 1134990677303164952) (lf 12416508069) (lf 12416508069)) (node (lf 12249124504285601153092) (lf 140754334023716) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 131407344877742) (lf 7969876236634862157862) (lf 131407344877742) (lf 131407344877742)) (lf 864774695835664408))) (node (node (node (lf 1187975) (lf 1008906383028650038) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 7516831774) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 7969885229540465754124) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249042656) (lf 9076870042139403075640) (lf 17249042656) (lf 17249042656))) (node (node (lf 14161207443) (lf 7822194185559232315408) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 864790089333997620) (lf 3825639449) (lf 3825639449)) (node (lf 15101305045) (lf 1153051256509267982) (lf 15101305045) (lf 15101305045)) (node (lf 3506487) (lf 1153056760375722092) (lf 3506487) (lf 3506487))) (node (node (lf 172045) (lf 83568118448152) (lf 172045) (lf 172045)) (node (lf 141300197744825) (lf 698139315498287116) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577798375) (lf 9076770944255903072278) (lf 16577798375) (lf 16577798375)) (lf 3416479)) (node (node (lf 11745452171) (lf 963853890657894424) (lf 11745452171) (lf 11745452171)) (node (lf 52232104501263) (lf 135250333057072) (lf 52232104501263) (lf 52232104501263)) (node (lf 9224480056519836713138) (lf 972878680487821360) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 98966985670686))) (node (node (node (lf 5167489035) (lf 112155421147203) (lf 5167489035) (lf 5167489035)) (node (lf 93091568025198314593337364) (lf 9297942734051098345516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401685) (lf 9076870017950147264524) (lf 5973401685) (lf 5973401685)) (node (lf 3178765) (lf 140753059217476) (lf 3178765) (lf 3178765))) (node (node (lf 117110136316053) (lf 810727102998806544) (lf 117110136316053) (lf 117110136316053)) (node (lf 417835) (lf 7896071254737473241142) (lf 417835) (lf 417835)) (node (lf 6510338137) (lf 7969822183543728963604) (lf 6510338137) (lf 6510338137)) (lf 3244363)) (node (node (lf 204817) (lf 783709902878392344) (lf 204817) (lf 204817)) (node (lf 1613893) (lf 1130494775464869902) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 140748494602276) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 107212047630352)) (node (node (lf 130303739125925) (lf 1135001672419213342) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 140754334302278) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513849524) (lf 1062958370958917680) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 117660831105054))))) (node (node (node (node (node (lf 1138821) (lf 10939662366) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674252) (lf 95662746484766) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309182611) (lf 138004548878444) (lf 16309182611) (lf 16309182611)) (node (lf 7986896983) (lf 127557845057584) (lf 7986896983) (lf 7986896983))) (node (node (lf 95117487743115) (lf 123151745400899) (lf 95117487743115) (lf 95117487743115)) (node (lf 103916265447589) (lf 819749697698054188) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287332425) (lf 675618012652552206) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 1153052359644790852) (lf 3244303) (lf 3244303))) (node (node (lf 954862087049461892) (lf 9297969740255699828752) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 954863184077553718) (lf 1548443) (lf 1548443)) (node (lf 17248821469) (lf 1044942875622146068) (lf 17248821469) (lf 17248821469)) (lf 3490125)) (node (node (lf 794689) (lf 783709905562746904) (lf 794689) (lf 794689)) (node (lf 97926681115943859833552900) (lf 1062934733740933134) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68726792429645) (lf 1153022670682914852) (lf 68726792429645) (lf 68726792429645)) (lf 810737552788455440))) (node (node (node (lf 4630618117) (lf 954857689941966892) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122137102) (lf 954863182198259742) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 117112149942421) (lf 8781289767206029213708) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716105818200) (lf 1108019656671526960) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 81605370651179753903570950) (lf 684626313029550096) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 31339772698647) (lf 9298122878036193493036) (lf 31339772698647) (lf 31339772698647)) (node (lf 778323) (lf 1071934784022118414) (lf 778323) (lf 778323)) (node (lf 3195173) (lf 9076870049835984470086) (lf 3195173) (lf 3195173))) (node (node (lf 118209782145159) (lf 963849490866438160) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074925) (lf 1135012667535769664) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 7969732112650693017622) (lf 1925283) (lf 1925283)) (lf 3391835)) (node (node (lf 15369347237) (lf 819738702581776408) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 127553751924758) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929871) (lf 828753594659766310) (lf 62129856929871) (lf 62129856929871)) (lf 1134986279256612880))) (node (node (node (lf 2617434119) (lf 1135002774548742190) (lf 2617434119) (lf 2617434119)) (node (lf 62126769446957) (lf 123151745351710) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106587207) (lf 972854491231944716) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304224653533) (lf 1044953873154506808) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 9731956877) (lf 963849490866094096) (lf 9731956877) (lf 9731956877)) (node (lf 7010591510958326464662) (lf 963865983540903982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956932425629850) (lf 1153030365788028942) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522863) (lf 1108015266275442796) (lf 3522863) (lf 3522863))) (node (node (lf 5973155865) (lf 9298122862643030704144) (lf 5973155865) (lf 5973155865)) (node (lf 516151) (lf 963882477960216652) (lf 516151) (lf 516151)) (node (lf 15906676901) (lf 1153022669743390742) (lf 15906676901) (lf 15906676901)) (lf 3482023)) (node (node (lf 1515685) (lf 918817894384107544) (lf 1515685) (lf 1515685)) (node (lf 13758980293) (lf 1071947981182058534) (lf 13758980293) (lf 13758980293)) (node (lf 202317723713644) (lf 8781623047872106397734) (lf 202317723713644) (lf 202317723713644)) (lf 954846689523949592))) (node (node (node (lf 1253521) (lf 918839882200670272) (lf 1253521) (lf 1253521)) (node (lf 8929043885775664726162) (lf 1008923970718318622) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 1044953870201716748) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304157438144) (lf 9076689904751377694788) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 3556974613) (lf 7084333429808762830864) (lf 3556974613) (lf 3556974613)) (node (lf 12953526455) (lf 98963563282484) (lf 12953526455) (lf 12953526455)) (node (lf 16980353229) (lf 8707538824106122330132) (lf 16980353229) (lf 16980353229)) (lf 3350935)) (node (node (lf 2080563215) (lf 1134990677302820888) (lf 2080563215) (lf 2080563215)) (node (lf 140750441922748) (lf 882790748511567884) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040911015) (lf 1153051257046138902) (lf 16040911015) (lf 16040911015)) (lf 3359103)) (node (node (lf 24741897609229) (lf 783720896249823262) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920488879339945998) (lf 1130522266879852612) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389566517) (lf 1107986671322202160) (lf 8389566517) (lf 8389566517)) (lf 105557613084702)))) (node (node (node (node (lf 1138823) (lf 138546787147806) (lf 1138823) (lf 1138823)) (node (lf 26941189349391) (lf 95665028186142) (lf 26941189349391) (lf 26941189349391)) (node (lf 46734814781461) (lf 17181769883) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 1108004263508508720) (lf 7986667575) (lf 7986667575))) (node (node (lf 774698310208405636) (lf 138546787237955) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702859460757) (lf 864785693971841068) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973385241) (lf 9076473702282449567758) (lf 5973385241) (lf 5973385241)) (node (lf 3391773) (lf 8781623065464292442182) (lf 3391773) (lf 3391773))) (node (node (lf 47830836387863) (lf 819734302253563920) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564827) (lf 918839882200711232) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 1044953870738587668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457359)) (node (node (lf 319523) (lf 810731500642664472) (lf 319523) (lf 319523)) (node (lf 1026932878448541828) (lf 140754333843470) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104127639725) (lf 8707755005684329529380) (lf 139104127639725) (lf 139104127639725)) (lf 878307490117713936))) (node (node (node (lf 1155205) (lf 94568939651116) (lf 1155205) (lf 1155205)) (node (lf 1071961176664260774) (lf 105557948629022) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307415701) (lf 9002677717688710758412) (lf 119311307415701) (lf 119311307415701)) (node (lf 206715971371064) (lf 1044942878038065208) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 783705509597364358) (lf 8264825971336519286800) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104730989123407855654) (lf 7084369475098456277038) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827037) (lf 7969822180245194080270) (lf 1827037) (lf 1827037)) (node (lf 3326245) (lf 1062977069904658520) (lf 3326245) (lf 3326245))) (node (node (lf 7896026202252887867526) (lf 918813494055895056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107757) (lf 9298167925027583557696) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 8781397859094644441110) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 10847144912193109418018) (lf 8265006119719660945432) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99740291179273090748661770) (lf 140754333909014) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960527) (lf 127554489286694) (lf 7449960527) (lf 7449960527)) (lf 774708756306296856))) (node (node (node (lf 1368199) (lf 963869287243235380) (lf 1368199) (lf 1368199)) (node (lf 11216124835161333678124) (lf 954875276826345502) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 65426781003799) (lf 1107962482066325516) (lf 65426781003799) (lf 65426781003799)) (node (lf 9335178535360133824700) (lf 9076770962947600744504) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1543675923) (lf 6420241635954756255760) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 954858786031042606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794717) (lf 9076770939857856561166) (lf 794717) (lf 794717)) (node (lf 3375413) (lf 1108019664321953908) (lf 3375413) (lf 3375413))) (node (node (lf 12416393365) (lf 774702701744472088) (lf 12416393365) (lf 12416393365)) (node (lf 12953575607) (lf 123152819290190) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 9076680872263355498518) (lf 1892455) (lf 1892455)) (lf 3408249)) (node (node (lf 1400875) (lf 1008889885857792024) (lf 1400875) (lf 1400875)) (node (lf 15906480325) (lf 107762541953072) (lf 15906480325) (lf 15906480325)) (node (lf 202317723697200) (lf 1153051258119880742) (lf 202317723697200) (lf 202317723697200)) (lf 1134996726496591896))) (node (node (node (lf 11476770955) (lf 963877535526600768) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 1135030259721961502) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 9076770938758344933388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 8781623064364780814404) (lf 3350935) (lf 3350935))) (node (node (lf 5704687637) (lf 7895990169053459496976) (lf 5704687637) (lf 5704687637)) (node (lf 106115288703129) (lf 7896161325630509187124) (lf 106115288703129) (lf 106115288703129)) (node (lf 778327) (lf 891794094777827348) (lf 778327) (lf 778327)) (lf 3293509)) (node (node (lf 253969) (lf 774702704026288152) (lf 253969) (lf 253969)) (node (lf 581699) (lf 1062934733606715404) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 828752495148138532) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473791)) (node (node (lf 59927477755949) (lf 94562832187422) (lf 59927477755949) (lf 59927477755949)) (node (lf 1835212) (lf 1098986071620747332) (lf 1835212) (lf 1835212)) (node (lf 139104664576213) (lf 127556502716464) (lf 139104664576213) (lf 139104664576213)) (lf 112155286855710)))) (node (node (node (node (lf 1204363) (lf 810742501865848876) (lf 1204363) (lf 1204363)) (node (lf 61026184060943) (lf 954862082686615582) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135043605) (lf 140753461534830) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928259798) (lf 135255500439600) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1171471) (lf 123152819290179) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 7896125292435443646508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509781) (lf 747675606690611214) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522845) (lf 1071984267951456326) (lf 3522845) (lf 3522845))) (node (node (lf 84023517546404981246148614) (lf 864770298124697616) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056371) (lf 1008911876090298432) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 1062977065341255700) (lf 1876163) (lf 1876163)) (lf 3424597)) (node (node (lf 1466531) (lf 810731503327019032) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 127553751908372) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127393965) (lf 9002983975657512042532) (lf 139104127393965) (lf 139104127393965)) (lf 954870333050617872))) (node (node (node (lf 10000375941) (lf 819750800632234030) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 963875879145439262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 7305649320498383061004) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 1153029269094957112) (lf 2072701) (lf 2072701))) (node (node (lf 95667176464518) (lf 783705503086919696) (lf 95667176464518) (lf 95667176464518)) (node (lf 135802102669463) (lf 864786790799114286) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 9002839848374808018958) (lf 1827027) (lf 1827027)) (node (lf 3260711) (lf 140753059381336) (lf 3260711) (lf 3260711))) (node (node (lf 1677910037) (lf 79172354031632) (lf 1677910037) (lf 1677910037)) (node (lf 16980123837) (lf 1008922871206674504) (lf 16980123837) (lf 16980123837)) (node (lf 7852564517) (lf 1071939182068629526) (lf 7852564517) (lf 7852564517)) (lf 3309923)) (node (node (lf 15503581351) (lf 83568118792216) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 138004279885860) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 7969822193439333613606) (lf 7449731119) (lf 7449731119)) (lf 810737553325326360))) (node (node (node (lf 13355901063) (lf 100066497511478) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 116553870327838) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 1044936278015410188) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 210014103650366) (lf 9003074058645175894072) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12013707411) (lf 774698305577123856) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 7084369478396991160372) (lf 4362543159) (lf 4362543159)) (node (lf 8389369933) (lf 140753058775054) (lf 8389369933) (lf 8389369933)) (node (lf 3359031) (lf 1153052362329145452) (lf 3359031) (lf 3359031))) (node (node (lf 972878684850667668) (lf 864774695634059288) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1581121) (lf 1135024762163953750) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 1044953870872805398) (lf 7986798631) (lf 7986798631)) (lf 3219847)) (node (node (lf 11745468587) (lf 954846691403137048) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 129752774836272) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880275) (lf 1153055656166457382) (lf 16577880275) (lf 16577880275)) (lf 95668450738206))) (node (node (node (lf 13624500363) (lf 105560633008192) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 783720898397323308) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 8781713105571002810380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 1062977068562481220) (lf 3514795) (lf 3514795))) (node (node (lf 117110136283283) (lf 7084360451406527102992) (lf 117110136283283) (lf 117110136283283)) (node (lf 499755) (lf 1135006070466281524) (lf 499755) (lf 499755)) (node (lf 778271) (lf 140747420860436) (lf 778271) (lf 778271)) (lf 3293511)) (node (node (lf 4362330137) (lf 774702706307989528) (lf 4362330137) (lf 4362330137)) (node (lf 1630403) (lf 140754333827084) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 127554355068964) (lf 15906726091) (lf 15906726091)) (lf 684626312694005776)) (node (node (lf 90673421184014633310388236) (lf 963864884028997662) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1728595) (lf 1062958374113345606) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 140750642249776) (lf 139104664330421) (lf 139104664330421)) (lf 116553870237726)))) (node (node (node (node (lf 1597587) (lf 918828892922937388) (lf 1597587) (lf 1597587)) (node (lf 61026049777679) (lf 1135006070465789982) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400518164) (lf 140753998405750) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986913369) (lf 140753326932016) (lf 7986913369) (lf 7986913369))) (node (node (lf 25840603750411) (lf 6346364587667236257808) (lf 25840603750411) (lf 25840603750411)) (node (lf 1499191) (lf 1135001672419491884) (lf 1499191) (lf 1499191)) (node (lf 119311374647448) (lf 882783596853985294) (lf 119311374647448) (lf 119311374647448)) (node (lf 3490079) (lf 8781713137456840015942) (lf 3490079) (lf 3490079))) (node (node (lf 100615582834823) (lf 7896071233846752313360) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548349) (lf 8265060184905422045248) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 1153051256911921172) (lf 1892547) (lf 1892547)) (lf 3408215)) (node (node (lf 10773348923200854310916) (lf 819738700300075032) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 126458200121538) (lf 1098963531162615828) (lf 126458200121538) (lf 126458200121538)) (node (lf 1135037413930401964) (lf 9076861023945032040484) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 79172353679376))) (node (node (node (lf 13221798021) (lf 1008901984982138926) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622097) (lf 112155286896670) (lf 35737416622097) (lf 35737416622097)) (node (lf 9002984002601856041108) (lf 9002758782482003574796) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436585126035516) (lf 8781541992974418231352) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 26939175854093) (lf 79169669283856) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642742935) (lf 1008901980485648430) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 8781532962685419290638) (lf 2056403) (lf 2056403)) (node (lf 3391789) (lf 1153051261475323992) (lf 3391789) (lf 3391789))) (node (node (lf 5972893719) (lf 954842293356625936) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 1135030259721961544) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 7969822184643240591382) (lf 15638241477) (lf 15638241477)) (lf 3285391)) (node (node (lf 1368229) (lf 918817892102406168) (lf 1368229) (lf 1368229)) (node (lf 12249052438445024641036) (lf 91269867372582) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040935598) (lf 1044942876830105638) (lf 16040935598) (lf 16040935598)) (lf 878307490654584856))) (node (node (node (lf 1253511) (lf 100066497790006) (lf 1253511) (lf 1253511)) (node (lf 16308936883) (lf 138546787237918) (lf 16308936883) (lf 16308936883)) (node (lf 122610110881991) (lf 1044943974596919308) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249042624) (lf 1153052358839484472) (lf 17249042624) (lf 17249042624))) (node (node (lf 14161436819) (lf 8264916043329066860560) (lf 14161436819) (lf 14161436819)) (node (lf 4362543129) (lf 7822284277342989189172) (lf 4362543129) (lf 4362543129)) (node (lf 15101305037) (lf 9003083042754686468110) (lf 15101305037) (lf 15101305037)) (node (lf 3359035) (lf 9076897093423981297774) (lf 3359035) (lf 3359035))) (node (node (lf 761877) (lf 954846689523646488) (lf 761877) (lf 761877)) (node (lf 141300197728441) (lf 738675560435449868) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 1153040261929697302) (lf 15638257863) (lf 15638257863)) (lf 3441021)) (node (node (lf 15772016811) (lf 9298122867041077215256) (lf 15772016811) (lf 15772016811)) (node (lf 61028197523471) (lf 17181925424) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 127555697311792) (lf 2007157) (lf 2007157)) (lf 98960543219742))) (node (node (node (lf 3020038157) (lf 954875276826345539) (lf 3020038157) (lf 3020038157)) (node (lf 93091568025196665124454420) (lf 7527082324569524437036) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288983) (lf 1153052355886694412) (lf 6510288983) (lf 6510288983)) (node (lf 3195149) (lf 8781713136357328388164) (lf 3195149) (lf 3195149))) (node (node (lf 810731505810817156) (lf 7822230214356251344912) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1414164371881738282) (lf 1008906378532159542) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1585320401457348696) (lf 1044936278552281108) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375437)) (node (node (lf 532505) (lf 7527055291976643887128) (lf 532505) (lf 532505)) (node (lf 46734412161093) (lf 85221681004558) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941613) (lf 7231952429390097743908) (lf 1941613) (lf 1941613)) (lf 774708755769425936)) (node (node (lf 130304812884133) (lf 810743593928343582) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309199059) (lf 127557845606488) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 1071965570347876400) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 123156241842206))))) (node (node (node (node (node (lf 1204357) (lf 7516741662) (lf 1204357) (lf 1204357)) (node (lf 1062952877763625100) (lf 954858784151683102) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8929188018558074372242) (lf 130857454231662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896951) (lf 1062968266563715120) (lf 7986896951) (lf 7986896951))) (node (node (lf 112711552835723) (lf 123158389325902) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 864785691287486508) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288981) (lf 7305586271203111387150) (lf 6510288981) (lf 6510288981)) (node (lf 3277077) (lf 1153055658179723332) (lf 3277077) (lf 3277077))) (node (node (lf 954862087250813060) (lf 7084369458605781860368) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2056381) (lf 963870383332311094) (lf 2056381) (lf 2056381)) (node (lf 17248821465) (lf 9076680871163843870740) (lf 17248821465) (lf 17248821465)) (lf 3539277)) (node (node (lf 6510092305) (lf 9297942723055982067736) (lf 6510092305) (lf 6510092305)) (node (lf 117111747289221) (lf 1071941932995690510) (lf 117111747289221) (lf 117111747289221)) (node (lf 68726792233005) (lf 7305793448880598712356) (lf 68726792233005) (lf 68726792233005)) (lf 819744752043212816))) (node (node (node (lf 2483200005) (lf 963864889196724268) (lf 2483200005) (lf 2483200005)) (node (lf 96218744414351) (lf 1008906378532012062) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319253) (lf 9002650696090946486284) (lf 134704470319253) (lf 134704470319253)) (node (lf 206716105818168) (lf 140753863868464) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 81605370723237347941498886) (lf 684626313432203280) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65424767508519) (lf 1008900882047959084) (lf 65424767508519) (lf 65424767508519)) (node (lf 778315) (lf 1107963581577953294) (lf 778315) (lf 778315)) (node (lf 3227941) (lf 1153052359779008582) (lf 3227941) (lf 3227941))) (node (node (lf 819738705199775878) (lf 1008885487811231760) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 499765) (lf 9298113881832055013440) (lf 499765) (lf 499765)) (node (lf 1990851) (lf 9076536757075279380502) (lf 1990851) (lf 1990851)) (lf 3440987)) (node (node (lf 8412526040113556504708) (lf 864774696171208728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477229061188665412) (lf 138004279771158) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7584211023) (lf 882796790993518630) (lf 7584211023) (lf 7584211023)) (lf 89620398456856))) (node (node (node (lf 4765048839) (lf 819754099167117364) (lf 4765048839) (lf 4765048839)) (node (lf 62125695672337) (lf 7516782622) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426915254343) (lf 127552744456204) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445872513900345131228) (lf 8707836081472738623544) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1187983) (lf 1008885487810887696) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651925158) (lf 1008901980485697582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 1044953870335934478) (lf 1810525) (lf 1810525)) (node (lf 3178801) (lf 140753327947884) (lf 3178801) (lf 3178801))) (node (node (lf 10268893333) (lf 1008885488885170192) (lf 10268893333) (lf 10268893333)) (node (lf 4228243487) (lf 1135019264605814860) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 7305793441184017317910) (lf 16443547845) (lf 16443547845)) (lf 3506547)) (node (node (lf 1908901) (lf 9298077831044803428376) (lf 1908901) (lf 1908901)) (node (lf 15906480331) (lf 1098969578946330662) (lf 15906480331) (lf 15906480331)) (node (lf 1657386792662171696) (lf 9076770953051996094502) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 963877532842246168))) (node (node (node (lf 83572548485252) (lf 105558351306816) (lf 83572548485252) (lf 83572548485252)) (node (lf 1482805) (lf 117655261069342) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 8707836057283482812428) (lf 135804116164759) (lf 135804116164759)) (node (lf 3162371) (lf 1153030369411907652) (lf 3162371) (lf 3162371))) (node (node (lf 5704458261) (lf 783705504831881232) (lf 5704458261) (lf 5704458261)) (node (lf 106115288719513) (lf 918833287546896436) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338127) (lf 8707601874500905631764) (lf 6510338127) (lf 6510338127)) (lf 3522881)) (node (node (lf 4228112399) (lf 7084324427007554584600) (lf 4228112399) (lf 4228112399)) (node (lf 140750441922744) (lf 891797947766325260) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781959) (lf 1153052356557783062) (lf 16577781959) (lf 16577781959)) (lf 3383707)) (node (node (lf 59926403964965) (lf 810742494416699422) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920488879339913230) (lf 127556503429188) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852564533) (lf 140749836845104) (lf 7852564533) (lf 7852564533)) (lf 107215269134366)))) (node (node (node (node (lf 1204359) (lf 138551552344094) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 1135002771930857502) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933972254741) (lf 17181925608) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 140751984590896) (lf 7986667575) (lf 7986667575))) (node (node (lf 918813498284261508) (lf 1008922877850550356) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322458773) (lf 9298023798844391161900) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 6789140487533087719438) (lf 6510288969) (lf 6510288969)) (node (lf 3440925) (lf 9076770970644182138950) (lf 3440925) (lf 3440925))) (node (node (lf 47832447000599) (lf 7896026197850478526480) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056383) (lf 105558351347776) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 8707836061681529323540) (lf 1892581) (lf 1892581)) (lf 3539279)) (node (node (lf 1351843) (lf 7527082313574408159256) (lf 1351843) (lf 1351843)) (node (lf 1026937276495052932) (lf 738675560972320788) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307900154029) (lf 9002902910864219226148) (lf 130307900154029) (lf 130307900154029)) (lf 918841536031588368))) (node (node (node (lf 1220741) (lf 107213927350316) (lf 1220741) (lf 1220741)) (node (lf 1071952929991475342) (lf 918839882200645662) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771093) (lf 7969669056758351577100) (lf 134704738771093) (lf 134704738771093)) (node (lf 2072827) (lf 8707746009480191049784) (lf 2072827) (lf 2072827))) (node (node (lf 79174434898054) (lf 684626315713904656) (lf 79174434898054) (lf 79174434898054)) (node (lf 93696104730989123407855638) (lf 819750794927980590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 1044936278149627918) (lf 1810643) (lf 1810643)) (node (lf 3162407) (lf 1071984269159415896) (lf 3162407) (lf 3162407))) (node (node (lf 963870386017198214) (lf 7822338300747308433424) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1024061) (lf 1135012667536048192) (lf 1024061) (lf 1024061)) (node (lf 7315693637) (lf 828744798566744086) (lf 7315693637) (lf 7315693637)) (lf 3375457)) (node (node (lf 10847144907794593103878) (lf 864774698855563288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980235) (lf 90170355744804) (lf 13758980235) (lf 13758980235)) (node (lf 7449960495) (lf 1107976775717486630) (lf 7449960495) (lf 7449960495)) (lf 878296495538143256))) (node (node (node (lf 1630343) (lf 1008905283517022260) (lf 1630343) (lf 1630343)) (node (lf 11216124826914795126800) (lf 1008918473160097822) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 65426780905495) (lf 140746883989516) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014640652382) (lf 1071984267011932216) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 3422740499) (lf 6641602564839673528336) (lf 3422740499) (lf 3422740499)) (node (lf 1515577) (lf 963865985285799982) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 1071984264193359886) (lf 6241820749) (lf 6241820749)) (node (lf 3391797) (lf 140753864818804) (lf 3391797) (lf 3391797))) (node (node (lf 14563877013) (lf 783709901133430808) (lf 14563877013) (lf 14563877013)) (node (lf 12953575599) (lf 138546787516494) (lf 12953575599) (lf 12953575599)) (node (lf 7986864231) (lf 7969885235038023893014) (lf 7986864231) (lf 7986864231)) (lf 3424633)) (node (node (lf 3154485291) (lf 83570400542744) (lf 3154485291) (lf 3154485291)) (node (lf 13758931085) (lf 108862053597232) (lf 13758931085) (lf 13758931085)) (node (lf 13651122103080490516530) (lf 9003083055948826001446) (lf 13651122103080490516530) (lf 13651122103080490516530)) (lf 1134990677303123992))) (node (node (node (lf 13624254603) (lf 1008911880586788928) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 138546787516446) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571222) (lf 1099005861823414284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3416479) (lf 9002983993249698086980) (lf 3416479) (lf 3416479))) (node (node (lf 83418980840614172431630340) (lf 8264925050528321617936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622745) (lf 954862084565925940) (lf 12416622745) (lf 12416622745)) (node (lf 6376054815) (lf 972858889278455828) (lf 6376054815) (lf 6376054815)) (lf 3342661)) (node (node (lf 532511) (lf 7822194189957278826520) (lf 532511) (lf 532511)) (node (lf 614467) (lf 1071941932861472780) (lf 614467) (lf 614467)) (node (lf 15638249700) (lf 882795691481890852) (lf 15638249700) (lf 15638249700)) (lf 3506559)) (node (node (lf 59926672416781) (lf 918828887084204062) (lf 59926672416781) (lf 59926672416781)) (node (lf 1671312) (lf 140754334285892) (lf 1671312) (lf 1671312)) (node (lf 139104664576181) (lf 1062957271447273520) (lf 139104664576181) (lf 139104664576181)) (lf 10939383838)))) (node (node (node (node (lf 1335435) (lf 819749701120606252) (lf 1335435) (lf 1335435)) (node (lf 25841409253391) (lf 963869282075574302) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632900) (lf 140754334629998) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805928259766) (lf 17181769776) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 25840603766799) (lf 1135030262339436640) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002839869819446395028) (lf 918828889500385324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441764505) (lf 7231871352502177021966) (lf 119311441764505) (lf 119311441764505)) (node (lf 3359007) (lf 1099005865715728454) (lf 3359007) (lf 3359007))) (node (node (lf 84023517546408279848181766) (lf 7527136352371890192400) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1400987) (lf 105560633049152) (lf 1400987) (lf 1400987)) (node (lf 1876131) (lf 1071984264596013076) (lf 1876131) (lf 1876131)) (lf 3473749)) (node (node (lf 1351717) (lf 7084369463003828371480) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 138004279754772) (lf 56630151028807) (lf 56630151028807)) (node (lf 1135037413930598604) (lf 9076770951952484466724) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 963877532305375248))) (node (node (node (lf 13221601413) (lf 918841538044854318) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622125) (lf 1008911876090232862) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406084) (lf 7969732107153134878732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436585663037532) (lf 7969885253729721565240) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 95667109314694) (lf 810727101253795856) (lf 95667109314694) (lf 95667109314694)) (node (lf 100617327796375) (lf 864786791201767470) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056415) (lf 1153022669206519822) (lf 2056415) (lf 2056415)) (node (lf 3309863) (lf 8781713147352444665944) (lf 3309863) (lf 3309863))) (node (node (lf 31337759301653) (lf 1134986279256702992) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 116555749425224) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 1107967979624464406) (lf 6778560549) (lf 6778560549)) (lf 3342691)) (node (node (lf 100617059360903) (lf 1008889885857742872) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710733) (lf 1062939682415673380) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040935654) (lf 8707691956389057855526) (lf 16040935654) (lf 16040935654)) (lf 819744752580083736))) (node (node (node (lf 13356032135) (lf 954863187500105782) (lf 13356032135) (lf 13356032135)) (node (lf 7717969971) (lf 117653516173342) (lf 7717969971) (lf 7717969971)) (node (lf 119311441748167) (lf 8707691942095406694412) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720439936224313406) (lf 9076861034940148318264) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 14161191059) (lf 7527046280379342618640) (lf 14161191059) (lf 14161191059)) (node (lf 3825655833) (lf 7896026217641687826484) (lf 3825655833) (lf 3825655833)) (node (lf 761933) (lf 8781713106670514438158) (lf 761933) (lf 761933)) (node (lf 3408183) (lf 9076897092324469669996) (lf 3408183) (lf 3408183))) (node (node (lf 1269907) (lf 83567715794968) (lf 1269907) (lf 1269907)) (node (lf 4362543153) (lf 1135030259722092640) (lf 4362543153) (lf 4362543153)) (node (lf 6912794663) (lf 8707836062781040951318) (lf 6912794663) (lf 6912794663)) (lf 3375485)) (node (node (lf 11611234443) (lf 9298113859841822457880) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 130852286480432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 882806686598234160) (lf 16577880243) (lf 16577880243)) (lf 95662008287262))) (node (node (node (lf 7453250302387237781643) (lf 107215269527616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 7895990184446622285868) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1777753) (lf 9003074034455920082956) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 1071984267817238596) (lf 3547567) (lf 3547567))) (node (node (lf 99516071190661) (lf 810727102596153360) (lf 99516071190661) (lf 99516071190661)) (node (lf 516147) (lf 864791188845625398) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 7231952420594004721684) (lf 15101321431) (lf 15101321431)) (lf 3342663)) (node (node (lf 6509813785) (lf 9297933715856727310360) (lf 6509813785) (lf 6509813785)) (node (lf 1663171) (lf 738675560569667598) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 1098968476816900132) (lf 16040943819) (lf 16040943819)) (lf 89619861585936)) (node (node (lf 90673421238059478307602444) (lf 1008900880973791262) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5839167571) (lf 1107994370387132486) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980628) (lf 972886377069330480) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 116561319460894)))) (node (node (node (node (lf 7158066364012550996100) (lf 918841537910636588) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169894) (lf 864791188308672542) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307530437) (lf 140754334695542) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986913337) (lf 1099009158747635760) (lf 7986913337) (lf 7986913337))) (node (node (lf 25840603750407) (lf 6420151563962208682000) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772796967) (lf 954857686519414828) (lf 31339772796967) (lf 31339772796967)) (node (lf 778333) (lf 891790796242944014) (lf 778333) (lf 778333)) (node (lf 3522847) (lf 9003074066341757288518) (lf 3522847) (lf 3522847))) (node (node (lf 118207768879239) (lf 8265006115321614434320) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575917) (lf 9298077853035035983936) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 1153052356423565332) (lf 1892515) (lf 1892515)) (lf 3424599)) (node (node (lf 10773348927598900822020) (lf 7822239225953552613400) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117661100425350) (lf 140747891441684) (lf 117661100425350) (lf 117661100425350)) (node (lf 9298226494919463764140) (lf 1153051257985663012) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 89619862257680))) (node (node (node (lf 1543626759) (lf 1008913530592428078) (lf 1543626759) (lf 1543626759)) (node (lf 62126769446959) (lf 5235081246) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002017000365523092) (lf 1153012773467504652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088509751603462204) (lf 9002902921859335503928) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 3288473615) (lf 918813493921300496) (lf 3288473615) (lf 3288473615)) (node (lf 135802505322663) (lf 95665028399150) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 7969885230639977381902) (lf 1728667) (lf 1728667)) (node (lf 3457325) (lf 9076870059731589120088) (lf 3457325) (lf 3457325))) (node (node (lf 48932092846103) (lf 9298113855443775946768) (lf 48932092846103) (lf 48932092846103)) (node (lf 532543) (lf 138546787516488) (lf 532543) (lf 532543)) (node (lf 15638241445) (lf 1044936278686498838) (lf 15638241445) (lf 15638241445)) (lf 3375473)) (node (node (lf 15637733541) (lf 7822338305145354944536) (lf 15637733541) (lf 15637733541)) (node (lf 12249124496039062568972) (lf 127554490163238) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040902830) (lf 7969885243834116915238) (lf 16040902830) (lf 16040902830)) (lf 83567716098072))) (node (node (node (lf 10268844165) (lf 1135007172595253302) (lf 10268844165) (lf 10268844165)) (node (lf 12282388627) (lf 1008922871206674462) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 8707754992490189996044) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304157438144) (lf 7969885260326791331908) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 7748434236364146507923) (lf 774698308261478416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 864790092018352180) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980386013) (lf 9076870019049658892302) (lf 16980386013) (lf 16980386013)) (node (lf 3391803) (lf 1153056760509939822) (lf 3391803) (lf 3391803))) (node (node (lf 499725) (lf 963853888912605208) (lf 499725) (lf 499725)) (node (lf 106115624304824) (lf 747682759690207244) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257831) (lf 1108013061749260310) (lf 15638257831) (lf 15638257831)) (lf 3473789)) (node (node (lf 1417261) (lf 1008889886931681304) (lf 1417261) (lf 1417261)) (node (lf 12322920488879339946054) (lf 882806692436803640) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679253) (lf 1062950674377408560) (lf 7852679253) (lf 7852679253)) (lf 100066497314846))) (node (node (node (lf 5167521805) (lf 112157702848579) (lf 5167521805) (lf 5167521805)) (node (lf 93091568025198314593222676) (lf 7822230229749414133804) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401673) (lf 9076897039547911536652) (lf 5973401673) (lf 5973401673)) (node (lf 3244301) (lf 9003074065242245660740) (lf 3244301) (lf 3244301))) (node (node (lf 954846693886673028) (lf 7896017190651223769104) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564861) (lf 100063074910262) (lf 1564861) (lf 1564861)) (node (lf 15101321433) (lf 9002839851673342902292) (lf 15101321433) (lf 15101321433)) (lf 3391821)) (node (node (lf 794649) (lf 783709903281045528) (lf 794649) (lf 794649)) (node (lf 55531042086981) (lf 882790748645785614) (lf 55531042086981) (lf 55531042086981)) (node (lf 68727060930637) (lf 7305739405685070168100) (lf 68727060930637) (lf 68727060930637)) (lf 878296495001272336)) (node (node (lf 846771849111306380) (lf 819750793317302302) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916691) (lf 138004280311896) (lf 14295916691) (lf 14295916691)) (node (lf 9298262528114529304756) (lf 1098987168514752560) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 123151745310750))))))
set_option maxRecDepth 524288 in
private def p22877 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x407e2b9859687ab150c1ea46e18e661b8235cc6e50d714076257846aa0370a74221812ca03300bc32550178ac2185280ac00501611c4e3ad87128867035c2624425886610927fdc18d043a06ba1c1c36b070506c60c681b09fdb15047fd4727831a3fb238fc4ab0e3e1d4439350138d7214343728736a02315741d0c375009e0e8239cc7550e711a0e3a986828b1307bc29783b90b11403e357824e8d130aac22786891fed1b763b386dd05f93fd60c68ff49f2f11241b685571f2e40361528ff6a017053c804c02f00cd11062e88616887b10f42578440a00f0ccc0ff438f86e60e3a7cbcff107311abe7cb86aea00b0c0c1155003869a0b14180835e87ab0dcc1ea4fab831a3eaa2c4c5710b11400628e851f003d3ffe10480b09fe33fc437a43d5806e0f541c642b985720afc18d4fab8aaa3eaa7fec5730b3511ce23985969ff7174432085f69ff3174430a4ff7831a155c0d84ff5841e06ba7f9c42d01fd3fc639686b69fdf158479a85210b81117e22f845b09893fb610881ae9ecb1664239c5210bed11c623884b508e5015e02b8f649fd70fec2374f0d8a8e10ac7c742cd86e63c32165c2cb06120b327f4c18d041e06bc0518fe78d661a163a486849fcb001c00181268e7b000c094439d86ea0e72344c1150d6a180639e86888537014c1d0429785360c0414b412f8a7a15ba095c12f001e04aa2fdc0d301f9168630085130bf516762d085110b391afe3a286be9fc7152c0d342c385860ad40e54425884a13127f0c5a70cdf091c3374fdf8ae616e27eec2471e613f6e035808c9fb317442a385f89faf0d441624fd18a52007a657cfd1195d3f5606981289fa7143c28885b89fa3331c3118cd0833b062c01181f103393f3e2e88f349f9b01ac056461b9e7617f230cc6190a36186a0dcc1910ad206e27e5c17b02da258a7e4c34f1eb93f1e18582009f7f060c7df4fc586060c2c1b24fc38ee21b8e17e86e90dc53f06157876b0db31d4436c4fbf82f605b44b04fbd8a1e16e27ddc6170c2a0b0c2364fb9856a11b27dbc34f0b713ed60c0817b02da25527d9c159011d3ec603580ae9f5f064c0eb801e9f5b3b8c17880fc9f570a9c0d84fa9869e0d7a7d3c5630b6d3e9612c831a9f47187c30e8e449f430c1418b81fe9f3f00ec07f4f9d832215942954f9b81b6116c2034f999f3224142f188fc9f3317942f4893e8d971d243654f978ea61b1a7cac00f002a02ba7c9c1d504553e4620b875d0e2b1d4438a4f8f86e600cc1c74f8d92423e1e0b788c89f0b3e1c7c288ae9f17251c0b68a6a8e9f1d7431486718ce21d3a7c4c18b03393e1e0c0817b135d3e160be89209f07012c0334f81913605bc4514f7f8ab215ba7bdc6311ef53df633f86a69ef7174c26246998bea1922325c0d301fd128e304864e87870cb42c3863c877f0efc25183c286d33d5c34c410789ca192a080c101000e041a1b3c36905fe0d9a7bcc03b07153dde2bb83b2879301bc1e48090874701541d144699dd21cba1d1c37508d2159c1d14e159c0a37743108e149eeb0b24237825907f60412218c42308621312113c071044e02b2130c2610635334e6698cc70c4232ba7b9c373031e00f400f4f7187f613125c4c1d503fd2e1e5c48b8709893dbe2a5803d07191bb639686ec8d4b1d543524f6d8aba3da2356c0d5063519b633686ac80ef056403b4f6b80e602ba1cfc375073d3da61ba83a09ecb0dd47b24f058b4608c21f0c3e10d3719cc34d470d9e0a1c327b3c5730b6d3d962b583a09ec706440dc4f6181e603e400f4f5f8a4217e27aec1d504613d6e1ba83a28cff1d2433f47098ece1c22343c73d0d0d1cee3a4873a8da717442fb46778cee1b4a7acc62f0c951c6e3b3871a8ce719cc38646bd8eb61af2390c7330e413d5e338871e9eab1c8439986da9ea71bb439686aa9ea30ccc78f468f8da21d443474f4f82b202ba7a6c5e5065218ea7a5c5730b313d2639f85c89e8f1b443a8875c9e8b07541164f438ab615ba7a0c53b0bf2146c2b74f3f8a1e185a79ec48d166d3cee28d85210b6d3ce628785110b6d3cde2788ef49e6b158430b47658b4e3bec794473f8eca1d9c39f4f338b4e3cc633c85810ebe17243a1c6730e8519e619586789247248c0b68a3e9e5f194c796cee90ead3cae3b48eef1e2d3ca627885a70c9d3c9e199835e9e2f0c9c78b4f2586660bc41af4f2385da1a4a790c193032a0c6a78fc1d504093c761d784c49e370c0c1164f198c5e0cec2ca864c9e2f13642f2863a8d1b1d6c3464f1583420cdc0ff46cf8eb61b3a778c37706f21312772c25504f5106e23d83f708351d6677885cc8cf313642c0863c8cdf0cb42c085c90e7e1d0433c866f0e121d6431e849f1dc93c4e49180a111793c0e0c08f029e23136431d4f0f8a7615ba786c547071d16fe35185bd8ea61aba05ac5bd0a3216fa059c0b3001a02d2373c6770dcd1b1633b86c49e1716a430586509e13169c278860b0c9d3c1e27886549e0b1d143b64f0382de22f2780c6551dff088c3b686c38e8a1b0a77ec4f10caa3bee3b286790e7e172a77cc5a91def13d432a4ef58b4e1952360c7670d813bce1fd843a9de31d04777c75b0eb13bb602480ae8d2f1d9c34b4eeb8ede1a76399869c9dd31d9c3b24ee786020b1a772c4a307c93b8e175869386620d7a33ac6750d253b8611f85ab0b95) (q (ReplayFast.packedGroup 6 0x1c9a0d5c26f0a6a067a0ccc25905910626063901500cd05860a58f82804f062476980271c361aa46e58ec502c20fcc05c80c9018e016c63c8cd91eda01a40208ea107ba1cca0c4c0271c361aa46e58ec502c215641f9856f038e0324063852d1b3a31e466c815f008216fc7fa40279db6009a08ac0410229058676286870aae40ca0afc02303d23e2209fc02904da067a08bcd270d45045603480bd0e6503be256846e81a30cdc78f40cf81f63bca052c11b01bd009e013903c808b0d3c7714027804e031c0528d63009640bc66c8027019231e40348e1b03d2008c02280b900863b147f383b5010619ec34085bd0d563e242858ff50d0d029666c8197004e3aec70d80c918f2080c0f4813d02ca01944a640459d023aec013804500b241247408ebb014a346c20780270056386c7a981e902290296022814d014901160228d631d02065c0138ebb1c36032463c820303d204f402d80ef12d102960228d631d0200ac29b836b0316009c05c8ebb1c36395c09f80c70192336463c803f00d205940f483571f121a8c35386830cce19fc35080a501460344067808303120eac109820d02c2057c27d86e0808b3a040138045022b032463c40459c360114025802b0a6e3aec0f48f890d561bb407781ab0706346c20481470c9503be8248eba808b0184013cebb1c3603bc750903b1b3a009c0108033005e00b47408d1b18f20e9420781e91ea5009e75d804501de3a84762804b004e0e940338e81028e14f468d870502b631e2013cebb008a03bc750903b1d8a36740258e1b022a142c29685370a6a3a0476b81170ece070c68d8dcb004e011c1cc81990d4616f47fa8cd902b640b40358c78873307a481a41159d8a36741cc86b5022a3a04069802b1a3606ac377866d033e09b482143999d8a367470d82671f06051c0a48d1b052e009c29d819f0d4616f40e18f7f1b963b4c02385570e4d06ae2078382822b012c30086b10de21ad4740802b03561bbc336819f022a070c6e580470aae3fdc80d8398822b051c0a481148d6b386c29e811711ee030481a460180961a9408b8067033e051c0138d1a835700ac1c18409081e346c0a38102822f012c03381c9028e045672b826d1a3503be0228ec500963db2022ce1b1ac603bc63c802d008a336401f81151d42013c76281c30e56019c6e58443026607241078e57054a06ac35a860102ca045a08acd63008a33640778c791d7604546e586a983863b1208ac03f005a386c2ab8ec5022a1bdc35c8ff4822b11241cc83a51d0214f438240459d7603bc63c80451cae07247624045809200b4033813300d6358c3118ec51dae070c29d8dcb008a0a9435486b50c0215bc28e851f0aba007c75080cb08920452354cfff03551a1e0e18dca81df358c75d903719b240ec823804900f2386c6ce8203004607a446a90491d0200cc03380ef1cae053482240ef826600cc07787670c463b5a077c2cf1b3a346c066826d119e066414b86a90a8e1a1c1c7840901dd3d4e29b8f891ea60e0a824c3a5205f40bc76250478182386a822c15b1a35410e0e48e56a0830ccc1af903f8616081281bce1b1ac6059481b903d9b3a40ee0e38ec4a0733f0c3285037817a01e40cb81e9040622ca81ac70518f140ce8088ea0a0631a940cf502f9eda3a8276dc5071db540b62ab80471a4f16f47ff81ae8acb08a42b28f629a4b34942248d26a0570b9c1af5029869a0d82812c1dd0a55405e0b2844f14ad10d621a83909b2314642cb4d239b22348a806c4b508713fe626f86469fe3136c21c4fe981ea037a0d8c1b11fe20e627f3c0330a7a0e32399c20f0e653eee0b88ae29a4f113c6cb4d259a4a111c6934aaf958a044c5574f978ab63fe27adc9130226250a6c8c449089636423b3c43505991d6e027839e8eab0ebc03b47538cd61ada3a8c5390add1d262a1838c8e8f3ce47bf47459e76405a39bc7691dde19e239ac5591ecd1cce0538fe7035d1cb64d6816f12c11cae2ae8f5a8e5315a47dd472580823fa2344c0470d111c8e0238f968e0b0dcc81245898b861622374c04720191a663178698894713b4251419b8316066a0ccc18b0331067e0c5819e870b0dac1c241ab831a06aa1ccc36d073106be0c681ae835b06340d6439b86da0e6a34fc6e90d3d1a5637486948d771ccc35d46e58e661c120e9c6e503a519ae396866a8deb1cb437a46818e5a1a02381c7450e051be63a286f88da31d4436846698eb619a217ec75b05f91bfe3ad86fe8dbf1d9c36f46d58ece1b521d6c74907591a863a486a08cfb1d5433e46678ea6199a2e7c7470b9d143639b850c8df71cd428644ab8e5212aa36fc72309551aee39584aa8cd31c9425543ad8df60eb217ec6df05f9074e35d81d2800319a400046678cce0002335c66b00013d9632085411ec9409e29085989fef011c7fb429b86ea0a6a7f1c18f1fc50676298819c9f370de47cd4f7786ee3dda083c62f020d3de61b98f789e4f0d3c793422780a2089a06fc15701bd176e31885da87670ddc1d941a7831e069a1c5c37307150e461b983908af718cc2bd46498c5e1922323c62f0c8d09960ca8264880f0de4203464d8c5e1932788c32f1e210e361b9838c87130dcc1c44f6f86e63dba78cc4e51e3140961e7838c840f0fec235420384060c0c10346e189560bf4370872aa047013c810c5631ed1) (ReplayFast.packedGroup 6 0x11421dfc4d5077e2a142c383c30eae1d7c774870315222c0c35a8f53094e0f02548c58709aa1c9e1d58726950b13545428a9115360eac19784f10c1640cc3b4876b1dde19a4338863b07ea177421d80fb12ea124c16b862a877f40bc54d8b490d6a161c19683bea05f40bc3af87030eae3ba426a83ab09e240cc2c38726a0673d4c542502f89aa0f0c54f902d8bc63c42752cb4f168e2cfc5858aa9075613c41a2860b0ca61da437f902d16a6133c1be8ea4a05b1bfc34684d70656020433483bd02c60fd41bd80e10871406e1f290158e1a195a7ffcb0116622d045618b4514a20d0c27885b5072a183c05086570e1a0f9a7fbc1e71edb0bac1b343bf89aa178c31f875f0e060f041df83ab06fa2cca76dcf2d0c753a9604083bc97ef19c43b54af1969e16d456946e58dca1dba383c3f50cd11a2e35d876e83cf1bc41f581e709be196419a86491eb215042cd85210a3215d42b986950e0e17f45818aff09be18bc30b8c79073a2c1c304868a8e0f079c32c833507d6137c3248f590a82166c29085fd03ce196426f8c7903ce0cd432c84df0c923d642a083eb0b3614641a28695073a1c1c5678aa316962bc42da81cf09e20c9412a860b0e651c1e37881e7066a196426f86491eb215041f5859b0a32148430b83450d2a15cc2ba85dd0c5e13b430787070d9a2fdc3458ae515222afc382832504aa073c399cfc30cad1a2e399868a97ef2a6c575832504aa0b4c13d80e506ce2ce617889ce8e6716d41ca8ea48e0f183c27686f103ce0cd432c84df0c923d642a083eb0b3614642908617068a1a542ba862f1dd2195c38287070d171a2c56447078c1e13b41a28ee90cae16d454d8aeb039e0c9476d4705966616d455f4695869e0d92345c39517ee1a2c27f847f1d1d1a461a782308d17142413ec4210989079e37883eb167209f45808b4115ce2d1c27881e688f313c41ca860f08f20fdc22841e7868a0c9412a82d30bca3d4c3b486cf1dde09e431c81e705f909f659c870507561ccc57a84f10de22c2c1a2832509ae02043488b5309b61a541e083bd06f609f4345816301c203944f1849b08720fd41fd866916aa1da4347c60f0ca509f626d86f116160d1419282550daa1b7c36e83f503ce09f4283849b092a0d9c4f18b55059e182c08782ae84fb10e421b80e10bba058c347827c8d2b136c19283eb0dfa1c1c36f869507ea058c07080e513c6126c21d84390a8e017c1c647338e0a0eac59c86f109aa161c3998ad909e202041e086fd1dd23d4a399c32d0b0e13541d585e50e6618fa7a9c3451e0b182c3294edb84aa1b72382c6f1169e2bac58182d30bca1c1263cc4f718f11a4626783250d22161c2f5863f0ec219d476b4691899e2cfc1be80811dae1a441de4ed7864a133c04080ed02c53aee178836698f312542844b398de20fac54b8a8515362aa454084d509e21d9e1a2860b1e5e3d3234dc69b02d11b16362870e8e0b182c7a986f78c4e19c43ae46f18de2141c68d46918e061a42378c34d018e1a4c37b83eb16721964282850105ca0d7c1808303060a0c1c19987050b3a1d9c3788ebb1c8a0b6c50d8c2118f13aee76b89e28de30fac1a686f70d26031c59c86590a0a1404172835f06020c14183833306061c143b3859d1db63d4c3ab8ebb1dd21a5c54d89f909e60d2c66c86551e0a1bc27a9c4d507863d345404edb969e29bc59f84f306963b14084812116aa0e54304865308aa349e390876e8ecf349c76d8767167e278c23f848916aa2d4c09083fb08da0b2479ec56707411d9e76b876715222a044fc847f1e2e0d2c27a8aa30eae048477482c90c06194a76dc3a907561314599847f09122d2c1fd8b489daf13544ca89cf12ea3d341d585870e653b4e37287609a4f124c6934b3986ce0b9c59c850909b6386c75a4ec5998e05946aa4ebb8b0e3ab259cc4f716723ad2750c3b309893a06172835e9cff056c6864e5783fe07642cb4e1b9c3626e424489d49c37124c79e4b39967226e423f89da9673120c2498b389a07056c6814dcb8a8217e46cec5210b2d358e4dc8d2782d6291a349c34d05be1a4a68dc2e506cd1bde1a682e506ce0d7c28386590a0a14041808303060a0c1c1988333018e1bda66cc34b02d2194c0848cb58c060b22659cc5718ce188c63b46f787d6032437b4c79816a2aac5408af515d602842da858719ad30860d9822a8e0b29445a08b4715ce13cc78b834b0eae3ba432a85a30b6a08c456146f79e8216740e1806100ca3f9c16282c7045617ec2ad843d0ade144c30a8467098a0ea437b870514a22d045618b4715ce271405082db0bca32d237bc0b5153627e437886f7150225d416d8cb28e0b1c143b38af50dde278c04082db18411d9e2c384d507861cce3af87030e4f02041e04705948e286c5378a610bca161c1be866c8def16d453c46f194f2028454d46ef969e028456946b5953602045a046a9869a0b9c1b146a18a6e057a343c1471fa91a06453889f0142226a336c53b0a7a39fa325c557035d159618d80d504c9014602885648a9701ac06280b0853b014c81041b188860a740d844ab8ce612aa22ec54b08b900de01b838a8c03152c01e83908a6b0d34791406f80de3dda22ec03d071d115e22e84570989142e2168f78873314f41cc44fb80761d9a1ccc0370e090e0e38184aa842714d40af420d8aa6))) (q (ReplayFast.packedGroup 6 0x1a5203dc3eb0de2079c199807b01a2074c57f8b0316022c2c1d586591eb213c426b869506ca15f45598a29067a02842da83e50e161c3c33986ff0cd21a7c3b683bb02d2195c1be844d160a31e458341d380f60fac0e9821b0cb2135c5a3421b87d603440e9821b09ae3a9210dc4d709a62d0a0e9c1e70666034403d83eb03a6107434a8365067a086c5a48b43159a29841d584f1014216c210dc1e706660fac03d80d103a6107434a8365067a11e41b382cf0d323a9463c83e114b62b245758b4b0c1613d4193825502260abc36b86db0db20bf434e876b02d2086c32b43e187560f845238a0d14ce182c27885b5072a275222ac70d07bd0f8627983e101422afc5558acf0c160954089839508fe0abc7aa845487c313cc2d88abf07c22b3a2d8c60b0b6a406a23ccb4f168e2cfc5a98ad314de0eac63c80a107c22d5220ec5070cb22d3c5a38b530c1613c41d583450ca61da43b686cf0dfe19a4339837b07ea10dc21c841d1e4e2b4c5788b3314dd107607085dd059e0a2457a83271dc9074e0f3833301a201ec1f581d306ca141c32c8501169e2d1c59f860b091213c41d5837d068a194c3b486ff0cd20dec38383ba83a70d3c19e807b07d6074c32c8b4f168e29bc57886ef09e20eac5a241d3869e0cf40f3833301a201ec1f58367083a16c45378a51148e296c7ac83ab06fa13c42be81d307751076199870515e219247ac85930bba15f434d85b515860eac1be83bb0dfa1c0438d871508f22b3c27b850908ee126420e80e713091a6e204838916820df4204860b05d60bc42fe8aeb020217440768d068b630d9c2d8816b167116c627a81e706ce0ccc1a780b5067a0c2c20480d100f61bc41f5858500f20314044838b0b620eac34d86ef1eb215f41e081d38dfa3ba40e9469b875632f41f2837d0e162cfc37f8f590afa0f022d8cfff09ee142424c816b138916160e281fe83a7182c32b40d180f6079c19983eb098e141426d84df0d2a0d945a98b4f168e2cfc5378af1061613c41d5837d0dde0f9438586ff077616c41de407b83ce0ccc37883eb01a2131c28284db0d2a0d9c1b2830b00f6074c167833309ea16145818b0115b22c1455983ab065217ac07685b501420f94385868d0d9e058c13f8079032e07fa2c2c4f50b0916c603c857d040916167a987691dde3d344ca41d381a214147b6407b86660d9419e83671452296c1758a5109e2291c5308803100e077c50d825500f503460f386f107d6034434d85070a02161451481d309e2296a2d6c5b50ca9161626c834b09ea16b42d885850c16194c3b48eef09b22bbc7a683ab15d516c656c8b071e9a182479745ad89b2074c5818b0115b20eac7a687571dd21b7c32a865307ea168c2da8603156611bc235834f03aa08b402a81b51ed1074e26c858503a61d9c57545858ece2b9a0e9c3ab15dd01ee19483ab0bd60df478887570ebe3ba436e86df0e0619541fc83bb077a16b42da85b10b0a01ec0e9850c95df13647a987691dde3d3459889959e22178c577469b81a2079c19986f107d61a5434d43e189e6044c1ca83e102d11a6e1998365067a0d9c63489951ffe1a6c5148a4714b628345338395075613c42da860f13ab40541ef49958c6a13dc63c85090b4212644ca89d5020217940768d208d373ffc17884f5139e26144d289db075616d405081130d360f92634c367059e13646344d038a3215ba634c16b143628a45f1c255065217947a680e50d6b3d1c13d44a58ed20ede7778f4c81a33db435a81e70de20fac28383b701a22bfc5818b0507560df424485e309492d1632a870d07c9129626a8f110eba1d7c38a8703083a0dec1de80e11a05034635a81e707d61bc428383b7094a13c47a987690eda19cc06847078afa0fd438340d19dde1bfc27886b507560fac37881e70a0e14041db84d5065e3c44334863d0bc60fd40688e1b05da3c9c5668a610b6a2cce05083e481a315f41f581e707560dec19987070772032406880b5159a16d46344707877a2f945f18079098a15e610280750af20eca252c4d516662d2424485e306fa3c443ab875d1dd21c547a984a5082d0ede199870716060edc27a8a5a876f0cbc26a8f530ed21a347778b311e2218f41db85dd0afa058c070843d1ede0a6418882008e0f1c1c1d584d509e240bc5a2843b087a0fd41c1837aa05f13542ee8f110eae1d7c36f870307ea0dec21c8b4581f626940b58a288e0f0eac26a833309e23d4c3b486ff1dde0dec38385dd0c6e15f433483f508720a241478a979f8e0d7a1bdc37b152e15f41dd47078e0e10da598ceef0dfe13541978f110cd218f42ee83f50afa10dc54bc37b1ede0ef403c82028d6b079c37883eb16022cc45a084d9065e2a5c5a284f10c163d4c3b4876b0d1a3bbc7ab8f110c7a1ad42ee857d086e10ec7b780e104063fde03c81629d4b079c19986f107d61a5463c8ffe968b079c19986f107d6141c24a86951ffd2a5e1f58b410de22c045a18a858c16178c27883450ca60efe7968f1083cf1bc41f581e71fee141c32c85051d4a0efc5808b41152e0d14196860b09e2194c3b48eef150a2d0c548c4d10bc618ea542c4f116020d1430586530ed63d5c3b48eef0d1a0cb459884d91e2218f42ee86b5086e10ec7b7803b01c203ec1c68163138a144c28781f10926185c6cb46b587ea0fec5a2839508fe) (q (ReplayFast.packedGroup 6 0x6cc116427f84e627b42648a490cf21d5c774834504fd132613989ed0656132237bc5610b7113265218a2d0992196437b44c98992290c516833509ca19242ee8a3d14062c440e98a43145a0d9c5218a2d059e0bc417582e512ae284c510860b04aa19443b4876b0d9e19c413d81430c5128f60688a2c8993290c51e84c90ed229045228a2d0cb20cd42468a21068a182c1b2834f14061944588c5b5147d2c2e2d4821e948313243b48a43145a05fc4ab833507c2111451044c984e627b40408a43145a1bfc5208659148a291c2648583161529065218a2d06ce0bc44ab8a4109be05fc5224a4184e627b45218a2d148229145218a2d06ce0bc40bf895694831a3419a86590102135c0b1836705e2255c07280e714261a645204a4394863c0a581cee91e6d0f0e26a83c294872c0c5214b0b87820eac51f4b0787560f02581c273160627b2582c3f708f6114a581ca3f07d628f45238b01848a2b662c1833f08f3169c278869a84e709cc1aa8ad908f12b8e0db8fd695b309cc0328f029487061452249d589da275245ec5dd1e2109fe79b8a3e84e709cc13f86f7948a05fc0c188bd00ca255a1f0c34d205509fe1398a2d066609fc524865909be291c32485dd07c22884246c34d06c90f865618a030b52074c30586510ed619c41b382cf0c4d09fe1398a2d15b21364197833304fe3c9c1af8a0303a60d3452385a91442182c32887691dde18f42be83e10116410213fc273145a2b6437b895709b20cbc19982cf15c6288416f8a1301ca17947a6875d0ec21b44338867504fe189c3168163032e18242468079148629047d081ff09ee136c1fd831903ae07641f58ea095c709cc1678a2d0dee255c5718aef85d6284a571c4d917c52b661398a2d117a05ec4ab86f7948e136419986f71e4e0d7c50181d306120d342d48a210c1619443b48eef205a3c4478b8a410bba263450946f7859e0b9c1768a211426182c2f286f71e99269e69384528b631a6c2e484a70b621d02394c1a104b60a42222c4e91ea50dee305862884e705ac139816f134e11341bd844516322b643a584df0676126c58884d309322c4c1fb84ef08ee0d2c30486530ed219a4394864d15b7177431247298b2a1ca45864ad989322c4c2778ee9122b0d2c4ea444589362c4424c844516251ca61d58b0e888b13bc1a586091e5e40b21bdc16d122a11341bd8b16883b0224577437b86f60fac5868b0f09ae0eac27a85a708161da43b5876d0cd219c433983f507be0f941c9809501422ad40ea841d162618242228624883b13dc235846d02421074289851b0ba23cec2b78ec8883b3cd4394822e86f70dec58c832f09b217742f28ad90bc613d456d841d15c52bfe774840b89e60d2c77a437b8bba0cec26f83eb0c9a2c5c586857d161e135c1d5834b09ea169c32a87690dfe19a41dd837b07ea102c21b8b1095fb06841484af58abe15ba578c5a90ca92bbe042801e95d7150c1c747198d761d8233bc6770e312b9e3ab8ee915cb13d47a94aab9da60eea20ecaab0eae1072571cb1101f610ea570c73f0b89107631e83eb08392b6626d84df1622178c58c4ad383520ab2566c54707192afe305865317ee189a559c16f02da2452555cb0f07ea1b7c1d583eb16192756304865293731d5c7a6492789e602840b4480382e205b44934273866626e4401835f069a0c2c18483670cb627543828fbb05a609ca382c1a1159a190410042738666200c55589b91e4e0d7c185834d13aa2acc2d484f50696182c329876d0e862afc3b586710db21da418487050c4e17745668fbb04e6394c7f78e4e959b0684149427384aa0abc156816504160bf403281c700ba09cc0ff8fcd191d2afe2e3857d040206840d28fbb05a637847bf8ddc93731c14173880313aa0b3c4018abf13712b0e1998694957f13d41a5860b0ca61dac33886270bba3c641f64abd87f611b2559c17115792aae4018aba9373200c38289b905ce0bb44ea8ab315552aee0b88b3a93732aac4dc833306be0d344ea8ab389ea3d4c3b48eef02e23c5c57149b986660d7c1a689d513722aae0b88b3c93ab05c457e49b986660d7c18484f51ea61da4777902d02e22cd478889b781f6177414a492982da01ec49448038e0a200c75d49b389ee126428448038e0a0bc432c84f50666200c59f835f06120d3457f8f530ed23bbc7888f170bba178c572829501f62cda401cf2709ea0d2c40187330ca923de07d83090529200e32c880302da019449548a587560f92401c7691dde200c19784d90c7a15f4820480380f21da4777868d06660d7c1848999114a022c197816d1e223c5c26c81630bba200c47b499989aa15fc4cac32f0c79263607d8294914b3bbc3468f111e2e0cbc26c81630bba2b84401c0e105291d9e2d4869a8e6716a42d38aba8e0f144c6ce470582d61bc40b589b906660d2c27a816d114a1c14383836506ce1a541a6897b133202d432a8e230ed61b643b482cf05d6182c4c68255064e0bf4387c20b05591c1e382865913760cbc26c86550ed23bbc31e857f07d626ca382c5a713691bc60b889b68ddf022c10246db89a23d3234fc60b055d1a6e7a486548b631bfc1e0447988f205f40b7895688f3269c0b58a2c889b05c40b78b14883b2c5c2bf8b0c87c3291c2bf8a3c84371b0c10f41e78c1e095439941d386920d2c50140d1866a) (ReplayFast.packedGroup 6 0xc5c1868aef06ea2fc45df8317061a08b46038b0f04222e041ee883895df2a1c1158fde9577008418b8305031e14944da424f8a8600cc1274ab3874a2ff254cc15b171d2a2e0178104950705c44384a8182ae05641b98033003d29f63e4816b10011f4e0328a49003e2aec3e94a4995661f424dac1ff0b3524ae0f488cc91bf2a2c0b889ea91af0c14186835e905f20bc42188d304762482421c237047e237a417c8cd105e23c241bcf5f0b3120be12288e4904714e4681859a903b3df4041473b8b7e0832119c0390465028e0b780a28d9710ac1c445eb810225d22c4c5631ecd14c62b98f9c837f06fc5e844b38a32166a189c15702b2149c7e8424f879a0e320dfc24f037e09c60ab81592001093e1278b60837f1d44010c02116c206fc127c02f02b62e42010c1bf00422db4017815b173102f603480bd010500861828317040a06fc010824f006600bc01881ef02b60c141898b950ab23c3c14c81c904e1093e0198031005e24ac5b4853116b62d745b2830509660c4c25f8b71053210fc12744c38ab204ba138c4b309860f5c18284bf0c9a10fc1388a7d15322a4c2f580ed173909c61dc8bdf17da2e4c1388a810afe2a0a298c53b1efd093e20a827514fd008618b830d0a6208c410481bf060a08140ac86cb00421cec2e18589006600c45b2892b16ba14bc1278f890e731a9436445898b8607bc12786c90e721a942c4819d006600c45d8473b898612cc5b781ef00660f5c5f583b900c2235a365c0b9015d14c61828317040a06fc40e882312561cec5ae85310b8600847c486a70d962c3c5ac821513ca05b4127473b8966130c0df803307ae0c1418b8205103a208c2e1892b02b220bc0ce86a70e761b2c2c4883714922dfa41bc215017a093a417c03302b22ec41dc8a73042a01840568b76904724ac5dc853116de067435586ed00662dbc01084c309660f5c5f583b9070a00bc0318b9b01ce25aa40ec031037f0c1418b82050986055c18684b302b22bbc40e818f032e3dcc585801f07ae208c0df81ef136a2dbc5af822d0b86084442141bf8966130c1eb8317061a2db460881bf045a2f0c1088081106d06fe0df8c0290470c1418b8205103a05640ab818f003e14540d3830d15fe1f4a40ecaef060a0c5c1028157061a05645868b0512562074411822d0322007c58a8b1316de170c4174b1387722c4a411c92b1026208c608821117862c560e18c029047204c0ac80b702ae056425c8191003e0dcc4114b1386e620bc2e18bea92572c4c4958b6c960b2c345778305062e08142618157061a12cc0ac83d706e6007c0c8822d161e12e44098b13160a2db2589c1e903de2eda25cc4b9042a083c5e244b9898612e425984bf16f22c461088b86961f056405b4b0d95de0c1418b82050986055c18684b302b22f545b08bd7175e2c340f883d706e6007c0c8822d177a204c10e80b716f92c365d781f102ae056440e83b9179a0dcc00f851707192c2e0e38bd0960b2d7c5ac8b5d041e07ac4094aff9dc605bc40d4aef82ae056440f801f14871474521481f8a3e14942db481d82ae056440e881f003d2aee0b587ae956705ac3d648239046207c3e980a116fe0ee45ac4a87818e3d3a524c0c70159290e29185b6936b0dcc4da81ef103e0ee45d881bf17cd26d65ae81bf16d1204e0ab81591026204400f492b83d62d7234cc4e306721a62494c6330aee13122f9c4e9099a19a2119c28f046515260ed823085eb17bc2f9852a83ef146c28785fc83eb07dc17a81f4899305c445d444d83061e22139c5750765074e26481d304e61132119c549034d08be119830b045d24562778914924706cc16549099ef6101a473cdf30c4637aa34dc609160909ce26481d304e605bc5438ab3162e0fac5878b0d0b06135c04083ab07822bfc37e44c983a6132434d48d589be26d2401c34f04591a6e4948aba8993074c521880303a61324521869b11ce09cc0e98a4311aa19e43ab8ee90816248a473c8e70d530cd432c86a88d37074c521869b02da242234dc69b0b4e290c49148e782da24aa34dc27303a6290c34d88e6948f0cd47ac48e791aa28f43b48eef02da239c1a786791256291619a89258cb20d9234dc1d304e6132452188d50d362914378816d124929160e98a43012e3c4a34dc1cf047613d41a584f70932291404b8a470cb224ac2c0869a948f142426f8f31125529161a582230d861db451e48d582da2352378c4f50696183c3784a4380ca1322520c33105da0d8a51fc2f11f5128f61a58ef6945b196c1b34a21868e3be2362c0a104461b141f24a03869e3c8a4dac6591eb125ee26a863c92d3182c12a8fc30ca517562ea84068e67078413b44c99ac6074c13984c902d625a439989bb0cf21d5c774840b13691cce1a583350cb21a544da873312f63cdc0e7823b01423bfa3a7c6090e9e3c4239bc62917ee194a378c1130cae3bac0b444c982d61bc20e9c1d3148d09fe26d8c7883a709cc4f684c91492290c51681d304fe2bba360c76b0eba3d4c24f863c84ff0b3c2c0832d0bca18e43ae86d105e20b944ab8a2101ca3b920e9c4c9149209cc4f68a43145a09fc1af834f069a288439b860b03a509fe13989ed0992292433c87570d823ba417f830104fe288451e82c70c063ca451f41d39406074c2d48650947b06a40d98a0303a6073c11d8b0a9427)))) (q (q (ReplayFast.packedGroup 6 0x2f7e0028003015d2f5e2b781ca937309bc1368cf08baf03642eb8264843308644dc4bd581720fca573c18102da28da36dcae70db520de0898836958f18243b246bd868a2b1a35ac18d202606b210cc329043115b635a856c8ca3073c19282fc8c7f095416886508adb0ca431f426b816a15b20f9c6bd05fa09ac0f94bd19e9615cc7de41078676041a5e7c33b06352f367698b068bb71764201826484f3095413c4405880a176a5c7c65b15852d6e1a68e80958f13b45c7421984aa08623a9c18f0322072a164c2c915a2169c56342c98b522d6a12fc25f0591179e19983648433182c10c45e186da1d4a286c5e10bce14325e2c0ed0bd209ea2e8c5d103ee185a3a9c0470ea6192a17ccde305f2377a41bc3450c1e3f0434742f98a8220da112c25f0635088611282f904412f0e78b8f2d13a92efe29f82028c5309543b4876b0d9e1b64338827b055e04e43144bbd805e03f25dcc50f0bf12ede26c8bb3894a2b925d8c53b0bf12ebe00b8009011d2eae19f8f369753000c07f4ba5868a11e25d1c019001602325cec3390bea138c3264b9b86623ea25ccc1c7052d2e56116822f03b63bb25c9cddf1ada07c46204b9180923ec25c7c60f0cad2e1e28c859896df2dbc1174b8598e2187c62a4b8189c23dc25bfc5d11e7e17da5becd2708a12de620184c496ef072c0268f628dab00bc07f421986823ba436a82190db92dc61a482238b52088a306c5670c2d114e30683f708f6044c2294b6f8ad2185a5b6c4ad087116c612083490b5216c25a2c4f116892b8e024804d0455047608e8ae296d30d047854b03868a2c0a5b3c25905891d8e3b1863e96cb1d5c774868e96c7012c0934217853e085a5b0c02d00cd2d7e070829096bb156c30b4b5b8b6a2d32141c2830635085e1a082a7042e40e25acc04b025906e60e5804d0371194608582ae843308643284b5581f60a5a5a9c2e3167d1c1619c87048b5b13c42d64b4f895e12ec1eb4b4986120a4217dc1a10395086617d821905592cf600c80ae966b0c44181831716692cde188830305252b4e569822c966b3c84812831a963b0cdc100828185020c6a143c28704052c5e1fe843692f715fc4bd4af183aa080255fc345157d1bd61a786f490870d24578423d847a210a585c0411fe90eb61b783ac960b13d4582468f868a1a3a325c0470c9519b629c866c8d0f012c34344358a8e10d246ac33511a900f601e8fe287ab3dbc1ea81fe960b0d2c3294af5867203ec2fa82948d1f13b4347477b86160bfc10046f59e360d8217bc35118410ace2238c88820f165408342b185660bdc1584435807610d2239c54108e512e60b78b1c835f2cdc3bd40898112013c58b8b0a8347022c2cb408981122c3c5e88bf1162e1bd459e802116d20134024804b177e2e045d2855700d205943924089961e14e457a8b0f0a723dfc5878539062e0c3411681af0112012425c8b35160a016c0d18317060a23340e381fe960b068c182830d03be016c0e48b04966b2c3c04480030deb032459a46b7805614dc7c44089961e022458785390d6d06be18b830d045a2f3c5de8b49035e008401686b784e215ba0d7cbcf008e2f5c024804b16fa06bc5d183dd043a1adc50286f500ba0e6c086897e967b02e459e4b498aa2155c5e240898006008429c83d30ea214642cd8089168f0f4c1f7413f8a6e04fa5a0c0ed01ce22820d7c553041a06bc10e8b7c8b77158c2dd47d380761f4a59fc12102a92cf659a81a28fe705bc3f94a8382de2a0a59cc7e7030a200259bc16d03021f9a59ac3d31f652cce1ee9016955f08741ee8aaf14092cc60b588c0962f000c0168020962b3ed47c04b13874a074a587cb0f00060124026804f00962e145e18bf50aae300c0e38ba917860c5c182815916262db4064820101192c4e0b2806901761c945ea46cb8a8e1b2a587cc03062e0c140ac81c7004208040648b0d805a0232585c2711ed12a6654c8a3102d626aa54cc17d02de256a543c0b90165292e0b88a2e936b05bc525499582d6231a44fc4d9132920fe089860f17551ee63dc816b0fc51f4e0ab8ff28b1f170c108900f04190c4e0b288b4837f11b40b284491189068e01081a316c202ec0248b7c8347030405f804916b1008601081bf062e0c1418689b50fa607fc0d281a30b1e063c0de81c504e20c4c295889f06be20fa44fc305062e1f4c0ff81c7150e06fa3e9c9b5004206fc0ab81590fa6063c2a28031037a071c0d3801f113e2a1e0608b68913f09c418b830d1dc620fe3bd80c707d608ac7ef84b9107e05c43ec477b8ef605bc3c647d3837e227c06087d303d22a1c0178a98950f06fc0f4802104e21d445d947d382ae056454380610fa52a1e0ab81590efa22cc3bf801f02d6018c44e489f837e2a1c5878b59161602fc44f4b0b950e2c3c5ac8021037e0c14186806104e23f7c7b48b6f16d22d9c10a81c907ba2d8c1af8357156d2a1e18b830d150e08ac0e18b68913f06fc182830d161e2d6444f820f16be0704582c35f105d227e0ab81590f0622d43c0816b003e018c44f4aff82d62272577c8d3157705bc45949b5936a01841f74ab397ce2acc5f849b582ae05644da85150a2e007a4dac021062e055c18281591576007c2918aef038e26d2577c15902ae2aec00f85230042166c0ac81571576007c1388021037e0c5c18281ff037a) (q (ReplayFast.packedGroup 6 0xdd40488d8b00ca028c28a8375001606f40af81a700321e3440d8ba300fa317200cc3751bf237041988a3f06ea004c00c80ad1982083c3c187d9013220e20afc3751bf237040af81791982083c0d780bf0f0506be1a78f9282f3004c59e415f8146057a048c0a300ca02440afc78d02da1f9a048c37507a206bc71c81791b82002c0328df9005614dc1b98ab30032057c10981df03d63de40484213801600ac29b837517e6006435b86ab0dda0d9c7dd82131056024424283b50709084e28e80131e4e3a047b1415f86ea37e40cb8c5d03d2057c353867f04261dfc19981ff07de089c1da80bd1981084e1ba80c11bf106be1e88375029a342c207814d01460f44178886b0f8e123c4384179859e06a40cb81ca81470f4405186af06ea0dcc0bc8fa715662fa47dd8683035e1cea0bcc0a30a3a14541b981790ade06be1ab8dec82f3004c0648021018e02e41e881af01461abc1b98065042607240e08be91bda32ec62c8dbd1f7601a42ab872502ea05e43e442138192031c28e837506e61cec6288cab1bae071c0e18f0f1afa36cc7198557161616fc10941af86e6028c1ba81af1cc11a0e1e880130016019c0a4814d0f86123c244878e835f028c1ba8373039237a41ab8e288147028c1aa81ae81470f441d2851d0a2a0dd405183570ade37e2051c0a307a20e941ba8dd9039237e2051c0c9018e02e41e883a506ea21a40e48c5d198201a40e281c11b1637043508041041e1a8c34180a290d30e9428e851506ea15bc71c46af87a21abc0e487fb86e621a2357c3d106ea0dcc3fd83570d5d21a643483a51cf521a61ba8e9a8ff70dd41b98ef68f8f0dcc1bc8ff08f8711fc1e8478f86ea0dcc4478b6d11211cee1b9873b074a38b239dc3751c710f467d383d08a4707ac78143d18a460f444348cc71d5a290c75783dd1116170c70245238026031c59e43d187a203245a343d187a2148c28e8fa70b6e3aba1e8c7c710d20dcc2d183d1018e0fac3c781c7038608bc3e18cb91942308c6488c990d42011c39d47c38b460f745f888388f1f01944348cc707ba1f0c0bf888687a30ddc3e383d106f215f40448a7d098a1fec3c783f294fb148c28a862f060e0c6479781ff0b311e3e0098019096e02bc53e8869188a328405d878e94fb006400980af096e21a453e8c23017e1e3a53ec4b710d203043c747fb86e62f941f98fbb1ce51f1e1f787c70a4614542cd87fb14fa36623fdc065003a002c0e381a101fa39fc63247c78a4614542cd85970676065c0ff857d0112148c28a859700ca18bc434837706f229f47e283ed09be131427b87c7072a2a623e3c7c710da05d43fd4a7d8afa022429185150b2e18bc7dd83ec8e73377453e424b8e72092a434c3751f4e3a223cbc1e918cd1e561ca88688f27105413a884a8f1f3eec3c78797072a1e4a3c7c27f09ee1e54778837d09ba1e3a7ddc37706f2140428284c49f6707a478141ab8b7e06aa7d3c51d0a2a15ba57ec259066e2bf2555c4d91556227a7d0c7430b893e0619883649efb10541c24e0d9c1a113c69944b38a1e12ca7bdc2a7042206b25b6c3fb16da2af25acc14916b13de61e98e929ee707bc2c746eb8cfe1bac1c24acd88722b3421d4f718c423a62769c36706be2ce619a865a95072a0c59c499589be3b4a2ddc2090b7522b60ad8b968bc33efc6038995115906360c685e08c1b18c430645bb8c6616ea7afc4610c2906c62ab80470c6218540d886169eab18cc7d34f4b860e0c3c317835f0cb93d263188b5c9e8f10bc2fb4f3189321d6a48fc4c915ce231c0b7891e8e5b2ff43968a3782d605f451b4f2f838a071c183830f06be18bc32e8c0e956b0d5c55a46378bba15f431b4f138a1e1852781c557161616fc35b4ed3866a3b4a08bc1170d6d30de0f58c369dff02e41f746b3961602f433f86b28d5f383c70183a51be909360238211041a1abc1264ef98092019a77bce43074a38d277ac26f03d6066a6bfc7691dde227a6becd7d074a35fa5a1c5a713a12a7e54f858716853bce27b8abc8bd717ac4e24eeb89c210da5d4c00f17513b9604582029da719643244ea589b61254779498d84b20b8c4c64e8186660f821acc24506b1393e2c885f10c99386e27c8de38cc6041a5f3c1cf1f86210a0b4c34b02d1114e27784528b5b0d0c5f34405869216b2131c26308090c1618b80890afa0c141024cd989ea33620f3c34503cd25a61a289689bbb05c40bf87aa9b8b036c2354db582fe254a5facbf11932332c1088ca097e32fd45f88daa9ac713e46b14d9d801a000c04940a581e202926b1ca83030a1f9a693c5470721300e601843e9a0f0ce43264d0386120bfc1494c8f81ae03fa63cc18f18f110a61ff842899130ffc0984c7983260802638c57d0111029620180a498d33dbc1c48f790a8e0a5a62ac10908d9310629e838e984318041494c119a7a39341558db4980f05c427c8fbf02fe226a601cf6f052d10a612d8fe8814b096c052427d885209f2525c18514952ff60b8818502fe25522a1c54307110a1601084c485030a1414044c98306061426442fb85de0bea5fac215041e37125f8c21d1c112fb628d850f0bed2fae62281f11ae52f9e277811302d12f8e4fb816b12e518fe31f82550ca21b5a31ec8431e5a25ea2ebcf2d0c790bce12a8650856b0ad417942bb8576175a437c18110dd) (ReplayFast.packedGroup 6 0x5c04680208c63064c0ca833318f231c418d461d90a2179444c460d909e179444b45fb8f4617943c245bb8b2a0cec63c458f8172153c0c087e28acf090c124882c8ac305b4402455b8012005c0468107175d15566928d231b11153e0b7816d0f1114c640a85e5106114ae3da85e50f99147640a80e50f59033e2fa80ce8983182c48844b7896e391c30e8e54896f187c3108eb8896303ec752447584b20b8c14a441d89d60e541f343a38a761b4a0fec1d503f90c860ea8f5d03fb08ac78f832103fd07ee0fd81fd06350aa615482a51b5d0e7e69b82a71a51014e029839e862b13dc10343138a9e3dea005c00b16690c1e0058f6085eb002c17a420d801610720dfc00b1f5d06c60058f9c8313002c295401f8016007a097c0330715045e2d08fd90871011e09780471e9504560a385fa817b28a42c08a2a808f072405e8bf3096e12f45e98115008e04cc0a48153029a2e9c2368b97019a07045e082e90d1218646054047818e01247978bb5033a019c0e08b6b000a00cc5e081e917d2155c0238116822b2f4c5f98f2f176a0c64183830f0c5e2e0c0218115031203245b581ff03d206c400983eb0b3a30140e08bc10456163c05a8c0883630534456418997a604545c18bf3096e12f40c4814902a62e9c0df8bfe83132f4c08a8b831e5e2ed418c8307061e07045e0822b041e0624025819d16d607fc495418997060c4c5d34115817e2e0a05ec1c903122e0c05e80bf17a502f60e4818917063d546048319061e2f4c02b822d041a2f0405e80c9062a238c306860b181502f65e9855316161ac4352867d00823cbc5da8319060e18bc5b581ff004604540f480bd1ee61a841d58aab14f5062625b84bd0536159c3ad81b108de054c0c441b1829206260d8818887333f2c464836182d622ba0c4c04f0311004e0098be2862b013c174819c841b08541068b7a853b29d4466809913c9083626084b7096212f41078b1083630c64187829d045a15ac14d41ad835a16d42d38ace835b2b142d48b4a825f04bc607419d81922d82097c1c917c20c6425b830f062a12f45ee812f00920134027804b171a08ac5e58bfb175a0b1410782a50a3a307c23a844f156104be0978c0f033a070c318830f062a0b1c162855b1ebd0676607812f1e5e0c1c318862f062a067429d8725176106767a48c1f17c2187c60d412f825e2f2c02b8c0117f6074c00581910c6618c41d28c0f17de157c29e852a825f30045f0812f175a06b45fd86e90e461ac4352819c835b0c3c18a81a9058a18340d48f2f096e12f4237872b039504be6008be1025e0e8c0d8412f97c22f7460081ad0d621a940d48307061e0d8418c8bfb041a04bc60b822d04222ad40cecf2f17760e946078bef0732093c5ba819d18251476797863116ba06e2106cc0117c206c63108c1e825f15840d88561074a303c0978bee835b18cc0d68bfb008e192c1068fab0412305c37b8c1e835b0e8c60f8555054e3dec0d685bb182d12e6017804b028e019a207c3fb092a10da00ec01d11be05bc4fb432180161514298415f800e1cf2051ca4b0972293a00ec171030a27aa009c17102fe2532005c0a302be007424d80130016290c35787f30b4e2eac3b48eef064218bc26f850709fe305477840a3881e004e00e800b10c6004c23b87ab0146126424d886d10d613b430483f70fce2c143b58f570a3a11423d5c00b1ac51c0638a87008f370dd4421401d801600723cac24106921d9a0ccc34d03311e4e27488428f1f0d3c7a2478d9dba374c1088e248f0736bc10e8e208eff0ccc51f473986ea1112005c77f00161ce20ccc2df03311dfe032800b07e51cee1a48be68a4f054c0a484708a2b07041af400b82be141c0af8503001623542be862f02be13fc0448ef08017057c27f800b0a2a149c7b685f886ef3cb41e1400b80160dda190c32102de1fdc548880e8e4b3d1c148437386620dca2f3cfc70bcd1ade19685d78bae28f2357c87702de20222e4c2470b911a9e0d781c11e4d1a0e7978319060e080233fc32312f51476436879510c512161ca83de876f13f41db873088d3182c013440f86aa2a0a1e8c4d30bd2106a143c28720810de67968a3c8147028c032873886e70b7c814415186620542149c6091e562c12125c4e30871054612c82df0529040e12c82df069a0b1200ec24b0fce05f43d5400b80163bc428e85150ade3032005c315060e3cbc0af800b003a053c7978bbb06e62fbc1bc8ba1087e1e4a00ec29902a20a4a005c10308120074005837317de105407f8ba082073cbc1838315003a002c1e88103109603fc14c43d186e63cbc183831506f210fc1e882930392303a1e8c01d001603f2081cf2f17760074005826704ea040c5d0437786ee0de460c8c1b09890e167748f2886eb11a427e424b82de05ac3de422784aa20da109ce0d1bed05e627b846c82bf074c009c51d0a2a15bc1e88013074a0dcc0af8be906ea2acc7dd87fa82bf0f440af848f09261f220afc06507a2123c051c80102da1e6a048cdfb1ae207c4621401986662a5a009cfa700260dcc1ba8e608027028c1e8851506ea004c005801900ce02e406380c91bf2330462e80911b82083c0af8d8b038a38e40a287bd0f663c9c5cd81a682bf07a412586a081230dd462e8df9038206f471c8d8b028a07a43de87af06660d7c18581fe8033))) (q (ReplayFast.packedGroup 6 0xa020c8c18315cd002e18c800a830f0ffc21c417786761654377415d8a9e07cc3f140af8c5e2f3a011c5250a2e064c0c781ff034631e2008c023103a3e22004c0110012005e0328016811f030c0ff401785521ee2008c0110a3e145c111862f0c62006a008c33506ca03441a685250a3e16e4008833d0a523aec7b683670c2e0b3c00b817f02d61ff43ea87df0fb62654785860b064e177431440178f6205dc2d48ede8023201475d816b0f950026004801104d21e22008c0090eee00440b88798802319642ad801711aa15f40048777066a18bc28f81930a52065404787730d521e1c30b860b183a0c6c1a780110f01023e004816b0eed00461a3879f09ea1d9a004c011001221bc05c8187089900260048234802300442c78659066a123200bc193031e08d40ae833b03fd004640f8011002e02e405780090c5e06440c98195011e0084117823506a62f3c0ae42358326063c19a81ff0035023e40f8011002e02e405781910326023c11a834f0b1d023e2c788d50afa15840b687d50fde0d2423c40098172002400b808d0b76023a154c17d02de1e9a134c16f03021dda0f9c18102de05f43d380650eed05de30587b682e7197413f415d82ba159c3be82450f3d05763c48873048e206205bc0b702ba0e7c697415d85560aa46d240b79bca0aa469b401b80361a841a0401b82ba0d341a78173106a205c05b801b0c6a07cc28f85170a5217e40bb822386b60c720bbc32d0322063c7138dd504d208441bc863882e7006c31a81f302ba0d3c1a685250a3e145c29485b90c2e17e429285170c6a16640b988111082160423441738322182c3c640b7803618d40f9815d069e0d3419e87d10fb61f7c3ea80b70fbe147c28b85290c2e17e43058e24816f09540e7832d04721ddc03287a705a21b7419680b6803707cc0ae834f069a0cf400d87d10fb61f7c3ea81cf04aa0c9428e87a705a21b7405bc6cd02ed006e0f9815d069e147400d82231021006e28e80b7003605741a68011024e0d3c00b80ad067a147c294861706ba1e1c0b987b686bb06441ae80970a5608e40b987ac8a57325465382ab19090d763c2877d0ee6182c31f40b783e605741a780b710220194111c34d069e20d44198255067a1ec408582d104461b5c34f4223869a0d3c41a82d104aa0c94367817781ca09ea05bc35d02ba0d3c1a6833d02ee14ac11185290a3e185c29285170022005c4ca86590bfa09fc2e080b70a62215442c85b50142182466f453184aa194441082f3104d14ae28b852910a6211c4ca86590bfa09fc424884d05e716d405086f082ef05dc0b8884e82ef05741a6833d00ca05da111c83105e6217a0bbc22305e605da1aec4f502ba0d3419e876906ba211c30586570b6a21221aec15d069a0d740ae834d0e9a07cc295876909ea057419e8f048a57145c294885f132a19642fe836704fe0b3c42c86090c4d0d7627a8171105217ec42d4177905205dc3d6422390b605dc3db41f38bba057417f851f0a2e06440c7853103e620542f4882509c619241ad8bd683e71774298899502ba0d3c1a682ff03e6193427182230a5507ce298852902ba0d3428f86170afa17744ca834f069a0bfc29581f30c92138c111c4e9044605c43ed4223864a17a441d835d10ad07ce1a6834f0bba2654295833d0a4a147c1ad8fb709d2088c42e8847106a08ec4218325039e07cc3b4422389d2063c30584450eda1b0c2b68191106621440e7823b0f06088a2b6c60b064a0b4c4b48de503c2360a295c7fd10b620f4295884e8a6305741a7834d0a6215b42cf857d069a183431984f51afe3d4a2cfc529069a147c30b834f0c3a1abc2c0859e8d5f214c405885f108a13d4192867d84aa1cea319c5e5108d18362f287da8bf70c941ae459f804e179430588468adb214c405885f108a14ae19284f506bb073c4b4434185d61d4a0aec04702ba064c0ca8335063618cc00880c90041057628b852902ba0d041ae83310a3a17e4004818f002e15b4295859f0b0218722cfc16b101515b613a80c90119147617886ae86bb064c008819506360084064863286831abc1a082ed14910d063578517032200240c980110a5206541a0831b004218cc2fc80c30456204c2988bd9178e083c5c5434186ba145c29485f90a620724767431d8ade1d4a13ac27503e207bc6bb4275987207ac62542699c4e07ac6d1415d81123c84198867d0d5e0d742fd82cf0012006c03282e51f5a1b4c28b85290bf20224790831d0a4a063c13a815d068214ac13480e50b3e339a1a0c18f1b4509d6418851d102e136412a85e50ad9057629285170012005c0ae852b04ea33d40f482690b3e024c615426982fe0fac306415d8a2e14a42fc80891e420c74292815d0b3238620aec5170a5217e40c8819303c207a464080c30456348413480e50f9a1edc3d8815d06821b8c3b145fb8a2e002400d8529031e005c04687850efa0bc47d687730bf217ec0728c2d19d207a467846e99b02377c0f48c568da71ed40b587da8d5f1d4c350c51f0a2e15ba33ec0891e420cc400480170172023428b85290bf219f435786a10182187463b46af8a4a145c2cc46a18a2e14a42fc8009002e02e404686a08cfb145c29485f90012005c05c808d0a4a166433e86a19892386403e85308cfb149428b85990a5217e406082470a6231da319c0090022) (q (ReplayFast.packedGroup 6 0x16ec46580b7116e3b8c75d830906161c1205bc8c9116a1e4c3b586d90b520d2427483271d0222e4305896904aa0b4c15782ad021206a410580b70be73fbc6f045bb89f2247c2f0833307c222e422287691dde40b42dd8f1111860bb42e0cf230bba23da2ddc8b7068222e22dcc11b003d11be79e846e8b3f123c27e45999e7a3faa1b8c3b70a3a19641b8458f83423c541018641166d162e4ed85a7139511562c9858d03110ede1b683b708aa05b4533824713e9147e3058afa88ab115428e8333147e0edc1b6816d0a3d158627487388a3f28241208a66876f0edc1b6816d14d10ede1b683b70a3e05b44fa8f3314ad156e28990268a53137428085668a4b012c09843b78a3a0edc3bf8454876f0db405980b5076e06b4652451f82da299a28ec36d03020db40b68a3489430df41de4475866e11d21b8c36d06e205b4532447988f212821dbc3b71412026c52b436b8afe160454a403f86d600fa28bc36b0d6914361b5850c80030dac00044cb86d6199a250c36b0df511e61b5866a88ab0db41e5841982da257a1e8c0e501ce2bb21e5c17b06d90ede04b809915890e9e2d5809b0cdd0dc60c1836d86da24740b788c486db0db41b8865906ce23140b582f111550dc64a284d9065e0dc41d388ff06621a4c79182ed121e0c244628ae50ed23bbc816863b136e24e21d3c8c51e2e1d5c7748697176e28f448785a3069a0f841738301060633644a18095144208c44764371915605ac462436d86da25021b7ca911e5a11121b6c17111890dae1b5817f030a05c4266837106de1f943d484e90be61aec3b48761088a1f841b6880d065e3c5c7888a910fba17743fa833113190db61b5817102fe1ea40c287e506e20dbc2f98769088a1f8417383351f521f5c3c9880685bf0b7c5cd436b86d61ffc1a5836c8707112c732436d86d62254294888486d711541b8836d06d613b4304838310c211fc2288f570ed621d4794886687070dac1d383b707050e9e276837106de13641d343b786d61824276837106da26542ee81d308fe114438d874b0c490e0e1b5836d10f2203423f83cb07050dae1b587f906d6220c2658892874f0e0c334847f0ed224543f4438386e20db41b784ed076d0dae1c1849908ee0dac1d383d101ce12821d3c383093212541d3436b8706126424a836b074f1f140b587f486d70e9c26b838308ee0dac1b884190e220f4423c85251019128629287ce87a30f441d34479874e135c1b88478874f0e9c1c1849909421dd40b58778898f196408344a18706126424a847706d60dc41b783eb10fa1f0426980e708321c442c5887a88f30dbc2ad43d1899e0f441c1847706d60dc41b788d5132a15f42ee83ba874f0e0c24a83a70932147a1d3c38308ee149423c87170df20e0c24c847702f60dac1b683a70f7d11e626983d10706126423b836b06e2106420b80e70bba26543e7444d86b21b2c32343d188aa1f941c1849908aa05ac3dd438387a213dc23c84a102da1fb403f836b06e20dbc28e838287a311541e8887507a201ec3d043d189ee11e422a83d110ce11e427b844d0957137c32c850887a30f44250c4c7094214221e8c5a709e20db41b783d10e160f7a250c4550942196426b88648943136426b888088f313dc22a84dd0a120fac23c84ab02da1e443c584f30cb21e94250840a895711541b8836f0fca19643f8880d09e212ac28b447987d61e840b6880688ab115423c85608b1713c436f445588aa11e40c08790855313dc154456d85a2007c1c3843888f311e41f5887f08aa21ea2b3c04709891156278836d06de11522b0c1810f41147627a851c88f311e40b788068ab713d436f447982de11e22a7c0330a63013c03343bb87761c0420b447989ae0cfc3f8837106de13c423c452b8c122df44ea45299e6e1c3428b452589b20dac1b8902d0bc63e4228fc17b0f89147627887f08a2f13c41b6836f0b4e0f7a255c4d9095511361b5836f111a21ec2268888899713d41b6836f0995115622a8baa8997102c22ac5a708a90e0e1c183bc894b15f47a844a18ed213641e844798d163cda234c2a51b7d11362bf8aaa879711341e543b78cd20eda226cf570ed624521dbc71d076d103e207809b012e296a207cac9013228320fcc1f903290f461b783710cd10f2e250849f076f1824228439f8b1606221bcc5cb0e7e28f21aec2d505ae0b4c4c5435b89be19321acc3cd0a850c7e18f83588683132c25284448643112c2238d3a863b076c03b43159f421d7a183cbab0b4e2b820dbcd3b1a86111c69e4009801206da17ac00915010b4600483068327002417a41898012062200fc009003d063e48b815d82de22fa011c16512c1006e265848f09ce0eda00bc3491e010026004801702ba006c199818f0326080416883d3175d005e00b801b0666008a168c193031e401c00d42bd81420ade0e78b70802301a400842ab9db62452154c3fb092a11ba0d2c1a515e10a06272864c84d300c40e54261857a0adc18d403f819a00fc3334225871a0e3c106c3cb078a107c262412d800e000c09641b786a2075411581b70c5e0cec130820d02ae0892130c33b0c5e0d440ea830504c20c820fdcf2f03f5033e24b80ce846b03b41e8402980523df2111c4950629085e26d840e83e71394727416989ea05a2005c30b0015079e10e8216834713b40f341959e5e) (ReplayFast.packedGroup 6 0xac4011830700f60b5419983f1069e3c9c0ea8197138225644de89c70b4e0cbc26c85d7055615f42f28f510402263c0fc82df0256186441f899a832f065c4b2895b12be266430483850ead065e0cb83bd13b9065e0cb83bd865e15fc26a897b0bae1d5c2d38ee90779065e2b989d1147a1db4339819713750fc61f289c112b226f44be89c705e60cbc26c899b05561a4c2f2898e87cb0f944b2895b129e0cbc278863c87cb1bdc27a834b147a1da4777871b07e2195216ac0d10cb2291405a834d05aa276c4b189cf130a0bcc4d242d58c321bdc76f860905a90c1e1588023060e27144b58959137a0c8e20587690eda3bbc361828b12fa034433c89c6860f0f9419189db12c60c1c4f143238e4a12144a6896512b6020419144858e4a12144b889dd0b160cb426a85d6890b1c9448a83070ed227444bb86ff09ae1c9a1f2c0d111aa265432c84b30a82166c2908615016a0f944ed89630bd6273c4c286090b6a028463d8cdf1b3a152a1f2c6f71dbe18243c2878312be1b144e543c38b4e1ada1dec95b122a272a183c34b122a0c1c3b4872312e90dde040896c86470f0c26a8bcc860f0ddc4ea42d58c162682158c02307ca2c5415882d5060e26a43b98954860f0b5437e832312f61d5c7748bab15310b5616a89a9136226ac4aa834b0b4e0eac5a28095014225e400484f51e6e1db433983df0e861dac33884d70ed21bfc19d87110b8a15f478f835b00f217741de81d3074a189216ac4850dfa1e2c3c4833b15320eac27885a7067e2d1404a80090f0e0b54183857d06b6177455f478b953210143b687431dc11e260b7894e8f0f05bc4a94733929a0204583895a87cb0f944d486fd82de25621f2c3e505630ac44b144a1899e0eac25043e587ca259c2c189ab0b4e255431bc34b15c23cda1f2c16f129a09141f2448582de25921f8c3ab0f150f964b18955129a2b644ad42b182de26ba129c1a105d63b8c3bd86371a0506be0708ff6832f13ac1d58484832b25a412a873280470fc439686fd0666277c4e18789069e075479382cf09ae27341d5802313c215fc197899901121d743af86d10e062c1c03c815b1ea206540ff8993032e094c0fd40239e4e0b3c4ef84f10b4e1e1c3b5876d0db219cc1f28095035e00240d489a30c16008c1584789938627341d587888f1702845a2478993be260c4e683490b562d1405089608e1f182c16985b104aa1c3a37ec9df138625cc2c184d70102273458386fd1dd21e1e20589608d8b13cc36247858c1225c23c1c60913011e0626d843a873b2f7c77c405380a60e722d8c32712d1034632c80d0893f1e5424f85b08efb0914124889c8ef311b423884011e6a2dba326c33b0b2614ec326405380a61dde2b18057045d1dd627a8abe8def16a437b47739356102c79689988ae72d0c4f1410f8d1e043c2b9476795f20e5457b4763821e043450f475383fa20ba3a6ca0d048a279239fc10f021a22e2345c1db0e7d0c461888303052919ae0d08b5e8ae7183c4d341bb9e4e0ccc0ea866b1ea21a2c2cb81bb0ae61e3a2c3c9f90b0e29ba380c5a70e011d2e54e857f15351cfe1a88fa4815702a4055801e84a7094c13b4701812a1c0239ec17f02e2253a39cc633003d1b1611d81cf068e0eac2d586c48cab273c4e8832f0c79193e273865486eb13a41ba864e8e5705fc4ad47298ac227fa248c48f0922255a392c57f0b0625da369c57f0b0627ea341cfd31efd14ce1a4894e86bb169c50242bd80761b4a145c23b057907f61ae80b903f90a0e1458282866f0cdc39442b784760ada014c5330051065679381d5069e0c14199819488f31a0c58e43818672064c324437f87020dfc23c41d983ae07641d947239dde266238dc9871332261238bc0e715b919561a485b506ea1952388c60b132d1c3649a85a911d10d761ae8ab9048e29c21aec24104722a3211ec5a9164507f6124823d048629e2037cf3b06ba01bc0fe461d8aba11aa22ac33316b506260c484550c390f567b783d504011c2e65e8211192d1b7e36f84708e03139c45246fb86663f140ff45e78666179a322c6450b1a3a8237cc5e914c506560ca81fe8def169c4bf424b87f6092a378c539177d037e18880df037d1bbe2898f3e8dc72d3c77546df8802185a36ec3fb0d9a1b2c03346d783ae01da369c74909f6193201cc64100711b36019802f08711b2e025804f15791aee102866b0b2d1ad602b8f3d0595045e08b843a8d5f11c42008f348d3f025c34f46478c8e382a356c0331a4d1a862878d908bb712fc2ed469f81322b2a34bc1570d591a2e72b82028cdf025c04d895a8cd708142a281fe8bb712f42ed831a819f138c06746518cd61944518466b8132026c500435380e6131202ac3fb08d601547f542c185820d4a333c55d08e1194604b8ab68c8f33bc20a8dea8c7f00cc3a44639838e080a319c15716f118c654581548b7316e4043801e8c532d0445480e511f918760ec82048bf7179447d4039840a080c01c81be86bb15dc03983b285bb0b741ae85fa85bb0d7416e4125824a048c00f460d9596026450742dd85ba0b644c445fb932e0b6c56a40ef895e03ba2dcc5b9003d0a0e79782828b7706fc03b45b9837e1d52105c01508063a8208fc11f0b7104261d985210a32185a05bc17109f2247c2f08333147e13e42f0891f05e2060c27c891f0bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x158431a801b030a05c40518a1f00121c04518436f82e210fa15ec4e308760af421b430786de006c7408171091e1334272830714190dbe24784cd030a05c451c836f14010cde1ab8e3481e30bbc078833686f30e4c62a41e5875e079208ec2e302390bf60b882fc821f13b4087418383063e2a132c4ed0d35033e13380ce843f03741324087810e087a16fc62f0c89082e0ab820a84bf169c77e40a389f2028c0b881851476386c00dc2df02e20b3c25089ed13ce13344f8801b04be27ec3978ee906f211144f442df82e2128403284f905e212dc1ea82de896f060c3c985a90eda1d0c11d85ca804f12dc01344e79e72069a272c4e90f361ca2270c5a712650d7616a835c830705c40c144d589aa2fac0f78c3689ab364c3cb8e06899338ac725841519f5089e16982268943019426443af82b20eba243c2370e9912160c28171142110ce082815708650ebe27084c5075e079223ec70d0b6a169c478444d85d2248a1f2cb030ead0dd62d3837486d309541698368859f0f9427c82cf0e590f9603283e4887f061451c43f9830a28ea1f2c4c9059f099c1f280cf06623ea4167869302e236d424884450ed619c4305862a87e33cb481643ed8cb63aea1f2c2671406033a1b5caa306d62a9212cd02d1465047612c811d01e2056434543d5869e3b4a1e1ced11d36113c6b0400b845e08ac2ac800a8783381475785c31d590eb6738844f1a910e1636f846c86ef076c3aa41bb83761a021b7c4e90f35033e0b880cf099a074c1b78a5b091e193a1b7c4e9091e1e6a0c1c18311910aae02f82aa868f05fc4b243078c9e296a17ec17f12c50b562da85a914b5095e0508097126d08fe2ef83f90c0e095c2e7423785aa08fc11b89f885ab28e411d89ea819f033c0b889fc819f1cf406782d502e20bb419883e113fe3c8c184832f06de1114503876901f63bbc45e8294819f1cf406782d485bf060c45a40cf82e2033c16f853513fd0b7e266856085ab05c40c28a00819f283c23e84871412033c50342ad85c6048430982cb0ad611c2150c65111c90a1e28d8bb884cb1764132423d8b6a08f213cc6090a3d09de16b837a84bf139c2cf421f83ae1d520f9c02d1fb5079e1a3892683cb13842b641e18232097a0e8c007000604c20bbc03b0719004e00983ed03a205dc185833b0b2a3b940e2835e83a3004c6f183ec8363000c07e4111898a19142bc40e983b21312070c3f70e3e114a00ec2d30e1e0632000c3ad0001005e2bb81b08027004c1c28b09154e005c070832b003a2cac5018ad10692073c1768ee3061229ac3058af5160a1da43b5876f05fa19c434e80e9054205a40508b4c81d32d4459d84890c55005e00e8013165603845538af3064a0cd451f8b5b15a2005c58440e1802629ac009816b13bd005e0e78b4d09e225a2009c06501c20b54022801305aa0384771833d05d603a408889611306268c27a8a210476073c2d4832b0c16005c3b686c3032b087c0f3818c8223044416b860b06ee08ec2d4818d8be63792088c16b144d03a616a869301c3004c16a8287066a3ea4167834f07da18bc183832516b603840b58a59144e03a407284f11e12182c79d89690ed23cd40e686cf032a2f6c2b28cf281d3296451384f11e1209541a2860b12d21dac0e686d915a50386192820909ca25844d1834b09ea09542d8860b106e07340e88b0513b2176c3b4876b0d9e1b6416f82ad055e274c0d4811103e608b41158f3b1e6a078413c82770bba03840748281087e06342c48f7f007a362a0f0c1e103ca030c626428780260c1c1c283c102d6282c52c8a27039e0a1a1e0c32512c2260c4d184f50cf90e1616a8379866a2d6a183c30713250dde0b58a0a867313d44b4430782d62862089c34b0226183c7e086bc85ab019400e8a3713590a1e27885b08437086c3b6401d85aa0a1c1aa801c850f05f40b7833f060e29642d38f370eda1d0c3b886e7050e286419c84e5048a0d543318f590afa171a1b4c2350cee0b7a193c45306d216b2191c3571cb90c1e032802285bf0c9c5e242d582de29aa158ce1d06ae3962155c059003d0a1e16c831e81e303c407b801e840f125c103402380460fba10cc2d3043107e62d4824106f106ee337897f0132253a0d7c34b0a65065e2f2832905550316458816d12c901be7e588ae80470ac4011807b032e0ac4011806f12b203144e389bd08161da43468eef064625ac44f857d1e22177419784d90bc63d344df898f1d4a06bc14340c581a2235437b897d0afa2b84510406f8046065c158830705aa0ccc27b83e5069e2b0c79381d50a0a141c02383d500de0fec21b843905121a5c6e580fd006a3c7a037c1d307ca0ccc1bb804707ca2b0c282834f0666022416f84d5018a168c03781f9098a256c1fa8999075613c438c40c59f9203140dd43778afa15fc78f89d112ca275c03c840b0dca1282183c4f709be03444ca86590956291437b80b50bba09fc1b3844d069a0b3c0e9830706fa3a12183c95d0eea267a16ac2d50e4a167458784f7008e0b7c26a832f070a25ec183875f09b60fec3818743098a0ea41e08377077b169c2e2438589aa0cbc4bd87570ebe1d8477487030cea1ccc2058b0512da182c76b899d0d262642183c95d13920f0c4b742df8ae6274431b896485ab034446a86590dee02d425987511d9507e619785d6832f) (q (ReplayFast.packedGroup 6 0xd9452280ab01ae141c2808047098a0ecc29085110bf210da2f5c1450bd501460288f391efe03f60d381ca812700841b2834f045608c40da80450a0201842db80fd01ae24a201ac03501260054022806501f90d961a7836506060d9c0e080c70455039e07280e6886f05dc21b43518a263c4a092c34f06a206cc1728b5b20060c0c17b8a13024a3ce47bf82688c6f05ac248462b83a6124c1e046138a0e3b1a307c49303a5183626f801281cf039c306435185ca0d42306c16b142917ae1ef8b9286a30d447d4830103660b1a2ddc5531ff516ce09a8d008b5f316c74583b91cbd0e966858d0d074a34122c8c5910282050c72245919a1a051467e4589a03a14222c1c5a1020218a47cc8cfe873f16441cf455185c22bf218ac315113d14ae2a88eca89a70aac0b5817d153216ac50044b182fa28ca20dc16b02fa28ba20bc3b102eb06140ba823c87630ec40a2813b1ab10ec6724813d1a81035621a80d5085230821bfcd3f026a33f21b0c01507650d066df8dc7089e34aa190c3211c810c9e22384491abd0bce26f864c855705f40b58a388503151c1ad426589b2175a074c31701d108fe575838b059a0a02042c1d7010a01dc1d886ba80bf016402f80c9018e16ec155419782d6008a075c4811a9d038e23d83f70a5503860098582813f120c3a740019192027c000894a813f038404f836d1f1a0cd4071869511e1038e7c6858902d622bc354860d1225000626c809f06da065c00040e1813e0db47c680010b121964149894a813f05ac45785891f1a000427b809d0932252c5db8f1712261d5c1a682e702422cfc77485eb1609027627b8499095500067c3809f1242000404e87691dde16244ca894b059205ac81688af096224f204fc09f12262484000809d0ed63d5c3b48eef0b1226544a582c906da1864229893d02d63c4445782ed09362d540e38340813f0b243498920813b0b24572809c800324841648001013e2c14301860b122606640908360813f162400084f70bba1da4777816b115e12642558f11129502763498912800317742c4836d0002196448a83bf129500061b686090bba0d2c27a82c906e6244c7ad860f129617d449e832704ca1c747ab87210e261dac11f865706c211ec1fb82c906e6244c27a879d14820d3c26988f10836038420b82f3013a027c2d985af01d6038c1bf80008c1f244c1df8ae48c1b0bcc49a46078026196a300c65b1f01002e0e1800a87cb0f9433c410988ce042426245f387d6008a2f5c603005e07847ba45df8bca178c53f40b7816e2a822edc50f170d173e36989ef0b02294a2c3c58714a1133e2c087590cf1123e0098664877715ac0b7856087570eac267837d07750b2650d816f091e2b7a00dc01b0591004e00d80128047006c01144c1803613022e3c01b12c116c600d89728b5b006c488459f803623ba2cac01b1415162e00d89828b13006c4a3458380362d5a2bcc01b127515de00d8a5e8ae7006c513456d803628622b5c01b14d5159600d88c68ac3006c595454b803624022a1c01b132514ce00d89d88a3f006c4d144fd8036277a27cc01b13c113ce00d88dc89d7006c4fb44e980362d32272c01b1291133600d8ad0896f006c58444a980362732250c01b14b1124600d8a6c891f006c579816d00f6240a242c1e1020911d67578ec5030911463778f42888b2fb478743e989063a42092c0a9024a1d121bcc17d006f006c596803706f22ca424c89b102d628ea1bcca3b165e2c9458c8395006e11dc12cc34b0b4e182412c4037963200dc594847f006e0de212cc4eb0cae1dac3b68f570ce609642284379965e2c942d38b290cba18240bfcec10e8a3b0a0b9c1bf1e2900de00d8b2d09ee2c640b98b270cba14240bf8489006d05fe58c8173164e122400d8b2d0cba13dc2848445163105ce00d8173165902063b7869d0eda19cc27980a10b6a079c1bc83e8806f006c59684dd09b6180401b85430406006c59684dd163e2a3c0bf808118cd111600d8b2d0a0a136c59384dd163e0df4739443f85fe40fa1efc6e903d607bc618437586ea28542f18a1c86eb179437c40bd817a27a21a3c3411d6239443108ecc86833e8c75986231ca50c7e2c18a2e860f3cdc3b886e7063d0bf61e78036859f1d4c70a41138b4e044a0bfcb2f151e160c58f41718c120d2c39b40cf96ca18ea05bca9f0b0215fc54940a38b0215fc544401b803605c40bf80cf016e0bf41678951069e028c27c8ed306820b9422242fd80362ff2067c01b02fe033c051863502e213344a783df087d02de00d8c068147006c0b884cd09f21cb418382fd066a2d6c1a3860b0e5612441ba401b814602dc00d43df8eae3ba4202872a847b08f41ef44458146254a21fcf4d12c910ee0458f5087f329845d58a5487bf2ae42d38ab6812f232c04b8a0e84af1a7c12b4243848609244fc43af8efa22bc12189748137183404bc09b012e2972193c93d064e244a165c55f05950dbe04b89f084af095c479435d809604a21a3c1711b690c1e0b8834685ab039438b425989520f7a067c171019e254203cceef0d1a0cbc44f81630afa01e4820418585aa0d7450640f1802a03c2051c1d3060e028c3bf801a814713a418384cd091e0dbc2b084fd0e623bbc051801b030a05c41fc8a1f1e2e0964788848501f6177423a40a3899a13a427e872f0e12) (ReplayFast.packedGroup 6 0x14c06c802300be02ba06cc01307d6183419d80090a0e3d642c684ff0c5e082c064864906460c147cd8b6308c203a4130826a815f008c2ee81d306fe0d0c07483f5072a106a029c0390192075478a40398676183400980c90012141c3248f590b26031c01c81d503fe06f430d822e80730024029801307d6008c283837d0071017e0a0813b19c5014e19d860d002613fc1f5862f0686075c0ec849d00c2016c39c4039816a00e426981411a3d00e62698e5c8013016c02f80af00721a1c01780c9001210a40b9400980260fac19d805f015e0194011860d05020b5401c868701920c141be862f177a00541ff82bd0be2062428c83b3098a140400481d5016a0a7c0e484d31d950026009833b00be019406483eb004600e434380c706fa074c0ff8343037a0a7c10480090c320b740be84931822014a057c0650676183400980af0a02192402f80390d0e0fac064837d00460404144828f17120a7a057c05f005e004c3068509015e019407f40af81920c1400983eb0c1a0cec317801501ae044202cc02f062d00e602f802f018e032400983eb0c1a18bc27b8039062e00bc02c8147009e11b201cc0130c1a13dc284833b07d60a0406486cb042e0be401c405f8026183402f84f706760fac06380c90c5e0364057806100b6071402780e903fd036603280130c1a017c27b80c701920fac19d862f00123c7c3bc8b630b1a082a057c01307d60194011860d00be13dc28480c9060a031c1be862f053e012c030858f009e07ec23582bb058202ba02fc0650026183406e833b1eb2031c1be83eb0046017c06c81c303920a7c39a822e81b3017c00983eb0046183406e8509096a0cec2c8834300c2016c06f405f80260fac011860d01ba0cec324805f0502074c1ae812b01b215440af830b049607240e18f97058d092e1d283d109023ad20afc33b019207fc1a181c70b21037606e804b00261404064830507d6183419d862f00ca0d740af801501b60c640fdc0e901b606fa06ec01307d60374032802283bb3abc6aa8e89198e2ccc75940dd81920df419d80dd1e3e0eec10140dd802604cc0fd801507d6017c1be80c70a020cec064830503a6190416f80dd03ba2e2405a829f03920a520fdc01307d6017c099850106760324125864103f60c2418581ff03bb071c0e281dc852b124c23a41dd852a07720fdc05f0026140412580c701920c141be83eb0c1a0cec31781fb01d20b7c0ff8017077507ee02f80130a02092c320859307d60df419d828101920c140e984070a3617642b781fb074a0a64154424b81920c1400983eb0c1a0cec317835b040a076448480e880bf004c19d83eb050203241be860d075610f421c81870496190425d805f1e3e080c011835d077702d40e28416850300cc14043ab9eb21424127900c872b2a640b583ab09610df6009833b054a2914185834381921612191c305038e018402d81ff037e0764105827d09390c6616f8204862f040464780e91e290be6182860d067618bc00a83ff02210b562f68b16859305ac0c242a982fa0b52152c0130cb20d9a14fc0b5082d0a063a48281071909e60098156822b183426f8156809f12ec20186d7003d00c628381a10742143c01881c50a361d6c27b804f20223cf4182829f022a09e4287851b0bfe0d1a08ac4db07f60aa408a8438853f3cbc7b7845d078a2e0213cc33b006209e432085fd040a0aa412580d3037d09e60e2834684c70e540e941e98c120db2048c09103d230d40f58c5e83d307a40f78d8c8463060413c412d825a3e0a0b8c37d03a503ae277817080a7074c5568afb0ece04ac029876301d508862f180ce8437116424e41dd8202164401141c182d628d20c6c16b0b29060e0ef8581048e0be2073c0e702af2f5400e4109894210142ca40e780260fb200ec91f0bc2055c2728335003a28fc2cf401d8aca247c0ab84e50bc2042400d8ebb09822c143b586d909ea0cd42d68343041216a4178835f06120c2c07384f30e0a00742a540e78b52082419581cf04761cec073829f0319055e19784d9021216b42f0891f0aca2ecc572854b0ed20cc41768eef205a18ec2e085788213178448f856505ce0d34349835f0a960c0419a84e5069a0b9c78b875705263ba41b68b05024232d2073c3490436195a070c1c3045d006e073818301c2006c08484b70ad60eec1768bb70591006e1dd801b07aa133200dc01b0ad60284274401b8412006c0ab8183041202d400981690ac219841914169802628b20abc1570ad6082408484b7147a1db43b786c30d3a08840b480b5054a37820abc209003504260848021077504261dd82e701cf13f40b5856a80ef0b94010c36716722d6a005c3650a0e0184022805b00420494080810903a60d3c52285a1018e0d3c00b800b003d005e0ed854900ee08ac79c8f3b002d002e029861900460d3c00382630716002c79c8231045e0c0c28a400b8016039c1d2410986ca011c09284f70a0a031c093877916c6012c00a81570211049e3bb83a0821304ac09381091b8902a60e2820080430084047cf2703aa0ccc35381c5011d008626d8021062e0d94280831903ba076c1f583b3098a0ffc049c05b00c2007a010c365069e00841f5850700ca008c063822b038607042c8402187d60d3c5718061004100d62f584d48043011426d8035069e019404980a90042))) (q (ReplayFast.packedGroup 6 0x114406181851e8203ce0798c5303ca31aa079c0b902da03ca0f2c61f18d9061679183310612340c14880fb0889016600b81c302da2f541788367002e114432c80bf01ce02e40798cad199a01641538c9880b3016451540f384ae074c1db80792022088a00bc0170efe02e405980b5017e333c056c16d030901466328c5d1626316200bc2f101e609a400b834f008a28fc181822d00a208aa00bc2f101e6017413480171e5e2f541b3865911ae02fc07380b903ea055405680b319a618642338b7f09ee046c0f282ba815b0d1c657861908ce14042828353015907d61788017017e039c05c8233016632ba0dac6ef068d03ce0de801797aa0bc41b38659018202e40e5804703ea01140da80f30c32110400b825304f6030c637427b817e3342079cbd503ea0bc402e81cb01ce03cc1a3425382da0dd200bc77f05e2235c00b8ea481e7011417883670cb216840798057044503ce17883670cb201142d084db04a617e42a380f302aa061c09840f3808e109c079425381720bc41b38659008a168402383fd04a603ce0798eff0a020792129ca3f06060bc40aa81311f2a3cec34841f597aa0bc41b3865903722ddc0fa8bed050e3c8c19880fb169107d617880e7068d005e07c84db069e13dc02e83fb098a0b441e48073002d054e7528c890f01039e0a981f501cd030e02480c30efe3f320fac15305e207d20afc18102bd054e05c891f02a602e424c851d04a63cc405f85071989094e131823182da0a7a0a9c0470296054c02e849b09322a1c05c850309fe03047b58f4f1f623e5426284070baa174c289851b089a15bc1188b8518fd07ce0f98b2084733acc5898e7884330a0c08241f58a0e0d9a0f9c1711635062e0c58553008215c435886b90a1a40c20e7c173118106566ba8195039235b20cac1951ae6073c6b88d75162635bc29e8f430c4235e20e7c3a10aba35d20cac1951af606de30383f2832b141c6bd418382de27ba0b1c3f113a9041e0838163042a083c69641639906084464541079a5234d410e8c8480ff06dc03f8e37089e393203fc449064101f60b88e7a80f301f44f981cf146601e4531807f14c101e60e78a3300fa27cc1998b5b144a2984083895d05e228fc7928a07061213645b482190ed22854335807880fb0344461807d02c6298c53083a714a9058e0e78a330aee23542be8659066a0344461807d047212345308195144901f60e78a330aee281c1a7807d148a298a03eca610b0203444618247065a18d40e78a33140e0d3c26c867900fa05ec3af876112ba1afc33a8f2305e207d40b18a1506ea09b40c141cf81a20604461410781a205ec461407f81a2230c2bb88d50cb2041c2be8ac3149a281c03f849e832b2e9452a40d1832a28540f98a2504aa0d1453080d114c6073c4f98581064a0dd436082d30c161b4436c8671055e09ec1bd813900ca25720f9ca6101a2298c0e789f30b0207cc5198195024a281c2d4823b06ea168470f8bd11c31034653081cf13e607cc51980d1140e08ec05a81850aee196471141f3832a285416c81cf13e607cc53041cf80120b74519808f140e0ccc53184d9032a28545ad82191449065653082d514c60b7c51983311dc60bac5ad8045067a2894503860b16d21da43b68eef0d8606544f984d904a506562d4832d039e08ec0ca82b685bf0b7416ac57705be0b5451942df8cb23db216ac57705aa00244f98a61160229520f9c1f314a90b761aa818f14c2298c2bb83eb149a19fc3ab8ee907f10b561f58a4c8583002432e425984ae098c12c417f89ee14040bf429989b6196419a83aa83af26cc077c4af01de3cf40bc418f831e075c461418f82da0a62088c18f0302044215ec03307160aee26d8acc815702ac18e42a983a63b1214fc18114610a660c08a32852b37b46fc8b131c090a261d68e5e8503238c47488eb150a23ca13ecda91626369a135ce4b1c662c4c71f41d38912074a130c48103a5095e23f81d281d30e5c0e94055892e015206cc0e901b10886268822081ab034c06a40e3867e038a0f9c33f060d03c627182d48187030c0f94041808216ea007c00f01e1092e29e8f8e81a303440094237822a341a109c53d02ed06c600781b0812f095c04b41ff87ce129c1f141fb846e121c50041f98916074a0ecc3710a3a291c1db405587f601547f5811b03c9075e0b7891a831305bc483417382de24620afc16d147104460b68a2e81ff084c22484471a6d03a61938d55089e3aca06fcd310426112c70040dd83aa0ccc1a7831a81b33544744844b1d3102f6024819c815f13dc2c4405f883a074a02cca29015e016402f89fe815f28a431a89e9017a02bc3af889e815f091c3a185cc80b3090402c405f8efe05ec4a94059869207e412f8a2280a7173c2c34039875e26ba018cfb502fa05ac45d4009867618bc009860d07d60324004875b074213dc28c820b0072142401881ff03ae024a01cc01300120e84287851b0eb6032418283eb0c1a0cec317850708ae125432481d91e2a17f2004c0650676183400980090a0e192427f80c907d618bc01c842f00b100e6317833b0c1a004c1f580c9001213fc28386491eb216341918023060a00e4210827d092a03a41d98343002a0d7402f837e807318bc19d860d00260fac064800909fe141c3248f590b1a0c8c2be847706fa00e41c085ef093a) (q (ReplayFast.packedGroup 6 0x196c15283eb004605ac029409180920324378805b00ca031c058850f0742070c00681c90a7e14f429c853b0a5a123c1f58507004600d4048835b03ca067a048c1830046141c048860f1c5639bc6dd83570466028c01b409180a6008c1dc8171016e085c21e836b1faa09840868c2e809301940e483670e5a07241b380c90de2031c058850f0742070c006853f0a7a14e429d852d07d63fe405d80490122030c0ca8c4f19520ee40f880108187030c0748d6b1876324c2ab83b903de009435940e984de07ac0cd81830e961a8c1dc80e90b7a30fc5858c28818736e46c28523196d024604881830772318a024c3eb1ff20d9c0648df51cce01240f581ef186501260c1874b04c60dac10b80b7009215fc19b8036817709d40c18e87077230f46138c611896148c61c40b18a1e0e8400681c90a7214ec05880bb1d3e19b45898eb90a0e3b6205dc5390a7a072400681c30a1e0e8405880f301760d9c28382790e8e11f475b8e9d162639f205dc1c3039214fc29e853907d6031c064806506ce02ec061802281e714ec29c853d039200340e1850f074202c40798ff905e6141c13d81690ea60fac0328023033f05ac0fd40f38a7214f40e4800d0a1e0e8405880f31c7638bc5898e470a0e3962079c539038619740798dcd1c3a08241088fd31da905a66f78dfb1626381a079c5390a7a14fc0e1850f074237347418ea31b3e06ac32540c38a0e00d4061860f1cd6364c7458cc91e06370a061c1451c0d02ee6db8e3b1c5e36046ef8cb107be3c0a058c01d00ca05a4396409b82d613aa024c5e3155100ae30781ba804f09e4059400d804e0a1c00681c31b6202fc64d4027850e003405c83f30a7a143c28381c30742009c13e80bf0185009e64c80bf1b5500360fe800d0056009a020ce0b1bfe2c4c6f9402b8a7214f405c83ef07e6137403981a90a76012413d80b0804f07f405c83f30a0e03cc29e850f004e0e840ce40278a7614e405c83f303fa009c00681a904f5009e00680b907e607f428380f3039214fc29e853b0a1e14b47e98651004e010435886a5074206540d282d9033e00ac473402787420802006c0b907e607f428380f303520fbc0e4853d0a76143c4ca874704f202cc013800d010e3da40ce840f013602ec100cdfd1be22c4c70440bb843a169c2678a74804f02e40e481a904f202cc29d89950172072429f853d0a7214ec28783a1033a0694207809b01760d7c5ad830b067a1bbc100825f004e16041b7829c817702e41998331161a1b8c12080bb1895090631184d50bbd07f60d480b903921d1c0fe82410dea02ca039c07300d60f5a120c50f03fa0a6c05c83f30a7214ec7fc80f307de0ed40e4853f0a7a14b47138029832a01247018df51bce09bc589802b033e0994355900b0dda00a467a41fd81e607f20d5c02b035507f63a385390a7614fc29e852d032a062e6548e1d1bea389c711802b031506966eb8dd91626376a0cecca1193a2c4c64f40f38352072429f853d0a72143c05f80c307421d1c0798cc519b6324c6708cb703d6170c1ab824c81e702e41f983ef09ba0a0a061c50f03920e8405c83f307de137429c85070a020a1c079804b033a400c3778385018607620cec53902be09041248247033a06940b689ea833b05b450040f38a7614e405c83f3050e07242838747045e07f4079830105fe067400b82c7058a04841a8419d818206747e58cb30b863092079c53b132a07240608b5b002e1bbc0ce80f283fb09a40fe428781720fcc1f784dd0a7a14e4141c0491f623dac1eb427b8e8e19741ad82ff1e3509e61a7835f0e8e3c6a134c2f30cb906de28381b684cb197470741a583ca0692128c5050acd08ce1ab823304a21b2436386a50b7a192c77a8d868467082410786830e15060e0c18a88838305f40e0419182fa05ac0c841cd8c1227545fb86248347373466d8ed51d462abc6b2419193d60c7c51c412380ee39d208ac28f068d034e069835c81df064428180ef032213740e680230c1e141475a40ef839a064426d8115095a12bc0779011024611ac0d186d507462e62068c16b01a1081668781411c8d07360c88499024203ba0c8c1cd003a1a4c0c841a3895a12bc0d141cd839a0dcc032872c839b045432d41a39f7211aa062c0130039022e13185ae80ef2c4c749405f80ee008c02f895b02da0fac453405f80de017c04580c50b020cbc2d38fdd04ca226a062c06f00ee017c04582690b4e128c3b68743018a23542be85c90465022e2f9807680bf01dc01183eb00ee01bc011808b098e0edc11980770046131c1db806f0b4e05b44b2860909461da43b68eef0ce63c5c44f89510afa017c04a81bb1f920d3c5cd81d50e8a11e405f8bda811722740b6894c80ef01dc28f827909f2022c2d884a907ca01ba045c08b04f213e2045c4a90a66055c045851f024a162c1a486931786150a045c023065e022c31a83330d1e1da4777889f0afa10ec102843f0b1607342da81a30c02150a134c41906d9094e453816d12b508ce12c889a80df01bc2f9801a845708ac5618b14845702d405981bb00de1bdc67041f598b22c4c63241e585fe401201cc039075e228c123896681cf036c5b140c38186039c225844f197d039e1598c868187330c6668449191901666638cc1162632ea00bc059002e2f5417883670cb2030407380b9038e) (ReplayFast.packedGroup 6 0x1a82069c01b0a0e04ec0a08d3901a633d2062c5f30035026e1318a98803b34146a581391cd1006e0778bd5003a006c0628b8e803b055c0ae801d01ee15b200ec10901dd006e04d8bd5003a03bc092810f02d613ac00d8bd5018a12442b983e50941026e04d818d021d026e00d809b047605420aec16b021d05460a88bd5018a196c70b4157821e2f5406286368137026c087c01b17aa031408784f90b8e03bc08485431e2e1d5c774840b09510426175810882a7157c05b415197aa007403281c9018a196c1b3872c82430d3477383e082132f540628a2c81ef3c5c796810881df043c39640a5880605e2010c15f0001004e05280f702a2008400940a581ee011c052812109ee126428282e90d6a2cfc55e8179005e03bc25d843282a30b9c009411d82260b2c2b740138cbe004c48f4113801a3d0a052c10f02261aa40a880a4822703dc089865c814b043c24c80470b422d4c27d80a482270194087849901ee0484320864307de04740ab811302a607dc1d0817882af00cc11f41538806043c24c8113169e00b408282e9167d04760a8810e8227043c24c8047014a2d4a07bc0f7021f01940ab40f7893204840eb40ef81de26cc090849905c61ad42388611055a01941f780f70a6a197207bc39f046d0296090849909ee0b8c35a846d097e12ec23881d701ee0ab4052828d1fda047417186b51e1e02d408982bf0572013403281bf06be043a089cb6702060c2c32e857b0325043e3a9829481ab000406a810f065e25ec3ab8ee90afe135c00e811308fa0d3c4608915160a2b940b5836d0c06243401184f705ce078424c8121167e00bc7ba41138bae2302087c32f12f61d7c3a1857f0779035645f84f5022624c40a9890b1ea61da47778f11205a1774497810f11f2057448b88bf003a05ac01182ed01f6126c06a843c82a7043c47c815d0d26245a089c10f11f2057448b801d0cb2044c1b9890a8227043c47c815d122e007432c8699125e22fc3058b050ed63d5c229836d013a065a087c8bf021e05bc48b410f821e008c0b588be821f22fc00e810f06da0a4c49886a912160954169892d02260002087c01d021e24bc45f809d12622edc0a8890a821f0074087890b0d5224c419482e715221d7438a87571dd20d342048267117e08d41b68499167e2c1401786030909043e45f810f0db624c2087c01d013a0da41b640eb95de0206075836d021e23840408335124a0072087c0eb06da043c46d88b302a623441a584f509a2058c3ab8ee90ca6180c0b9819902d6048444e4173803a236c459815311a20d2c27a84d102c61d5c77486530c0602040b5889d0932048417381e10c61058e7a68693119d054e1f88ae4821f03ac1b688b3003a043c4688aff02a3125427b81210b323bca087c4f51ea61da477780811e2e05ac4678f231139020600e84f7061a0c3c19e834f069a233445988d109ea182c08786590ca623843b48eef205a236c26d849507f613141d4808111b1043e00e827f11b6074c459834f119a000451087691dde043c81688e0821f22cc1a788cd14421dac338834d11a200744ca809d0bba09dc44e40eb9576234c07588cf02a2236c1fb847b02a60dcc08788d1069e233445984531eae1dac5b4800082a7007432c88e102c60d2c459410f81d6233c1b98a4111a2043c44e41519576234c07588cf116624543b48eef15fe0074176849b01f6055414c804b11c23c442ee815102a503ae07588e1052622ca075c0eb113a007435488d1044e22ca075c2db090605cc07588b2813f0b6c04f4173803a17742f2899511c102860b980a102de0a820bbcced162633aa0b4c26307d1048e1318e8881ab0cc400e8f6f024605dc0b4825b01aa0a420bbc4db085a107c2158c0282d305a41988f9f05220a5c184825d0a8e0d8c32c85f682d3126c63441239ede048c0b4843500760e4429e8693036905a6356829682471a4c091843502ee084c0da4123803a3dbc14b8423057903fe28380a281e70cc41758ee30342340c2398a9681d32eac2d38efa81bf03fc06f40c3878a00ec2128c408177070c11640b18e8e02c205bc00d0add02c681180a30c26004c32d8ec68147048c756402986ae02fc45d40199b2a187c6cb401193720652006c53f0a7a14e4287800d03860e84058801100020064014877b0e8e3d14059809108fa388a048c5c31d4e37446d08e850a463382014c00d0386004400c80b10a1e0e840e4853f0a7a14e429d852d005101262e18ec11d4e2c4c74240298e8e00747fc83ef076a00041b38049032a389c014818b1b6101262e18e5d1b420d5c0f588d2804f37d47018b131c1d00660068011003a0fbc28783a10386072429f853d0a7214ec28380910032012429d85390a7a14fc0e4800d038600441f7801d0a0e02441348019803a13740008279004e1d1c00c801d11b22334459825917ea07640e9821711b502460068011003a141c1f784dd000202c428783a10386072429e85390a76077c2c080910146265413c80270e8e2fd447940a383be007428381c3009300743a3827b08fa0122048c001003a074c12b81d9042e24fc32c874704f61384024c75304010046058850f074200340e4853f0a7a14e429680c7019201940248091032a181c1f58507004600d40ce860f188a37ac1dc80108123012406486f100ca02c40e48091054a)))) (q (q (ReplayFast.packedGroup 6 0x2dc2ce83330e0e15f422a80890c2e0fbc032808f018e008c7ef8085012602ec23880d9035a183c757404f87de15f4044863f01de0264032802302120b041d08061009e07c42ba83b30b3600542a280af08da11ac1618b628157095c7594061836e167425980f10c82066c30a843d074216740ae81b71046018403280af004501860db837109720362027c04f01320fba027c1b7009e12cc2ce815d07de03247b380650046018425d841b0c1e02bc068840302e2024c73680ab02e9013e02780ef07dd01ce0398e38809f06dc25f80470236057422a870701e6185c10f80dd1fbe0fbc03280c9018e018402d8023009e183c07381dc82370b041f740d58512035422384491a9903561c18d468177042400a80db04e607c2057ca9903820984091409981de02da043c18d02be1b72018c031162901de0e2804104c63a9a038c48d069a3b9a020c1c50b4e008200cc1150726058c07b801107f61b340ef819f008e0562008c115072606340b18065002604fc00c81a105e201dc0a380870386071c3a38445052e09e40598041002e06940ce807100220262020c0b31f3211f41408dcf0082083c66e4087822a0e4c09f816300ca00641788077028e02bc04380591722056c0fa4087822a0e4c09f8163002600640438163022a04fc1c9801905e201dc0a380af02b607d404a818d00ca068405d893f012e03b4022890481770194000813f00320bc403b80630236012c06a81150726058c03285b901d60f4c2c080a2815f089c68640778032004c0c68163034204541c9847116fe05e403283ef070a073c0fe813f00e601dc043c017052901de03b8f2708fa3b243118eae80ef00042ed80eb169e028c2c08b91127e0aa446540739c8a2c4c71640718082191c20881768053019411f4019827e04541c9816300ca00a40e181fd0226051c08d80af00c60fbc08f80b70ab207f40258393031e07ec0e28019034e08041ee819c803302dc2ac8211095e044c0e381c900e201cc05980bb0cba0c2417f8641052206e4264801906ae01dc2f4826d1a2501de47a816d142100a60c6816300ca04fc0098115072605340de85a3031e00840fd81c500ee03dc7348e4502a2073c0a381a91a1a3f3c2068413047211ac2008063036a047c014807304523d942a082fb0bf900a61c9808700b23d941ec83db014619a43a085cb06ae00a405f816701d6241c0f681e305461b820e7c6af02f1071611881ce837b04541c9813f02c6019401081fb1d5e01dc14a83c107a6319406085a7039d06d602e8063027e05340b1804700ca0554059811b00ee16e40ac82ce829b04541c9816300ca004c29382ef029a17440d4c18f03f63ac468684151cd1069e2dc822f0ea505660c6811f08ce056209fc16300660e3c166824b002604541c986ef0a4e0d1a08ac16300ca018c02e801300360bd409f811505e2092c1c782cd036904fe0c6806500c6017400d82f5022a092c0978aeb071e143c1d080f705fa011c1e28633027e02cc289845d0026069c79a82290a4e072a0d3cdf9020a008209fc01f0b720ddc3a98df8822b064c1fd83ef02230f140d441059d2a170c7494077831e04440fd81711cd1006e09f801b031a058c0328105022a01dc02e9021030a03dc0d381508373074c32341a78742063c0fd8021078239a468684151d6219045f6418580ca0fba08ac063031a058c03282f102aa047c232804702b20fba082c063031a041425e84bb00ee12bc0b1843308c6053402b8115039504160a3818d02c611ba03bc163031a0fec0df81470b31006e0b1801b07f606fc0a381de803704fc0b182950026006c00b8184803701dc0de81c5027e058c14a801300c60634032801b023e06140d0810503720bec2d08f991d2d04160ed80451e4e139c401401b80ee06f40e2813f02c60a540098063031a01940aa8471003606140d086ef020a069c02281b8820b0bec08241b9800203ac11d828080ef01dc178818480ef04fc0b180771c723dc47444077827e072c0b182950026063403281b90ad206140d08017008a3c9c7cc85a101d6185c7318d8f1d6207ac2ad8076830b04fc0b1806503f63a2209fc1c9001a058c2b781130aba04fc7328e290c42397a09fc00d0ade1574089819f0ab2146c0b181fd028e070c0e481c700260634032813f03f606840c285f7049218846ec824104d509267008ea90483005c7cc413f9bee36fc71b8d891a123a34747813f0b7e0c4a11fc1ab01ee0fba11ac4691a9d08ce75790111d19089e6828b131a15088e67b8b1319f100de48c8037120e0f94469409980f22ba404c88fc842f2c4c75a415981ee056478e4211831a02dc089861c84130fec0df41fd816e044c33341fb83a6063a0fbc2570245029674d8eb5162639ea00dc0a5003507c6128801a83c33fe400d40ff81fe006a0bfc17f0035075e0eb801a83bf3bcc00d417982f2006a0dfcff1003506ee263801a815f02bc00d400b8016006a04ec09d003506ae4d9801a835314a400d41a18956006a0cfc2230035066e10b801a8333265400d4197948a006a0cac8d50035064e13f801a80f701ec00d418d89ee006a0c5c4ff0035060e24a801a82e7126c00d41638932006a0afc4db0035057632c801a82af0fac00d41518a12006a092c5050035043e281801a8213140400d40f789ba006a077c4b30012) (q (ReplayFast.packedGroup 6 0xdc405a80ad0166012412b80bf1995012612b8e08808b0bc4008806506663c9c1f080b5002e0114024408985e204241b34011813a004408a839302c606340af802907f6081c0ef8147022d01de0b1818d04120e1c02a40498c3238246f086211c410116056847c805301dc0148047001601241c38173000603ec0af82ef02aa012c17a8109078a0f3c262843107fe0c4400f87550cba011405940778092002c1e68b9c80ab056402a402985de057c0b9800303561a641db80290eb60d9c04340298092000c177808900521d6c34c8367076e130c03b40898092002c07d817302aa071c025829705ea108c088404981f605cc0af81bf096a054421e85f500921972043c00303ee0712024c0fb02e60bbc0aa804b009208243498130810b19740a8408382ba24dc19784d9010623ec17683310d263c8c48683090442033c4db893281070a4c460407d82f62cc203dc5e5013d0016304800480eb186402dc60900b501a609780618306021a02dc2391d31015e13181c4804b1f4c012404f83860e74117404982be03d40c34043800602ca01dc00300610096023810f0316142c01d842d078a08942b38513004a035c0b18406807f228c0ca88b0806b030c10940258076323a00dc0030731002e00183ee80130024672813d1a1e06dc68e4009801204d40db8d648013050c09a8d56800b183c75981b71da1000e001800502ae00241c9901107421d6c811811501de060c05d83c0801300140ab80091fce00cc127838d00163ce4078400b82ae00247f38065018a093c00281b70c5600240ab80ae801300140ab800b036e013c03280c500360024051401b82a61d1c001800b004a07240db8065018a055c02780c7019208bc00d81c7040600d453a8a7714e6183c0454025836e003200dc00b039206dc03280c5018e000c5fa8145028604f411181070d0e00361fd821080170014005800d004a006c001800501e20724023809b00b602dc28c818b02e602240c980c702be055c01f812906c2021201fc0b70abe143c08e81a2804b055c07780b7001a3a6c0018065018a064c047836505923b2a006c00b02ae01ec058400b818e00343a3800a801b000c20480c9017231cc70b8cd51cf601a40f783b9004a14bc3758082801715f4063800501c2006c05b81c70abe024400280e10392000c0c9800302e603140698de68007000c3a3800b02ae03bc05b80028017000c808800b036e000c0ab800d0712001401f8065018a072402480570b86010c71d40579d1a051471e4049808601242e18e47162638ba024ce49162638c2021c1450282010c2e183b120323442021c13b028a081480c8d56807f06dc0018157001a0e240e48065034a03140a2806502760504699901919dd002e01f8e1d007e002c0ab800d0712000c0648e231bea313c70180c703920ee4654836707ba2c6c0ab89b4807f00140ab800d0712000c064803f0b8631f474281c903de0ee41b38e5d06ae18e4544403f8016055c0068389000600fc7518e83018e072466d836705620f740f9403f8016055c00683890006032474e8e7d18ea031c66b81c3038e37247d98d9a8037009c0248ea31d062c4c75e400ba022000e002807d0006002c0db902301e1002e0018057072601f40ab800d071203240058e11188e37b41d08dad1c0a0ee42b180c70eb6006c6518e13024e031410e81f91581002e001839300fa055c0068389000a408c07883c10212049402383a10eb61464105801b018a1b5400585c302863452005c1431a2d000e03e8157001a0e2400280030146019406280a500130364005809900120642005c0c902ae002c05a400380fa00140db80f1018e03440db818b021e055c006838900fa032405c80b1181a31cc73d8e9b19aa07bc1dc802500d2010c041867b00c2159c4948f770006005403a80a71ac205943f589ef007e080c21f82191a31018606481b718e602e40638cd500d2020c33d8157097601846b081650fd627bc26586d70196024a068c1b71c2d029e00a81b702ae052c5b180c51a36106a03ec157009e01f470b40618296116c030407d82ae03bc1d08157001a0e242be808900fa03bc02780c901723b2c6398e7b1d36031c10b852b19aa043c0c5806907ba085402180a70d0a1bcc1cd844301a2166c29085750ace3e6c30a83c281a303240ab804f18e6062c087800d0afa0224004859702b615d468c8567029e00bc647407d82ae407c0048ffc801b001406481571e720374006807d01a203c60708ec681a315142a081990df6167203ec0051e72037400680e101a2143c0ab8ecb1da23b1c1ac83a11cf63a6c063821700fa335401183dd02c6052c80b8d6081c33b2c2e18e1681bb3ce4287800502ae06dc02783a1025e02dc06cc0d90781034679c850f000a055c00680d1036e013c1e083a1025e036607f82950b8604145898e7681a30374287851302ae04bc07085130a1e003406c815101a203143778d1b00f903660ab810f01b103860c6861481a3058c30a407d82ae106c03e80d081bb143c1d040d9825e029205dc60f018902be0198f39071901ee0778f66800b019403d80c48007062c08780050006011c1d982848137031c070409982ae106c155857f06f101ee03d82aa811f026c0e040858296131422f806181b60d72027c1b700c2013c0ae86a107410186027815d0d42) (ReplayFast.packedGroup 6 0x1dac338801f003222e200fc003002600141aa80190311007600180051576000c000824506aa03a40e24009801e0024002835501ee021200dc17d00090056001801506da098c002816f003601e200ac003000a05bc460400d8eda19cc0ff4009800601140028355006100160018009000a00341b680011232096445d400d800600240028013006100160078003000a0db400b8483001a06843498015000600041a58259039a17ec49b401580060db4465807b116d003617281b706cd001600681b70006060c0088373000a118408086291a3202dc2af801c801b003c07b815100060004008815d001a22c444d84d9114e102c3b48eef1e9a1a4c450400d82ba183c349801505ca000c0088e45001a160a00ac00305b605ac45b40098006005400489070006239400088bb14421dbc34e876d0d861dac33889190516079c469810b0032228a004c0030022002423e80b5003e009410880e703f9009600180b31d5e00ac667401f8022000c0db80051fca058200ac003002a007c00889071176010451e876b004719c400cc00f000603dc0228151002219743058f190bba189401a8018803f000c0ea80010062001c79381bb0666007c18a857d0151007e00188cb02d622c200ac0030002007c018800701d6005451e876d0e8617142be858102d600fa00ac0030002226c46088b907ca183c278834505ae182c46580150e6d007e00180010022246445d840b0eda1d0c3b586710b4e234c48380370656182c2e585c50afa078c19c88f5005208dc0fd8ada8013000c0f48008803b0b94038401b89da038a007c0030036007c000800f0022001c00e401f831a003c0bd8016803b063400780170c12120c0c5817e8037000c0c6800f0796005a00ac5dd0331003e001803b031a011428e80410c12095c0bf40098012000c00b800f02f61cfa007c00307950026008812b0c32005c3078d5b036e0052002c00900320012004c00f1c2d0016001800f000a00541ce8cd502ca02fc44d4005801e000c00480150266001409a8d18800b00bc298800500c2015a007c0150036003c0e4813b0b65003e8088003001200640e48367003a07241b3800e803b009c11580388037012400d8003039200bc298800906ce08ac01c800f004d006e00180490392071c01785311df2070c004801502760d9c7218db91c6a379c6c28cb71f0a3c0c0b280bf048a22ea004c003007a153c004824f07de03dc0a8818d03b200c402f816900f900261278015008a3c3401281e1003601a40118f6f00ba00ec004810d0bce014a00dc033008a019c02680250a9e011c00a83cf003e006c00e8b7302b62e7a00ec3c5021e062c022820d0436159a00dc04703160114012802d044a143c28885b7003a006a016cbf9173e2f2460e80cd026a1a2200fc18b008a092c0e4820d11ae00ea00ec0071d95005e008805e802b358400a90111aa500561c98d61002e004402281130029005e6b081c91a8a34e4001874706ce359c1ab804f047900566a980031ad211c428e844f088e3572003c0070b4e01f2003c5a704a500160038005001f000c0228030800b001c0db836705ca1864003804500be0014003810f008a1274001851d076e01740ec819708420c3400b4007800601d4003851d06e20edc008805f066a1234096800f044e04e46a88b130039003e00180070a3a00441b883b7066a1234096805f00ea34346aa813700e603941758a1702162b5a003c257000e01d40018d0d001e016c0318015017e030403b805900d6014200ac06300aa01cc1ab80030022006408c804b1176056c028802d003e01ac036805905ee0282007c00700ea018c001805b0022015400c807306ae14940e8801501b606fc0c7807700ca056c007808d00a101de00180bf1dda0162032c0ed11e9016e02f8b14800f01d4001813300ca09840398d0d026a35540258067000e2d641308d0d026604d46aa806500e60b8417282b500b501d602480032012013403b84b9036200c4081807480ef0dc41db81b10d322ea2032c14502823432031c0d10529017628e8199076d015e5d4900880ab052400c4049828e0062022c14b008900d6008804704ae07ec28e807701f2063402a40218022147456381c4803300641c981150eb50066022800300220fbc00c851d010e000c1f780190022147401e8109008e01140e48747016e071c089815500c601740e1854d04e2155403f8035038a008406a826304ae14dc119823506823a3c2d585a50c0a145a022c1b7007b00f43ad80110006147402b80110a3a182475581131d3500f60b181d6802f0fbc0c583c70acd004600881b71d750046008806505e20d9c1b88017000200f402283e10666020423e80b5009208ec45a825911d101160088065002e0bc41b381e90c3200f4000837102ba11f405a8ebf1cb602cc66f8083012e3ca431183be807b0bc41a7835f060601947938b9b007a07941168bdf1e7209e407e403d80ca005c178801106ce0dc403281c3036618640f480aa802f004403282f106ce0dc446b81850112011c3ad804501160d3c5cd835f0606023c01e80170366004403282f111ae0d9c1b881850112011c3ad804501162e6c1a7835f0606023c01e801702421d145ca408f816e1d1c2af8802807b03dc14a803d078a13140e581b30c32037c06d85248117004403282f106ce))) (q (ReplayFast.packedGroup 3 0xe008806f12b6001403c800f12ca40b4001875700023ba44a68f070d4e06ba002c01d002e004400240078036009c00a89ea80033f7400040038006001a010c003004100ae00180408053000c115402784860002012c0030a39003e00781a0803f3f84000401d82f6000200dc16d000100660c08000802b091c0004009817e0006000800a800b000c0304001800600141aa81c5002a0024001800500022eac3b687430ed619c427885a7003205f4770889b116a03a42e282450afa03ac5ce8f19116e177416c8abf0c4e18b445c8603006a113200cc16f0009005600a801b00060074000800506aa2c5400981c51756) (q (ReplayFast.packedGroup 2 0x3ca4004800c800b006400e801b0002255451c800b002628c450f8f290eca1dac0118006800700ec000c01d003600444ad806f0006169c0db8029129a0054000825f12ca0cf40cb400380360074001801d003600440378095000a256c021800f12ca169c00f8315094a2532002c005002202f2002c01b003a) (ReplayFast.packedGroup 1 0x801b000600143058609004a004c00c8a1e800b007400d8001000a009400c8955147228c4015802104c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22877 : (runProg 6 (evenMask 217) (s22877,get4 s22877 0) p22877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h52 h60 h63 h64 h68 h78 h79 h80 h84 h88 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s22877 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4236 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1143 u88 88),(R Z5224 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6652 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2998 u124 124),(R Z7658 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u14 Z267 14),Z4615,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1335,(R Z5439 u120 120),Z1335,Z1335⟩,⟨Z2251,(R Z7035 u64 64),Z2251,Z2251⟩,⟨Z3378,Z7761,Z3378,Z3378⟩⟩,⟨⟨(R Z508 u78 78),Z4833,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1485 93),(R Z5676 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u104 Z2469 104),(R Z7247 u64 64),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3674⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4973,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1730,(R Z6146 u52 52),Z1730,Z1730⟩,⟨Z2749,Z7517,Z2749,Z2749⟩,Z3994⟩⟩,⟨⟨⟨Z35,(R Z4338 u103 103),Z35,Z35⟩,⟨Z1171,(R (R Z5248 u79 79) u100 100),Z1171,Z1171⟩,⟨Z2165,Z6890,Z2165,Z2165⟩,⟨(R u60 Z3062 60),(R Z7683 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z320,Z4738,Z320,Z320⟩,⟨Z1363,Z5492,Z1363,Z1363⟩,⟨(R u45 Z2298 45),(R Z7111 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3471,Z7789,Z3471,Z3471⟩⟩,⟨⟨Z548,(R Z4855 u120 120),Z548,Z548⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5725 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2515 113),(R Z7291 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3722⟩,⟨⟨(R u84 Z920 84),Z4996,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6232 u64 64),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2786 u120 120),(R Z7563 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z4035 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4406 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1211,(R (R Z5270 u79 79) u100 100),Z1211,Z1211⟩,⟨Z2188,(R Z6971 u88 88),Z2188,Z2188⟩,⟨Z3195,Z7703,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4776 u79 79) u103 103),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1405,Z5552,Z1405,Z1405⟩,⟨(R u109 Z2325 109),(R Z7139 u52 52),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3536,(R Z7829 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u16 Z577 16),Z4889,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1564 29),(R (R Z5792 u103 103) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),Z7349,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3827⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),Z5023,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R Z1948 u40 40),(R Z6428 u52 52),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7599 u52 52),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4087⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R Z4515 u100 100),(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R u93 Z1293 93),(R (R Z5294 u79 79) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,Z7006,Z2225,Z2225⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7735 u52 52),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z459,Z4811,Z459,Z459⟩,⟨(R u84 Z1441 84),(R Z5608 u100 100),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2360 109),(R Z7169 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3595⟩,⟨⟨(R u16 (R u14 Z686 14) 16),(R Z4932 u79 79),(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R Z1654 u88 88),(R Z6054 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2612 113),(R (R Z7387 u52 52) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3878⟩,⟨⟨Z1096,Z5049,Z1096,Z1096⟩,⟨(R Z1999 u40 40),(R Z6532 u64 64),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u60 Z2950 60),(R Z7639 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩,(R Z4207 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4240 u79 79) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,(R Z5229 u79 79),Z1148,Z1148⟩,⟨Z2136,(R Z6660 u52 52),Z2136,Z2136⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7669 u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z285,(R (R Z4635 u103 103) u120 120),Z285,Z285⟩,⟨Z1349,Z5455,Z1349,Z1349⟩,⟨(R u60 Z2256 60),Z7061,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3427,(R Z7776 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z512,(R Z4839 u100 100),Z512,Z512⟩,⟨(R u93 Z1489 93),(R Z5698 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2484 u80 80),Z7258,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3680⟩,⟨⟨(R u16 Z802 16),Z4979,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R Z1759 u100 100),Z6156,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2757,Z7532,Z2757,Z2757⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4350,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R (R Z5254 u79 79) u120 120),Z1193,Z1193⟩,⟨Z2174,(R Z6900 u64 64),Z2174,Z2174⟩,⟨(R (R u60 Z3075 60) u64 64),Z7688,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z329,Z4744,Z329,Z329⟩,⟨Z1370,(R Z5504 u120 120),Z1370,Z1370⟩,⟨(R u45 Z2306 45),(R (R Z7117 u64 64) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3493,Z7794,Z3493,Z3493⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4864 u100 100) u120 120),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1507 29),Z5741,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),(R Z7320 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3738⟩,⟨⟨Z936,Z5003,Z936,Z936⟩,⟨Z1871,Z6274,Z1871,Z1871⟩,⟨(R u63 Z2796 63),(R Z7569 u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R Z4055 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4438 u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1221,(R (R Z5275 u79 79) u100 100),Z1221,Z1221⟩,⟨Z2198,(R Z6977 u88 88),Z2198,Z2198⟩,⟨Z3207,Z7714,Z3207,Z3207⟩⟩,⟨⟨(R u104 (R u68 Z392 68) 104),(R (R Z4780 u79 79) u120 120),(R u104 (R u68 Z392 68) 104),(R u104 (R u68 Z392 68) 104)⟩,⟨Z1409,(R (R Z5562 u103 103) u120 120),Z1409,Z1409⟩,⟨(R u45 Z2331 45),Z7153,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3546,(R Z7837 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u68 Z599 68),Z4896,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5819 u103 103) u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2557 113),Z7355,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3854⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R Z5029 u103 103),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u104 Z1954 104),(R Z6446 u64 64),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z7623,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4524 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,(R Z5301 u79 79),Z1315,Z1315⟩,⟨Z2235,Z7018,Z2235,Z2235⟩,⟨Z3321,(R Z7748 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z476 14),(R Z4818 u103 103),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u84 Z1447 84),(R Z5625 u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7212,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3620⟩,⟨⟨(R Z750 u13 13),(R Z4956 u100 100),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6078 u52 52),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R Z7397 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3882⟩,⟨⟨Z1107,(R Z5210 u79 79),Z1107,Z1107⟩,⟨Z2003,(R Z6548 u52 52),Z2003,Z2003⟩,⟨(R u60 Z2962 60),(R Z7643 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R (R Z4215 u79 79) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4314,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1155,(R Z5236 u79 79),Z1155,Z1155⟩,⟨Z2152,Z6674,Z2152,Z2152⟩,⟨Z3041,(R (R Z7673 u52 52) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z296,Z4676,Z296,Z296⟩,⟨Z1354,(R (R Z5469 u100 100) u120 120),Z1354,Z1354⟩,⟨(R u60 Z2261 60),Z7088,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3455,(R Z7781 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z524,Z4844,Z524,Z524⟩,⟨(R u93 Z1493 93),(R Z5710 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),Z7274,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3707⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4983 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1763,(R Z6186 u88 88),Z1763,Z1763⟩,⟨Z2777,Z7537,Z2777,Z2777⟩,(R Z4019 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4362,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1198 u88 88),(R (R Z5260 u79 79) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2179,Z6948,Z2179,Z2179⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7693,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z349 u103 103),Z4749,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1384,Z5526,Z1384,Z1384⟩,⟨(R u109 Z2316 109),Z7123,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3500,(R Z7820 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R Z564 u79 79),Z4874,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1527 93),(R (R Z5757 u100 100) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),(R Z7334 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3759⟩,⟨⟨(R Z960 u20 20),Z5010,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 Z1917 109),Z6362,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u63 Z2804 63),(R (R Z7577 u64 64) u88 88),(R u63 Z2804 63),(R u63 Z2804 63)⟩,Z4066⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4454 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1226 u20 20),(R (R Z5281 u79 79) u120 120),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2210,Z6982,Z2210,Z2210⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7720 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z421 1),Z4801,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1416,(R Z5577 u120 120),Z1416,Z1416⟩,⟨(R u45 Z2335 45),(R Z7160 u52 52),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3566,(R (R Z7842 u52 52) u64 64),Z3566,Z3566⟩⟩,⟨⟨Z607,(R Z4924 u79 79),Z607,Z607⟩,⟨(R u93 Z1590 93),(R Z5843 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2587 49),(R Z7364 u52 52),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3861⟩,⟨⟨(R u29 Z1050 29),(R Z5034 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u104 Z1964 104),(R (R Z6470 u52 52) u88 88),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u113 Z2921 113),(R Z7629 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4194 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4536,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,Z5420,Z1323,Z1323⟩,⟨Z2239,(R Z7025 u52 52),Z2239,Z2239⟩,⟨Z3333,Z7752,Z3333,Z3333⟩⟩,⟨⟨Z488,(R Z4822 u120 120),Z488,Z488⟩,⟨(R u84 Z1456 84),(R Z5639 u120 120),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7235 u88 88),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3644⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4960,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6090,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2682 49),(R Z7503 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3886⟩,⟨⟨Z1114,(R (R Z5214 u79 79) u103 103),Z1114,Z1114⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z6578 u52 52),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨Z2989,(R Z7648 u88 88),Z2989,Z2989⟩,(R (R Z4223 u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4326,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1161,(R Z5242 u79 79),Z1161,Z1161⟩,⟨Z2158,(R Z6706 u64 64),Z2158,Z2158⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7679 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z309,(R Z4714 u120 120),Z309,Z309⟩,⟨Z1358,Z5479,Z1358,Z1358⟩,⟨Z2275,Z7100,Z2275,Z2275⟩,⟨Z3463,(R Z7785 u52 52),Z3463,Z3463⟩⟩,⟨⟨Z541,(R Z4851 u103 103),Z541,Z541⟩,⟨(R u93 Z1497 93),(R Z5715 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R (R Z7282 u52 52) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3715⟩,⟨⟨(R Z904 u20 20),(R Z4992 u100 100),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1789,Z6214,Z1789,Z1789⟩,⟨(R Z2782 u120 120),(R Z7551 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4392 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1204,(R (R Z5264 u79 79) u120 120),Z1204,Z1204⟩,⟨Z2184,Z6956,Z2184,Z2184⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7699 u52 52),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z353,(R Z4772 u79 79),Z353,Z353⟩,⟨Z1401,(R Z5538 u120 120),Z1401,Z1401⟩,⟨(R u109 Z2321 109),Z7130,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3506,Z7824,Z3506,Z3506⟩⟩,⟨⟨Z569,Z4883,Z569,Z569⟩,⟨(R u93 Z1533 93),(R (R Z5775 u100 100) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2549 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3811⟩,⟨⟨Z988,(R (R Z5017 u100 100) u120 120),Z988,Z988⟩,⟨Z1943,Z6386,Z1943,Z1943⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7587 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,Z4078⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4490,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u93 Z1281 93),(R (R Z5287 u79 79) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2218,(R Z6995 u52 52),Z2218,Z2218⟩,⟨Z3306,(R Z7726 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u65 Z446 65),(R Z4805 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1426 60),(R Z5594 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7165,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3575,(R Z7847 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4928 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1628 u64 64),Z6030,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2602 113),Z7379,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3874⟩,⟨⟨(R u93 Z1077 93),Z5042,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1990,(R Z6482 u88 88),Z1990,Z1990⟩,⟨(R u113 Z2939 113),(R Z7634 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4200 u79 79)⟩⟩,⟨⟨⟨Z247,(R Z4583 u100 100),Z247,Z247⟩,⟨Z1329,(R Z5427 u120 120),Z1329,Z1329⟩,⟨Z2244,Z7029,Z2244,Z2244⟩,⟨Z3341,(R Z7757 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z500,Z4829,Z500,Z500⟩,⟨(R u29 Z1474 29),(R Z5655 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,Z7239,Z2435,Z2435⟩,Z3656⟩,⟨⟨(R u16 Z787 16),Z4968,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6118,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2726 113),(R Z7510 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z3983 u79 79)⟩,⟨⟨Z1127,(R (R Z5218 u79 79) u120 120),Z1127,Z1127⟩,⟨(R u45 Z2089 45),(R Z6598 u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2994 u124 124),(R (R Z7654 u52 52) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R Z4231 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4237 u79 79) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1144 u88 88),(R (R Z5225 u79 79) u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6654 u52 52),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R (R Z7659 u64 64) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z270,(R Z4627 u103 103),Z270,Z270⟩,⟨Z1341,Z5441,Z1341,Z1341⟩,⟨(R u60 Z2252 60),Z7055,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3382,(R Z7762 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z509,(R Z4834 u120 120),Z509,Z509⟩,⟨(R u93 Z1486 93),(R (R Z5683 u103 103) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u104 Z2472 104),Z7250,(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3675⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4974,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1736,(R Z6148 u52 52),Z1736,Z1736⟩,⟨Z2750,Z7520,Z2750,Z2750⟩,Z3996⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4340 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1172,(R (R Z5250 u79 79) u103 103),Z1172,Z1172⟩,⟨Z2170,Z6894,Z2170,Z2170⟩,⟨(R u60 Z3068 60),(R (R Z7684 u64 64) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z321,Z4740,Z321,Z321⟩,⟨Z1364,(R Z5495 u120 120),Z1364,Z1364⟩,⟨(R u45 Z2299 45),(R (R Z7112 u52 52) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3488,(R Z7790 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z554,(R (R Z4860 u100 100) u103 103),Z554,Z554⟩,⟨(R u29 Z1504 29),(R (R Z5728 u103 103) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2516 113),Z7311,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3733⟩,⟨⟨(R u84 Z921 84),Z4997,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1817 u103 103),(R Z6246 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2787,(R Z7565 u64 64),Z2787,Z2787⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4408 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1215,(R (R Z5271 u79 79) u100 100),Z1215,Z1215⟩,⟨Z2189,(R Z6973 u88 88),Z2189,Z2189⟩,⟨Z3197,(R Z7704 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z380 68),(R Z4777 u79 79),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1406,(R Z5555 u120 120),Z1406,Z1406⟩,⟨(R u109 Z2326 109),Z7143,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3540,(R Z7832 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u16 Z578 16),(R Z4890 u120 120),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1565 29),(R Z5798 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),Z7351,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3829⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z5024,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R Z1950 u40 40),Z6430,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2844,Z7613,Z2844,Z2844⟩,(R Z4092 u103 103)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R Z4516 u100 100),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R u93 Z1299 93),(R Z5296 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,(R Z7008 u64 64),Z2229,Z2229⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7738,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z466 14),Z4814,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1442,(R Z5612 u100 100),Z1442,Z1442⟩,⟨(R u109 Z2361 109),(R Z7182 u52 52),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3596⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4933 u79 79) u120 120),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1655 u80 80),Z6058,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2613 113),Z7390,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3879⟩,⟨⟨Z1099,(R Z5052 u120 120),Z1099,Z1099⟩,⟨(R Z2000 u40 40),Z6542,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u60 Z2958 60),(R Z7640 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R Z4210 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4246 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1149,(R Z5230 u79 79),Z1149,Z1149⟩,⟨Z2144,(R Z6668 u52 52),Z2144,Z2144⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7670 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z289,(R (R Z4636 u103 103) u120 120),Z289,Z289⟩,⟨Z1350,Z5459,Z1350,Z1350⟩,⟨Z2257,Z7064,Z2257,Z2257⟩,⟨Z3451,Z7777,Z3451,Z3451⟩⟩,⟨⟨Z518,Z4840,Z518,Z518⟩,⟨(R u93 Z1490 93),(R Z5703 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),(R Z7259 u52 52),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3682⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4980,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1760 u100 100),Z6158,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2768,(R Z7533 u52 52),Z2768,Z2768⟩,Z4007⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1195 u88 88),(R Z5256 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2176,Z6912,Z2176,Z2176⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z7690,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨Z332,Z4745,Z332,Z332⟩,⟨Z1380,(R Z5517 u120 120),Z1380,Z1380⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7118,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3495,(R Z7796 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R Z561 u79 79),(R Z4866 u100 100),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5743 u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2521 113),Z7325,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3739⟩,⟨⟨(R Z957 u20 20),(R Z5004 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u45 Z1873 45),Z6286,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2797,(R Z7571 u88 88),Z2797,Z2797⟩,(R Z4056 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4444,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1222 u20 20),(R (R Z5277 u79 79) u103 103),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2199,(R Z6979 u88 88),Z2199,Z2199⟩,⟨Z3208,Z7715,Z3208,Z3208⟩⟩,⟨⟨Z406,(R Z4782 u79 79),Z406,Z406⟩,⟨Z1410,(R Z5564 u103 103),Z1410,Z1410⟩,⟨(R u45 Z2332 45),Z7154,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3547,(R (R Z7839 u52 52) u64 64),Z3547,Z3547⟩⟩,⟨⟨(R u68 Z600 68),(R Z4899 u120 120),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5824 u103 103) u120 120),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2558 113),(R Z7356 u52 52),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3858⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z5030 u103 103),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u104 Z1961 104),(R Z6448 u64 64),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R (R Z2865 u40 40) u52 52) u64 64),Z7625,(R (R (R Z2865 u40 40) u52 52) u64 64),(R (R (R Z2865 u40 40) u52 52) u64 64)⟩,(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4528,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,(R (R Z5303 u79 79) u120 120),Z1316,Z1316⟩,⟨Z2236,Z7019,Z2236,Z2236⟩,⟨Z3325,Z7749,Z3325,Z3325⟩⟩,⟨⟨(R u14 Z477 14),Z4819,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u84 Z1450 84),(R (R Z5628 u103 103) u120 120),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2393 45),(R Z7228 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3635⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4957,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6080 u52 52),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),(R Z7500 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3883⟩,⟨⟨Z1108,(R Z5211 u79 79),Z1108,Z1108⟩,⟨(R u104 Z2071 104),Z6554,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2965,(R Z7645 u88 88),Z2965,Z2965⟩,(R Z4217 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4316,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1156,(R (R Z5237 u79 79) u100 100),Z1156,Z1156⟩,⟨Z2154,(R Z6688 u64 64),Z2154,Z2154⟩,⟨Z3045,(R (R Z7674 u52 52) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R Z298 u78 78),(R Z4679 u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1355,Z5474,Z1355,Z1355⟩,⟨(R u60 Z2262 60),(R Z7094 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3456,(R Z7782 u52 52),Z3456,Z3456⟩⟩,⟨⟨Z531,(R Z4845 u120 120),Z531,Z531⟩,⟨(R u93 Z1494 93),(R Z5711 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),Z7275,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3708⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4986,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z6194,Z1765,Z1765⟩,⟨Z2778,Z7547,Z2778,Z2778⟩,(R Z4020 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4370,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1199 u88 88),(R Z5261 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2180,Z6949,Z2180,Z2180⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7694,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4769 u79 79),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1385,(R Z5528 u120 120),Z1385,Z1385⟩,⟨(R u109 Z2317 109),Z7124,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3501,(R Z7821 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z565,(R Z4876 u103 103),Z565,Z565⟩,⟨(R u93 Z1528 93),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),(R Z7336 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3763⟩,⟨⟨(R u84 Z967 84),(R Z5012 u100 100),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1920 u103 103),(R Z6378 u52 52),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2805 63),Z7578,(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4462,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R Z5283 u79 79),Z1254,Z1254⟩,⟨Z2212,Z6985,Z2212,Z2212⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7721 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4802,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1417 60),(R Z5582 u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7161 u52 52),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3570,Z7844,Z3570,Z3570⟩⟩,⟨⟨(R u68 Z611 68),(R Z4925 u79 79),(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5848 u120 120),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u49 Z2588 49),(R Z7369 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3866⟩,⟨⟨Z1065,Z5037,Z1065,Z1065⟩,⟨(R u104 Z1966 104),(R (R Z6472 u52 52) u88 88),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2927 113),Z7630,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4196 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4538 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1325,Z5422,Z1325,Z1325⟩,⟨Z2240,(R (R Z7026 u52 52) u64 64),Z2240,Z2240⟩,⟨Z3335,(R Z7753 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z489,Z4824,Z489,Z489⟩,⟨(R Z1462 u124 124),(R Z5643 u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2397 45),(R Z7236 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3645⟩,⟨⟨(R u16 Z782 16),Z4961,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6098 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2708 113),(R Z7505 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3974⟩,⟨⟨Z1117,(R Z5215 u79 79),Z1117,Z1117⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R Z6580 u52 52),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨Z2990,(R Z7649 u88 88),Z2990,Z2990⟩,(R (R Z4224 u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1164,(R (R Z5243 u79 79) u120 120),Z1164,Z1164⟩,⟨Z2159,(R Z6708 u64 64),Z2159,Z2159⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7680 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z310,(R Z4734 u79 79),Z310,Z310⟩,⟨Z1359,(R (R Z5484 u103 103) u120 120),Z1359,Z1359⟩,⟨Z2281,(R Z7106 u64 64),Z2281,Z2281⟩,⟨Z3464,(R (R Z7786 u52 52) u64 64),Z3464,Z3464⟩⟩,⟨⟨Z542,Z4852,Z542,Z542⟩,⟨(R u93 Z1499 93),(R Z5717 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),Z7285,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3716⟩,⟨⟨(R Z905 u20 20),Z4993,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1791,Z6218,Z1791,Z1791⟩,⟨(R Z2783 u120 120),Z7557,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4394,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1205,(R Z5266 u79 79),Z1205,Z1205⟩,⟨Z2185,(R Z6958 u64 64),Z2185,Z2185⟩,⟨(R (R Z3181 u61 61) u64 64),Z7700,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4773 u79 79),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1402,(R (R Z5543 u100 100) u103 103),Z1402,Z1402⟩,⟨(R u109 Z2322 109),(R Z7131 u52 52),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3525,Z7825,Z3525,Z3525⟩⟩,⟨⟨(R u16 Z571 16),Z4884,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1535 93),(R (R Z5779 u100 100) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2550 113),Z7344,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3813⟩,⟨⟨(R u84 Z1017 84),(R Z5019 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1945 u40 40),(R Z6400 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7590,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4079⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z4494,(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨(R u93 Z1286 93),(R (R (R Z5288 u79 79) u103 103) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2219,Z7002,Z2219,Z2219⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7728,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4806,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1429 60),(R Z5598 u100 100),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2356 109),(R Z7166 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3578,(R Z7848 u64 64),Z3578,Z3578⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R Z4929 u79 79) u103 103),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1639,Z6034,Z1639,Z1639⟩,⟨(R u113 Z2603 113),Z7381,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3875⟩,⟨⟨(R u93 Z1082 93),(R Z5043 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1995,(R Z6486 u88 88),Z1995,Z1995⟩,⟨Z2942,(R Z7636 u88 88),Z2942,Z2942⟩,(R Z4202 u79 79)⟩⟩,⟨⟨⟨(R u14 Z256 14),(R Z4591 u103 103),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1330,Z5429,Z1330,Z1330⟩,⟨(R u60 Z2245 60),Z7032,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3372,(R (R Z7758 u52 52) u64 64),Z3372,Z3372⟩⟩,⟨⟨Z501,(R Z4830 u103 103),Z501,Z501⟩,⟨(R u29 Z1477 29),Z5657,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u16 Z2442 16),Z7241,(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3665⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4969 u100 100),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1712,Z6120,Z1712,Z1712⟩,⟨Z2731,(R (R Z7511 u64 64) u88 88),Z2731,Z2731⟩,(R Z3984 u79 79)⟩,⟨⟨Z1128,(R Z5220 u79 79),Z1128,Z1128⟩,⟨(R u109 Z2110 109),(R Z6600 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2995 u124 124),(R Z7655 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R Z4232 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4238 u79 79) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1145 u88 88),(R (R Z5227 u79 79) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2128 109),(R Z6656 u52 52),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3002 60),(R (R Z7667 u52 52) u88 88),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z276,(R Z4631 u103 103),Z276,Z276⟩,⟨Z1344,(R Z5450 u120 120),Z1344,Z1344⟩,⟨Z2253,(R Z7056 u88 88),Z2253,Z2253⟩,⟨Z3385,(R Z7765 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z510 u78 78),Z4836,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1487 93),(R Z5689 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u104 Z2475 104),(R Z7251 u52 52),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3677⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4975 u120 120),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1737,Z6150,Z1737,Z1737⟩,⟨Z2751,(R Z7521 u64 64),Z2751,Z2751⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4342,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1173,(R Z5251 u79 79),Z1173,Z1173⟩,⟨Z2171,Z6897,Z2171,Z2171⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7685 u88 88),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z322,(R Z4741 u100 100),Z322,Z322⟩,⟨Z1368,Z5497,Z1368,Z1368⟩,⟨(R u45 Z2302 45),(R Z7114 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3489,Z7792,Z3489,Z3489⟩⟩,⟨⟨Z558,(R Z4862 u100 100),Z558,Z558⟩,⟨(R u29 Z1505 29),(R Z5730 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),Z7313,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3735⟩,⟨⟨(R u84 Z922 84),(R Z4998 u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1820,(R Z6270 u52 52),Z1820,Z1820⟩,⟨Z2790,(R Z7567 u88 88),Z2790,Z2790⟩,Z4043⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4414,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1216,(R (R Z5272 u79 79) u100 100),Z1216,Z1216⟩,⟨Z2191,(R Z6975 u88 88),Z2191,Z2191⟩,⟨Z3198,(R Z7712 u52 52),Z3198,Z3198⟩⟩,⟨⟨(R u104 Z383 104),(R Z4778 u79 79),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1407,(R Z5560 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2328 109),(R Z7144 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3543,(R Z7835 u52 52),Z3543,Z3543⟩⟩,⟨⟨(R u16 Z584 16),Z4892,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5803 u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2555 113),(R Z7352 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3830⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R Z5025 u120 120),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u104 Z1951 104),Z6434,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z2861 u40 40) u52 52) u64 64),Z7614,(R (R (R Z2861 u40 40) u52 52) u64 64),(R (R (R Z2861 u40 40) u52 52) u64 64)⟩,Z4095⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4519,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1304,(R Z5298 u79 79),Z1304,Z1304⟩,⟨Z2230,(R Z7016 u52 52),Z2230,Z2230⟩,⟨(R (R Z3316 u120 120) u124 124),Z7739,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z471 14),Z4815,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u84 Z1444 84),(R (R Z5613 u100 100) u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2363 109),Z7183,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3613⟩,⟨⟨(R u16 Z729 16),(R Z4935 u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6062,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),(R Z7391 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3880⟩,⟨⟨Z1101,(R Z5208 u79 79),Z1101,Z1101⟩,⟨(R Z2001 u40 40),Z6544,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u60 Z2959 60),(R Z7641 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R Z4211 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4247 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1151,(R (R Z5231 u79 79) u120 120),Z1151,Z1151⟩,⟨Z2145,(R (R Z6670 u52 52) u64 64),Z2145,Z2145⟩,⟨(R u60 Z3009 60),(R Z7671 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4643 u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1352,(R Z5460 u120 120),Z1352,Z1352⟩,⟨(R u60 Z2258 60),Z7066,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3452,Z7778,Z3452,Z3452⟩⟩,⟨⟨Z519,(R Z4841 u103 103),Z519,Z519⟩,⟨(R u93 Z1491 93),(R Z5708 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),(R Z7272 u52 52),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4981 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1761 u100 100),(R Z6168 u64 64),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2769,Z7534,Z2769,Z2769⟩,Z4008⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4354 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1196 u88 88),(R (R Z5258 u79 79) u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2177,Z6914,Z2177,Z2177⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7691 u52 52),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R Z347 u79 79),Z4746,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1382,Z5521,Z1382,Z1382⟩,⟨(R u109 Z2313 109),Z7121,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3496,(R Z7818 u52 52),Z3496,Z3496⟩⟩,⟨⟨Z562,(R Z4868 u103 103),Z562,Z562⟩,⟨(R u29 Z1509 29),Z5745,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2522,Z7328,Z2522,Z2522⟩,Z3756⟩,⟨⟨(R Z958 u20 20),Z5007,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1894,(R Z6292 u64 64),Z1894,Z1894⟩,⟨(R u63 Z2801 63),(R (R Z7572 u52 52) u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩,Z4062⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4446,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1223 u20 20),(R Z5278 u79 79),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2205,(R Z6980 u88 88),Z2205,Z2205⟩,⟨Z3209,Z7716,Z3209,Z3209⟩⟩,⟨⟨(R u1 Z408 1),Z4799,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,(R Z5568 u120 120),Z1411,Z1411⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7156,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3563,(R Z7840 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u68 Z605 68),(R Z4922 u79 79),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1580 93),(R (R Z5828 u103 103) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,Z7360,Z2575,Z2575⟩,Z3859⟩,⟨⟨Z1042,(R Z5031 u103 103),Z1042,Z1042⟩,⟨(R u104 Z1962 104),(R Z6454 u88 88),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R Z2866 u40 40) u52 52) u64 64),(R Z7626 u64 64),(R (R (R Z2866 u40 40) u52 52) u64 64),(R (R (R Z2866 u40 40) u52 52) u64 64)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4532,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,(R Z5305 u79 79),Z1321,Z1321⟩,⟨Z2237,Z7020,Z2237,Z2237⟩,⟨Z3328,Z7750,Z3328,Z3328⟩⟩,⟨⟨(R u14 Z478 14),Z4820,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1451,Z5632,Z1451,Z1451⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7229 u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3639⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4958 u103 103),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6082,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2626,(R Z7501 u88 88),Z2626,Z2626⟩,Z3884⟩,⟨⟨Z1110,(R (R Z5212 u79 79) u100 100),Z1110,Z1110⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),Z6558,(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨Z2978,(R (R Z7646 u52 52) u88 88),Z2978,Z2978⟩,(R Z4219 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4318,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1158,(R Z5240 u79 79),Z1158,Z1158⟩,⟨Z2156,(R Z6698 u64 64),Z2156,Z2156⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7676 u52 52) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z300,(R Z4695 u120 120),Z300,Z300⟩,⟨Z1356,Z5475,Z1356,Z1356⟩,⟨Z2269,(R Z7095 u88 88),Z2269,Z2269⟩,⟨Z3458,(R Z7783 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z536,(R Z4849 u100 100),Z536,Z536⟩,⟨(R u93 Z1495 93),(R Z5712 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),(R Z7278 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3710⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4987 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,(R Z6210 u52 52),Z1770,Z1770⟩,⟨Z2780,Z7549,Z2780,Z2780⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4374,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1200,(R Z5262 u79 79),Z1200,Z1200⟩,⟨Z2182,Z6950,Z2182,Z2182⟩,⟨Z3158,(R Z7696 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4770 u79 79),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1396,(R Z5532 u100 100),Z1396,Z1396⟩,⟨(R u109 Z2318 109),Z7125,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3503,(R (R Z7822 u52 52) u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4879 u103 103) u120 120),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1530 93),(R Z5769 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2531 49),(R Z7339 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3773⟩,⟨⟨(R u84 Z969 84),(R (R Z5013 u100 100) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1924,(R Z6380 u52 52),Z1924,Z1924⟩,⟨(R u63 Z2807 63),Z7581,(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4482 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),(R (R Z5285 u79 79) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2214,(R Z6986 u52 52),Z2214,Z2214⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7724,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4803 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1420 60),Z5587,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2337 45),(R (R Z7162 u52 52) u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3572,(R Z7845 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R Z614 u80 80),(R Z4926 u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1606,(R Z5858 u120 120),Z1606,Z1606⟩,⟨(R u49 Z2590 49),(R Z7377 u52 52),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3868⟩,⟨⟨(R u93 Z1070 93),(R Z5038 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,(R Z6474 u88 88),Z1969,Z1969⟩,⟨(R u113 Z2933 113),(R Z7631 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4198 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4539 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1327,(R Z5423 u103 103),Z1327,Z1327⟩,⟨Z2241,Z7027,Z2241,Z2241⟩,⟨Z3337,(R Z7754 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z495,Z4827,Z495,Z495⟩,⟨(R u29 Z1470 29),(R Z5648 u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7237 u64 64) u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3649⟩,⟨⟨(R u16 Z783 16),(R Z4962 u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6100 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2713 113),(R (R Z7506 u52 52) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3975⟩,⟨⟨Z1118,(R Z5216 u79 79),Z1118,Z1118⟩,⟨Z2083,Z6582,Z2083,Z2083⟩,⟨Z2991,(R (R Z7651 u64 64) u88 88),Z2991,Z2991⟩,(R Z4227 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4334,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,(R Z5245 u79 79),Z1167,Z1167⟩,⟨Z2162,(R Z6710 u64 64),Z2162,Z2162⟩,⟨(R u60 Z3055 60),(R (R Z7681 u64 64) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z314,Z4736,Z314,Z314⟩,⟨Z1360,(R Z5486 u103 103),Z1360,Z1360⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7108 u88 88),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3465,Z7787,Z3465,Z3465⟩⟩,⟨⟨Z546,Z4853,Z546,Z546⟩,⟨Z1500,Z5720,Z1500,Z1500⟩,⟨(R u113 Z2513 113),(R Z7286 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3718⟩,⟨⟨(R Z906 u20 20),(R Z4994 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6222,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2784 u120 120),Z7559,(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R Z4033 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4402,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1209,(R (R Z5268 u79 79) u100 100),Z1209,Z1209⟩,⟨Z2186,Z6968,Z2186,Z2186⟩,⟨(R (R Z3182 u61 61) u64 64),Z7701,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z356,(R (R Z4774 u79 79) u100 100),Z356,Z356⟩,⟨Z1403,(R Z5546 u100 100),Z1403,Z1403⟩,⟨(R u109 Z2323 109),Z7133,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3528,(R Z7826 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u16 Z572 16),(R Z4885 u120 120),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1553,(R Z5781 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2551 113),Z7346,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3823⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z5021 u103 103),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R Z1946 u40 40),(R Z6402 u88 88),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7591 u52 52),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,Z4080⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R Z4498 u120 120),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨(R u93 Z1287 93),(R (R Z5290 u79 79) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2220,(R Z7003 u52 52),Z2220,Z2220⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7729 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4808,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1432 60),Z5601,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2357 109),Z7167,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3589,Z7849,Z3589,Z3589⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R Z4930 u79 79),(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨Z1645,Z6046,Z1645,Z1645⟩,⟨(R u113 Z2604 113),(R Z7382 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3876⟩,⟨⟨(R u93 Z1083 93),Z5045,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1996,(R (R Z6492 u64 64) u88 88),Z1996,Z1996⟩,⟨Z2946,(R (R Z7637 u52 52) u88 88),Z2946,Z2946⟩,(R Z4203 u79 79)⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4595,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1332,Z5434,Z1332,Z1332⟩,⟨(R u60 Z2248 60),(R Z7033 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3373,Z7759,Z3373,Z3373⟩⟩,⟨⟨(R Z506 u78 78),Z4831,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5667 u100 100),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7242 u52 52),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3671⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4970,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1723,(R Z6122 u88 88),Z1723,Z1723⟩,⟨Z2734,Z7512,Z2734,Z2734⟩,Z3990⟩,⟨⟨Z1139,(R Z5222 u79 79),Z1139,Z1139⟩,⟨(R u109 Z2115 109),(R Z6630 u52 52),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2996 u124 124),(R Z7656 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R Z4234 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4239 u79 79) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1147 u88 88),(R Z5228 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2133,(R Z6658 u52 52),Z2133,Z2133⟩,⟨(R u60 Z3003 60),(R Z7668 u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z283,(R Z4632 u103 103),Z283,Z283⟩,⟨Z1347,(R Z5454 u100 100),Z1347,Z1347⟩,⟨(R u60 Z2254 60),Z7059,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3417,(R Z7767 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z511 u78 78),Z4838,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1488 93),(R Z5694 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u104 Z2478 104),Z7255,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3679⟩,⟨⟨(R u16 Z797 16),Z4977,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1756,Z6154,Z1756,Z1756⟩,⟨Z2754,Z7522,Z2754,Z2754⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4346,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1186,(R Z5253 u79 79),Z1186,Z1186⟩,⟨Z2172,Z6898,Z2172,Z2172⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R Z7686 u64 64) u88 88),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z323,(R Z4743 u103 103),Z323,Z323⟩,⟨Z1369,(R Z5499 u120 120),Z1369,Z1369⟩,⟨(R u45 Z2303 45),(R Z7116 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3491,(R Z7793 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R Z559 u79 79),(R Z4863 u100 100),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5736,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2518 113),Z7318,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3737⟩,⟨⟨Z934,(R Z5002 u100 100),Z934,Z934⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z6272 u52 52),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u63 Z2795 63),(R Z7568 u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩,(R Z4054 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4422,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1217,(R (R (R Z5273 u79 79) u100 100) u120 120),Z1217,Z1217⟩,⟨Z2197,(R (R Z6976 u52 52) u88 88),Z2197,Z2197⟩,⟨Z3205,Z7713,Z3205,Z3205⟩⟩,⟨⟨(R u104 (R u68 Z386 68) 104),(R Z4779 u79 79),(R u104 (R u68 Z386 68) 104),(R u104 (R u68 Z386 68) 104)⟩,⟨Z1408,(R Z5561 u103 103),Z1408,Z1408⟩,⟨Z2329,(R Z7152 u52 52),Z2329,Z2329⟩,⟨Z3545,(R (R Z7836 u52 52) u64 64),Z3545,Z3545⟩⟩,⟨⟨(R u68 Z593 68),(R Z4894 u120 120),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 Z1567 29),(R Z5812 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),Z7353,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3840⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z5027,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u104 Z1953 104),Z6438,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2862 u52 52) u64 64),Z7616,(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩,Z4100⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),(R Z4523 u103 103),(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨Z1307,(R (R Z5299 u79 79) u120 120),Z1307,Z1307⟩,⟨Z2231,Z7017,Z2231,Z2231⟩,⟨Z3317,(R Z7740 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z472 14),(R Z4816 u100 100),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1445,(R Z5621 u120 120),Z1445,Z1445⟩,⟨(R u45 Z2384 45),Z7210,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3619⟩,⟨⟨(R u16 Z732 16),Z4955,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6066,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),(R Z7394 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3881⟩,⟨⟨Z1102,(R Z5209 u79 79),Z1102,Z1102⟩,⟨(R Z2002 u40 40),(R Z6546 u52 52),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u60 Z2961 60),(R (R Z7642 u64 64) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩,(R Z4212 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4248 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1154,(R Z5233 u79 79),Z1154,Z1154⟩,⟨Z2151,(R (R Z6672 u52 52) u64 64),Z2151,Z2151⟩,⟨(R u63 Z3018 63),(R (R Z7672 u64 64) u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z295 u78 78),Z4656,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1353,Z5462,Z1353,Z1353⟩,⟨(R u60 Z2259 60),Z7084,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3454,Z7780,Z3454,Z3454⟩⟩,⟨⟨Z522,Z4843,Z522,Z522⟩,⟨(R u93 Z1492 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),Z7273,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3688⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4982,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1762 u100 100),Z6178,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2770,Z7536,Z2770,Z2770⟩,Z4016⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4356 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1197 u88 88),(R Z5259 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2178,Z6925,Z2178,Z2178⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7692,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4747 u120 120),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1383,(R Z5524 u103 103),Z1383,Z1383⟩,⟨(R u109 Z2314 109),(R Z7122 u52 52),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3498,(R Z7819 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R Z563 u79 79),Z4869,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5748 u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2528 49),(R Z7332 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3758⟩,⟨⟨(R Z959 u20 20),(R Z5008 u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z1906 109),(R Z6354 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2802 63),(R Z7576 u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z4064⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4450,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1224 u20 20),(R Z5280 u79 79),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2209,(R (R Z6981 u64 64) u88 88),Z2209,Z2209⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7719 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z4800,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1413,(R Z5573 u120 120),Z1413,Z1413⟩,⟨(R u45 Z2334 45),(R Z7159 u52 52),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3564,(R (R Z7841 u52 52) u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u68 Z606 68),(R Z4923 u79 79),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u93 Z1581 93),(R (R Z5833 u103 103) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2586 49),Z7363,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3860⟩,⟨⟨(R u29 Z1044 29),(R (R Z5032 u103 103) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1963 104),(R Z6458 u88 88),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2916 u61 61),Z7627,(R Z2916 u61 61),(R Z2916 u61 61)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4534,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,(R (R Z5308 u79 79) u120 120),Z1322,Z1322⟩,⟨Z2238,(R Z7024 u52 52),Z2238,Z2238⟩,⟨Z3331,Z7751,Z3331,Z3331⟩⟩,⟨⟨Z483,Z4821,Z483,Z483⟩,⟨(R u84 Z1453 84),(R Z5634 u120 120),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2395 45),(R Z7231 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3641⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4959,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6086,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z7502 u88 88),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,Z3885⟩,⟨⟨Z1111,(R Z5213 u79 79),Z1111,Z1111⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R Z6568 u64 64),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨Z2979,(R Z7647 u88 88),Z2979,Z2979⟩,(R (R Z4222 u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4322,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1160,(R Z5241 u79 79),Z1160,Z1160⟩,⟨Z2157,(R Z6700 u64 64),Z2157,Z2157⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7677 u52 52) u64 64) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z308,Z4702,Z308,Z308⟩,⟨Z1357,(R Z5477 u120 120),Z1357,Z1357⟩,⟨Z2272,Z7097,Z2272,Z2272⟩,⟨Z3460,(R Z7784 u52 52),Z3460,Z3460⟩⟩,⟨⟨Z537,Z4850,Z537,Z537⟩,⟨(R u93 Z1496 93),(R (R Z5713 u100 100) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2510 113),(R Z7279 u52 52),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3712⟩,⟨⟨Z883,Z4991,Z883,Z883⟩,⟨Z1771,(R Z6212 u52 52),Z1771,Z1771⟩,⟨(R Z2781 u120 120),Z7550,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4388,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1203,(R Z5263 u79 79),Z1203,Z1203⟩,⟨Z2183,Z6952,Z2183,Z2183⟩,⟨(R (R Z3179 u61 61) u64 64),Z7698,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4771 u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1400,(R Z5534 u103 103),Z1400,Z1400⟩,⟨(R u109 Z2320 109),(R Z7127 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3505,Z7823,Z3505,Z3505⟩⟩,⟨⟨Z568,(R Z4881 u103 103),Z568,Z568⟩,⟨(R u93 Z1531 93),(R (R Z5770 u100 100) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2532 49),(R Z7341 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3774⟩,⟨⟨Z979,(R Z5016 u100 100),Z979,Z979⟩,⟨Z1934,Z6382,Z1934,Z1934⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7583,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4486,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1267 29),(R (R Z5286 u79 79) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2217,Z6987,Z2217,Z2217⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7725,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4804,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1423 60),Z5592,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7163,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3574,Z7846,Z3574,Z3574⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4927 u79 79) u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u16 Z1623 16),(R Z5864 u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2591 49),Z7378,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3873⟩,⟨⟨(R u93 Z1076 93),Z5040,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,(R Z6478 u88 88),Z1975,Z1975⟩,⟨(R u113 Z2934 113),(R Z7633 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4199 u79 79)⟩⟩,⟨⟨⟨Z244,(R Z4540 u120 120),Z244,Z244⟩,⟨Z1328,Z5425,Z1328,Z1328⟩,⟨Z2242,Z7028,Z2242,Z2242⟩,⟨Z3339,(R Z7755 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z499,(R Z4828 u100 100),Z499,Z499⟩,⟨(R u29 Z1473 29),(R Z5653 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),Z7238,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3651⟩,⟨⟨(R u16 Z784 16),Z4964,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6114,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2719 113),(R Z7509 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z3982 u79 79)⟩,⟨⟨Z1121,(R Z5217 u79 79),Z1121,Z1121⟩,⟨(R u45 Z2084 45),Z6594,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2993 u124 124),(R Z7653 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩,(R Z4228 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4336,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1170,(R Z5247 u79 79),Z1170,Z1170⟩,⟨Z2164,(R Z6712 u64 64),Z2164,Z2164⟩,⟨(R u60 Z3056 60),(R Z7682 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z317,Z4737,Z317,Z317⟩,⟨Z1362,(R Z5490 u120 120),Z1362,Z1362⟩,⟨(R u45 Z2297 45),(R Z7109 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3467,Z7788,Z3467,Z3467⟩⟩,⟨⟨Z547,Z4854,Z547,Z547⟩,⟨(R u29 Z1502 29),Z5723,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),(R Z7289 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3719⟩,⟨⟨(R Z907 u20 20),Z4995,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6230 u64 64),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2785,(R Z7560 u64 64),Z2785,Z2785⟩,(R Z4034 u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4404,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1210,(R (R (R Z5269 u79 79) u100 100) u103 103),Z1210,Z1210⟩,⟨Z2187,(R Z6970 u64 64),Z2187,Z2187⟩,⟨(R Z3183 u61 61),Z7702,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4775 u79 79),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1404,(R (R Z5547 u100 100) u120 120),Z1404,Z1404⟩,⟨(R u109 Z2324 109),Z7138,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3531,Z7828,Z3531,Z3531⟩⟩,⟨⟨Z575,Z4887,Z575,Z575⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5784 u100 100) u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2552 113),(R Z7347 u52 52),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3826⟩,⟨⟨(R u84 Z1019 84),Z5022,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1947 u40 40),(R Z6426 u52 52),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7598,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,(R Z4083 u100 100)⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4506,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u93 Z1292 93),(R Z5293 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2222,Z7004,Z2222,Z2222⟩,⟨(R (R Z3313 u124 124) u127 127),Z7734,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z455,(R Z4809 u120 120),Z455,Z455⟩,⟨Z1440,(R Z5604 u120 120),Z1440,Z1440⟩,⟨(R u109 Z2358 109),Z7168,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3591,(R Z7851 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z4931 u79 79),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6050,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),(R Z7386 u52 52),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3877⟩,⟨⟨Z1095,(R Z5047 u120 120),Z1095,Z1095⟩,⟨(R Z1998 u40 40),Z6494,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u60 Z2949 60),(R Z7638 u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩,(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u14 Z262 14),(R Z4607 u120 120),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1333,Z5436,Z1333,Z1333⟩,⟨(R u60 Z2250 60),Z7034,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3375,Z7760,Z3375,Z3375⟩⟩,⟨⟨(R Z507 u78 78),Z4832,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1484 93),(R (R Z5668 u100 100) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u104 Z2466 104),Z7245,(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3672⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4971 u103 103),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1729,Z6130,Z1729,Z1729⟩,⟨Z2748,Z7513,Z2748,Z2748⟩,Z3992⟩,⟨⟨(R Z1142 u88 88),(R Z5223 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6632 u52 52),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2997,(R Z7657 u88 88),Z2997,Z2997⟩,(R Z4235 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22877 ok22877)
