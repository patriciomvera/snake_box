import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s40481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522863) (lf 8560226090190170095654) (lf 57349)) (node (lf 57728185999397) (lf 6420169578360718196752) (lf 57728185999397) (lf 57728185999397)) (node (lf 869299194305118384) (lf 9371864818334892130348) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510223393) (lf 140754334679156) (lf 6510223393) (lf 6510223393))) (node (node (lf 11476770955) (lf 3539297) (lf 1153055657374416952) (lf 11476770955)) (node (lf 97318524510375) (lf 864776900563173404) (lf 97318524510375) (lf 97318524510375)) (node (lf 860233) (lf 8265060179407863906358) (lf 860233) (lf 860233)) (node (lf 6912794663) (lf 882786895388737556) (lf 6912794663) (lf 6912794663))) (node (node (lf 10182836931262867980292) (lf 117657945423939) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 6936804533563976614036) (lf 14362542166) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 663625) (lf 140754333827084) (lf 663625) (lf 663625)) (node (lf 16443662547) (lf 96768163627040) (lf 16443662547) (lf 16443662547))) (node (node (lf 120958896808076) (lf 1008906383028650038) (lf 120958896808076) (lf 120958896808076)) (node (lf 499755) (lf 94569274638376) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 138001998282822) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358887647) (lf 7305658340891777351716) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597575) (lf 3506491) (lf 140749837828152) (lf 1597575)) (node (lf 1044936280432255142) (lf 7527028265980833103888) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 55531042086981) (lf 7822284274044454305838) (lf 55531042086981) (lf 55531042086981)) (node (lf 106994141370981130044981282) (lf 1098955282677235724) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049483) (lf 3277173) (lf 1153052359644790852) (lf 95118293049483)) (node (lf 106114751783081) (lf 11275534376) (lf 106114751783081) (lf 106114751783081)) (node (lf 13758980235) (lf 9371864829330008408128) (lf 13758980235) (lf 13758980235)) (node (lf 15638257833) (lf 1153030366190682132) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108525670533) (lf 1008913529384468508) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104703966975552176150) (lf 7527046286976412385308) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159329734856) (lf 1130504671606538262) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443416757) (lf 129754184122400) (lf 16443416757) (lf 16443416757))) (node (node (lf 1466531) (lf 963880284506996808) (lf 1466531) (lf 1466531)) (node (lf 1466539) (lf 7527136365566029725736) (lf 1466539) (lf 1466539)) (node (lf 761931) (lf 1130531062167699512) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 7231952429390097743908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 1107999869354557520) (lf 4630814725)) (node (lf 59926403915789) (lf 9371729694952907980816) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670170696942895236) (lf 9371909855430677545006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1044931879969292300) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980976582794) (lf 3506559) (lf 1153056757825585222) (lf 7527046286980976582794)) (node (lf 12148170899) (lf 1008901984243941422) (lf 12148170899) (lf 12148170899)) (node (lf 112713566560397) (lf 8265105225299742343240) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 1153011674626949142) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118207768879251) (lf 1008898686447255592) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 98966515908636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7852433491) (lf 135248185573408) (lf 7852433491) (lf 7852433491)) (node (lf 16577781943) (lf 1044942872669356064) (lf 16577781943) (lf 16577781943))) (node (node (lf 6641602578041397330052) (lf 963886881576763476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12684992669) (lf 117659019165736) (lf 12684992669) (lf 12684992669)) (node (lf 1728715) (lf 1130517868967493702) (lf 1728715) (lf 1728715)) (node (lf 3522835) (lf 8781587017975575740452) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1368199) (lf 3178841) (lf 7674728341350577111096) (lf 1368199)) (node (lf 103915460010125) (lf 109960827043856) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259987013) (lf 9371846808334429126708) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 8781587004781436207116) (lf 15906676933) (lf 15906676933))) (node (node (lf 14027202705) (lf 1143993478645571600) (lf 1153056760375722092) (lf 14027202705)) (node (lf 93089501971846011145191444) (lf 954868684320047168) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898083468) (lf 123159664394326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452463) (lf 8707908120375079010326) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101165338640532) (lf 11678277678) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717107875993) (lf 7822338307344378200092) (lf 101717107875993) (lf 101717107875993)) (node (lf 1098999269653364884) (lf 138000521805862) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153056760913526968) (lf 1107999865461932064) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 127004935774343) (lf 17047249022) (lf 127004935774343) (lf 127004935774343)) (node (lf 1564847) (lf 100067101294636) (lf 1564847) (lf 1564847)) (node (lf 14832738461) (lf 140754334384208) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 1071953479478394918) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286727) (lf 3359031) (lf 9003056034351061729318) (lf 286727)) (node (lf 101716168335525) (lf 7379400270195359711248) (lf 101716168335525) (lf 101716168335525)) (node (lf 1153027620231119024) (lf 9371900847131911159852) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564942032) (lf 7674512144379207122956) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1155085) (lf 3260777) (lf 8781541999571487998020) (lf 1155085)) (node (lf 131403519221927) (lf 963856092365504540) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035269) (lf 9371900852629469298742) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1107966880112705556) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516071190675) (lf 1597592) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 6346436651858344083484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 663569) (lf 1130504671472320532) (lf 663569) (lf 663569)) (node (lf 16309182643) (lf 936839987327189024) (lf 16309182643) (lf 16309182643))) (node (node (lf 14899724438) (lf 954868679756505152) (lf 14899724438) (lf 14899724438)) (node (lf 1007679) (lf 7379508369780556333096) (lf 1007679) (lf 1007679)) (node (lf 1108003719927611542) (lf 129754184245356) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445881521099733975230) (lf 9002758795676143108132) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335443) (lf 3408193) (lf 1062957276011003972) (lf 1335443)) (node (lf 7181033515) (lf 9371702673355143708688) (lf 7181033515) (lf 7181033515)) (node (lf 117111747322053) (lf 9371810776238875213870) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 6789140486433576091660) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743109) (lf 3277175) (lf 8781587036667273412678) (lf 95117487743109)) (node (lf 97318390276241) (lf 900814493675225132) (lf 97318390276241) (lf 97318390276241)) (node (lf 59928820162629) (lf 8265105220901695832128) (lf 59928820162629) (lf 59928820162629)) (node (lf 1049465172316979368) (lf 8707908119275567382548) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7822122132367603810436) (lf 774711505823563816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957911) (lf 9371720694350722990108) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229187940496) (lf 137999849668640) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13798732086116386390102) (lf 17181311008) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 88253503491431971867082756) (lf 13423370312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548349) (lf 105564391079976) (lf 1548349) (lf 1548349)) (node (lf 778267) (lf 1130538758749208632) (lf 778267) (lf 778267)) (node (lf 3547567) (lf 9002839860469435924516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 1099005864239333480) (lf 11074183301)) (node (lf 11068532865973856010252) (lf 98965710602256) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5839052807) (lf 7379517383576880857140) (lf 5839052807) (lf 5839052807)) (node (lf 7047258149) (lf 7674674273965792755724) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187975) (lf 878294295977984016) (lf 9076861048134287851600) (lf 1187975)) (node (lf 16308920467) (lf 900818891721736244) (lf 16308920467) (lf 16308920467)) (node (lf 114912724033677) (lf 9371954905720602493000) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307833036972) (lf 891809493309505558) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 100615582834823) (lf 783720904101576748) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558581) (lf 7896026204447548293148) (lf 35737953558581) (lf 35737953558581)) (node (lf 5704818709) (lf 138000521789476) (lf 5704818709) (lf 5704818709)) (node (lf 9372058511608756486326) (lf 1107993268392067104) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8412526040113556504708) (lf 1144030866671910996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 7084333445201925619756) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 1130537660177088582) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 8707908128071660404772) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13356032135) (lf 3342681) (lf 1153030368606601272) (lf 13356032135)) (node (lf 8707709976289488486564) (lf 112159850332176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028807) (lf 117659824472116) (lf 7047028807) (lf 7047028807)) (node (lf 15369543845) (lf 9076842996352382992396) (lf 15369543845) (lf 15369543845))) (node (node (lf 1543675923) (lf 107213659242536) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025331) (lf 1144019868669952064) (lf 134702591025331) (lf 134702591025331)) (node (lf 7449698375) (lf 1130494775330652172) (lf 7449698375) (lf 7449698375)) (node (lf 139654017663150) (lf 1153056754604359702) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 237595) (lf 900818892459933748) (lf 237595) (lf 237595)) (node (lf 106115288703129) (lf 9371864809538799108124) (lf 106115288703129) (lf 106115288703129)) (node (lf 1761367) (lf 1130517866820010022) (lf 1761367) (lf 1761367)) (node (lf 140753864818872) (lf 140753058463776) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 8486322024707362447522) (lf 783709907710230544) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11806208975238779568160) (lf 7896071249239915102252) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 794719) (lf 1130538761970434152) (lf 794719) (lf 794719)) (node (lf 3260711) (lf 7674674288259443916838) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3178809) (lf 9076861025044543668262) (lf 1106053)) (node (lf 128105521160359) (lf 85771570872336) (lf 128105521160359) (lf 128105521160359)) (node (lf 614467) (lf 98967723868206) (lf 614467) (lf 614467)) (node (lf 140752589668560) (lf 738667307118886924) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 42334217707533) (lf 3285391) (lf 8560226106682844512324) (lf 42334217707533)) (node (lf 11745452199) (lf 783718704340123688) (lf 11745452199) (lf 11745452199)) (node (lf 127556839325892) (lf 139650191573046) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577781959) (lf 792724803814735892) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136283283) (lf 864780749122306076) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930791) (lf 7527028272577902870556) (lf 34638441930791) (lf 34638441930791)) (node (lf 5436448785) (lf 1130533258775068692) (lf 5436448785) (lf 5436448785)) (node (lf 1675403390463279156) (lf 1098969576328445984) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 53330676293649) (lf 12886237248) (lf 53330676293649) (lf 53330676293649)) (node (lf 94905178124558540946620442) (lf 8264952085320225423400) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5839167561) (lf 138004682637422) (lf 5839167561) (lf 5839167561)) (node (lf 17249067201) (lf 891809494249029668) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 106501) (lf 3522881) (lf 1044943977013116998) (lf 106501)) (node (lf 11745452171) (lf 94567664025616) (lf 11745452171) (lf 11745452171)) (node (lf 117111478853765) (lf 7822338317239982850094) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 792724803277864972) (lf 1892547) (lf 1892547))) (node (node (lf 112711552868493) (lf 3187075) (lf 8781695123058330501190) (lf 112711552868493)) (node (lf 864788446912544936) (lf 1008900884732313644) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 100344827939109294114947140) (lf 9371954901322555981888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 96767089836054) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957885309060) (lf 878301994170105896) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802102669463) (lf 7822203199355556839452) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 101163324604448) (lf 14430150867) (lf 14430150867)) (node (lf 13798732086115580952630) (lf 1044936275599491104) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 99517413531813) (lf 963882476215304259) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074925) (lf 7896107275837910876200) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608356753915930) (lf 1130512371275055172) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3260681) (lf 8707745998485074772004) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3539277) (lf 1108015262517346412) (lf 1105927)) (node (lf 95119232770189) (lf 100065222246416) (lf 95119232770189) (lf 95119232770189)) (node (lf 127008023044231) (lf 7896071253637961613364) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 7305793435686459179020) (lf 7852564549) (lf 7852564549))) (node (node (lf 95667176423558) (lf 900827137522073616) (lf 1153055658985029712) (lf 95667176423558)) (node (lf 29140480991253) (lf 864791194214334518) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306960629957) (lf 9371900864724097204300) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960495) (lf 7305739397988488773654) (lf 7449960495) (lf 7449960495))) (node (node (lf 14429642899) (lf 963864889196724268) (lf 14429642899) (lf 14429642899)) (node (lf 1405154423445291048) (lf 7379562406379015110684) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 117112149942421) (lf 1130517866685792292) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001705) (lf 1062958370958917664) (lf 17249001705) (lf 17249001705))) (node (node (lf 88858040197222780681601030) (lf 14362894422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8523341871) (lf 7527082324569524437036) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 1130531063778312272) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 9076861023945032040484) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1188972292932157444) (lf 3490139) (lf 9076734934150581715000) (lf 1188972292932157444)) (node (lf 8707709976289488437388) (lf 117657408552976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 7527136373262611120182) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 9076861010750892507148) (lf 7986815079) (lf 7986815079))) (node (node (lf 14161191059) (lf 105564056256576) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 13423018056) (lf 103916265447589) (lf 103916265447589)) (node (lf 1504262754990161994) (lf 1130512367516958732) (lf 1504262754990161994) (lf 1504262754990161994)) (node (lf 7449976913) (lf 882795691481792544) (lf 7449976913) (lf 7449976913))) (node (node (lf 85835946946058649289785356) (lf 13087703092) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12416622745) (lf 117658213859356) (lf 12416622745) (lf 12416622745)) (node (lf 7986667543) (lf 1130537658029604902) (lf 7986667543) (lf 7986667543)) (node (lf 2056427) (lf 1108016358136594464) (lf 2056427) (lf 2056427))) (node (node (lf 1384489) (lf 900803498022076432) (lf 1384489) (lf 1384489)) (node (lf 1441187619047669792) (lf 7527172396562072010796) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1040479) (lf 1108015258624950299) (lf 1040479) (lf 1040479)) (node (lf 3391789) (lf 9002839861568947552294) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 891813893100847160) (lf 1597573)) (node (lf 128105521225897) (lf 6641584550441164013584) (lf 128105521225897) (lf 128105521225897)) (node (lf 1663171) (lf 8264961095818015064110) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 882782497342226444) (lf 827459) (lf 827459))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 1153049061109858372) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 918826693161484328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 630859) (lf 9371846814931498893376) (lf 630859) (lf 630859)) (node (lf 1908841) (lf 7674674278363839266836) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190661) (lf 963859940924637212) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 9371702679952213475356) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085556937) (lf 140747421474836) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662549) (lf 107763951239200) (lf 16443662549) (lf 16443662549))) (node (node (lf 319523) (lf 1144019866924638272) (lf 319523) (lf 319523)) (node (lf 2056381) (lf 7896026211044618059816) (lf 2056381) (lf 2056381)) (node (lf 189121772027976) (lf 17181311099) (lf 189121772027976) (lf 189121772027976)) (node (lf 3195139) (lf 1071953479344177188) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 140750777352262) (lf 2483134469)) (node (lf 24741897609229) (lf 7379481334988652527632) (lf 24741897609229) (lf 24741897609229)) (node (lf 125907840311429) (lf 7896161322331974303790) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925283) (lf 9076545758776975998988) (lf 1925283) (lf 1925283))) (node (node (lf 112711552966797) (lf 3383707) (lf 9003074066341757288518) (lf 112711552966797)) (node (lf 864788446778294416) (lf 864786796167823406) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 100344827939109294114897932) (lf 9371864833728054919240) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693613) (lf 140747554947094) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256777044238822162438) (lf 918826693899681832) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968320663) (lf 7084360458003596869660) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 138004279394336) (lf 14430134419) (lf 14430134419)) (node (lf 17114783975) (lf 1107986671322202144) (lf 17114783975) (lf 17114783975))) (node (node (lf 125906229469349) (lf 13691805772) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559213) (lf 7822338313941447966760) (lf 12953559213) (lf 12953559213)) (node (lf 2056413) (lf 1130534361507938372) (lf 2056413) (lf 2056413)) (node (lf 3375377) (lf 8707755005684329529380) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617434119) (lf 3490127) (lf 1108019660563857524) (lf 2617434119)) (node (lf 130304007577765) (lf 105562780467216) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486466154191170060422) (lf 7822320306140008218676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 8707754992490189996044) (lf 16443580645) (lf 16443580645))) (node (node (lf 5436088337) (lf 1008895936393117712) (lf 1153056760107286632) (lf 5436088337)) (node (lf 64325255864357) (lf 12215058486) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117504253868195217548) (lf 117661971955796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735147) (lf 1153029266813255702) (lf 8523735147) (lf 8523735147))) (node (node (lf 7896026202252887867526) (lf 13087637548) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 105563585773596) (lf 101717107974297) (lf 101717107974297)) (node (lf 134705007206549) (lf 1130537657895387172) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248985273) (lf 1044949469739221024) (lf 17248985273) (lf 17248985273))) (node (node (lf 96218610196615) (lf 15033983072) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114341567) (lf 7084369473998944649260) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 1130534362313244752) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 882802295128490022) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188989886728896518) (lf 3408225) (lf 9076861034940148318264) (lf 1188989886728896518)) (node (lf 11142328850567594852390) (lf 774704908015599644) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7047028805) (lf 9371810780636921724982) (lf 7047028805) (lf 7047028805)) (node (lf 7449927751) (lf 738671705165398036) (lf 7449927751) (lf 7449927751))) (node (node (lf 945853788350218387) (lf 112160387203139) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702591025301) (lf 13691453516) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448841) (lf 1130534357749841932) (lf 5436448841) (lf 5436448841)) (node (lf 202317522337872) (lf 1071946878649925664) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 103914386137229) (lf 900819985864613942) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416524441) (lf 6715389554328785485864) (lf 12416524441) (lf 12416524441)) (node (lf 118211661586583) (lf 101166881923128) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902398014) (lf 140753998102560) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825541159) (lf 10201726992) (lf 3825541159) (lf 3825541159)) (node (lf 106115557171377) (lf 7822338316140471222316) (lf 106115557171377) (lf 106115557171377)) (node (lf 17114587351) (lf 1130537662861443182) (lf 17114587351) (lf 17114587351)) (node (lf 3359023) (lf 1153029267886997542) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 8781587019075087368230) (lf 155653)) (node (lf 7046766629) (lf 6641530507245635469328) (lf 7046766629) (lf 7046766629)) (node (lf 9445602264933595545776) (lf 7896161321232462676012) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944728738600452128) (lf 140754334695542) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 13624254603) (lf 3195235) (lf 7674737355146901635140) (lf 13624254603)) (node (lf 11879702699) (lf 900805697582202908) (lf 11879702699) (lf 11879702699)) (node (lf 114912455614661) (lf 112162400469046) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 936830091722489876) (lf 16040927463) (lf 16040927463))) (node (node (lf 10182981046450943836164) (lf 123158389784672) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857885867424759972) (lf 1144031963297857622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436416017) (lf 1130493676355878932) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 828753594659684384) (lf 16443662515) (lf 16443662515))) (node (node (lf 990895282651824268) (lf 12215148598) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 516147) (lf 9371720700947792756776) (lf 516147) (lf 516147)) (node (lf 1108007568553951430) (lf 114361021456464) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304358887615) (lf 7674593222366639472676) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1204363) (lf 3522875) (lf 891820490170613828) (lf 1204363)) (node (lf 1044936280432255140) (lf 7822176171160722800656) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 97926090784102505085681668) (lf 7896071250339426730030) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 1107962482066194444) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093899) (lf 3309941) (lf 1153055658179723332) (lf 112710479093899)) (node (lf 97318524493969) (lf 1144006674530418728) (lf 97318524493969) (lf 97318524493969)) (node (lf 15772246155) (lf 7896161332227578953792) (lf 15772246155) (lf 15772246155)) (node (lf 15638241481) (lf 8560226080294565445652) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136348821) (lf 10940022812) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407757334) (lf 7822194192156302082076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912656949392) (lf 1130531059885998102) (lf 114912656949392) (lf 114912656949392)) (node (lf 1103514964915290292) (lf 130853695766560) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1351717) (lf 1008916278633300040) (lf 1351717) (lf 1351717)) (node (lf 2056371) (lf 7822284270745919422504) (lf 2056371) (lf 2056371)) (node (lf 1007709) (lf 1130533261190987832) (lf 1007709) (lf 1007709)) (node (lf 3449251) (lf 7674674287159932289060) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 140751448440912) (lf 10000375941)) (node (lf 11068316684945203691532) (lf 6715425569931664982032) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8412670172895966150788) (lf 123156980039726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 1062946278478807052) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980775231620) (lf 3539327) (lf 8707908152260916215888) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 11678187566) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871693) (lf 117661166649416) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307833233612) (lf 8560036930209727168534) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10268893319) (lf 11275624488) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651826838) (lf 9371756723147742019612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5704933397) (lf 138005219033120) (lf 5704933397) (lf 5704933397)) (node (lf 16577650871) (lf 1062957271447273504) (lf 16577650871) (lf 16577650871))) (node (node (lf 8412526040113757855906) (lf 14228414548) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 864795044384964764) (lf 123156577386536) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 2056403) (lf 1130531063107223622) (lf 2056403) (lf 2056403)) (node (lf 3195157) (lf 9002947946860493013028) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1630343) (lf 3211609) (lf 1153029269094957112) (lf 1630343)) (node (lf 130304812884133) (lf 9371846788543219826704) (lf 130304812884133) (lf 130304812884133)) (node (lf 4899528773) (lf 112162266251316) (lf 4899528773) (lf 4899528773)) (node (lf 15906676901) (lf 9002947933666353479692) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559501) (lf 89620667891740) (lf 1153055660998295662) (lf 114910844559501)) (node (lf 93091568025198314593337380) (lf 963875883574804544) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436432455) (lf 139652339056726) (lf 5436432455) (lf 5436432455)) (node (lf 139654017663206) (lf 1153049058022850582) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 101165338640532) (lf 11677491246) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639145) (lf 7896125283639350624284) (lf 12416639145) (lf 12416639145)) (node (lf 1098995421161226388) (lf 1130504672680280102) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140753999134904) (lf 140751447654432) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 100617059360903) (lf 702645114417414160) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325167) (lf 9371765739143089799212) (lf 17114325167) (lf 17114325167)) (node (lf 1008927826794610844) (lf 1130533264412213352) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3326245) (lf 1098975077242667046) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548871) (lf 3408183) (lf 9076843010646034153510) (lf 548871)) (node (lf 128104447402149) (lf 7526974222785304559632) (lf 128104447402149) (lf 128104447402149)) (node (lf 1153027620096901296) (lf 117659287601196) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 123709958095056) (lf 8559955859918876213260) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 15944059559941) (lf 3309929) (lf 9002902928456405270596) (lf 15944059559941)) (node (lf 12819243183) (lf 1008892088639291420) (lf 12819243183) (lf 12819243183)) (node (lf 1044949476249747652) (lf 117659958689846) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577847527) (lf 140747420729364) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108257235091) (lf 139648178307139) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 6420223628153316507676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436448841) (lf 1130512368053829652) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 1044926379994693664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 35736342732817) (lf 963875884313002048) (lf 35736342732817) (lf 35736342732817)) (node (lf 417835) (lf 7527082322370501181480) (lf 417835) (lf 417835)) (node (lf 1108007568553853078) (lf 138004548419692) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445881521099197104318) (lf 1153012775078117412) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1597587) (lf 3440961) (lf 1071964475265761348) (lf 1597587)) (node (lf 11745468587) (lf 6641602564839673528336) (lf 11745468587) (lf 11745468587)) (node (lf 125907840344261) (lf 7896107279136445759534) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 7674584201973245181964) (lf 1876131) (lf 1876131))) (node (node (lf 112709673787525) (lf 3309943) (lf 9076734941847163109446) (lf 112709673787525)) (node (lf 106114751766673) (lf 918828892184739884) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535388872717) (lf 117660629778496) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 9076861015148939018260) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957885309074) (lf 810740295393411107) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015777091751) (lf 6715398554930970476572) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 11812167712) (lf 1728595) (lf 1728595)) (node (lf 13798732086116386390070) (lf 882806686598234144) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 88255274378863047984037892) (lf 1144024264971190339) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575925) (lf 9371810772940340330536) (lf 4362575925) (lf 4362575925)) (node (lf 680011) (lf 140749836845083) (lf 680011) (lf 680011)) (node (lf 3178761) (lf 1153022670682914852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3375437) (lf 1108013063494090856) (lf 13221666949)) (node (lf 97318390292645) (lf 9371756716550672252944) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 8264961099116549947444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 8560117989505461846028) (lf 7852630117) (lf 7852630117))) (node (node (lf 1433745) (lf 864780748316999696) (lf 1153051260938453072) (lf 1433745)) (node (lf 8929043885775664726162) (lf 954862087250280500) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306960662733) (lf 139651399532616) (lf 130306960662733) (lf 130306960662733)) (node (lf 1067481769849749676) (lf 936845489583292438) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118207768879239) (lf 810742501865848876) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813353) (lf 8264961085922410414108) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852433429) (lf 1130504672546062372) (lf 7852433429) (lf 7852433429)) (node (lf 17249001717) (lf 140750642249760) (lf 17249001717) (lf 17249001717))) (node (node (lf 1368103) (lf 1008923975214694486) (lf 1368103) (lf 1368103)) (node (lf 8523358271) (lf 7822203208151649861676) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 1130538759688732742) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 9003056033251550101540) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2751602695) (lf 3359067) (lf 8560226100085774745656) (lf 2751602695)) (node (lf 8707655931444491223180) (lf 9371864802941729341456) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 598087) (lf 123157382692916) (lf 598087) (lf 598087)) (node (lf 9003074085041038983332) (lf 1153049057351761932) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 82814444134824463330082835) (lf 94568939978796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 954873082366558280) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920488879407054918) (lf 138000521592844) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139654017630382) (lf 747687700647411744) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 221203) (lf 963877534721294388) (lf 221203) (lf 221203)) (node (lf 12953526453) (lf 7896161312436369653788) (lf 12953526453) (lf 12953526453)) (node (lf 5839151175) (lf 1130531060959739942) (lf 5839151175) (lf 5839151175)) (node (lf 1040507) (lf 1071986461069115424) (lf 1040507) (lf 1040507))) (node (node (lf 8486285992611741450374) (lf 810731505474502672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187619047702584) (lf 8265006130714777223212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523620447) (lf 140754334580840) (lf 8523620447) (lf 8523620447)) (node (lf 3309863) (lf 8560118003799113007142) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3211577) (lf 1153051258119880742) (lf 1138821)) (node (lf 101716705222821) (lf 9371648630159615164432) (lf 101716705222821) (lf 101716705222821)) (node (lf 680003) (lf 7084369475098456277038) (lf 680003) (lf 680003)) (node (lf 140752589652176) (lf 747674506507845644) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 42334217805837) (lf 3375473) (lf 8707800059272789360708) (lf 42334217805837)) (node (lf 16040452267) (lf 819747501359153192) (lf 16040452267) (lf 16040452267)) (node (lf 127557309112518) (lf 7822320312737077985344) (lf 127557309112518) (lf 127557309112518)) (node (lf 16577781927) (lf 7231871355800711905300) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321931657349) (lf 900827138327379996) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772698647) (lf 7822176177757792567324) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223433) (lf 1130534358286712852) (lf 6510223433) (lf 6510223433)) (node (lf 1675403390463148084) (lf 1107976775717404704) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 1297071879269613584) (lf 12885450816) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 1564861) (lf 98967321215016) (lf 1564861) (lf 1564861)) (node (lf 6510272585) (lf 138005085290612) (lf 6510272585) (lf 6510272585)) (node (lf 141304358772929) (lf 936845490522816548) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 172037) (lf 3547567) (lf 1062958375522631750) (lf 172037)) (node (lf 15772016811) (lf 9371720687753653223440) (lf 15772016811) (lf 15772016811)) (node (lf 125907571875973) (lf 7896125293534955274286) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892515) (lf 6789149493632830849036) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049477) (lf 3219847) (lf 9076843028238220197958) (lf 95118293049477)) (node (lf 797232803100295312) (lf 11543969836) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100344237589254090412032012) (lf 139650862661696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 891795194289324054) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 864783498371137576) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 7895990175650529263644) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309199059) (lf 138001057775648) (lf 16309199059) (lf 16309199059)) (node (lf 17114783987) (lf 1062950674377408544) (lf 17114783987) (lf 17114783987))) (node (node (lf 95119098552453) (lf 963882483530252364) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094074909) (lf 8265042157312772997160) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 1130517868833275972) (lf 1827037) (lf 1827037)) (node (lf 3293449) (lf 1153029267752779812) (lf 3293449) (lf 3293449)))) (node (node (node (lf 188423) (lf 3359055) (lf 140753327489132) (lf 188423)) (node (lf 130303739125925) (lf 9371765723749927010320) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035945575462789314) (lf 8265006135112823734324) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 9076680866765797359628) (lf 7852564517) (lf 7852564517))) (node (node (lf 1187857) (lf 954842291477438480) (lf 8781713156148537688168) (lf 1187857)) (node (lf 64324987412517) (lf 900819991233364022) (lf 64324987412517) (lf 64324987412517)) (node (lf 121509793800333) (lf 117661435084876) (lf 121509793800333) (lf 121509793800333)) (node (lf 1040495) (lf 8781478923887937257494) (lf 1040495) (lf 1040495))) (node (node (lf 12282159239) (lf 963877534184423468) (lf 12282159239) (lf 12282159239)) (node (lf 1405158271937331240) (lf 7527136358968959959068) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 134704470319253) (lf 1130531060825522212) (lf 134704470319253) (lf 134704470319253)) (node (lf 17249001657) (lf 1071965570347876384) (lf 17249001657) (lf 17249001657))) (node (node (lf 88859811084653856798556166) (lf 1144031966183538774) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575607) (lf 7822230229749414133804) (lf 12953575607) (lf 12953575607)) (node (lf 6241820701) (lf 1130533262801600592) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 1153051257985663012) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188989885118201860) (lf 3539291) (lf 1153035866164822072) (lf 1188989885118201860)) (node (lf 1433647) (lf 123154966773776) (lf 1433647) (lf 1433647)) (node (lf 5436416069) (lf 7822284278442500816950) (lf 5436416069) (lf 5436416069)) (node (lf 7047274567) (lf 9076897039547911536652) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013723795) (lf 107215269855296) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 1144024266716463176) (lf 103916265447573) (lf 103916265447573)) (node (lf 1504262754990161990) (lf 1130517865075179532) (lf 1504262754990161990) (lf 1504262754990161990)) (node (lf 7449944145) (lf 891802890870751264) (lf 7449944145) (lf 7449944145))) (node (node (lf 85837127663781805736280084) (lf 864791194952532022) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115288604825) (lf 9371909845535072895004) (lf 106115288604825) (lf 106115288604825)) (node (lf 65426780905495) (lf 1130538757541249062) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 140753461166112) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174565) (lf 918817896531591184) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187618913452064) (lf 7822320301741961707564) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 15101321431) (lf 1108015258960576620) (lf 15101321431) (lf 15101321431)) (node (lf 3440941) (lf 1153022670817132582) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 936849889374634040) (lf 1138823)) (node (lf 828759099802173604) (lf 6715371526736136437776) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1728707) (lf 100067235512366) (lf 1728707) (lf 1728707)) (node (lf 827427) (lf 891789696731185164) (lf 827427) (lf 827427))) (node (node (lf 86321394720907) (lf 3506545) (lf 9003074065242245660740) (lf 86321394720907)) (node (lf 97318524526761) (lf 954855490180513832) (lf 97318524526761) (lf 97318524526761)) (node (lf 876619) (lf 7822338327135587500096) (lf 876619) (lf 876619)) (node (lf 7047028777) (lf 1153022669609173012) (lf 7047028777) (lf 7047028777))) (node (node (lf 117108257235077) (lf 963856087936163868) (lf 117108257235077) (lf 117108257235077)) (node (lf 93694038668630720082395158) (lf 6641602571436743295004) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912724066449) (lf 140754333892628) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662517) (lf 108863462883360) (lf 16443662517) (lf 16443662517))) (node (node (lf 1351843) (lf 918844280247222339) (lf 1351843) (lf 1351843)) (node (lf 1564851) (lf 8264961092519480180776) (lf 1564851) (lf 1564851)) (node (lf 189122443133000) (lf 17181925552) (lf 189122443133000) (lf 189122443133000)) (node (lf 3219847) (lf 1098975077108449316) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 1044949474571255888) (lf 4630618117)) (node (lf 59926403964965) (lf 7527055287578597376016) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172896167502018) (lf 116559910174766) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 828759097855115276) (lf 1990851) (lf 1990851))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 9076861042636729712710) (lf 6346382602072256233604)) (node (lf 1466419) (lf 900815593186852910) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 7896161336625625464904) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 792723704437309462) (lf 7315497005) (lf 7315497005))) (node (node (lf 1252047979033059334) (lf 918841537642201128) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 7010591510958326464662) (lf 7822230220953321111580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929188018558074372242) (lf 138004682096672) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783959) (lf 140749836845088) (lf 17114783959) (lf 17114783959))) (node (node (lf 99517413499013) (lf 1144026463994478659) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559197) (lf 112161460944936) (lf 12953559197) (lf 12953559197)) (node (lf 1827027) (lf 1130537660042870852) (lf 1827027) (lf 1827027)) (node (lf 3408145) (lf 1153030367264423972) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764917767) (lf 3539279) (lf 140753864360052) (lf 4764917767)) (node (lf 103915728511117) (lf 9371810759746200797200) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035945575395639430) (lf 7896107282434980642868) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 9002902897670079692812) (lf 15638241477) (lf 15638241477))) (node (node (lf 1225023081257508876) (lf 10939924496) (lf 9076870070726705397868) (lf 1225023081257508876)) (node (lf 64325255864341) (lf 1144014371111813174) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707800064226900869260) (lf 9371909876321398472788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324271) (lf 8707754997987748134934) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 101715094462613) (lf 1144008874291871788) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 9371810766343270563868) (lf 12416639157) (lf 12416639157)) (node (lf 134704470204565) (lf 1130538757407031332) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443580601) (lf 1062963868517138464) (lf 16443580601) (lf 16443580601))) (node (node (lf 127005338443943) (lf 1144037461594194016) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819292335) (lf 7822239236948668891180) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 1130537660848177232) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 936845490657034278) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188989886728896516) (lf 3473761) (lf 1153051259327840312) (lf 1188989886728896516)) (node (lf 1360147563759878182) (lf 783712107270357020) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 7047094345) (lf 7896107283534492270646) (lf 7047094345) (lf 7047094345)) (node (lf 7449927719) (lf 747678904554356756) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 112163273506892) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 1144026465739718732) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223437) (lf 1130537656284774412) (lf 6510223437) (lf 6510223437)) (node (lf 202317388120144) (lf 1098968476816801824) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 103364630315148) (lf 900827140072210486) (lf 103364630315148) (lf 103364630315148)) (node (lf 7084382990303170461848) (lf 7084324435803647606824) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 135804116164759) (lf 138001058758712) (lf 135804116164759) (lf 135804116164759)) (node (lf 14093884496544365527102) (lf 792724804888477732) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57728185999399) (lf 1143997877900525584) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197728441) (lf 7896125292435443646508) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827031) (lf 1130538762373087342) (lf 1827031) (lf 1827031)) (node (lf 3408175) (lf 8560181054193896308774) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 548869) (lf 3391797) (lf 1153035864956862502) (lf 548869)) (node (lf 7046897705) (lf 6715317483540607893520) (lf 7046897705) (lf 7046897705)) (node (lf 1153027620231151800) (lf 8265096202707324796972) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490641) (lf 6789068428839538032652) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1400971) (lf 3178857) (lf 8560181070686570725444) (lf 1400971)) (node (lf 105015240155303) (lf 918820096091717660) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147973) (lf 7896161326730020814902) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 1044916484389994516) (lf 16577798375) (lf 16577798375))) (node (node (lf 10182981059645083369476) (lf 1335448) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424759956) (lf 15033630816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794705) (lf 1130494775867523092) (lf 794705) (lf 794705)) (node (lf 16577880275) (lf 882796790993436704) (lf 16577880275) (lf 16577880275))) (node (node (lf 1564823) (lf 13087719478) (lf 1564823) (lf 1564823)) (node (lf 516139) (lf 7379481348182792060968) (lf 516139) (lf 516139)) (node (lf 999917328870719638) (lf 138002669371472) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445881521099734106334) (lf 8560036937906308562980) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335435) (lf 3350935) (lf 936856486444400708) (lf 1335435)) (node (lf 1400875) (lf 8264898028930557345808) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 8265006131814288850990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 140746883858444) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835723) (lf 3211639) (lf 1153056757691367492) (lf 112711552835723)) (node (lf 106114751783057) (lf 819749700382408748) (lf 106114751783057) (lf 106114751783057)) (node (lf 1053954476615417994) (lf 116561118134336) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638241449) (lf 9002947938064399990804) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136283269) (lf 10469531676) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730988573316399126) (lf 7895981168451274506268) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123159329734800) (lf 1130533258909286422) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023543) (lf 134152230699040) (lf 2023543) (lf 2023543))) (node (node (lf 29140078370853) (lf 13423108168) (lf 29140078370853) (lf 29140078370853)) (node (lf 2056363) (lf 7896071247040891846696) (lf 2056363) (lf 2056363)) (node (lf 761883) (lf 1130534360702631992) (lf 761883) (lf 761883)) (node (lf 3482023) (lf 8560118002699601379364) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 1062977067220303976) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 7084360451406527102992) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1630279) (lf 9371954891426951331886) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1107982274752593932) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980976582788) (lf 107212585435152) (lf 1153049061915164752) (lf 7527046286980976582788)) (node (lf 12282388627) (lf 1144009973065302062) (lf 12282388627) (lf 12282388627)) (node (lf 121510062301381) (lf 9371909869724328706120) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307833233580) (lf 1153012774138593302) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12282175639) (lf 13087604776) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 7084369465202851627036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820741) (lf 17181925408) (lf 6241820741) (lf 6241820741)) (node (lf 140204310421687) (lf 1071964470836232224) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412490009117514285188) (lf 14227767363) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 9371954888128416448552) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 1130533262130511942) (lf 2056395) (lf 2056395)) (node (lf 3277077) (lf 9076734923155465437220) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 7674737348549831868472) (lf 11208417415)) (node (lf 130303739076749) (lf 7822338300747308433424) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416071) (lf 9371864822732938641460) (lf 5436416071) (lf 5436416071)) (node (lf 16443547845) (lf 1153035863212032012) (lf 16443547845) (lf 16443547845))) (node (node (lf 114361021636748) (lf 107212853936156) (lf 1153056760912593012) (lf 114361021636748)) (node (lf 101716973740197) (lf 1008911879848591424) (lf 101716973740197) (lf 101716973740197)) (node (lf 6376005703) (lf 139653010145376) (lf 6376005703) (lf 6376005703)) (node (lf 1144045712696983726) (lf 9076861016248450646038) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12349284502) (lf 13087653934) (lf 12349284502) (lf 12349284502)) (node (lf 12416639129) (lf 8265060165114212745244) (lf 12416639129) (lf 12416639129)) (node (lf 9003002017000365523092) (lf 1130511269750145062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135256306679992) (lf 1071984262045827104) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 127005875364007) (lf 756688309945958416) (lf 127005875364007) (lf 127005875364007)) (node (lf 2089151) (lf 7527136367765052981292) (lf 2089151) (lf 2089151)) (node (lf 1826911) (lf 1130534363923857512) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 140749300875302) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 1153049059096592422) (lf 155659)) (node (lf 101716705222823) (lf 7822122127965194256400) (lf 101716705222823) (lf 101716705222823)) (node (lf 565315) (lf 123156845821996) (lf 565315) (lf 565315)) (node (lf 140752589668572) (lf 9076464693983683182604) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 24740957921293) (lf 3342697) (lf 9076689904751377694788) (lf 24740957921293)) (node (lf 131404458762415) (lf 10470227996) (lf 131404458762415) (lf 131404458762415)) (node (lf 114362699792580) (lf 123157516910646) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040911047) (lf 792723704303091732) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626131) (lf 756694358065217564) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 6715371533333206204444) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 1130517865612050452) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 1062940778772611104) (lf 2007157) (lf 2007157))) (node (node (lf 53328528777233) (lf 1008911880586788928) (lf 53328528777233) (lf 53328528777233)) (node (lf 352283) (lf 7822230227550390878248) (lf 352283) (lf 352283)) (node (lf 9076798001593970114710) (lf 130853695766555) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9408965512754617893054) (lf 828759099465728036) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 140750643134532) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 7084324422609508073488) (lf 11611234443) (lf 11611234443)) (node (lf 112713432342661) (lf 109962840309806) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 8707601870102859120652) (lf 1925351) (lf 1925351))) (node (node (lf 95118293082253) (lf 3342711) (lf 1153035867104346182) (lf 95118293082253)) (node (lf 106114751733905) (lf 954857689203769388) (lf 106114751733905) (lf 106114751733905)) (node (lf 59928820162573) (lf 9371909865326282195008) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 738672804677025814) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230218758660702340) (lf 810740302842593320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 7084333436405832597532) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 16845766688) (lf 5839167571) (lf 5839167571)) (node (lf 13798732086116386258998) (lf 891813885987192864) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 88255274414891845003001860) (lf 1144024269602144328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575917) (lf 7527172394363048755240) (lf 4362575917) (lf 4362575917)) (node (lf 1007691) (lf 140749837393976) (lf 1007691) (lf 1007691)) (node (lf 3211529) (lf 7305793448880598712356) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 140753059053672) (lf 13221798021)) (node (lf 97318390292621) (lf 7084369458605781860368) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023060679) (lf 100067638165556) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 8707691942095406694412) (lf 7315693637) (lf 7315693637))) (node (node (lf 1433739) (lf 864770297789153296) (lf 9076870055333542608976) (lf 1433739)) (node (lf 1482805) (lf 1008905282778824756) (lf 1482805) (lf 1482805)) (node (lf 121510062301325) (lf 7896161338824648720460) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307430383788) (lf 1107982275423682582) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 118209782161559) (lf 819749701120606252) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558569) (lf 100066027552796) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327135043605) (lf 1130511269615927332) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896681) (lf 936857579513495584) (lf 16577896681) (lf 16577896681))) (node (node (lf 30239724216359) (lf 14362632278) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309039) (lf 95669054717996) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 140750776918086) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 9076843009546522525732) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4899086343) (lf 3391835) (lf 8707800052675719594040) (lf 4899086343)) (node (lf 8707709976289488486540) (lf 116557896908816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047028807) (lf 9371954894725486215220) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 8781713105571002810380) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 98966986489908) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 963880281621315656) (lf 134702322573477) (lf 134702322573477)) (node (lf 1504253957957566534) (lf 1130504670935449612) (lf 1504253957957566534) (lf 1504253957957566534)) (node (lf 1144045712696983726) (lf 96768029392928) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1286173) (lf 1008905283517022260) (lf 1286173) (lf 1286173)) (node (lf 101716973658265) (lf 116558702215196) (lf 101716973658265) (lf 101716973658265)) (node (lf 7986667591) (lf 1130533259983028262) (lf 7986667591) (lf 7986667591)) (node (lf 2089211) (lf 1108015258624950304) (lf 2089211) (lf 2089211))) (node (node (lf 8486322021408760414342) (lf 819738704729260048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11806208975238779568160) (lf 105564659515436) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 778327) (lf 1130534364192292972) (lf 778327) (lf 778327)) (node (lf 3326247) (lf 8707691956389057855526) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 1153052357631524902) (lf 1204357)) (node (lf 128104984289445) (lf 6346436645261274316816) (lf 128104984289445) (lf 128104984289445)) (node (lf 1614019) (lf 7822239238048180518958) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 96766418747404) (lf 843877) (lf 843877))) (node (node (lf 80999653353768227677749252) (lf 3408241) (lf 1153035866970128452) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 864783497632940072) (lf 16040452263) (lf 16040452263)) (node (lf 127557309112516) (lf 7896107289032050409536) (lf 127557309112516) (lf 127557309112516)) (node (lf 15503777959) (lf 9002758786880050085908) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339658901) (lf 918820090991370268) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508519) (lf 8264898035527627112476) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436416017) (lf 1130537656821645332) (lf 5436416017) (lf 5436416017)) (node (lf 13724904574675183108148) (lf 140748628738080) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1297089471455658000) (lf 13087801408) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1548467) (lf 7379517376979811090472) (lf 1548467) (lf 1548467)) (node (lf 6510256201) (lf 138005219508342) (lf 6510256201) (lf 6510256201)) (node (lf 17248821441) (lf 1044931881579905060) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 303109) (lf 3178821) (lf 1071965574777389126) (lf 303109)) (node (lf 8633859947400709554314) (lf 6641611572038928285712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377247941) (lf 112161863598126) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 7305658327697637818380) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093893) (lf 3416479) (lf 1153049061244076102) (lf 112710479093893)) (node (lf 864788446912544912) (lf 1144008873553674284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100344827885064449117683724) (lf 7822338331533634011208) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023324234301610) (lf 936831191234117654) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1252030384766599174) (lf 900812295390167080) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 135801968418967) (lf 95667980976156) (lf 135801968418967) (lf 135801968418967)) (node (lf 14295916691) (lf 138001997414432) (lf 14295916691) (lf 14295916691)) (node (lf 16577880279) (lf 1071957873766367264) (lf 16577880279) (lf 16577880279))) (node (node (lf 125905692598437) (lf 13691543628) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094009373) (lf 109962437656616) (lf 4094009373) (lf 4094009373)) (node (lf 1810643) (lf 1130531062973005892) (lf 1810643) (lf 1810643)) (node (lf 3326217) (lf 7674737337554715590692) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3408207) (lf 1108016362028974190) (lf 319495)) (node (lf 103915728511141) (lf 7379562399781945344016) (lf 103915728511141) (lf 103915728511141)) (node (lf 963880284776317062) (lf 105565196386356) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 1153029266142167052) (lf 6778560549) (lf 6778560549))) (node (node (lf 2214731789) (lf 954870333050617872) (lf 9003074085033454960744) (lf 2214731789)) (node (lf 33538930286629) (lf 954863186761908278) (lf 33538930286629) (lf 33538930286629)) (node (lf 130305886822541) (lf 123158993305676) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 1153022669743390742) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429642887) (lf 11544059948) (lf 14429642887) (lf 14429642887)) (node (lf 1405158271937314856) (lf 7822284264148849655836) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 134705007206597) (lf 1130533259848810532) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577798329) (lf 1107994367903711264) (lf 16577798329) (lf 16577798329))) (node (node (lf 88859811120682653817520134) (lf 15033720928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575599) (lf 98967589650476) (lf 12953575599) (lf 12953575599)) (node (lf 6241755165) (lf 1071971067906097179) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 1153052357497307172) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205152083120275460) (lf 3318163) (lf 8707908139066776682552) (lf 9740205152083120275460)) (node (lf 61026049810471) (lf 139647641436176) (lf 61026049810471) (lf 61026049810471)) (node (lf 7047028805) (lf 8265006136212335362102) (lf 7047028805) (lf 7047028805)) (node (lf 7047274535) (lf 1153055654421626892) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161207443) (lf 109961363914819) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 954875281389813836) (lf 101716973625493) (lf 101716973625493)) (node (lf 1504262754990112838) (lf 1130531059214909452) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 7315726417) (lf 936838887815544864) (lf 7315726417) (lf 7315726417))) (node (node (lf 85837127663781805736280076) (lf 864791188510081078) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953526441) (lf 123155772080156) (lf 12953526441) (lf 12953526441)) (node (lf 103367511432038389123694614) (lf 140754334040102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529118) (lf 1108019656671526944) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2751782949) (lf 954846693550620688) (lf 2751782949) (lf 2751782949)) (node (lf 106115691389105) (lf 109962706092076) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114603743) (lf 1130538762238869612) (lf 17114603743) (lf 17114603743)) (node (lf 3457325) (lf 7305793449980110340134) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1044936280431722552) (lf 1204359)) (node (lf 1044931881915957412) (lf 7084306408210998558736) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1613893) (lf 9371765740242601426990) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 936825693675978764) (lf 942183) (lf 942183))) (node (node (lf 95117487743115) (lf 3539313) (lf 9076861041537218084932) (lf 95117487743115)) (node (lf 106114751783085) (lf 963862689435271208) (lf 106114751783085) (lf 106114751783085)) (node (lf 614411) (lf 7896125303430559924288) (lf 614411) (lf 614411)) (node (lf 13282128667113555558440) (lf 7674737328758622568468) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136316053) (lf 963877533110681628) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855654) (lf 6715389547731715719196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085556881) (lf 1130493676490096662) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443547861) (lf 114361021104160) (lf 16443547861) (lf 16443547861))) (node (node (lf 1368227) (lf 954873077803057219) (lf 1368227) (lf 1368227)) (node (lf 1564843) (lf 100066832859176) (lf 1564843) (lf 1564843)) (node (lf 189122443116616) (lf 1130511270958104632) (lf 189122443116616) (lf 189122443116616)) (node (lf 3285391) (lf 1107982276363206692) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 1062963873080770640) (lf 2483200005)) (node (lf 59926403964941) (lf 7822203192758487072784) (lf 59926403964941) (lf 59926403964941)) (node (lf 7822338331541218279556) (lf 9371900848231422787630) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 891809492638416908) (lf 1990819) (lf 1990819))) (node (node (lf 7526974222789667537028) (lf 3441023) (lf 1153051260267364422) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 918829991696367662) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082829) (lf 116561655005256) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429720636300764741676) (lf 7674584207470803320854) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268893331) (lf 954870334661230632) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925158) (lf 7896017197248293535772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 138005084799008) (lf 1744981) (lf 1744981)) (node (lf 17114783927) (lf 891820483057057824) (lf 17114783927) (lf 17114783927))) (node (node (lf 125906229502117) (lf 1144026468625399884) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 116559507521576) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 1130538759554515012) (lf 1827019) (lf 1827019)) (node (lf 3457297) (lf 8560226089090658467876) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 140753998577782) (lf 4765048839)) (node (lf 130304812916909) (lf 7527172381168909221904) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646665) (lf 8265042163909842763828) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1153030365653811212) (lf 15638241445) (lf 15638241445))) (node (node (lf 11879456909) (lf 9664225296) (lf 1153052362329145452) (lf 11879456909)) (node (lf 64325524299813) (lf 900825488791502912) (lf 64325524299813) (lf 64325524299813)) (node (lf 8707854109071898132620) (lf 123159530176596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 1153030366324899862) (lf 8523735087) (lf 8523735087))) (node (node (lf 101165338640532) (lf 864786796906020910) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288719513) (lf 109961632350236) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098999269653364932) (lf 140754334023716) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248886969) (lf 1071971067906097184) (lf 17248886969) (lf 17248886969))) (node (node (lf 100616656707719) (lf 17046986878) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564855) (lf 7896026213243641315372) (lf 1564855) (lf 1564855)) (node (lf 14832804045) (lf 1130538760359821392) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 1044931881714122790) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3490145) (lf 9076870042139403075640) (lf 1138699)) (node (lf 1360147564766552106) (lf 810733705034629148) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 663625) (lf 8265042165009354391606) (lf 663625) (lf 663625)) (node (lf 7986798663) (lf 96766955618324) (lf 7986798663) (lf 7986798663))) (node (node (lf 46731190509587) (lf 116559172534356) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702859460773) (lf 1008922874964869204) (lf 134702859460773) (lf 134702859460773)) (node (lf 663629) (lf 1130538755796418572) (lf 663629) (lf 663629)) (node (lf 7986913395) (lf 1107975676205760544) (lf 7986913395) (lf 7986913395))) (node (node (lf 120956816359564) (lf 918841538581725238) (lf 120956816359564) (lf 120956816359564)) (node (lf 516157) (lf 7527046293573482151976) (lf 516157) (lf 516157)) (node (lf 135804653068487) (lf 107763951689796) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457101795695841518534718) (lf 6789149506826970382372) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7046766631) (lf 6198808649475800924176) (lf 7046766631) (lf 7046766631)) (node (lf 141300197728433) (lf 8265060173910305767468) (lf 141300197728433) (lf 141300197728433)) (node (lf 2089183) (lf 140754334629998) (lf 2089183) (lf 2089183)) (node (lf 3440943) (lf 8707755006783841157158) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155655) (lf 3424565) (lf 8707908129171172032550) (lf 155655)) (node (lf 97318121824421) (lf 7084252365015470014480) (lf 97318121824421) (lf 97318121824421)) (node (lf 1153027620231151792) (lf 116559775957036) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345474257) (lf 7305577262904345001996) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1663115) (lf 3211625) (lf 8707755023276515573828) (lf 1663115)) (node (lf 11879702695) (lf 954848893110747164) (lf 11879702695) (lf 11879702695)) (node (lf 128107132035271) (lf 116560447045686) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 1098959680723746836) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321931657363) (lf 1245251) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 17046896766) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223377) (lf 138000521658388) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 891803990382395424) (lf 16577880243) (lf 16577880243))) (node (node (lf 1826967) (lf 900827140743299136) (lf 1826967) (lf 1826967)) (node (lf 516123) (lf 8264925063722461151272) (lf 516123) (lf 516123)) (node (lf 1108007568553951382) (lf 138004279984232) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445881521099734106302) (lf 8707610890496253411364) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597579) (lf 3375425) (lf 1044942877501489220) (lf 1597579)) (node (lf 3154485291) (lf 92368640737296) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115941660810297348) (lf 105564793733166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 792723703766220812) (lf 1990885) (lf 1990885))) (node (node (lf 86321394720901) (lf 3252619) (lf 8560226107782356140102) (lf 86321394720901)) (node (lf 106114751766697) (lf 864785696656195628) (lf 106114751766697) (lf 106114751766697)) (node (lf 1679437) (lf 9371900858127027437632) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 1153035863748902932) (lf 15638012073) (lf 15638012073))) (node (node (lf 6641530511650192507012) (lf 13087506460) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957927) (lf 94568469331996) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159329702032) (lf 140754333909014) (lf 123159329702032) (lf 123159329702032)) (node (lf 69826975031351) (lf 135251742343200) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29139809902597) (lf 13422362691) (lf 29139809902597) (lf 29139809902597)) (node (lf 1126004373065187498) (lf 8265006128515753967656) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778315) (lf 1130537659237564472) (lf 778315) (lf 778315)) (node (lf 3514795) (lf 8707691955289546227748) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 1071984266475061352) (lf 13221601413)) (node (lf 11068532865973856059404) (lf 7822230214356251344912) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5839069255) (lf 139649654702126) (lf 5839069255) (lf 5839069255)) (node (lf 7047258181) (lf 140749300662284) (lf 7047258181) (lf 7047258181))) (node (node (lf 1187979) (lf 756694357259911184) (lf 8781713142954398154832) (lf 1187979)) (node (lf 16308953267) (lf 864790094702706740) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323589) (lf 123158724870216) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 828759098526203926) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14429659287) (lf 1144021519011135528) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 7822239228152575868956) (lf 1515577) (lf 1515577)) (node (lf 7852433477) (lf 1130494776941264932) (lf 7852433477) (lf 7852433477)) (node (lf 140204310192311) (lf 1098986069003108384) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8412526037914533249156) (lf 14228676692) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592311) (lf 139649252048936) (lf 4362592311) (lf 4362592311)) (node (lf 1126021967398977738) (lf 1130534361642156102) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3162391) (lf 1153035864822644772) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355901063) (lf 3293529) (lf 8707755016679445807160) (lf 13355901063)) (node (lf 6936768500368374268044) (lf 8265060158517142978576) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416071) (lf 116560312827956) (lf 5436416071) (lf 5436416071)) (node (lf 16443547813) (lf 8707908114877520871436) (lf 16443547813) (lf 16443547813))) (node (node (lf 1204243) (lf 92369916723240) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 12886147136) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449747527) (lf 1130484879725854732) (lf 7449747527) (lf 7449747527)) (node (lf 131407344877742) (lf 1153055655092715542) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12349284500) (lf 864790095440904244) (lf 12349284500) (lf 12349284500)) (node (lf 106115288703145) (lf 112160655638556) (lf 106115288703145) (lf 106115288703145)) (node (lf 1098999269653250196) (lf 1130512369261789222) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140753999036600) (lf 1108013059601661984) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 6715398561535624495238) (lf 774702708455473168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581121) (lf 7822284272944942678060) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 1130537662458789992) (lf 6510338135) (lf 6510338135)) (node (lf 3211559) (lf 7231952430489609371686) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 8781713119864653971494) (lf 77978150488493595035746308)) (node (lf 128104984289447) (lf 8264843985735028801552) (lf 128104984289447) (lf 128104984289447)) (node (lf 581699) (lf 139649520484396) (lf 581699) (lf 581699)) (node (lf 1153045214564942032) (lf 1153003977374351372) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42333143965709) (lf 3244397) (lf 1153030369411907652) (lf 42333143965709)) (node (lf 16040468655) (lf 1144000077460652060) (lf 16040468655) (lf 16040468655)) (node (lf 1044949476249747652) (lf 9371954895824997842998) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911015) (lf 7674584206371291693076) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670547) (lf 810737553593761820) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796967) (lf 7084306414808068325404) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395921) (lf 1130531059751780372) (lf 53331750395921) (lf 53331750395921)) (node (lf 1675403390463279188) (lf 1071947978161569824) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 53330676293661) (lf 1008913531800387648) (lf 53330676293661) (lf 53330676293661)) (node (lf 1007659) (lf 7896017203845363302440) (lf 1007659) (lf 1007659)) (node (lf 6510272597) (lf 130853695873134) (lf 6510272597) (lf 6510272597)) (node (lf 17249067233) (lf 882802294994272292) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1089541) (lf 3506497) (lf 936857585956028486) (lf 1089541)) (node (lf 15772000427) (lf 7822194185559232315408) (lf 15772000427) (lf 15772000427)) (node (lf 125908377215173) (lf 9371846805035894243374) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 1153011673955860492) (lf 1990887) (lf 1990887))) (node (node (lf 112710479126669) (lf 3449251) (lf 8707908146763358076998) (lf 112710479126669)) (node (lf 7084346957107568115856) (lf 963864888458526764) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 59928551661581) (lf 123158187999296) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 747680004065984534) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957683957892) (lf 819747502097350696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 7527055294175667142684) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704933395) (lf 101158828113947) (lf 5704933395) (lf 5704933395)) (node (lf 13798700558169410289718) (lf 936849882931986464) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 88255274414894044026257412) (lf 954875276826345539) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575901) (lf 7822320299542938452008) (lf 4362575901) (lf 4362575901)) (node (lf 614427) (lf 140754334187576) (lf 614427) (lf 614427)) (node (lf 3227913) (lf 7674728330355460833316) (lf 3227913) (lf 3227913)))) (node (node (node (lf 882795696851353733) (lf 3457357) (lf 1071986465498316908) (lf 882795696851353733)) (node (lf 130304007577771) (lf 7822239221555506102288) (lf 130304007577771) (lf 130304007577771)) (node (lf 118210990497927) (lf 7527136372163099492404) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693605) (lf 1153022669072302092) (lf 7315693605) (lf 7315693605))) (node (node (lf 1433735) (lf 900799095143686160) (lf 1153052360450097232) (lf 1433735)) (node (lf 31339638579237) (lf 12080840756) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323533) (lf 116561923440716) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 140749300744214) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 864785697394393132) (lf 12282159251) (lf 12282159251)) (node (lf 35737953542185) (lf 9371765730346996776988) (lf 35737953542185) (lf 35737953542185)) (node (lf 134704470319301) (lf 1130512369127571492) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896633) (lf 1044943972181000224) (lf 16577896633) (lf 16577896633))) (node (node (lf 30239724199943) (lf 14362001475) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523341879) (lf 7084360466799689891884) (lf 8523341879) (lf 8523341879)) (node (lf 6510321693) (lf 140754334302278) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 1153049058962374692) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4899282961) (lf 3473755) (lf 8781587028970692018232) (lf 4899282961)) (node (lf 8707709974640019669132) (lf 9371900831738748370960) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416069) (lf 139650057355316) (lf 5436416069) (lf 5436416069)) (node (lf 7449944167) (lf 9003074034455920082956) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013707411) (lf 100066498117686) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 1008916277895102536) (lf 134702322573461) (lf 134702322573461)) (node (lf 1504262754050588742) (lf 1130511268005314572) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7449976937) (lf 828752495148040224) (lf 7449976937) (lf 7449976937))) (node (node (lf 18143888187405) (lf 12080930868) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622761) (lf 9371900838335818137628) (lf 12416622761) (lf 12416622761)) (node (lf 5839052823) (lf 1130534359494672422) (lf 5839052823) (lf 5839052823)) (node (lf 2056435) (lf 140753326932000) (lf 2056435) (lf 2056435))) (node (node (lf 8486322024707295297670) (lf 864774701003046928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187619047702560) (lf 9371810775139363586092) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 8523604055) (lf 1130537662727225452) (lf 8523604055) (lf 8523604055)) (node (lf 3375405) (lf 8781478932684030279718) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 882806693846089784) (lf 1335429)) (node (lf 128105521160357) (lf 6420223621556246741008) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630403) (lf 7896026214343152943150) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 828739301008474124) (lf 942181) (lf 942181))) (node (node (lf 81000833945388945089052676) (lf 3457393) (lf 8707908145663846449220) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 900812294651969576) (lf 16040583343) (lf 16040583343)) (node (lf 1663051) (lf 109964048269376) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 140749300727828) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108525703317) (lf 954848888547205148) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508503) (lf 92369446043676) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223377) (lf 1130538756333289492) (lf 6510223377) (lf 6510223377)) (node (lf 1675403389523623988) (lf 101166881374240) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 303139) (lf 1144019869408149568) (lf 303139) (lf 303139)) (node (lf 1548459) (lf 7527091329569755938856) (lf 1548459) (lf 1548459)) (node (lf 189122443133012) (lf 17181311003) (lf 189122443133012) (lf 189122443133012)) (node (lf 141304291655872) (lf 1062946280089419812) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 565253) (lf 3195205) (lf 1107994371796418630) (lf 565253)) (node (lf 1417261) (lf 7084333429808762830864) (lf 1417261) (lf 1417261)) (node (lf 117111747289221) (lf 9371864819434403758126) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 8560036924712169029644) (lf 1925315) (lf 1925315))) (node (node (lf 112711552835717) (lf 3359103) (lf 8781713137456840015942) (lf 112711552835717)) (node (lf 864788446912512144) (lf 819750799894036526) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 100344827939109294114947084) (lf 112163608428616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1107967979624333334) (lf 1941613) (lf 1941613))) (node (node (lf 1252047976952643590) (lf 900812289283219496) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 105015642742935) (lf 9371729701549977747484) (lf 105015642742935) (lf 105015642742935)) (node (lf 16309215443) (lf 138002668584992) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 1098979471933243424) (lf 16577880247) (lf 16577880247))) (node (node (lf 99517145063557) (lf 13690830915) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559221) (lf 9371846801737359360040) (lf 12953559221) (lf 12953559221)) (node (lf 1810635) (lf 1130533261996294212) (lf 1810635) (lf 1810635)) (node (lf 3195149) (lf 8560181053094384680996) (lf 3195149) (lf 3195149)))) (node (node (node (lf 581639) (lf 3457359) (lf 140753461706862) (lf 581639)) (node (lf 97318390243469) (lf 7527136352371890192400) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035937878814244998) (lf 9371810779537410097204) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 8560181039900245147660) (lf 15906709733) (lf 15906709733))) (node (node (lf 5435957261) (lf 963877532305375248) (lf 9076861061328427384936) (lf 5435957261)) (node (lf 31339638464533) (lf 1008906382290452534) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132676) (lf 139651667968076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909359) (lf 8707745990788493377558) (lf 909359) (lf 909359))) (node (node (lf 14429905047) (lf 11543273516) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719541) (lf 7896071240443822080028) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510330671253) (lf 1130534359360454692) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248985321) (lf 140750776483872) (lf 17248985321) (lf 17248985321))) (node (node (lf 100617059377319) (lf 15033172035) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581247) (lf 9371756731943835041836) (lf 1581247) (lf 1581247)) (node (lf 15101305045) (lf 1071971068778758224) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 828759099599945766) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1188989886728814596) (lf 3375457) (lf 1153049060304551992) (lf 1188989886728814596)) (node (lf 1360121175480811558) (lf 756690509506084892) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 598085) (lf 105565330604086) (lf 598085) (lf 598085)) (node (lf 7986864231) (lf 1153056753933271052) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161436819) (lf 112161126023244) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025317) (lf 963882480644571212) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712209) (lf 1130533258238197772) (lf 1712209) (lf 1712209)) (node (lf 202317522370640) (lf 1044925280483049504) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 85837127663780156267462668) (lf 900819991971561526) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526425) (lf 139648446742556) (lf 12953526425) (lf 12953526425)) (node (lf 135804116164807) (lf 101166881374235) (lf 135804116164807) (lf 135804116164807)) (node (lf 14093884496544902529086) (lf 140753863868448) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 57727112241189) (lf 1008889889079164944) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197744817) (lf 9371846803936382615596) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843423) (lf 140754334613612) (lf 1843423) (lf 1843423)) (node (lf 3522861) (lf 8707745999584586399782) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 1062950678941237304) (lf 1335431)) (node (lf 1044936279962468516) (lf 7379454313390888255504) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 46734412161093) (lf 7527136368864564609070) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 1062926485121400844) (lf 942187) (lf 942187))) (node (node (lf 112709673787531) (lf 3195253) (lf 1153051260133146692) (lf 112709673787531)) (node (lf 97318524526737) (lf 1008898685709058088) (lf 97318524526737) (lf 97318524526737)) (node (lf 15772262603) (lf 112163071557696) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 8707754996888236507156) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339626117) (lf 1008895937198424092) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 7084324429206577840156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085524113) (lf 138000521674774) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443547829) (lf 127555160834080) (lf 16443547829) (lf 16443547829))) (node (node (lf 1400995) (lf 954873085252239432) (lf 1400995) (lf 1400995)) (node (lf 2056383) (lf 7379562412976084877352) (lf 2056383) (lf 2056383)) (node (lf 778333) (lf 1130512370469748792) (lf 778333) (lf 778333)) (node (lf 3318163) (lf 140749300858916) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 1071971072335528016) (lf 4630683653)) (node (lf 33538124849165) (lf 95667175669776) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412634141899923931268) (lf 117659421818926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 936845488912203788) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 1153055658313941062) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 963865987970154542) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871749) (lf 9371900862525073948744) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 8560027923010472411158) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615582834835) (lf 963877533915988008) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 8264952078723155656732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5704933445) (lf 135247849324571) (lf 5704933445) (lf 5704933445)) (node (lf 16577781975) (lf 936856480001851424) (lf 16577781975) (lf 16577781975))) (node (node (lf 125905692565637) (lf 963886874261880899) (lf 125905692565637) (lf 125905692565637)) (node (lf 12685058205) (lf 9371900844932887904296) (lf 12685058205) (lf 12685058205)) (node (lf 2056415) (lf 140754334285892) (lf 2056415) (lf 2056415)) (node (lf 3490067) (lf 8707800041680603316260) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1237127) (lf 3424599) (lf 7305793459875714990136) (lf 1237127)) (node (lf 130304007577741) (lf 8265042144118633463824) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899528773) (lf 109963242962996) (lf 4899528773) (lf 4899528773)) (node (lf 16443613413) (lf 8707800028486463782924) (lf 16443613413) (lf 16443613413))) (node (node (lf 14026940557) (lf 13087408144) (lf 9076897092324469669996) (lf 14026940557)) (node (lf 64324987297813) (lf 918839887301017664) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854107422429315212) (lf 139652204838996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485231) (lf 1153035863883120662) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268885140) (lf 918841538044854318) (lf 10268885140) (lf 10268885140)) (node (lf 12953526455) (lf 9371846795140289593372) (lf 12953526455) (lf 12953526455)) (node (lf 990909030104334484) (lf 96768164323366) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753999134952) (lf 1098992666072973344) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 127005875314855) (lf 17046683715) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325175) (lf 8264961094718503436332) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 140751447654427) (lf 14832803997) (lf 14832803997)) (node (lf 3260709) (lf 1062946280223637542) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1155211) (lf 3514795) (lf 1153052358839484472) (lf 1155211)) (node (lf 1360147564766552102) (lf 819740904289386524) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 7047094345) (lf 109963377180726) (lf 7047094345) (lf 7047094345)) (node (lf 7986798631) (lf 828743699054985236) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801187861) (lf 116558433779779) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 14228324436) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448785) (lf 140746884603916) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 140748494503968) (lf 16577896691) (lf 16577896691))) (node (node (lf 120958896808084) (lf 963877534855512118) (lf 120958896808084) (lf 120958896808084)) (node (lf 499763) (lf 7822194198753371848744) (lf 499763) (lf 499763)) (node (lf 122609976533143) (lf 138001864065092) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358953199) (lf 7231871364596804927524) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3825541157) (lf 6346382602065745772560) (lf 3825541157) (lf 3825541157)) (node (lf 141300197695665) (lf 112161729380396) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 1130538762775740532) (lf 1843297) (lf 1843297)) (node (lf 3457327) (lf 1153030367398641702) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p40481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40c0f581ef1e5a081c19c8ef31eaa1924338855480170354029805500a2105c0058eaf1d620a1c34a845b22f617ec1ee818882070674081400b882e035406b805500a2002c5698f1d1e123c3434a87a122f52b4e00580d500d601b402a805115a63c348c18f0f0d1a457c8d184831e093c36143828f1e1d2b4e7808f23102b0a54786400b9a52035406b806b00da034c02a8051001200040058f1d1e120a1c0ce8695239645ec0f58f59065a081c3378f2f1dea1e7632485558d3a221c444879b0f3a1f6c40a81ab06a608dc1f382b48017035402a80510016155456982871e192b4e8d48f0a8aab002c20b8d2901aa01ac036805500a215548c1915f1e0a120c22a8157028e2b4a8c1c0511e1b45ec34a84170f43055c22d455580160354035806d01a601541438f0c8207083419681ec8017105c06a806b00da015402b80511e021a548d4845b23463c7c2b484830cde3c643d0800b02063bb429e85471cfa3c94076804905fe04b48e0814d2305153e2a785550b8d473634481eca3970674344820f03d5472629e8440a2cb1cbc30b869c8017002c0009164a38f1c843b251c5809604b28e1c04b0ab604b28dcd1af102521963ce88650b3146ae11b82b4a33303b40ac5191875a43da8b0c76d0f193d4644888149a530354029805500a20c347a88d291d5e3ac4143917a9ea30c3406a80d700d601b402a805700a200240008f4d1e363c1c143819d03de079c311862d0cda1a3c34482071ea63d3c77986490f421a748c888870f361f6c0d58237048246e47a84d2981aa035c035806d01a60154028841723863c247808d2922c203440c38013010e457c7828483234611543118579087e13142e3515f80a246a4785841701a6457c787868d08b616048d586711e2545868e1805501aa014406b8f0923523c2c780806b00da034c1478f0f1e1b457c8cc848322c21bbc786515f80a246a4785866f082e034c8d5845b0c4618b43488f1322be129c25787a11e1a3bac363c2590d8d46ae02891a91e16191c2b4858123563c4a8e1c30d01aa035c028917b23860a1c78e51c380a20c348bd869501aa01548e191990906468a8e1c30d00a245ec14391c18d2a105c06a806b00da034c02882952352116c7918f1f0ad21604323866f1e4e46ae8af84a723561a728dfc4150336013401651bd8a62171a8ddc2ed05fa0e9a8dcc4c70d8d46de2429174a36b19842688442a2c3131c29148a3a36a1a72003c007000245823e1c8b30f851e7e3cf88a2a36b46bc44351b38cd2013421f51b190ea20f2081c549000e00040815161820a45842cc51af91661f6a8d6c5690b3146ae444879d0a4a21942ff859aa353121c8bac68723451f8e2a48aea8f4319bc3238009000245d434e8091111a06ac142c7a10fc50a061428281074d4596323869d22ba109a081c59922ca218c459808f0f86040a8d3c89110c9469620b8454a347105c22b51a18d1a1a5414c5195882e46528cfc2ed0cce1c0c391519d85220e9a886c5eb0ed61b4c279877b10af443442b519b8d5a1b8a8afc67122bd466678c82871e09465e3b681ef0d1e1a4c3c651958d2a115a8c9c69303d9464679e917b1e09463e0ce81eea31b1464305518b8bb61f4a8c4c3c107e1461e090810f00594616085811b0059460e78d917b1e010fc62ef83f0a30317742af517f882e116a8bec4170d2a116a8bdc19d0d2a07ba8bcc5d90a3213628bbc78f0f2232ba8bac66f22bd45ce3f788539172214a3e2c8910f89223e453888ea2c345843e15171916620da8b7c69503d9217e3e788788f4b1e9442b47f1916a1fc23d1c7a310bd45b62f083bb030145ae41e88750fc145a61dc913ea2cf1a9c24a516580160004211859922c720dc8b0c8b310c543c62f090f08f0f1db43c3515f8016000432384250d3a457641b88b3110d456e35686c4a2b30a848a2514ba2961bda45bc68b0dc5200e45b88b91005455e1158298a2ab08ac36081b504d1454e31786350dc5454631186250dc5453e3698775229b1be48a5c8b71172224a8a4c125086e159a44bc7a5112d1dd63b585f10da61dd28a3c3b9080145161b98400a1f30da487c5143816a06028a0c19f03420e9a89fc22b04d943de3b586d321ed44f625085c6a23b0f1c88e513b90521f3e45a87ce899f0ef4115829b036244e42678268a27306c41de8266a26f0eb45fa513581ea0622402c829116a2012899c4190836171a898c0b7037609ba897c06708ad44b615f912b84560ef41d350fd8b3e43f2894c3bf224f04540bf5125877a09bc13681b1056d448e4f8818b150544860c0817d077e04b288fc27d07160c7a88ec2bd063d446e1b08164a23304740b35117828a062288ac219056d444e3328440a2231f64375c8b10fc91ba6374862d0dd520c646183eb0f531ea441848018f522002887d1090ef5443644c88bea21709f4884c8bf0fff22643ff51078dae089c37b827d11261fe645c87f8a20b03b401651038a62158237dc2050df5440645c88b6a1ff10041ca833ca1fb168427850fb86ce43e61db8400a1ef0f2c2f8877b21eb0fbc879c8b71172209a878c0b90fa70f040c047a787920ebc0b483ef011a20bc0ba87a70fa543be0b4808d02ea43b606d90eb8f9e22d43dd50e98a0a0fce2f4860287e3045c0bf437d87e60df41f850e782d2173c1d7818f02e5) (q (ReplayFast.packedGroup 6 0x1ae7de806b258247c432b80790f5a1ed43d988b3104a21d441b88690fd64b6c7c1819900aa162c7e1874d00f63f122c5c6870e6212147d7840d006e162a398c41708b246b429e8730a5b701e43d688b3106e1a1c32b92d90d5212147d780371f8e103421385470eae3f0a96cc20f1f2548460cc805500f719fc908407980f2000403d52d7865e07b296ac40d006e109a966c6ad0dcd46660ad9198a57b0a1c8e5406b9f7a4b040358f8323e20154343841700f21eb43d988b310ea20dc3f592bd06260c5475e8fc50b024b3295ec19903aa19fc95e52d18b023af2035c06b23e33e8c199c75d1f8d01ae0ce8fbf0d0e105c199916f0d4a1a9c22c856900d60004017803700f23ebc3da8441104a14f4434859880d701ac29e8fc70eae3f0c398c5470a963ebc8f88e8e866f08cc1d34333833a1a1c20b830d0e623af4199833725a24b4e7d7848508ad4b4601b92d100f647ee8fd8836a5a335442068037084e10942a4807b0a7a12bc74787b31c5603b443a8043102e00b41a88081059a0e9c967c179025d1cc6186805300f21eb43d588b3116220dc3e392cf1f8a15c409d472d8e62187439652cf8d0e105c3a192cd8e9a11647e184851f5e4b2e01b9298a593066433f831903a94b069608fbca58f066434081d480db1a2403652c583320c4c900d20100f14b0e1b28a9ca5833ed495fc05700f21ed4412884925764af695c8fc4a577103c33e856d08954ae63a88fc6a56f221434e51d79f7e3e4c02f86ef1f823f1c147878123ad4ad61f292b38bfa0622958c88b0d3949e633a831324f247e495152af84b6093612683a6a55b21d43f552ab8b7a135a954c25f017e129c26a8faf006e1092953c0110036190c95352a584be4a92953cfbf0c8e097c7d792a589aa02fa951c6430d394a868f48884a53f034c0198e8f01da00dc7d78415251600bc6a88f9300fe00b40d0819f25364a760c283a6a537096c0bc9254a5331034328858b8a8e109a2c4c5890b76162a94bc04b02b946560349194a52b14c42c352938dfe199431f52918a92109a889c41522254a3e0298139000601da946c31924f14a2e01a80311c554a26207844b026e49cc4224aed8ade2bb2943c67d0ae6112a942d25f00ae4a0e445928180ee0d0e43a87b286830d041cd8342a3bf065c8ef5279833249e293fc2730dd149f60cc81f903a649ee8ff8076a4f319d402c81d4a4ef105c2295275833203a418981d502721fa4939c8910f910c2e0318456860f0c2c1ca8306a4e3175c937c5f30c1545be034916ea4db051c2fd8586a4d7146489052698c421ca444188b31149499e1d583ad17a949967bb8eff05be3a2a931c19b008a0702930c0ed024d44862eb860a8d9b008c05191208d931b3431286c88feb22643fa47f790661fda92fc6730d3949767e3874b1f85496e113827ca4b319a40e452578aa2171a92ac07f0175494e2ec921ca4a30f741f081eea49f176c90e524d87b60cea925c6230c4a1b92924c66109aa1b32923d1410059443e13e876b221d49160c68a8ca487209444652418cc2456a0d5c197007209040d5523f80fe034291ec07f017d48ee3699056a47303b491bc07f005948d68a083a70e0e0b2a81fd03d207e1bbc81d5233854e0ee41eb921ea26b44d42e35223821e488a918c19d245f1a4c0f7522d8f2a1842915c0d1045a01fc1374613882a184a914c3d70801184e2eb85d90885184630985b30c21208e46183911066208a913c31f244b22f4406c8af1019488e2ef817ea443105433491bf021e110a90fc37508013d4e7a98191031a2a0290ec5f70c15486e03f80bca43314cc38552179086227e459889ea42b0b9c0935213833e08b40165211862a0752907c3d50801483613986e6a417007c31f51fd806a47f2904c40f00ba112a903c7df114322444505205857e0e9a901c19d0d1e18fa900c1d523ff1bac3d547818f021ba28fec19708ce07d402a81ab00ea1f6e3ed91fb91661eb28fcc6eb110947de42088b10f5534566d382d71a2947d638483a6a3e718fc3b787050b8d47c60258440a3df0e4441388b9103147b61e483eaa3d7103421251e9916221028f3c315172947960cb81aa9c7f035406c8e3ea3c31dbc8f04471881a191c2388424a3c71b9c11583a6a3c31c042e351df85ae192401e81aca3bb191c23a869ca3b70d443f288b1102147660768128a3af06241f283e10dd1475624c85cd096503162fe83e50f15030606080130189445e1ee9116a3a7177421484d8a3a30f643b687330f221e228e7c60323830fbc8c1c87d10fe20ba25cc5f5230512d625a85a10971460e3b6879322bf0f643c54f539516062c572440b8a0a04c636990ce825704ac00a81308813102c1c984089e37012c21e479b8a7200ac00e85870b0a1a4422b47998f5a003e007879b0f313c3635884a49e0f020c25e80be9a53019c6944f058c061dec758d10110ed3abe14e91469a53105c2c0869108b52b4e1f191608f43196c21d45558cba082c354406d833a0cb410881ec80d701ec005c599234e1ec2004c05300aa015c069806d00d60354694800b1d663c6c7838051050e067469a85550cda1a4c3478f530012079c3c6c3370f191e7632481aa8f1b061c0a2878d15221b74551400980a2472c7a780090002081c1068ef30f3a3cb22aac05123963d3c0ce80090002) (ReplayFast.packedGroup 6 0x4b0c7c1867500a64c9c7d7841508b54c9689d83e8a6330d4c03586991f6a124c2b78aed06f22ec2985c06b0cea1ed43d9882510ea22343f5869d251a19147e292f38e9e3f0a961c3531f2601ac34c820d25863ed4249856f176149e6207930a86a701ac34c8fa3239249e403393191f06087c33a805506a64bcc7e2435380aa01ac33a8f9300f60c543f687e5104a22c444687ab10224a8c03b807906a63efc94580d326494bce92e888b10ea1ecc9795327806e4a0c8ee472b833a0a2435681ef0dca0c343b9872aa3c347842e380f50a75492612f9248a4f33e8c0358f930d323af402993191f06087c33a92c5062638ac93c80d30fca3efc45887ab102201dc1a9928b264b0f9c12f82b8a62b15c498a531fa516034c7c98287247d4c668e492a780d245f292bc0f10b8d155e2ab9256a4bb01ac92e869ca39301ac34c8fb50926015c98f8ebd23923f149538f8326324a7e03b807900be4a7a8e4c05700d619cc95d856d108e21044d088751162222c3d588610d3a477403b85990c823ebc01791c8a54f4a9c7c9531f9f6a15bc98f5315862e4c548b2c67122c94c8e2a68427881a109a990c19903a938ae0cc86751c554c7e0358673081e015c225884111621eac03b800325114c76196806526370a1c0f35319833201ac33987b50f66209443a888d0fd6074c13992a31f7e1b5c7e092a98d164b32953c287245f01940ce8339245d475e0698f9300d6006c95392a923ad04d645887c702694c5e33a819903aa1fb44129165911a22b48b2531180d612040ce916f260a0c349888ebd262b20943da87cb251d4c4e446869d0c8a4c32988c8ad111a01ac186832f1f8a19c48b251c3a3ba1a747d786451f860be48e15305833a4c12961c19d22de0cbc7e2857125854c3e0198076a61b3f0c3ac8fc6a5e74bcc03c530b8ade112a92ec64524b94c1e02a9307033a3e0a984c19d065e45ba983c05500a63e0c75e9305865a45ba97ec04300594b5e031917ea487191492f512f8d264b5a357c6af0b8d3ef632f86ad0d85115e92187b4888347ec03b406ba5fa01ac22e8fbd0d0e105c89784411f7a1d547e28457063219fc0cc80590eb63f0c37e85710e5e22a444887e903aa07c497e868700d6117423b8faf2607196c35452bf8afa4afa93ac45d234544be8978ebc8aef105c033858108b1115e7de92fd0d0e105c035845d08ae3e0a229c5dd0ac111069818f831f464bf420b806b08ba3ef402a81f9260a00440338ebd0626114c7e2867f0ae211dc96f92751f5e3f0c747865b0ab61102229d305003e00447de92fd0d0e105c035845d1aa211dc7d7865b088210fc2ee84530aee15f439a85c7093e18fa229d2fd082e3ef4035845d08a54b7e0fc80550cfe4b7a982d2fd00d611748ba8fbca6073ef497e8687082e01ac22e845780d2115a980c6830d514bfe16d8818a5fb3ed4235806a903307e418a91db00f50cce45c8819072101ae03580630665114e3438452a5ef1a9431f43339f7a01ac19992f6a5f7152c2cc52f98d661b9a97bcfa31f6a01440308f83255a017c75e52ad8ade4ab297ac6350dcd4ab620781f90d024ab4977c313258d4bb60ce916ea5bf01ec37e88838e5e220c3f651cd8e860d022b3c19d2399158e2b185b50acd47c602e91f0a5b70ee413352d98f96209443452d38e86162295cc41508814ab6956844aa50f177c0be52018c4a1b9a30dc5c10b7a160a30cc3bb02f5162e45887c680d73ef403586190d0e162c320861b0eb63f0c3288faf090a3e4c10c86a88c373e8c30c92d30d0e105c2c5861b0c2a3e4c90092bd1f0607e403b87b310ea1fac03d81d51f8a4b443a684591f8612143288faea35b186c30a8e2b8626075230cc3331f6a3e8c30c928b1c5518667d18fb500ae162c30c8ebd253e38aa30cc6410c3218542b791ad08963f14420874d11623f0c430864b0ca216647df8faf0a7a105402384d5088538ae96d8f931f0607e47155247882a011c96c51ad8c32185c30a8573250e0c5c42392df0e5d0bce17982e7074d38ae2c586151c5646b28f8d2bb255a01ea715c05701a601dc976807f1c55162e19992b91f2648042c591f0a40301548d6d2bd1f05162e9008fb525a601dc3d988750fd6162c7e2807b25b63e0a03dc19900f5162e3da882510d21eb4459883725a61d347e1858b253246b2900cf93257a3e0c715868100ae034c6a8807f25de4bb41458077005e000c01b803324023ebc7478ebd082a03b494d9246a5a30c5418992d11f894bce94f8076a5e320dc2a488b310c61672977c07f01a6034277ac0e9027138ae71580d51de94b4e3438417006e4b4a976c1990f6621d43f581d325d709cc06852ada55a211a96dd2bd1f254b6626a843ea583134c26085c6a57f15dc2e352018d0201542b7928880d73ef403592db24014ae69608fa2a403186c30a92b91f8a4afc7c191f100aa0c5490052bfa57e4b647da52e9829a059296cc6890c824b6435484851f8e3ebc3ab86511f854b9e25f85c6a5cb1ccc31f52e380ae4aea035cfbd25b601aa970c4850d514b060f881f91f063e4c0ce86892581220e41288ac8c4322cc4418620a5bf21d445552dd833a07b241ec0370a8e4a64387879f8f3e20f296dd2db0d123e0c0fc91f0a5b747c40f881f91f063e4c0ce92c1850e07aa8d6c65b1f5d1cc603f80dd01a1))) (q (ReplayFast.packedGroup 6 0x44cc8f041ed841a07b28d6c05b251120f623b883ca32f015493e515588da4a128a4c1f9258943be1da90ee884b1034212472b8cea1caa40cc0551031450e02e92aca23b0134910510d8a0a44327e3c19d232d1e9e0c587a6917310547e348b588d2490a459c31525bd22be02a92fe915301648d648a781ba4a6a44cc4152525224602e92ee90ff03bc90a479d832e1e7243ec4fb23a921d62ee914882e705a40b948738bc2450a0d7c197035d06a60cb81a8835b065c0d6417582d205d20bbc16902ed05c60b48170884710342114871869244720e8c19903a1112e207844a83a706640e947778ed61dda3bec76b0ef91de63b5877890670a6c8aa477b8ed61dea22dc47508b503ae41980ea8fab20cc3ea482190fe20823dfc87f0f7d216643f887c904b21fc42c47b5904a1ed2433c87510cd211e43a8846909f226442747bd91321ef2403c8af100d207e45a881e8f8322d43e0484d916a2132435c8b910d5202645c880890df224445447d7914e1f5a3dbc8b30f6d16c643985b090db21bc2d8486b90d616c2410c8710b61207e43685b0872320841c8481d903a0e4240dc81f07211f0640d839081d71f0407547bf8f7e03aa8efc6350d89475e3469276a393017496351c388d64b8a185c417061546d60ce9250a367066c92c51938ede48620d5c64f03553c3620c8f0ca2f708048ef4f1b882a3c6a757c3d51d5d457e3b6915e8f4310543d0410380ca040a2aac6890aa91c2e3b7870a846b067c11a47858eda1e123c4c76d0f111e2e3b6878a83d706740f541e9833a07a2252c419094907260cd81c8838f066c0e341c38336070a0e2c19b0389079e0ce81e6887b105421e4443882a110a35ac7710d69116620b845885970684165453b883614ea0e0c19b038110fe20a843e8877105421d406b80ca01aa2bbc6910aed01b6032806ca2df018495e40c58eda03128b2c06922f544be20a91b2a25b14f42ce4fc7899210fa7e2c3a1073a0cf27e1c02d0c6207aa7e0c5310b053efe09e802c9f6b031c01647c78bfe1e5a138c4750f8d075633a81990d9a0752135c26b072e09c27d7d29922c61672782c5b107223c144384455882e15a422a445b807e116a7d1c02301753e4e34691a29f070f6c8964f0590fe208275ec68f0dc53a3e166812c8fdb20943f64e2b83f638aa6a8c5b50b052bb625084dc91630c9c1d3442580760244212488d82de0402420c159004603423f2c5f915a51f2e1f383548f931a2c356863e8f8f00fc8ee915d08b51ece2f58f048e5707ec03d86cda3f21a7209dc01301a101ae0ce833923250016035800503e208147d1813b00ae4c1c7da413b80d600140fe8f83033a08147d181f11f261b3498280690d2a45bc75e81ef03d60c347e282891f8215c409d872b0f951cb696c81388e57209436988ad0e591b36035800503fa3e0c0ce82051f4607c47c986cd263a3af2366c06b000a07f47c1806100d600147da8673081e11b436685690896211444887c903fa3e0c0f88f930ad2067414381e7061a04ea366c06b000a07f47c1819d040a3e8c0f88f93263a01ac00281fd1f06018475e806b1f6a11b400281fd1f0606741028fa303e23e4c34c849315da0d9498d41ed833a07b40f5832705010d4e2f086cc83df0674897400580d612043958f8300aa01ac3958f830cea0d4c20b8005111a3a3c0f78ebd0af215fc3f2932700d507be0f7872b1f0601ac33a8f93264e3ebc3d9869d254619147df8fc324924a2c42080768f6700142b48885111622c443a87c70f6601dc0018136911b00140f78569261e1ed4412886925f64c32420c7b310ea1fac946874f1f891cae1a981ef000a15a47c9820d2621116e2068647252107be0028f9306a6116c028805500a63e0c75e819d0d2a0a1c0ab81ee88b70d4c20b806b000a116c39585790b0215fc7e28671264e1f967d787e5111621d43d9929e8fcb012c0358d510d3a4a8c32086451f7e3f0c2ad8443236a4b9a395cfa306a601ac00286991d7a4c547e2872b089e01a47c1821f25a21d0c5ca472b800a01ac7d183531d7a4c547e2872b0d223e4c3f2925d0cde19d47e08f83051207bc3a386e88fcb01ac75e8885111622c443a87e50f6638ac03b8079263e3e0a395cfa300d61a640ce8f83043e4b443a1892e88b73e8c1a9806b000a15a47c98e8f261e1ed43d9882510ea21a444688ad0fd6166c2ff845b0b0215fc0338fc50ce201ec8b2869d25463e0c18686171f7e0674976869503de1cac1508ad30f2e3f1a22dc0050ad23a3c98787ab11621f1c75e80e9026d0d4e03580050ad21a647da8493081e19cc02b844b264e211c4208faf10ea22c444587ab0d3a4a8c03b86411f7e491c94540059f2601ac1a9800508b63f1433891d702b603b48e48067258646647c1830d033201540ea87ed104a22348e151d788b63f1400283531f263a3c8eb8fb525863e0c02a845b1f8a3a3c035867106a64c3c3da882526254b0e1069304a3af015c95d91f7261d116e00283530662116c747805f2331116e1a980051f2601ac22d8fb50d22019c3a781031f863e0c3228675106f015434e8457261d116e019806b250a1914979400580d63af402992c31f0600147e2857106324c5a002cebd06a6014c9618f83261601e403b928b005e0014035867524ba221c459883723ae01ac75e93190d22) (q (ReplayFast.packedGroup 6 0x34c03a48c781c20aca453c03100ee117423193ac849b4bf4126802f006a4df47e8424d87ea4e048b79011049a1eac9d7424da1b619ec126907925fa231c07183f527021bac9bb81d31dca09cc159825704b6017c915487fa3720d421fac055274d093646392fd27021334126802f008e0114021909d1fa23aac2a4865526c24da411b883f27461ed41bb8077152e015c24390ba849b4bf446384cd2702093475583f5152e122484e854915361f163ad8562899b4e6423b93a887eb4bf446380e306ee0ae412d87c5118e13341268eab00664bf40719381057208dc12b83f51fa23b94036901100aa4e9490d80770bb6117429447c5849a3aac01992fd118e038c9c08377057208dc12b8fd107ea3b94036901102fe01549d2921b00ee132423b909c87eb095c7e8823700664e04074875b21be194c2a582df23ca04163e28104849b4eac12688c725fa3db40719381222a0ae405083f511d2239c4f28a9503222a7c067828b0bee00b4076818887eb095c7e8803521e208dc0bc938107e2056c77280530eb6437c32991e50fc20d0c03b845d08ee3c6c84e424d918e4bf49c080e324aa038c6fa8f6d049a056c11b82571fa200d41bb911507c24abc0c482e701de486c2fb812f0992149c29e909d08ba4d82126cdf513ca29dc43f818b152a229c92a83f504994bf686d820f202219ec02a82151fa2086483c93812762074c9bb827325f94ec601a87eb06864ebe03b845d26ca4eb69c990baa6cb4d94231804721394e4e343830a918f432423e90db118e083c808867b00aa08547e88035043241e49c0914900ee1eac375937725fb3b9402f8730a29309cc8cb48c7a1924e4c9d390db0cf64e044638f6c91930c4c5ca48c781ba036423e89e51192231c03f805520f24524772805f02ce04f497e5393a7264eae1ff90e0a7274e9c86493ab2726095c7e88035046e4e0402a93ad274b00d43d691af23ca4e7e329939ea7274e4c9d2802f006a07147e853ad80ea4e8606c8f6ca7274eac9c9938121b637d4311865d1fa200d49c490bb275a4e8480853ad80d207b29d5c47327324ea632d909ca7274e4c9c88fd1006a4e969d293a7a2de40429d2d38121b64e8602a867b01ba0abc139927b03a54e4e9c0802f008e0114021909d1fa23aac32a916f202201549d28076a713139c86d5381a1b64e049c490d727264e8473880451fa207d4808916f20a14e963d6917126d14e8e07182b8a74341449c490d7005e45bc80881f503f23f4483c804d213a4e748b7901100aa01cc3d6917125324e7e3ad90dea73b03547b6539b890e0c2a9c4c011002607f48089051271242ec27390c9050e03840685323a646437a9c0d38121b54e4e9c98fd10cba07c49ccc45d08d64e5e85d93958d0e1aa29c9c45d040607d486b901108d642ec0349174a71b01949af5381a7024e3485d539184aa0bc40e0538f890a10fa9c6d38921ae41448b7901103f241e49c5c75d21c14e2603181f103fa40448288287270f1a540f5538183e237d427390c92702435c0fe82050406404483c90511fa201849c2c28703ce07ac193832b0c46071c0e282f12707092c1d3538183e237d482880e122de40440fa81f91fa241e432e81c7038a095412582e5074e4dfe14583f522294d9622e846708c64d929bec25726dd4dee2558baca6f300fc16b81aca6ef01641899320a6eb199c0e353738b66161a89fc3bd227d4dc60a080f8a6df19740e2536d8c023db29b5c0410caa4da416b883f050a06b29b4c549084d4d9e3908562a6cb432484e865b11714d8e2b7846508954d8632a91e522d6109a9afc6890cba4d7696e81eb038e3e0c0e2535b8cd2071a9acc3b908020e7413653578cd207129aac6f321914d4e12b81c4a35b15bc8d65351a4f215bc432c8651089228e8bd864911454d3e8d781ac8f8b1f143ef534d822a0efc9a5c5e102fd4d2614780d0a68f41449a2c28f0e613a3e0208427035a14f474753438cea07f40e942d18f5a1eac8d786eb035a47940e9932107620b4411383cd0f82202e405831e89c301540fe930e89b7136c2db84e0a5e71bac97591c900464bca98fc03f263d4bae340805d0dd64bac0e95341852a1a3c8c74fb581da3ed290ac295242911c6443917109fe11c293cc05b24f14cfe1ae8400a67b1bcc7cc5193858e464a99dd17123d54ce6119863ea66f15c439753358e421c7c22153338ab6110a998c62d0d854cbe359808104694cb61eb8406a6571c842ae53298d064b3298fc54908454c761ef83a6a637469c42252c5a57615b49625319a2a61d22194c32902b14bc602c8e2a88b74bc422d53178d1a45fa98ac5d70abd4c4e3a98f9ea6231d2c7cf530d8c8e1a72985c30d03a94c1e2ec84d6a5ff191c0ea52fba2e2221c8ee52f3861a0562977c11101f14b9e322869ca50b00ec94252e38ca2109a96fc5711f394b661c98344a5a3196c21f52c7877605fa962c845234e166a756cead1de54af616080f8a55b0b1407c5221a4423e3294fc5e102f94a6e2de860aa5270d941a04ead8ade3ab2889c55b22254a466a785c6a51712ac8f552898cae1aa2942c4ab08e11bfe3b486ff0ecd49f634186a90f1e454292ec09b005949663ca8408a4a31e3c30852498bb605f2923c5bb0ac148867ca81fb1ef5486614492158d1e07aa22cc69508b147863438458a3ab) (ReplayFast.packedGroup 6 0x4f9c03b42fd826e4854808868100aa4e2c6fa86eb03a609cc0c292f9074d03f69c582fd01fa3aac02493c905ea437c0e3864527c903f617e8137242a4044340840f00aa4e2c01980770f5a1eac37591e903a6112c13980fd05ee437c322915481fb17b40199171264646b409b9215202201549c586cf1be237cc0e38013009a0114068909d1ce2034c3238427250a03f4296800d09390bf609b921520221a048d68055271637d49ed93e91d5600cc03b87ad068645c43e1888b26464b9c86f93eb0c8e427402681c7038a0b3417682fd27de06148dd53ef806637d48df818501ce4fb67b683a7020209440b78e70a7d74e2c9ed93e91d5600cc8aa51bb802602148dd81c6a7d346b49c593c901da437c322915527cf00dc018909d1ce201fc8df53e58cd242749f1c03722a912768b88055033200dc323800f084e47ac24e85d109e24ef63d2886ca35b04dc90a901100c642ec340805f1dca4ef486b846d27c6000c8d653e388da4f86340805527bf4e2c9d9d3b300ed4f764239278a7b704dc90a90111dca450c83c53bd826e485480880632176017c7728011271619740e382cd277a41e4448831323b54ef6008865d038e017c031938b06e24ef29c5c13703e248549c59010a42b018490a538b83f207f483c938b21ad4f661a1888b27af19d434e527fa4fe074a906d20d03a54bd631792f489a7011c269843ea7ab00cc23b9368a7a701140e241a985ae06a29dac66927694f463ed81aca79f01249cb4e8f8caa3a3a9ded0bb277a3b929e6c3a70e071c0c165535d8f5a46bc45393a2a59f010c967492b8cd201349ae40fda2e200c499187b70386071c11b804d012a42742068647084e03fc07e892b001d4c8e32086690cce4c8c84e53cb80ca0cb496e53c98092199c17f81c6a78f011c21e53c58afe45fa9e1c669009a110a041c0831e194f0641483eca77f1acc11a53bd8b1215bc54e53a988ba118c9d486a8a71300dc03b5381a34e436a9aac0f10a75436e09b917f0dce15a431a86250b3214f439144558686222c126c46d24bd04de1269389026e39c49c0888b06864ee49c081371ce24e24445834326a9093686d93812712093486b84551fa219249ddc66f0d394d56018917c918f0a1c463478d81da0bd40964455a1b61154808805526aa1eac375824d21ae1b5c9a1445588aa3b94032938121b637d48288287040e1e340f35355a71204dc738938126aa4ee60048078a6ab4e2409b8e7100624e048bed39d00e911569c481371ce200c49c0805300ee436c12690d726aa1eac8f4917d1fa24e2486d824d21ae19bc93c90bb00c64ee484e848308a94ee61a1888b21b6093486b866f2702477222ac7b1234e19a4026845525714ede10982f7038d115629e938908aa16629dac04d25714ece3d591e924f14ec60298031250545f612690d70c92014c9c481371ce200c48be5389849a120486b4137849a435c2408136820b04140d64137a0a204dc02a901100a24ac61438730826f093486b81371fa219249d8917da1b619bc9c08077223b0d0c9584137808a066c9d8911d2176105c12690d7270201fc031802d01ce4ecc8be80770f561bac2c593890ad2054409b8ee4a2fb014c02a8ee5202205448be53b3a1b6093486b80df26a94e2603180d122fe09cc34a9388a763436c12690d7223a42ec01b909d006a3f443349355275f120c45c511da1b6447427380df2191447688e802f008e0114021909d1fa23aac9c080572502093486b90e120a2191c9c087eb0fc24de43ce9079046e0ffc15c82b5041a09cc9c4d3432021447686d824d21ae19bc03f938921924ebc9d88035006e00cc7e8909d1d56132490d911d00be49e477253b1a75e01fc02b90db049a435c337938124f201dc77287ab00be03449759011050e41429d7d3892192015c9c08849108e1ed44458077049a435c9c08035006e00cc7e8909d1d5619a42648443275b156c45a90de849b093482853ab8cb6122445c53a7809a4d7a889c04b222522e602388b8a74b213c436539ba51642729afc20b26bd4e3e32d938ea73300bc01a80331fa23aac9cbc2170cba4dee17a81c6a37301a48db48a785b2229a1fac75721c109361fa824c884b019c8ba43f588d642ec266847d21910936212820f20220934738803107ea4e748dc52fd8caa47aa8dcd0db0cf64e0403a87ab0dd64e92266c687273510969c0824d084a432497e84cd0cb6436c2739396914f194c0d644cda19239c484e84db08e64dea212c4cd049a39c4212909d0cb64eac9be4425849a39c401883f5270211048dc8fd10caa4bf41268e7100620fd49c09299114e437c3d68659235e1aa48f28687084a4e9c85d52fda3723f449cc92fd21914e6622e824d1ce200c41fa938121b6035c03a87ad22e24a2c9cc909ca517195494552fd88ba4eb28dcc24d1ce246e497e93ab8d0e4eaa97ec65d0d524bf486491b9275b09347388487275742ec9ce93a7a1b619e41268e7100620fd49c080750f561bac8b79011274b1b5c0e952fda5fa42748dc824d1ce200c41fa938101ae12ac03a87ad22e247ac32893a3a1c21d5c86f52fd8cba436c97e937d21921aa49ccc48509ce42ea9bec4890d514bf68dc824d1ce24e0486d86872176139c864848901c24e7450f51b98cba4e6235ac49f0d69445615f833e91d320d441f92eb0f6a)))) (q (q (ReplayFast.packedGroup 6 0xbc86b846d0ce608fc7e8819b271604dc0ca844b108a212493987ed0f6a4d0c8088061020200b418680ed251e3b920cac00d006239c409b934700be15bc772419380fe19a420a819b005a03bc084810b03924f0c130825101620e9c14b80d0820301849a0400d847e3f44005800d012b1154808400da1ae11b411f8fd123fa1eac00686eb00164e2c448809520f1003686b846d047e3f448fe87ab1dca1bac95b901126861eb43db87c30f5e1f5c1a1888b001a41e4005809584264142006d38b0dd640448e4830d00be435c2368673047e3f4400581371bea0d1c973822121be4d143338e71111a06147b680d5001a3aac02482ff0392092c12a93cc801b0f340b78193032a0d24080800d0a0a441c04a488d80be002c9c58023002a039c07692eb1d560aa40e48f6d059a223295bc23f1fa2002c22ac20720a108fe86b938b026e1b3c6f88df3006a08fc85d805708da1154030901100ee0fd632480350f5a1eac8d786eb0f3a06b49a183b1044e0fd222ad0d7047e42ec95b8e71271611b401a917d0c924e2c22a52b7a68e04da11fc1a3001604dc346806322fe08fc7389345044608749a092b7065617ec0c451ad80c604dc346917f235a3b948fe805520224ade0ab9340a3fb4e2c03b51ada716014c03b423f826e1a340319275006a4e2c11f8bb38fc20d0c8be423f826e414486b868d00c649d4324803500164e2c0d682cd047e40441069079114e437c5d987b122fb4ee403b4bb3826e018c147868d24ea4e0211fd0d7006a4e2c3ce8239047e19240d681370d9e37c46f9805507ea1fac1a1917c87eb19d402a934325c64c82005d38b026e1b3c6f88df3242a404402a800b1fa200d48d683f500c62ecc03a87ad0f5646bc37591fd20a21cc473892b721ae19d4324879d26864c840d6823f04724b8e15e83cd09c54ade09b83f523fa018c82887311ce246b490a901100aa4e2c0058fd1006a2ecc03a87ad22e246ec2438485273643228fed1fd026d2ece09b8bb323fb0a3c8284bb387ea034c03180d100fe4e74738481d80c604dc06b93471ce115161d882bd09cb0f3411384e38f821fec13e43f5a1764b8c09b921520221a048d6800b1fa200d402a938b1be237cc27180d300ea1eb43d58343235e1bac8f4888b23ca06b48e481d324f20ec415e83cd044e2074406831f114e1a7486f83f521ad138e85d92e3026e485480891ad00163f4401a80552716138c27290d70a8a01d41a1888b24bd15169718137242a404434091ad2716151495b44e5826e4b8c5d991ad00163f4401a9215202201549c58df11be6122484e84e50a8a28963d580768a8b04dc90a90110d0246b402a938b0dd647a40e992791eda09cc77280d500be41443988e7089cb1a0401a805500ea1eb43d59171235e1bac8f491eb084e47940d691c903a6112c24c852d0a8a0ec415e83cd044e17b478244e3a1764b8c09b921520221a048d6800b1fa200d402a938b1be237cc86493a100ea47f427284e30f5a1eac8d786eb23d206b48e481d308963db41d882bd079a089c2b586010722289441085c924394b8e0058fd10c92435c32993a297672ecc86b92e3219204dc3419215202246b40058fd1006a01549c586a90c82196c84e850900ea13f499d87aca5c704dc34186a90c4a454497186e701a60a5c293927d253b17d43c44bb3a71646b40058fd10c924a7402f8ee51766432497180d30a46497c253800b1fa219248d680352716221c9d891711ce247ac264909ca53b4a748648bb380163f443248137242a40448d6938b21c241441478f6d01b247f428282370dd22ecc3c982b0a53b002c7e88649006a4e2c09b92e301a64a743ec91e5046e414414782b2a53b034c09b9215202201549c586eb25d64d0c042929ca5c746b49c58a1f01c2414294ec273001604dc90a90112716034c975905100fe0acc15b83b904dd46b609b845d237642ec23691ad21ad46ee0318f92a35b04dc34193a8801704dc8d6800b08ba3e4c85d846d21ae1a0c07ec65d0d51002e0058eab2792437c09b92152022015407e90bb235a3e4c8dd90d70c8a19d4024938b0d3a221c8b892cb213a19a40e382f50ec946ee9c58485213a23a601b84412531002e8d680fd217604dc346917f0ad248548088055271600cc474909d00ee152400548e9a35a03f485d81370d1a45fc2b48f93242a404402a938b0906432498787b1234e0bf69b6859a81fb46b409b9215202237d407e90d70cba0bf4755803323764b8c97c8ee526460b9417b82f121be23a40e29397093a427420a921325394e5e019805527161102474c03300aa4e2c009804d11d24272991d1bb05fa3aac01980fd21ae19748d68137242a404402a938b038e004c026909d0eb6437c474c8e909394be617e8eab006604dc90a93e120214b8e8dd82fd1d5600cc07e90d70cba04dc341921520221a040cd8055271637d400a81c705ca0bdc17892e327663b92971c02b01ea1c2c31f86b3253946ee17e8eab006603f486b865d026e48548088055271637d49ed80770f5a1f0c8dd801501ce03cc0e381c5030a0b341de93eca37704dc90a90110d02015417e8eab00664e2c03b87ab23d2112c2b486eb23920c349ed91ad02ce056224ec54d25c50bf607e90d70cba04dc34191ad242a404402a938b00924e5c0e393db05d60bec07682fd0f56) (q (ReplayFast.packedGroup 6 0x219495d492b8d2a01a4495548785ee070aa42c09302e9520e330865f0ab952062fd874302ae161a415c3ed101a20aaa3fc7710d62171aa3ec5df010e01fc2e3839903014d9e0929366a8f7063c4f1547982a2055401654778bd61dac0b485cf103d51d617f944ea8e717349f55467844e519aa38c3dd0bf6055c0c4546f8bce17ac656546d892a1234343917ea8d7173c0c69458a8d317ec0a38188a8cf0f4436e910ea8cb141ca31c5e928c3173c0c6945fa8b2517642f8602a8b702d40c142498b8216f42c3424584920e041225459876a02340ba5457922206344655455a12a11fc84c5453822a0c1aa28cfc903fa3e1aa27c667039151361f1944b8e7617e43c45449822e4a1aa0bc3bf282d511e0eb8340a83b1d1ca0e4fc583ae3f1414c544582960592a21c6bb27d1510635d943f89fa4fa2a1ec5f50f1e0f8c3c5543b8bb644a2a1cc6dd04f950de057817ca86b0f643c99424a2171b74885877ca8671a4c0f4515987aa4562a18d3ef0c2250be2ec8522a85b0f541dd942b86ee1e54202542986ee4ff2a13c7950c1950961db83690809508e03081e6a843089c35d8093048d507e11381cd04f150760a6833ea83717d4306541987aa0a942005417822a05eaa0ac50d2295504e33181c4a82309f46fa84f0a81f03c4382853aa81b0edc202540b86d61012a04c06503cd1fce1d887f29ce30dd473847f3857a0d2c0d282e10fe60922a03c663038550161dd92b6a807175c80847758e4a1dd2a00c3cf27314ffe1cb8393072a075c14c877f06794ff61dd8404a7f71fe413e53f9815e45b29fbc6d504f14fd61e78778a7e7173435d850d27d54fc61138246a7df17d4403c78f0c191fce40387f2a7db1d4c2c453eb893212da9f4c3cb0da64f9e2f8914aa7cb0fac9f0c82722024e620f1c1e324994f7e1e58778a7bb0d3c8f653998be24e6299fc3d3267d49661bb9258a633452c37b85a7263222529edc4450b054f3628e85d90c150276054809ca7730d3c1f553b3a42a0d0204ec09d00594ec633092b8a75b1b4c8a553a9823a15829d1c5db231605fc02180a1020e00b29d0c68f03d14e5e1e09396a73f17d4305539d8a6a03e29cdc1f51fb94e66369877aa72f176c446538b86ee10029c0c37302c94db608a8304a1770ee414e90baa6cb14c42c2431d839a0c729aec49909e14d1e94d84dca6830474182533b8daa452a40ec62710394c8e1bb8408901f09fc3ff880ea297452c3bd5319909a12da97cc68b26314b8e1e9835f08014b862fb911690370af40e6881b0ffe09e2864c76b0e4e0af486452b787a60d7c202528f8d2249da93ac85709d547f62f891ad8932441a8b5c6dd0ef5441e3bd885709e14416298855ca1c30e7413450df87b21e4c20350db824605fa86bc82111814326411877ca1770f54203509d84761f0283cc7270ef141463ca8ee4a02317cc3064df39be612ca7e8c3b10ba2024c7b6c0ff02ed3b962eb860c9d570dcc738c2ad081138ae8a893009beb200442d4df3909e1f426f8c667038522360568180908b099c11786c2903b18d43614815809207023ebce2d03fe39323e1c65d03851ebe0e181c10c4600440f544558bb6060217ec067234908fe02a846b0d0201dc8fb844a8473196c9704193914e0b6443f41378cb2196c84d40958082229c8b59298801b16d42a991d4801704dc005800d047e46ec85d80950d0240441079050812b02543eb8ee4812b1f0c22a82fd026e08fc8dd90bb012a0034005938b0d9e37c46f9805f03261eb43d591af0dd647940d683b120a245bc10c9345202241e473891c903a60b3c11c831109c5064e3d782fd03251f0e3e1907908aa4e7c00647d7826e08fc8dd90bb001600343e190790422404434087af05fa02549ef47c38f5e115417e8095001a4e2c9ae80768f5f04dc11f91bb08d642ea22ac00d00163f4410a905085fb04dc11f91bb21760034005802f006a00dc019803127323f4484e8eab1ce241e40cd820b082a01fc9b2901122863b9414bc05f22090986078802c84a31a040e9423f801a1a9c0054193a3fa025604a8136801b04dc006809580a2014c02a80571dca404440a90ba801b414411f8fd1001a42ec86b81370d1a018c93a80951d5600cc8d6834311161ec48d3917f0ad246ec005938b040e404433a869d0c8e4274241859b26da432204ac00d217604dc346806324ea09447388031012a0d0c8d64095a1ae064c84e8647001a42ec09b868d00c649d411f8fd100164e2c445869d0cea02520c9c00d217609447388031032608fc7e8804921ae04dc346806324ea46ec005938b1bea120c864881d00ea1eac375905121c20a3c10982070dce1e0483c90110d6238ac2ab8ee5278647642f084dc84a304dc0319346832b03bc1654193a1ae003485d81370d1a018c93a938b0326427401b864700ee1eb43d8834322e2469c445929921be08fc7e882ff21ae04dc346806324ea4e2c34e867520220a5486d4193a71637d409b823f1fa2012403181931ce200c4346927522fa1ec48d391bb090643248bf856905f9003611f8fd121ae1114006802f006e00cc018909d1d5639c4334819504a24ae49e184c90925065686b867308da00340188e71032a09cc03f938b11160d0c03c80d301a2017c9ee8ee484a34e2c9d64195801a00c4738807f006e427420a80331d56) (ReplayFast.packedGroup 6 0x4740b981710ba6023460246d1811e43b2114c2290da209f2aebc50901b557561ce826eaba71db467255d1875e53a2ae7cbc3039a310a8b5c5f122d557361f285fd2b55572e02f815eab871454ae15535aa6a230aae4c14b089e1622ae3c5b50b82137aae2c1a3060d570e1a68f2eab830684ac155bf869a2602893c3bd07c2505c89380a1016616e406795b5005956f61ee8145067e1cdcac7c7712b1d55f61de81bd0e3e0c0a7dfc1431f7d02e605c957cab7706c413755b9837a1c7c18355b7827a4e72adac2c1225556ce1f2876d22560b04062953f0e9656c6ad7958b819e562aad7c1bb02320c1aa2dc11f28b556b60e68f028feb1fd43e855abab4e505aad4c1bb243509d613a8332ab4f01fcaaa55a580ca07aaad1c5fd222d56861d3959f810a5552acec10d023e00b2acdd13b07dd551e2ee9546ab330c1c9ab8562ab2f51e40c455958b8e564e2509554ab2301847e352018c464802ac7c22f074d563611283a6aa431b04a9041d983b2087aac5c0cd00595626084802cab0f124c2638490ab0b062489a81588e170b0c38555818d4656023f2c73b0fc9560e160802cab031c7c3b2557f877a44ac8a082c30c7d55f62f08182aaf702240c15579823a547a86dc5e1077e436c439817f019e0d4cabbc10d005955d6ab38298aae7127c2508234aae3011c24a556582fe55940c05339a2824ce41d3556f808a4dbaab6c5fd03120cc48b0556b808a4952aafc3c92abd55a60318490aacf018496e5565808602faab1c18102fe010c91e5561974e309463a9423039a3c02aafc3c71831557606b8e14aab70b0c1d3551baa360c22aacc3a7228208bc31f555780ca3f1aaaac18900be0342aa9d22b00c6124aaa8c3bd05ca4e0aaa7c047088521062fe83e529e2062439d805f108155360118158a22344440d6554b8a4a3d8aaa4c5250a12410aaa3c42909ad551615c8f28aa8753c4a5f80c4aa830b941d3553f8bfa0f948b0553d8246060a569cad32a771b8431f55078bbe541aa9cc4ff27d554de11786b4aa6b1ea41f655338d9e142437b55318dbe1ad2a97c29b1e5154b639e94f0aa571ea41f75529868e0df29a9c04526a5549e1df90daaa4b0ef409180b90305548e08e8562837306e41115521885619aaa8fc4290ac55476353876883cb18fc39b81e50679546e1d0826eaa330bac137474184d609bc11582b68e6f1cdc3a0863eaa2f0efc0bf53858362088a99dc3d1267500362e0800c841308249c247b38ed61eca3f1c4770fc5524e02a9492a92f11aca4b4bb380722eca9c6c20b2719116e23a845aa5ff11d497f435380260d4aa8ac3d122d553ce1eb94f2a36b01a48da54dd8c8a5272a3dc65329b950761ef941ca8e713eca39537d8be2519a9b6c19128f54da61df936ca2fb00c48be44e1890213820d4c03d03514d8e32d937ca6c3016c9b1534981c24d22945c03925154a960209360807f00fc9b4432981e60ca20b5c047254903ae0b580ea8f7f05ac3df5513876a521283cc3cf20f14ac603092b0a5fb010497e425180ba0942a43c667290d04de32b8136a59711dc965449d807e12729e2c68d278922361e0888ca1b7177c86d539184264e42a71c3bb07e10996331826485df0bbca7153338cca4cca9abc04d26ad11660348458a36701348d947c987b2457c3e48788aa230f5ca34550f8b9a54362868602a90b1754a42550b8bee1832a84c5d507da44eca4253ad8bd614149d6550782fe060403f9186aa0b04840c1524d83ae493283cc5ef20f1540e2fa83df0f1154061d683e8a9ff174ca2c54e98baa53a2a7ec7210ac14e8e1e093a2a9f702b4a0b54f9815e5122a7bc5b9030553d61a6837ca76717f41f2916106ca05149d954f38556101a758ceb10ef153c62fe83e50f1116c624c85d10b614ea62d985bb0e424ea2a77c14507ba0ceaa76c51101b54ec60258557276153ae2f08180a9d3023c0ba52e58e724b92615c6dd1855099602282650391539e25f84d10b8d0e0e01b864722a90c8e0ab810086430c8c1c18320a36b1a548bf85fb236a0622a72c0350c924552a71c0ef0e054d0e02a93429d1f45c48d78e8ea667012c99954e18082195421352ff83f64bfaa6fc68d0dc5537616f81aca9b700448d154d986260752a6bc4c70d85535605886c2a41b1a0402e86eb24195266020865523c9482e010920aa6f31224a4c5281a6f24a043f053798caa4de2a69c9eb01fe278aa68c27303a5533e32391eaa99b120ca65c4c7225d530e02294c2a9930124a0954c7809a504aa62c68f05124b32a61c66304ca0712a60c657272952fe34586e6a8270964a0953b78cce4edaa50c55b2941041632982df020908e63438238a97b197410a86a8a97744448f254b983ea01d2a5bc32d03cd52d69db81c705ea15829c3c069270d52ce3fa882ca9631a3496654af8e76160a8a1c46b228552b62b7823ea9571d0c19f54a993fa28840498a14a307460c8745475809251d246bc6830dc5235646b858f11a9529e2a3893ca61b0d0c445930ca94b012c93054a380ae112aa50c2ff025d527e20a8417092152663309498a93b19c434e549b8376099aa4cc4c7087d525e02b949583fe01daa49c1f900ed20f6328883ca92318b4365548f8ada08faa46c7db00e12ece5d981aaa91712bc23c91eaa91347ac8fd80749deb014c77a48658ada))) (q (ReplayFast.packedGroup 6 0x4444aff81d90d9e0a3c78e852521b6584c5ba87b901b558a61b58ad2ac4f177426f85c10ac92b4eb13956107c20f9c1db840522ee55841db83e10802339456983cf191a0afcb288b0495a7339436985f10a125634606939922961aec66a8ad3269a2c12569c8bb0f9e55841db83e108020a84ac68c0d16ea2b4c58253d3822a4f4ca0b5111aac209ccac682cd01a61e5cb1482b9041a086410981f11e2a3da477f93430c9200d4888557faafe2b92b28c28729dd593e87b8ce4a1fb113424950ef878e0fa23dcc7b921de214c87e564d8a62592e214918083c7125c26f415382a6078ab24c7972041591e32f86c4aa6b54d43bd5645833e067414c5639860258e40e256438d8a137ab20c6630d8958fe393877c83cb0afc38f871b03c90cde3b88336a7cf1b4c28493e6ab7714c42ee84290ab94fde31686c495a70ed4ac68ad32b764fdab1ec153029e00b2aadc76f2ab5588e0218045060d574e34792dcaac3574c1ad96232ac22c128dec5dd237958ee1f295a6ac6f004406853bf810a4efaab0d5d32b1a034c0ec836d055e5582b11c36b2ba5516e2f083bf28b558761d683eeaba7574cb135577aa4e0efc2f0934d10e60d4cabb55d3ac3a1e44ae9561d9886588cb0e5577aaee545ab11d37d19c956f61ee95bc82471c842ef8122a7a758e49e98300aba758dcb1195d2ac730c043338304ac6f588c657563587a21b742f884ff09325042b11d623077e5812091c1232205442e2f8910aaae755cc1d356338d4a087ab18c7912a5958be344918eac5b0f643c89424ac4f589c582562b856a58a63cb8f28ac4f0764657562589524bf2a1cc3d12871588e5ba8c432c3a0234b0d88530a121b5c87e90eeac43177426b561f84fa1fe4b0d561dab1a3032b0dc7b92bad1e663cc8076ac330f5c87c561784023f72b0ac1eb067d584e606808d16e958462e185b90abd57aeaf58f0303fa3cc2b07c5fd226557c634195f0a63314441e886d526314e6eb07939b1f29583e0fe82031ef5441e2f89106ac1b415c9d08fe4ac17149478e50e1a1c2100ab04cfe503ea3e7ab03c6310c6e1b8ab02c3d70809580e34786e48e1714dc39a871b0e155806035953eabff03143a9953eabfb3c5418a8f3aabf7017c0c455f9877a047c059817aabef35ec1028d86abeb35ec0fc8d60abe7010c13555f18d0a4582a7bc3bd2aa2095c17a94f6aa4b177ca9241eb8d2601840f555ef8a76171aaf6c1ff03f23baaaf5c1f9040a3c2a175c2eb074d57a6966922a8eef0f443bb55e79fe607fc7c547778dba1ddc45f87ff2b85579615f873d06791b8636a87970dc1145628a914cabbb1a9c10f558dabba32bc1b5958cabc72034190543387b21012407c80f06391e1e9d094330f0d578628a8cc6ab1b5774ac68caf077a48a2ac6c3bd2bba32bc1eb95e3057e563caf089d913aa0a74a388c4319c2579467283d10daa17bcabe87372a2a0cfc19e88bf02a6072c90c87ff04f234ecac655e5abc65774657829d057e0f5c1de80d30eda56862fe95a0abc7577465795e12bc60f5c1de8401195e0a7488f91772846310c67286d50dd23c3aaf1c3d7077a1012af0d5dd195e0a9c1eb90faabbf117434e55dd87ce574e0ec8b04ab9f151c83155c58166099aae1c6dd04fd56f63a18157067d54f62ef953cab730fbc413910122d556cea19916503ce01942c45139857e55f47c1876f227156c61d790f6ab2309dc1c5831aaaff2b5c1a68a9ea40f481c38a5533851e1f929d4c7972a5d4da62fe83e52b214ce616080ed0601447eae78c8c8fdf17f406294f103121b3c3928133223d1eee2f795148dc31ba47b941d98dc20f2c4ea89d90f760efc08a81d9181a0eb4ae283712a660afc9b483010e3e1c6c0d187ef18860f6c0f287710c5a4ce23f7c22727521fbc12155338dc21eec0ec8c0d022a0dc41d68c8d07960fbcabf882683b30dc43dd81152b720efc4ec89d503b20afcade5139857e3e0c1ed877103c907661b887bb022a0efc05c8cd513b22754370877301a632343cb85112a6606c418083a1058256c4621829b208644e429480a101661a9c0ec802cab6302e466a85110daa55fc3dc88930dee1adc13795998112036aabfd10120f251646705533822a0efc05c8cd50a2232341b880d317860d342929072a8b3051c0b053f78e4256629d4c7f929de072c9fb4c058e4204741834ad3a9fe33723ddcb75075e43dc370c0d30f761b842848c0d269a335436485250d763d6a3ddd53319ca2dd41d786e1181a023456987bb2bad2b4e606808d13b227541b887cf0fe23014a7494ff28b2335466e85c90e424ea42b18561060e19a429981a3048a090c35b82252a624b9456946e1aa6633944ec89d52ba60f8cada83710dc21c7cad846e187c656cc37086df2afd54ce1b89533057e33941ef873d028a0cfaa99d5332b863392ae2c0890122060c2f08cd4ab87034cae65533aabe33945ba8c432a663034113808d075e0dc41f787a71052174c3e787f119ba301412187212b8954ceaaf8c8d16ea0ebc1b883ef104e20a441687f90f9e225ca748cd52b7654cc04481750ba6337439083072a3e158c0d88cc70992570c5e155bb81f604740b985d319b954ce1b895b913b22754add86b70d7e4b94a99953eab770ef462186d704fa09fc11295bb2b9d576eacd94e8abb31a4ca9f4c0581f6) (q (ReplayFast.packedGroup 6 0x5a6e884827aaca71c849a05627960a0ddcb138b0507ae5094a88840508120ea41dd8c0d18d62dd4b098c8d19c205a41998c4305422f0c0d2834b2ca50cce1138332ac4f2c14ad6c35d2b2f05140b2557f8bf6565a05cc3c10171068e67281d918d65a1c0d18caeaa930decabf9020aa0b177c1e080b32a09068e0d183b9160a50161bb96049be3034caa44bdf879e58fa401c34b2b59068e0d1880301a60f9caa242c79be2501c93191b3102a589a0d1c1a32d3a32bcb4f9405058e2f7c1a58f3b06ee2ac2163c80303b20694b4d808922da0b1ab4fc80317855a76606880301de06940ec96132d3738949318efeacf30f4cb3c481b8daa089c40d480383e2200ab4bc6e92475200e4018ce4ad2b02d40be483d858a20f2401c1d918d65a1c4015689904e4404ab056738e6a14dc2c151f38d2247caac9c5bd2b2559ae1139634aa5f089c1d887c0a7ff0eec99651778dba13fa41ec363249920ae3748696900703bc65783bb07ae0dd420242c78d923dbc0b8ccd50d763032077cbc32a5e03bc0b8880307c6275414d85fd03b2034c8bb8b7518d62764b39850903123c7409985270a4a0b1c6468349078e43bc78b882b10521d643e78f252d121bf4214883d1e310b1e14d83e303ae5a3c39e83632cd64ffc16388332a7559ce1d583af167d54be0b8952f01dd1f760eb836129dd03be0778bc284b7071c13540ef96ea076463588030bfa2c1488b817101de0ea4b39823706f232bcaaf83ef104e20a43fc87cf2d0a53a478b825b04aa097470b8eef1e6606ac32787dd111e1af41148c42acdf127ca5f482b869220aa695c5dd09be5a5426e40ef96ea5a5c0778c4307920ebc1f788290f9e53a466a40ef81de068e0ec8c6a81df310cb4b966f100603bc1d7955f07de20a43e7882703b2034c0d1427582b606220d1c7f926d205a464696891a563c0415e827503455a6633186c2ad2f59cc65755e1ac360e9aacac023003a0342335c437009d0b8e39d9294849f1cf48b040ef81de2dd20d1c5dd0bfa0f943b6827d044a0e9cb0d959481df076463588032cde4da40b8967303b20ecc4ec8c43195e32341e683ef104e20a441687f90f9e225cb2d94e919ba3354b4b80ef2a7e1b3c582837903461d9434c86a72bc21be20d1c37907660f34386875705c6068c10f40ef87ca1db48a085fd0e9603bc1d3958f049e092c33540ef8bba1db4b0d80ef093e171ab4bc5dd079a17f41f2876d018a53c4367827d044a0e9cb0d947f297d59be0ec8c6b100659cc1d983630e7a54fc3678c43195e0f241f788270ff22c140a2966f06815a5621485268b5309f4a0887fb0b521f02b49c7bd29d91d1e3a392948e131c2429c82ca9007200c5e15691858e0cf2b47c29b03ae0f6c8ab5535879654d2b41c55f0ac21c7421f56458a4e3d8a9d4c3e10c6618e43719644a43f0f8414d81d7058a487c8ab480390065a0c9d4817085930b241d3568d8c6618e4371568b8046005405e521fac0e562a401d683243e05c2170c80305c15a26b2d8cdca43f0f541dc829b243d58fe2f7963eabb70ebcaed568398865a0c67242e3857a0d241715687875643dab42c34919195a0eb3986e0ad0317ec94a50ed875e023c87694e8acff06cc111567d8dd2415ab3dd1cb0ecd59e61af8402ace759cc5e150ed8a2243b29c5c3d7271513fe24c84ff09e159de36986d7188959d60d980b704d559ce9198170a28b0f5c8a25671858a0cfab37c1cb04f559b628484eaacd70d8c19e566988d61a048cb5667851e0312b27c6870c7d4b3e1ca833e9f47010c7d192cea90b4fc43fa9484abaf1a9c110550187be1cf413fc7910f1105c6606827f195e2dd4b098bc32c9e07646358171191a0d24a80882d0f7a575a0b8c3b506c61cf40b883ef07922c146218145288d05c61da88290f9e05c407d8b05028a058ab27ccaf076a593a13bc227079209dc3e081cb057653bab0fc28f0569586e29a8533059554061e39500a77f1db41f285fd018a512c0c495fb02b203cc87fc3a721930a4c9df427f84fe2f0a791d37d181909fe5ba961303b209fc64690c90f22339487f8c4305422c14a888ce10e4e1b4c79392f91e4543fe63583b302d230341138b050666544467050c986ea4324b338c42a19330340ec8c6b076605a411383cd160a5444670833319ca0314367961e86670f3436a85ef219109fe1ba8b75181a584c199827f18860a840eb90ff0ea20882199c375181a599c621827f844e58c467281d918d60ecc0b483d70daa586c1e8876b22021fe419982790576072cade827f067943fe0eb82a107ae43fa1c5c38b059e090a913c3cf0e4e489c83c5667854210229d9c73d276558560a2961529dd599632e81c6acc7391c9318f9e84ff1c9467085ef0ef909ee13f838504f55986b2585c123a519ae3a8874b25ca10d4335482b905621c2b2fc71d0e3254eab2ec71d0ed1596e1d985d301fe05ca077c73325ca0b2c21a80ef0ac559663e7882921dd595e39c86a8acab04f416556539c9e498c7d556398d0a1d22402c04d26b50b8e1f4880505c558a6b148c4b069e31d2b14c34b069a314aac6c3d5053a100a38bc71d0c7d1c4e20d84150ab9185e38b86170e2555861e59398aa771b7ca9d5111a3b258e2569c30500920c0a3dcc027003202ea0ecd5612b1a034c56989d513b230342849629195e) (ReplayFast.packedGroup 6 0xc0c0cd959cac6f178426b55c58336067410f52ef83365712055c0ab00590b0616092eea6e30b049b854918c46524252ac5cf0b9a2d9a504ca0914aa06345a84a098322063c5045633ac6628740c68b0eac6706440c789fcac5354fc1f296138aee0622aacc3bd2ab158362e785cb16d957ce1c99160abd30e6c07c558980865622ae2c19d0435560e77782411e65553e330843aaa831984aa7474587be1d14b48531d895e2fc27f5c3af075a2c9a7d2c2f12a813e163b682bf26393df67c28fa504063df27d2c2051f093df60fe8f7c9f0b3e140ff81f51fd53e167d281f91f094db62ff936d1ea627baaaec3bd008e012ca8d554daaba3c727eed54d1fae08147ee554d83fa07e480e5549868e0592a96c1470b0953de0f98eeca90b0eb44aa53ff877e4efe8a09583074d4a0642c8602a43f02bca7551998b9a172c66751778b6a03e2892c01b2a99416e2ef888ca0a70074008812e8e2f1c6438b4e97aa2644ecb0e4e4981261aeca4247f38d761fca6f8ceef0f863cc240dc3cf07621dac40d4279844e09e26ccd357280e365e93184da98a746140b34b91834a3e7a0dac1b527fd2cfe15e952e962b498c40a817a931f4d0c8ff84e0924300dc940480f8bbe06020e4c66303910cd68d981c90cc6135a0d1c25b074d03be077892103460b4608a81bf86e2059a0d1c1a307ca17f40c48921027a54b43b680ef018a06fc9ff833513b24854a78825b101e0f047f28f2905a258a45cd8b9106922e9a168cd971b3204cc39290210eaa1d3c0ad904d20b63a5c33a864509c203540fe805500660b44b31480fa2820e9c359880f219124860d183e52a5a1db407785fd037e4ffc19a81892bf6034c2d180f32a920efc9df83a72256567a19ac1a30eda03bc2fe80c5037e2764b06810107ca062419a898f037e0cd41bc90212c1a2484420d68518d50cd60df81a301de2764b0680d310820f942fe8189289657ec0ac80ed005253c439980c50eda54ec6f886a50bc241340be83352b09263ea0b83bf243e01fc8a08fbe924303bc0df93ff195d130e0d995c486cf177c2af4335898612f482986f5208506fe0d180d3037e58fc0df81a30bfa03bc0698335222e584cb339369078227641b3480f98a61ff6059811302f50d9eb3383e50bfa0624a78898f1c92096a19ac1a307ca17f4077876d066a57ec0c483670b470f94a96944b02b10d9e1e080f301da4abc0bd4335837e068c069961284b70cd43fe41bf834653c4062868b07ca17f407780d307765814afd9667036a0d9c8bb94f72bd106d6a7883bb2c0a0f942fe8189066257ec062876d0ffa0e9c86492af02f6512c8cc40ef8346034c2d180ef101e3d4c4908ac1167e06d458a85fd222e031408094f10d160f940c495fb0e66096c0099555037e54ea12dc13d0d163efcac58c53242601fc9668625224a096a0dfc1bf27361d5435192892be6059a0dacb3f01de203c56089211ea6068c2fe9117018a04041f294f10b46034c1bc8733043608840da86a72a76149cad38e3e967f203c06981a32cce0adc2d18b3f1c9353c4062868b0bfa0f94afd83bd036257a259fc80f01a603bc0d19667056e3d4c1bc892107ca17f40c49117018a0404a7885a30eda2cfc3fe92af131e095410f86a70e9a149c28480051c920b6406a8e629c9303547244ac1923e062c4c6498f86f20f943b691412b1e0e9c972824b2c652486490818b131d203e2d181a307b20ee420290bb080e0a9c1a3835f06ee0dac5668ad715822a7c15e83cd039a53c406287250d9e203a077c0ef1e5150ce009963681df03bc0f881a301a650ccb1fd667056d50ce0d185a3053a034ca96943306ee2102a19c1a30b460ee4a1956278922149a629d58b297d2cfe59f818b18a5584eb3382b4ac1b54b40d147fd81e61c1a2d1c5a3244a1ff258acba703162c523fec1a3018a53c42d18b0503b20f942fe876d222e0624864813d0ff948965ba818b195d487e1b681b704351ff61e192348e0f1c1c16545a3960a068c1ec942518d6068c1ec8b0516ea3034b0994f1018a17f439286cf222e062464681330486310c13ed6672645090e15e83b302d2089c1e6827d09c61fec3fe85a30f9e1fc4406817704860b5c18f5177acce0aca0d1c1a319c9454636b9056a24f17c48bb4f6d87964f9a18ec3cf0e4e58fc912831c899f0ecc2674ddf86f20592267c5d31ed9068e3b581a301a6589c2678347195e062c1e58b75160a449c878918919aa337428885d122a20f84a3485250be24e6424c8ce11bbe22ec296881ea2a3310c36a836506f20adc88f960ca24f0f2c60687dd875a4f92267d6270346034c58289d913aa32bc0c583cb16ea4544284939927ce230c3d487dd21e2133c8938525178641cc90f96288fbb27646068171075a4d341f58c6b06920d3c6468bc32d3e1f728a8c1a32c4e32bc0c58b750796034c62186d52d2e43c466a851123f92d2e32f8722899f068c0c5829b275259246f890f1124245442848b4b20860d242678b3ea43f1b4c0a296752c92415c90a8fe5243e0d02b3ac6d3050e0a3c80a834120fe487e0fd8725229d454614d81452d1e1f740eb834122a2487c39b86ad2ce95a562f081132d2920c64189078ad3f0684b4f5697856a5a5a8d6c3cf0be21b4c8d6569f872a0b14439958aac4f589c1bb8b04ac4f589cb4ec3b92c09))))) (q (q (q (ReplayFast.packedGroup 6 0x4d5a6d5c03101aa01ca169c7550ea20b4c810488f8ade1662169c7510eaa418c3a69081259620fc3da8037111e41ec83982d31daa014c03b807303e2035c727916f1fe607d47d584e584ae55ba169c7510eaa41ec83990630e9a4204965883f050a20d4375888f1be2069c1698d2909190b4e342857720d21aa401b86511b5a36ac0f88215041e3eac7f992a5035a472412883b105a6139c272507b8ea21d54831874d21024b2c41f87b5006e223c0d3868520f61aa40f8820f1fe6482602a8076a0f71d443aa90630e9a4204965883b234e223c6f884870d4e41a42cc8057259620fc3da88350dd615bc76a806b1fe61a0483d8fab006e01cc069920905720acc3e183d52819482612b8e4f01aa3cea83dc03703ea4a940e98075046e09cc06982b29f531a04904488f8eaa1d4423b90628e231c5430e93768e1f09cc12841a78e1e069c352865b0cba1a8c32087550e9a1d4423584771f66428c831803505b206b40c987d90fbe0c3437588a10e221874847857725da3fe49bb8ed890730b7c74c470f8ea21d5432e865b2df2069a35eceef03ea3c0a30fc47720bd185e02081ae88075bf480f41a788061a8c64b86a50d462ed43a8874d0eaa1a8c32e865b0d4a185c1a78fab0ea21d343aa86410d46197432b865b0d4a185c30f834f034e196c3aa874d0ea242047d790628c3f0d3c2ff908120c641ec7d590211be201040d28427107220ec44788a10e1e187c35e84a70a1a12bcb7a8e4f01c614a23cfcfa90a8e3e8230bc64118be185c5da834d28a631fa30bd08120c63eac6f880410c2e1e7c21354538e7a0c1c15f8af1199603ecabe945307963fac5ae959b25c2331aae7c0cb0dcd566e873818f2b354aae3e7887921d14a0627b914ea1c317649f74fa38bb218326f8d5cf2101206e2ee84de8a274a049ef44039f461d443a687550d46197432b865b0d4a5bbc40d89f925563e8c34c87510d0a1d343aa86270d46197432b865b0d4a5bbc201881b2c4229c48708a730a2637c2870d2ab1f461a643a886850e9a1d5431386a30cba195c32d86a52dde100c40d96eb21c2404453685d914d2107c7f381f51f4158862c9859114e65bac53652ab9f461a643a886850e9a1d5431386a30cba195c32d86a52dde100c40d92ab14e65bacb788a6d149216441a58a710e862942955c5950b2629b453889f9180a1d0c524834b14a1438603581649f471a643a886850e9a1d5431386a30cba195c32d86a52dde01bc2014df18a4e41ca201cdf121c2100c5fa8b9118bd37c640d8af11be25a745fa4df194c208dc15983d528522d74b788c5f034a08dcb7f81650d7601ac65b8fa3198e0634af68df090375bdcb7c8bf508120a9461696f118be2bc4b7f86bb196e4fe4955962116ba331cb6981690e861cec63f881b19955c062e085b70ab95aeeb02840907720aca201c3b72d76100ab7fc16500d63e1eb7f81ff03f23e1ab7fcfa703ea3fb2b7ec1ff1f2d5afe2f596beac4317742ae85c12c42038c26f56fb8bba1572955c51d25555be623b8fb303fe418ab7bc2ab21c12976289851714b95bd600290d105b241cab79c4590e864bb27d7c5471f5d3e8e955851d0bb2496415996eb2de6404430683d52dea16f4a1484df1f46059a870c3b921c15bd69f792b70e915bc61db96bb08095bbe3a687510d4a196c3518bb52de25bbab79d6bb28495bc655096eb177a1644a888bc0a20b175c88256eb8bae5baab77cbb51786164c5e0951115415bb635d8b80a55717649558608add715742dd860caaff0f5cabf56e98bae440aa8dc3bd0362546aa41c0130022314a357d4830d861dc43575341857e0d649a056e7854e0ee499f56e587c217f40c4813d2b155b8e1e593e4adc30d241f556df8d0e49dab6ed4711409579634f848a90471dac11388232a2956de1d98172aa630d6caf2551d86f25472a72c20329c9525e01a9496a9e7042cadb4233846654c28b5c3d122d551ee01e947aa78b0ee4a79532b80ce4f121fac1fd07e94bce02f92f29f6b017c7da4309877e5674ae0830895c32b742ca8ae0a64b0f3c6094713875e4c92130c7210e264d9c99582610ac52e7e5cf8593174930761e583c9078e3072b6dca9b0b2a2a5ab6cd11306015b5e2e78926adab053496956d3ada6330c2c78cbcada7164c2ca8cd8a6e34dc44d0858f133d30161b88c04a6e3164c2ca89c09f8706747e15325a64a05d280bc10926e13f667ec81f9202d5b463328442ad9f21e430156cd8d2a18fab65cc3b2d93163c61f568f994a163c655554189aa55024f8d68f13e15b1e0358582ad8b080c0fa9000aa9b553421e56c3875e473ab60c5c10b6e1582940d28111815afe7588602ad7b12bc78c56bb87360e4c18156b9822a059ab5bc5eb0796473ab5ac4af1c395ace0788128ad2f066cb4b55a9877a09a4ad4826cad634e6c7d28d872d5f07f46b056ad87961ecab11d62324355aae2e68bbaa41f0edc90756a9810a0e9ab53c5cf142154f61df953cad4b156c26c42c18a6a0b0278fcf1f03fa3c02b51d3b504ae136ab50c0b72a9a136ab4fc3af02e95a5e0cf8268ad1f16544fa5685ac4648f29b8c53926e159d632c865d0605598e0c68a76ac93196c95c4ae395c2163c571555d95fe163c5804b618b9e17342e58b60aa9b0134aae5509876a542271fce3f2a9958fe1df95c1060a) (q (ReplayFast.packedGroup 6 0x88467e94b90c86191467d8def04ae1354a484cfd83e21bb434c82212e22339c682846d00ae1114a5c866d2dde1cac9eb888511161bac1a181d300f209cc0698cfd0d165a1412c825719ee1bbc67c568583e24f5c4448f5123660b34b8c4cfd8d2e33f402f93449a0b11b4a5c8d05006233a412b91b328ea35c445a8885111647a41a191c300f235cc069868b1ade139c6b484c92d093416b8b915504b21914a3a8d7099cf07c46738d0500665904b8b4ce788da52e433681f10eda339cb8e846d006634348f88d170d16139c6894ce7a97219b4026971f19ce038c12b84c924795c7e236876d2e3b45548cb86430dae09cc37496411bd95c6e2368057088a52e43368669009a1a640f8876f08864ed43918493059a06c417f84c9098e146c673971700ee465c3d882731ea25c663e582b4ae2f35b4b8ac64322a95c4e14786e899cf00c40198ce6a9430134a50571183e21bb434c822129725904b828d671b8a015432186ef1b8e1a2cb888dcaae0b52e433484150ee217142df85b9033647cc34697051bf61bbc0055705a9721a34b828ded1ade190c02a971189021caab82c669083a1bbc37997051ba648449d787eb19ee0d0c018970d8902524a376c6ed1b3a52e4b888d9f0d0e1a34110970d1b415c463768d9d29725c443508da0ae231bb46ce94b91ac601540f8869908da49fc110570f8062035c03a570b88da0154442888b0dd60d0c0e9827300be1cc48be8ceca4ff19b43b696411b461bbc6d292a3110a1bac93f46ed8dda367cb858da103e20e0ab85c2151af530be3698c2eac0f1db4b0346ed8ee21dbc0cd84170dda368432e964e8ddb358c0cd96ef00aa5c2c6d484170d320884376868d2e1b369437796411b451bb6323867f081a01540cc81f10ee21dbc3b6819b0c7e198c3338da31b4e477437e8887110a188437586ab03a61bb46d2570b882e07c43b885c50ede16fc2dc876d0aee160434891f308ba1d2432086a5061a07546d057098dde3692a45c0310c86522ab83c4af23d55c166b48d651ace53346b6570380aa1caab20c7712c815bfe3b8876d29bd590612c9640a71311e49c456fd88c636fab7cc47708d636c2b7bc73f0b055bc63768de4addf16fc1cf8188add7367c02e8d62ada735a402e8dc0ad3b3644b10c6f31b0956fe3798d810d1a3642a5cc7710ede066c20a86690c7d1bb613986eca81b19cc33a8d66a6c3370c2318db4a1a3191c3228dbaa1474ed428c93c2a0ff1994b744fffa24a5552094c129284a04ba7fcc6bb14d11186323846124bd3ece2a386510e293bae32e821504b2070a753c3ff0561378610181fd1dd522a60c594e8913f1b543d9427f87b209fa409c5f707ae062230ec0370c9a109a0d7c03d0ca606ba2ccd3510ade18742cc8715113e218a408c3bd2256563c373471188d641fa2bed40d0ea215f438884771ff2083c81647118ea21d34169940d0afa07c422e868508ee428c81694bd08d63ecc84780350aee064c1898ed88afb1d447ff857d08fa40148dc93608afb3ffc3a893610ea21d347ff8de121a2204c22e85772c4250340f882d3034e1a1423e800503364ed4897853d06a20b6c7539277082a1cd42be95bf0c7d0d46189835110221c4437588a8a1a311f4868481385a61d447ff845d0aee5884189940d03e2069c16c865329724ae429e83510e23204c408889f0dd61c42b10c47d1dbd56fe24f8556a97300bc0c94de19ffe1d4423e8de09fff13347ff54538afa4a3a952c7511f3d3ffe3a893ab2c425034adf8fff0ea21d34a29940d05a600c402a81f108d64a9403880d51ead4a9601881f10f5a46bc45392a5042a52e2b10c46b1cb93ffe2358ffeabcf034c29151dba3b64722adfc20f297311ac81c545388d642faa06c45d26c7069c34286a8a6c311ac23e90aca54b11ac7dd508183f2579a83fc477211d41ee01a8192a0d32504adf898c9c9f127c26e42d385a61d543a8847d08d641cc266906885a70b4c3a887550d0a41ec76a805326c2393c018907f00e645f406b81f126c641ca83fc7510eaa41ec76a940d20d215bc169874d2102069c3d587b123d2469c7d492790b323fcc33c92a520fe1a9c90a5361a8a61d443aa82d3275641cc83d8ed5281a41a42b7874d2102069ca5c92a5111e218443491e90f6a3ea49b080791fe619e40f8921520fd52e6a2987510eaa0b4c83d8ed5281a41a42b780530d4e52e47f9916f204152e67d488490f6a37c47d58dad2041514e3a8875505a64eac83980d91e7550363a88755281a1334839540d8ea21a143a68755034e0b4c83d8485281a4e3c27b9453257236bca5c84c12c42155aa5cc2d3034e12143a8874d0eaa41eca0692b90d0a4e3ca2985510bba36bca5c94e72c4315f493b54b9834e1a1426e928f22ea127c39a920aa8a7503495c85dd220649daa06d0810096013418381631d363eac16f8ac8a54b14f42a592b900963a6a83dc2d30eaa1d4483d9069090a15da83dc2d30eaa1d343a89081034e4a947f9907b0a7a152c74d804b2572122435390731e76184430084e720fe408414786e90e7a447a83dc7510eaa015c169907b10d21ed479d8dab1c9e4eac83984e720fe017c9a29020a54b1d543a8806b041e408283dc7550ea2408416987510eaa3cec2ce85ff0c0241cc24480e10a4d418e10a84e49be300d4a5c4dad84ae) (ReplayFast.packedGroup 6 0x482c01380192cca09846bf82cd1b2a1d343aa859900d6364cafa94a68b33364c68f86510a8e16624afc1f9242123ee17a82171b7237b46fd80370c9a470c4219171253200fc6fc93c91a25224e2729641170a197434c84f7088a085c3b8876f0b7e0e8c2e1819b0d3e18fc9058019038a599412b927b0da6268467488fb0df20dc444991012a5a26cc5ef87bb12fa59444af4ce9804e2514484837125e633e4676921903f233a2979c4af269236e24d0c7710eda268293dc76d13c12e1693d930b25e6085c32e930105ea0e941cf876d0aaa0a645c295f50eba366a5c2cbb70daa2e12985c2170cba4c0493d8d9125e71394291527b842e197498080e11b220bd43b686d7019630ba868c69f0c7d3af63b886c285eb3af493d94b90d0a1a2410b8805059a11749da82f521a24f3c23592d59b96359c40c8d9ea4f70bd4b7c44e5842e17142dc964109ca137a921c2170b8a16e426c94c309ad46fe235847d1b8143462dc85c329f93af624082f51b7b11ac6e149f79ea64db44fb4dad8e1a44ba682c6d91b0d1c3610b85c50b72531c6d684dc85eb120436c84771b6a16fc20b819b0b721dc42e2866923e637a44cf8d6b042e11749da912f100a1c3417a8de68e1b0b3417b8d0485eb0b342e1870d08a60bd4682c8191b411b660cd865d19dd156e36c8620842f085c2ad8d05040e3602682c19b042e267c3318695040e082c6c38d8b0ee21db437786e31b2126863718dec933f1dc43b784172d9925ee3b686e2905732b436e8c228ab7085c103820b0ab6361a376c7710eda3af22adc217040e07c43b8876f0ce611b42ad84150cd2480c37692a30f1a1dc46c594d71b091e363798d908ddb085c2ad94b90d26081c44291e91341156e0f883830ab5099617f82648ab7085c1038d7e88831dbc3b6869306721d2210bc4410426085c6b0424d80921e3210bc6ed0882085c3f391710ab625ec376855b21a21bb410b86eb110a07c4126882a8ab71bb4415846d042e1bac44287eb0686110410981f10ab6490c6c9455b8cd21dbc17b87230ab61d646de482b842e1bac44287eb06861f9c8b886ed0882084c0f8882b133e34126dec4e11a35267e4cf94b8905720ac682c97b1afe4b2c6c9497b8ede0bdc33387230a7a1d646df864708f24b52415c4f712f63414415497b9a0a19d46de897b090636026ded5df299525ee33483a5073216e42e193b511721584136897a933f56fc6c242178dda120410b482b8c8619146f78ddb299a372210bc1f10882084c37682170cea01549938d7e842f1bb42208217042607c43b885c50b7e16e40cd84150cd2267c41591f31b2a53746c987591b3520ae4cf94b9268609cc6c092431b261d3c4154d058cd21dbc17b87230ab61384683499fa97222148f4899f1b221a343458d811343470c6ca499fac42222c1a188850cea01e4069899f19d60354696499fa3d219a49d7807f1b0249e4975805f1a3d20ae3b6882a92f70bd48d946ed8882085c1098d8689ab1d4c6f54441adde1bb426a897b044235ac2208de91b7a01344cf8d051342343a4cfc1f11bd248443f5834300aa095c67a8031133e01c26dec4411b6a00dc0f88de924221fac1a1805508ee01da682d4750ec9268645788191bce0b34a2744418b7e26840cd85b90ee217142208db5082a47cc6e1846b088236d4a5c868b1bca16fc4d0819b0b721dc42e2841523e6370c39f81f10d9633f602f80ed237e01fc67a80310dae59a2365c0551a1e4c3c3d584e71ba2059c07092f28883268420e80371a0a1104a4987ad22e21b2c6f1864d19fa4f54a3a8d0e8d971dc412c86cb28ea129c98f8d0e888310742208d0588ba15dc9b044419bce00dc0f892cb00aa110267ec03700aa07c412b8cf5095e11048f549a180aa07c43b7876d0c4619a46da803719fa370c9b0868113424c8418687490ad208fa67ecdb500aa07c43b8876f0eda15dc2c0845d0e920c344d0932103a219ecb7849a1806e49ea4cfc0d51a7125ee350819b0cba33bc10a86ed0ee21dbca5c863f1b0216fc1cf876d0746170c67e8463133e0cf46ca86a7135a25ec39385831341267e67e84630b72170c3a8874d0d4e15744cf85471c0133f667e8dbd0ea236fa67ecd6503e248443f58847238533be3b8876f082e593a673c0dd2479135626a869904425bbc0f88ce7070611b43398d651a0a11b402b8673110a222c375834303a609cc02f873122fa33ba673c4d50d32088437696ef03e2066c67e8d6500aa339c90886eb110a120433a8d05a54659046db4ce79b621dbc3b68dbd19ce160434885770c821d2422e930a99fb1bb4b7781f10c8e11e467e948b1a0a45c4443869d27ae50346948d729a0b07c43768cfd08f2191cb42834311164f5c6825685806e1bb467e970d1a09522e23c86470ce21a74443888522e21bac9088d05a59635c267ec4790c8e00dc0f887710ede199c67e86710d3a221c442888b22e21bac1a192d523d6484429e84a70e4606dc0d886cb1ada522c03c8ce901a648f267ec66708f2191c3b885c50ede16fc2dc819b1a0a105c31f91f30cda1a74445834319f9341623c8647006e359c9eb888b06865c3267ecd7300aa4e22673c7710b8a16fc2dc8dbd1b62105c8f944d58dda1a64110971119ce07c426a8cfd0c861914b208dee99fb00c48aa4ce799ce156cb8d44d58d32))) (q (ReplayFast.packedGroup 6 0xbd410b84d5297a360226acd9f073e0e8c34286891b96347c6b342618b321b64395826109aa36840fc88351ad5135639586d90b3236d417a84d51bce4b2c2a3883b234e37ac3b683ff0f2e17fc2ce42618e56166436c8db50076085c33384d51bce09846da4667806e193436c82f5042e368441a8d6b00aa524c47487ad1bce45c433393c91a0e00fc9a98e0a906b085c14393868e571b646c38599800e20d42cc8db12dfe36e22ccc835000e16646e380370076190c00382f50ee21db46c08ce91ace50340fe8055111e367c3958dcb0d164524372488f800e0bd426a848f1b91166601b883505ea1db42cc84d52dfe37e46fe8d9107fe1e5c2ff8fae8b33105c41a803b0c860bd43b8876f0b72170c0cd96ff1b4a223c31f86670aba081417a8da503361dbc3b884170c86223c31f86671bf2151c2cc488f8d2a1a446b797031bf520d6377803a8d8f09cc9a144d5842e1dbc47d403b800e00ec245cdc52c82360201dc6d911261dc43b694df007659046db8ded0cde00dc2458db705ea085c2478def279209c4688448fa5f64a62245d64112fa07f46b6869502065bba01dc19b00765abc4cf86631b1500ee6bf803b0c8e0bd49dd8d9080770bd410b888722e2362ca618ceb0076533c2538cf684c316e42e1855d0a8e2ef2003c2612486001c247848b1ba21dc43b68d8509aa374c3778dd9170a07f46b4448b84c2490c32e8ebd0cba123c2458261088a0bd410b87710ede066c6e986c70c7e1a143448ddd2da620d4679956f04ae361241ac64d1a0e20d48f492ba8d8f123c1308dd30d8e3764245865d2486085c3b6888f26a633cc25786d31379223e247888e8d8f1dc4341897a891f1dc43b6848f11ae123c3638d870eda5c4a363c48f0d8e33a4130924319ee001c37a81fd1ad91b1e130924319ee1bd46c5448f89ce09842459243091e37946c8865d19ee37b432682f5042e4d4c67c803b1a0e20fc3da805701ae01ca247c4e704c2490c67b86f51bd9122e13092430ee2123c6da865d0916123c6da82611b661dc43b686f111ae36e226ac7710cc61b1a247c2611b66001c10b84e71b7248540fe8d6489171b0c6db400784c2001c921877109165a646db448b84c2001c6d9848b0dea36d2245c65d04c2001c6d987710ede066c3788db90d06581c31f400784c2490c17a82170ee21dbc0cd848b09aa197400384a921a22eb2003c4d50cba123c07d826105ea085c5c596110ede1c8c3a682cd1bba15240034b8b81f616e42e18565172d1356245848f01f6098492182170b72170c26a86670aca2e2c37a8b979bb615345de4b8b9ba2379c254854d1771135624582612486085c26a8dd109522eea26ac48b0dea122c326826105ea085c447935319e61354683488f84c23612245c26124861dc424596991ba5122e24780fb04c2111417a82170ee21dbc0cd96110916199c2a48baf127a223a245c48f01f65844130844505ea085c5c58699091615245d74b8b891e03ecb0882612486111417a821717161f8c2a68baf091633dc6894b8b81f6085c1cc85b9011212ac0c18bb91622153407f8de717162a641b88b9689ab45c44438460891f085c2dc85c309aa4f242ae848e8fc7085c6f794c319f5123e10b84d500920984921844505ea1f8c65f8cf32616123c5d684af1ba6504c6c2530b842e4f246ed82f50ee21dbc0cd865d261e374c25790d126154c3e32e8ebca1a324ec8684cbf84c232fc6c2530b8a8e2eba65fc261088a0bd410b8cbf26a5341e01d970699ef1dc4b4c47e384c2490c68384a9095633dc3f14d138cba085c3b8876f033637bca53863f0d0634362738dec99ef085c32e8cf729864d4c6c54cf78cba1dc43618cf6972f369c10b893b0ee21dbc1cf83a30336197431f86890d0a0cf46b88dff062a2e5a683c21704c2490c49d82f5175a11143b8876f0336122c32e90d089ab098422282f5042e066c26a8cbf8cba122c5da44d5888a1dc43b785bf0b8613542c18d170ada24fc5d8888fabca18fa26acd0d0ee21db427388b71a25098626a82610fc7111417a821709222ed22ccc21717791356130844505ea085c3b784910b3236d402b84d50cce4f24b088d0f0e461f8c2a482f702c621946d08de903f201ac6b544d584c216646da803705ea085c6f38547259620d441d883f23d2469c3da91c3111e37a4691806b1ad6524c26a8da08b3316640fe8d651afe33a4b208db90dde36da2ccc20504c2085c3b7930b0b3223ee33393c905ee5844391459984c2111424882052616085c2dc85c30aba1664331964113421db468387e306ee116c3e38d9a8b33170c2dc855d04c2111424882f50b324c3c6c945998b8616e42ae8261088a124417a876d0b3237bc2a381fd197e35b467486d31bd916662e185b90aba09842228491040a4c2c47d859905ea4c3e2a38cbc91f71bbc6748dfd0ea623ea985d5f72c8207f44be8d630dde33a46d240078ada001c43252f3840a2ed293dc69303f235aa908c057261d347e19e81f923cd33a63b8876d170b0a24b0149a180924dea4bec2051b45224e6f196411b0d194610293e28b3307f46b84261970a224c2cc85bf088a170c39285830cba085c3b8876f0b72066c34f863f2416009c00c966504c235fc2b689c10a92151c68393c91b2516664498b850cba0bd410b87710ede16e40cd869f0c7e) (q (ReplayFast.packedGroup 6 0x43bc413882922021f3c3bd90e70a86152443584e920bd26b620a87210ac60474484483b8bd64f7a412c7512a7d1b6636c8e1e817b2094928882521c202f428f89f68db3035472140bd8032209436c8027017a1db446f883b171638944d689b89717006401380bd1716008401380d12cce391a5c5c0d511bd26b604789268db3176c36c489b853a45a2412cb8b0d32082c5d784f7135a26a44f089b90a3e17c436988df0df213fc412889a935b2ebc31b86310dc62e2c10586290832105420d85d90a321aa44d681f10da617dc30685c70eae1d740038db91bf2369404a8d56975f105c20a848d13ed2eb63c78b97ab9e03125c5d49f13ed2e1672e856d1ced27de10589a8937b17cc2c2497d86d2483a4bdc5f71277176c30648fba9a21b9246bc1170e4522ce3a580c48d970f84a34461f8b6605fa105c415082e22c4365845d0c6218a423584770d52235c30f87110afa1d5c846908b13b21bf40f8847708d6105c20a85930b2a22cc7fa820b1f5a00d432988a705b2481a46bc415082e22c43ae8710916311ac240847721091f2e2fc87ca91270c548ed46cb8d96105420b96f910761c42447c7912789210e3698f5c9077106420d86050c0e171a365c4770d9520d628f921c902f0f840c447e3855206c413547cb882e106ca57478d811e37ca395c417082a1a9c248471587960fb2387c4ad1e851c363ea85b08db31db42fa91328d97105c20a847d08d6420a355c32b1161109e344930286ab014c01a949485eb1934683426184c23acc2b88f5484c315bc2b68eb6842f085c74085471d0d085e2a585491e8d00ee0208426800f001c01d8261042e14f4386421784c200ec00394b905ea085c6e886d90d0a1a241aa421784c200ec00394b905ea085c6ec868d0d1e1a2c1aacdc12da621946ee4217807609846c2803b04c2085c00394c70dde374a130c0070e1e120c36586ab06aa085c003880504c20bdc9e494b90b7e170c39096f7040a2ef45e0858f02ce2a7a387c261042e001c38788048d971aac10b8007100a098417b82cd297219a420a82f50ee217142df85b903361b2c38a86d9133e47cc6b588191bd11c566e1848909a91b2e3558217000e201413082f727920b34a5c935705ea0e941cc8715276a4f0c24484c9098e09b467a80570d9635ac3498de9238621243da8dab1a711b2e6878033228607e440c8d23047e37a42b4868b0d96379238ac217000e201439082608d57085c003880504c20bdca5c82f50d56368436c86850d12122426a8da92dd64ed429e88648d57085c003880504c20bdc3558d9f09061c3e39093b48d57085c13093c9000e201417b8d09006619a420a82f50ee21dbc02b86ab1b52470c43288490a7a1ed49e184e100ee131c6b1897d24065c22355c057042e0984003880505ee52e417a86931ac607f493f8d7a86ab085c003880504c21c848514261842e001c402935704c219a44d085b90b86158485193b52786146c05c836b0eda1e5c1b889f71a89098600394b90cda085c40282cd26ae0bd41d2839904c24ed49e184890a361324263826d06aa368467a80310c9635ac0fc9493232e1ec41398f510f960ada325c6930ec90d5617a80072972098485193b509124f0c26382170c9608143368805059a1db43b4879707ce0d5440b8f51068622248be92e725461f8a325cda30d561d92130c007297219b410b8805059a0bd429e864b0912120c3878da11b4e367c322805704c236a43498d6303fa22d44428d7b23d25c2c93c8d208e1f001c325848309120e6410b880507460c1408e853d0e1e1c541028aa08e2b001ca5c86930d160e6410b880507460c1433682f51b8637946b5935119fa348a387c0070c961224395464b842e001c40294b905ea532c325870f0e2a085c17a92f28e2b1c3c6d191c70d571a2cb84464b842e001c402839907460c1408e94cb0a7a52e433682f50db21a0c34286890e2a367c6d18da51b52358c20786ab238606644218da70c961bf43104715952e1a2434284d503f2015c4328d728e1f0e641d18305023a368454b927b238d1c369e1870d1b09199e22685828b33182c3cb44e59b8e15b46fd448b9b0215b46ca42618dfa4aec90b87148077139400382170076098424586d91a0a531c6f14261842e001c01d84e504c23714a638d8084c3098427b80070b321c3433393c284c3098401d870f1a0a3602387c261007636042ccc00729721a343c64261807613940038669042e066ca638dc51b461b644cf8de3040a5c1201dc4e509ee001ca5c8217088a00ec6d694c71a1a1a0c249403b8ee2001c20a876f0cd200ec90194b90d121e34130403b906a015c27280072972085c40282f50eda362c6b094c319d600c401d8d870f1a166403a87ab0dd61c3c374403b8d0600ea41ac4e5042e035c6c594c319d51cae10b91c71009139600394b90dea13943788d870d063642272c4f7042e001c40282cd297236b438693c30cce1bc439584930d1a1392395c6830d0a1a246fd8da5103235ba333c0070cd2013410b85b90b8652d22ccc3a5073e5ac4afb44e58dea1bc46f244af9b8609862738de48077139c6c840078b32001c1308dc300761d746e7403b800e199c34f80071b3e197401d87710ede066c31f872b1b0219740038db1042e13949a9893b095e33c2395c00703f236048b78d668ccf) (ReplayFast.packedGroup 6 0x36bc0038d5d12130d0ca4b48479b5e001c6ae81ff1aea014403d87eb108e470c0318dce92071a2c3b7876d0e9215a422584690afa37aa46fc39f07461c9419e91e6918b001c6ae88c503fe36ba462c01903e2001c6ae87710ede16fc2dc85c3040607d46f58d75033a01b43448d270c7e1d6c32d8e011b7e15749b1854708ee380c2c3857119750e966df8df7000e35741d285c5073216e4680826f09be090498e40f181e244d43c2c39302fd0fce28383f28e5701349ab913f26b513a60d386a8848b069412240ab8032027c055441b8032029c92e441595362a7c2c78a9c86cf5af470a420b95c62b9205ec3ab2771006674d80bd0032249a05ec3670179006600c89091206274200cc0bd04161e1420a85e7003226a4274872b12e2106c4a247cb8a0e473a20bc3dd028a0d6488a40bd921202f44ec8903123a274220ac0bd13b224243e5890311be23141b38d0d1226274c4d984fb0f0a105c20a937109221b4cab086992299244e3e588c506ce1e14489858f2ac22722489c7cb118a0d9c45f88971226105c20a84910a0a1a642c789c90da61be2489c909120623141b3937091bf237c3c248c58f0a02f44ec818f124d0d9e1b389088fc744048b547858032265238ac74311a118de2fa87848c530ebc38a441983fe248213ac5b90b7e183a00cc913041609d420c801905560ee405e862907ae10044628417082a26a43ae84908c53106400c82ab0c6e18a405693f91a26186436187e326b22684135491388320ee400c863185564e2a13ac0bd13b2141413a8913017a276400c85e92dae180c43b80cb220245ac4b2427587ae106400c82ab0772100431b862927f209d4318491392262782318c6c307ae106400c82ab0772100431480ad1a26186413587e3134100664848419130e006446a908a80570a7413340278bd65452010c3d1113d006620c83b9130e18c400c83d5053a08ac8ac8e812ae9006620c86310056008400c8027231e5b9c7e148d587aa0a748ab427587ae02b444686190b6609d220cc4191211206e0fa820320191ee66748efe8c77488475981f32c2d1066ad689b9175e02f431b862908320d9c3dc86c51036149220cc0bd13b233dca88893d06ee10644dc88d5031a18ec48ec58f138d18ee00c8629038a18ec20a897f138224746d6872312d6254c1a5879e927b24fc2c7893c92630a1c8424419937233dc314908b175e02f431b86310042106420a8931050e4b7480e91170f7216ccb21852492630ddca888913003218a467b81c5082e24c4a778145057e25144ac89d112e2069475649318c6218ec3a4908d1dde3bf4af68930a11b18c431d8749211a3ce478981f31289423665f8930a117008401380d09b5b00640138dac90470f444114cf78e5626e45d780bd0a4d26e64dc80e1175d27de1db8cf693732ebc4fb851b137218dc31486c5017a27643e5898713c21b4c8275085a59e4cfa80ec3bb267d40161dd92289e8f1aec99d4f4383ea401275ec3d10dba441a4a3c0071a9a151c6ac4931928e24fc39389309d673f5c0fb901c9d3702f44ec4e8186ba3aba4a9c93f12d606944a947b3879e1eca73bc3b92715387e25584a91c3d26e64ac86bb1371206e20c84151035392687885249bf30f241f74df38772437a6eecf3f2d6a3d6a6e0c47328a935a61da8e48930f18dc31889130dc526161dd8400922702f44ec87cb8f962422468c363288d1f2e10587cb130a26a23e5c3e50f96082c6b4872b11a206440c689871bba244a6b4c7cb1ad21e446e04d698f9635a46e0c99511bf064446f4d6986ee1024b3396ba930b18dc3188417082a032c24886e7104b209406247cb8f9627442c7820b13521cac4a287cb13a2179c4c289271be617fc3148019082a271c6b68971038e106c4ca8df91b8217746b44df986ee082c4d4872b128a105c01084152646124415291cb197d370610589a9082e1054292848c8837082c4d4841b1b8137ce4c2820b0f96106c3c8892713a226544d485e70e5625142c784e9138e25c46e0c34f06fa20a441787cf10b2439ca8780fb2c9626e24c2c76d130a17f46e0498593ee1cac6f687cb13a226544dc89450bce543c44087a929ea4ecc4c24ded87b2377252ec50d14b937763c894289bb7213c43d4dd9888e13aa2b2c5b30ac9374e1f2944a9b8f07d40024dc18bc244ca6dcc5dd0ac936ce1ef85fd031253c419884089b5b4d3405f94169b570f740a291149adb1c84a914d698eda583a1b3c11706cd240e20b841b1205344e01580190782344a68fc2cb21fd344e056905b025a05ea688c4fd27d5343631b8629083210542f080af09be22343624d078bc202bc0c14367882a106c1b34357876e0d5a682c3e528d133f62f0943699f70ddc0b34cf987ca5552481c5fb2a5923ce89d817286af0afc1ab830491cb0afc1ab83d3067523164728903031a063c46293c511e533de1eb940a99e70dbc0d8830699d307d478a4cbfabda1af25dcc34f06f92e2e1ef95308a870dc42a149ad8a0a180a2a1c11528b113a610585ff082e26a44ca89ad138e163c48489d10e560dc43e596d5128a26141a684e9124e04542a187971d35150e20b89090b1e2744b6a8985041626a43958945069a10542a48f2a89d3163c4e887cb13c20f2c2f5876b082e2424b6a8985041626a43958945069a172c20a8169075e)))) (q (q (ReplayFast.packedGroup 6 0x37a419e83151739064e6b580071aa600d46d081ff0aee348c189874b0326379a17cc05b00e2074c6b58007043e36846a981ff073e0e8c46f8de905f215dc691833b11910be60388da100b6074c6b580071aa607fc10f88df1bd21db45db92810ee21db445b833083a716fc1cf8189033a019417c8577133e074c23b832e83a736840e9832f9b6a19943b241d38032001c6a981ff26d602546878de701da197c6f18bb303a50be60038d53006a36840ff8dc300ae36f403b87ad0f5646bc8f488a71bce1d2c95d8de883a733d40219236832f4a2c8fd970e80e3016c17c8459032e001c6a9876d006a361c1ff87970eb21d4c2ff8d391bce37a432986fd0afa370cb7f8de50cee11ec23b8db5065e0d546b5805503ea01c43d687ab235e1bac8f281d3046e09cc07082b486ab16fc2e18354865f035467a832f061511eeb7f8de5000e354c32980350eda16647d78d6b01c20c2c6da847b0c46035445c8cf48afb015c23592c48ab701546f8432f8c4622e20cbc45905f2016c2be81971ac21d4c197855b04063654240949d110a47a48e191951b01065e19781970ab6001c3b681cb0cea07dc10e87590ea6364c6ca86fd090224dc5db869d110e221431086eb0cf24d0c36d8d908cf347a43b896ff1b0248347d4868b091515f602d8459065e156c1ff857d090207dc33a869d110e221444591af0dd60d0c0fb8055006a4d0c6f8879d04e6034c8d5457d80b60ffc3b684590f2e17fc3a9832f0ab612042df839f0312166402f8d73095e5394a4e8d671112469c8d285690b350cbe003876d1a920ffc3cb87590ea617fc19784810b320e642df839f0312038402f857d04e648ac15a432f800e16641978d468b3308342df839f0312018414394b6865f072c0038d5b0eda120402a857d258a09cc6a794b1065d156e3ac858c895f001c0fe82031a8d116602d82f9095e116223dc0550cf6065c6f88a63119e156c3d6445988b2361c6c2847b08b2361c0038d491ac207dc10e8bb48b1b001c32486451ab115f60038d471ab2356c0fe934323f25372257c6ed05f212bcb4e8d86895f016c22cc5bf0b721db422c4355a5860d5222cc3ff0b310d562c38458866312bc6e8432f80ba355a17cc75d00b508460038d6103ea35220f0c6d70da6310202ec6d7185d016e46282f91b9e11ac1978deb05f2373c0f0805b0eaa15b4701405b865e37ac17c8dcf03c20cc41088dfd0cf2016c42487ed06aa35d402e81d31b360864247c76d0dba2eda1aac5bf0b8601b42c2405b9f52112c6ba805b00da349a108c32f1bd60be46e781e1176a1a0c3b8876d042235d4340805d1f5221243f688fa86630cbc6f581e1176208646cd432f85f2373c2df876d0b8611a41978dfd0662380c2c1856d0da63312198c0071aba080c17c8dcf03c211a433980071aba19243a7869d1c02221c44291af23d251ec93c8d1b1a4e056c076833100be05642b494a2865f0be46e784690ce607840038d5d0ede1db41aa8d750d1e123c197874f0e9238042b4820329464a8445a448f85f2373c23485bf0b86380c2c183a58ada330a1aac469000e357432481f700ba0d54701949d25424aea1aac05d000e35740fb84690ce619249eb81d5110a0c348f4890285f323141aa8e030b7e0e7c1d185c30afa36fc17c8d270b0e15c422c8d75068a0c6423b8c7a85f315f41aa8e0305f210946f542f9800e35746df8655008207843b7867108ea123c13891dd1c02346c44382f901da056c8b88e8f0076010c29e8b4b074915f62be86871bd612041aa857d0d2a1a1c3b08d748afb0d5470180071aba16fc2e1857d1bd619242c6949d110a1bac4238d270b0e4a3422c8d74908f0d542be858d03c21d846ba81031b351d860038d5d1c0637ac324949d006a222c1a192088b1b15f42408dea8afb1dc43b7865b08db482c8d143558b7e0e7cb0941e1800e35746d781ff03c211b42be8deb0c9216344238dcf0aee349c240805306aa53641a18d75111648c4b79869d044619bc1448dfc8b1b001c6ae857d1bd616348ca94e51b9d16362be8e030ec237ac6d780071aba07fc6ba821f12be237c3f38479235e36fc8bd91131a3515f62be8763003215f47018daf000e35740ff80350ee21dbc32c858d0c7e33bc3448dcf291e35d22c6c57d1c0636bc23680071aba06746ba8315103225dc16b84771a36444c6df457d803236bc0038d5d0ee21dbc1cc83a30d0a069c3a6857d0c7e380418182d912d111b6489858d08da373c22c839f074652ac2bb8766922716340ce846d1b9e267c6d780071aba07fc01a86590cb638046df88a70fc246c4965446d803216340ce87710ede211c6f586890c7e11b41078d9a908f001ca728d5c8b1b0c346d780071aba07fc1cf83a31aea0cf419d85770b1907866d780071aba07fc1cf83a303c20c340308d750676019c2c6cdcf239224243f5446d9b5e001c6ae81ff07320e8c32c865b2cea3804b7e82d9171107866d780071aba07fc3b8876f0b7e170c423806900ca373c69389131c06163418b8573173231ec0f096fd08da482c32d8dea922701a46e780071aba1dc43b786932416069ca728dea908f0064028801f1b5e1dc42e285bf0b7235d44238e031226373c03391f31a4e069c3b48665062637ac97f8dbe922735d46d780071aba07fc34089130fd64ddc02f8d269227) (q (ReplayFast.packedGroup 6 0x52ec990425384a6098c1d3493d8d0a1aa43aa821a926f191c02a81fd27b24e22495c03708e60154a44492780fe010c00c4921876e506248ec73d2a05244e03191a492131ab434683a4920717cc7e0460f8bb2147430748fba48e3b920a4c13f029202aa14bc0df2479006600c829691d30064b7248df803255fa464c0192905231600c963e8613006418448b98032556245bc0192b81211e00c8c52903300649df47c980324ffa3b0c0192b111cde00c959c8e2f006438b46ed803258f236dc0191f7d079600c81e48d1f0064a9d46818032597a33cc0192aed19de00c90da8cbf0064ac54651803244e2325c0192a0d18fe00c92e48c4300649d1459980321cda272c0190f91135600c9478891f00648c2448b8032461a04ec0190139109e00c8fb487eb006490943a5803218fa016c01900590e0e2399624866319d402a81ff006a01dc324911c84bf097c67342f9a34618b425241db80aa0fd42ad41d380924d7a0c9c207125502560038da91ab60b646ff4071a2462b72020c6710cde37ea01dc03b032601c400382050406352a01dc427232a006401d848b084e06740c9869900e2001c3b885c50ede16fc2dc85c300824a44339809503a61a4c31f88990c820cc492f804b110a47a493c8d1d245e03b4ac541d38032170c2e280070b7e16e4948805b033a1dc43b7876d0b062ec466287650cca480c31f8d5703b630aa04ac4270082170c2e280070b7e16e4948805b00e2064c01d848b0d320e641d180950e4a160c62d96d90ec902562138041000e01c401d848b033a1dc41cc83a31ab61a4c44c830318bd016e00385690ada15bc6ad84411a39010600c80710326109c01d848b033a001c3b8876f073216fc3b683a30b8619240208665222618fc180866d0d261a742c18887235e016c5c48c6118b606b40ef803d18921c9c68b405b803201c4213848b0ede1dc40ce803b0082199431f91130b8616fc349858300b60e946cf82d71a15016e0e98da8808300640c98071084e00ec0ce86990ee21dbc02086610c9618fa020c07103261924213848b0d3201046d18dc51bde19cc92f82d9110e22148d791e90eca06b493c80011a4a112c2b484408083006403881930c92109c01d848b033a010417c83310ce6497c0258887110a222c8d791e9068606ac93c949719da348403292388083001c1d1839900e20c0c2458c5e8077122c0c9807100b6123c26a8649007636746d8820124be2424445403b8076367c10183828077192410080950706372427280410c921dbc8b891af00764bf4a4c81ad0a7a0b34391865f0d763712272c887293a1d2c6e544d5800e17142df85b90b8635349488647000e19446a5448fa32a109a245c4810325109e0c9848103261a640388007043e2ed4003848b084e352a245c007040207ec6a3447b869243ba236d2551a55109e10081f71ac50be66e482d91b3d083e63186bb17a9064e0c982f900b601c4213820f03e2001c236848f08f6122c6ac448f800e11f42358005099a353a245c0071a8e01546a585c50b7e16e42e188e91a9a196c245929123e21d446ad448b800e351c6a5839f07461d44677833d1ab60c544bb446d83260be402d8071084e083c0f8803508da11ec3a88599091636a42478d72891700d424587510b321a1c00383a307320c0c26a84e505b220622cccda71ae237fca4991ff12bd13966b882d9012a25a46b2865b19dd135601a8da71ac6015426a87ad00ed135600c87710ede45c494c8d9d0cb6269431f448b806a122c6cf8d63047e15b43a88da8891700d42458dc91ace123e45387db2925122e01a8057292e1eb43d591af23d2229c95d87511bfd11ee0c9875700b511b60c982f900b601c4213820f03e211b4b7c91bf27561d5c01a846b1b92367c69a8d6719e2229c02a80d5291911b60c982f900b601c421386a50ede1a1c3b8846c884f4d8c3ab847b091611f42138bb503fe07d48ca8d62884f170c2df8583000e0e8c1cc8303084e07fc5c48bb105b237fc2b68dc8884f170c2df8583091e16e46d48d9f0ada2ec465d81f50aba109c6b1448f8a7a123c6d3854b0a8e34246ce804b2c91123e0ff8bb48917001c2e285bf0b72170c6ad847d0916160c1d29290891713dc00385c50b72170c11c94c10aba35344a384d71aaa12a465a447ba6c6001c23d8d4b000a356c245847708d6353411c8d4e8917001c2e285bf0b72170c8b784cd1a8e4a440fc91f088f71d5c9b1803508f6196c11c93010d521a24247848b03fe07d46b1448f891e11ac6cf448f88d6372416c92d489170e8c1cf8689067a170c2df85830eda2edc26a8bb1172a1c9c2728da91ae6123cb34447b88f607fc0fa916f1ac511ee3ab800707460e641819363091611ec6dd8dff08ee45bc46f8d7088f70b645c942f98326016c038847b0eae16e42e182f90cb615746c983551afe151c23b8c58891716645da42f98ede1dc417c848b0c661aa2245c0190ede1dc417c875108f61d5c2df85c319de18fc2c1868906aa122cafa8b8e85f3006497782f88b3311dc6ce447b800e0e641d184598eae0c0a1aac0071af6352416c8d928663001c1988d4b1ab20b6c68143319a2a0b6416f8d08865f001c6a48ceb0482362a17cc6a125ed074e0038d5b05ae345a0c9c0071aa601c46d0805b073e0e8c0ff81d3043e35ac17c8dbd0326) (ReplayFast.packedGroup 6 0x22ec8b542dd85ba0e64203891906ea0b743ae890f1285246616e83990801243e0ce819b1b0e35240fb8d6091fb23f44aa490d86d6100247ec6bb13690b7616e840906ea4c8c0ce819b2c12239a16ec19f03420e9c1fd83b7033a06840cd890d0c761e443a8833d120a059409982dd129625344ad834b057a489ca88895085bb066c4b78983034a0d2c7c64029802e00a409782dd02ce23f2486c3fb25de250a476cf9b03ea3f8a471c751067923660fc8f7a8a9b067c0d083b9074d0b7611d82dd0a9a23b4487896d031e33ec4b3454d8a9a24141bb88d90b1e057c0a3898b031e246246cc37706ca18cc00f891f1302263415e818b11b2238c0af8133028e272c496917f06ca26043158017121a124c28d8442925b0d1c3ae875529e2489c4ed490d891a124427b86990eba1d54a7889db0e4e453a471c9a302be051c2c889ca8a9b059c48242dd85ba238c2a6837918b223b22a6c2dd11c618ac0ce80170336087c35392b9121a24b479b854d1e5524b616b8c7a921b3bec2a68ef091c7238c0cd890d0a963bea486c19d0a9607d478848e3925a03fc48642dd833a066c73c8e7b1d0e316c47188e7125a243416c82dd2cb639fc3e78365173220a4877892e91c7066c73c8e8711c60d1c16c8c7b82ce23b2471ce87033639e473f837906ea0d8c47688e311e223bc16e96592cb5316e0fa8e7898b303fc4714c538bee4142624c43f0abd30be28f922c98571e54a854bb78bb2147490e4b89a1e647b25a5c7a923d91f661cc817e847724143ec823b12f6248a11dc78f0f2a08ec4c8896f13ba0eac1e5968927711f665a5878f13ba2d2c3ca87d92b6226424cbc5d9268d23de6f08f0b03ea3bda3eccb4b0f1e1e5411d8b890316259c4cb85f725c225cc47b82bd176e0f843ec4bb7a8d206244c58133244d2d2e11d8b89176e062c5a58990976f06740cd87b896970ddc5a5423b928608ec5c48bb70fb12ebe31c862b21e20f043619696847730ac1bc86390c561b145d792e124ce066c4b7895513060f1c1a482bd203e3e341f58d771af208ec8f74baf86f206740cd821f1712034c5d782b506f2067c0d086a702ca059c01d83e1028e0e9c1e18117134a27342c889c298572ebc4c84bb786f20a6c9774bb18f1e50c25d7c3790f2a2d2e0b38b4b2a152e265c48b8e97330de41bb89329697005c0148b4a971f18cc315819d0336264446d879506ee48b4755851f12861aa47be4b898c56067400b80290c7a25bc46d83ab25c2032c4c1896106920f1c5c486130bae176c39189c3025e248c07f8b8f039a250c5cac37902cd2e3e74a85471d252e269f793e513b92d2e2eb85db025d2b960ce819b15c73e340fa8fd695bb1f8c8f64a9d86f24bba54dc5d727dd25263c78dd292730d8c35387649253146430448f786960d3c4b948eb829a4732442c8c127311f9e3e093c08aef209c8f642e38bf20b8a19dc5190c21000632493d703aa221c000934e82f31464927403982f222143f3803901a6066c0ce821b043e07c40d0830d0d4e0cec15a83db249a0cf42bb89a511d611ac79648eb833611ac83d8ef28677067400b81a10336009418683d3067a0cec3a88577256e0eec05d8e111c26385c70d82d923b505e61ee8178817f005c01280bb269602fa0bcc8eb02f121fe16b887f22f523ae0ce888503420cf43f3874d2b8905e67928025002e221400f80d30072388405d88c51a7a23ac79b82b503363bec69e819f03420f6c1d381791d0e0b5c4b7488586c61f9e4a187e70072034c0ce80170336009444280bb11ee0ae41e983bb228257b469948f7953a3c5a442c19d0336384470981f31c2d1f9e3f3836511cd1f9e069835f05722b8a01cc0390fb3034c35ec01f004a034201cc039012223dc35e80d30fce1f6431c862b03361b1415c83632b051f9e9d483db007218ac0ce819f03361f9c572915b05311f9e47b803915ba0f6c0cd9583051e55b23ecc2a115360eec49c40398d7a24a41b183dd0fce067447b8f0303363bbc35e86390c560684186833d067600e43ec86eb23923cb42bb86c5110900e601c91e50f3a194c798874d1e6d1f9e0cd88f71dde067478186bd0c7218ac186827312921f9c8d781ab0d8a3cca4a4c00903a122164a4845d125218e4319819d03360c3439e86a712b61b9436a8f6b1df23c3c7b2864f0cea221434e48f791ee2412572cf2104823bb256ec6390c561b1249cc089153653ac49c48f7868e06740d094ee8d7b2b7435e48eb87a60eec8a046bd95c623ac47b819d03361af247bc1f101a623dc1ae82b893c3371c78448f781222b9404489e122da23da572c0d303e20ae2475c19d03361af41b288ea95c70674780819b03ea3bb256ec19d033657b254ec19d033653dc7804a9b9252023448649e191c6023447549d989fa4d724e9c1b30435274634392d693933fe451849c79ada44bc60249c1823a5ba24dcd0510e4526ce2fb860e93530f2474b49958bda140c4c3c44709e525fe2fe8cf892ef0f844a2493f8f1e24fa4b8c3d5054243ea4b5c3bb0bb611544ac817e92d357ec32549658a7205442c34023804600744624959924e204a3c4c5f50f260f643c44629875e23cc31449538ac252942ae47e38fc6209a4a3c6031bb612c2442c887110a46bc37591e500024c824a2c5f70032062249fc5db2835098e01a81f500aa))) (q (ReplayFast.packedGroup 6 0x2c0189714906f08342418f61106e076a43fc1f124323c9a41bc20d09063d8479394c51aa9083610683470d32064c8898764841b064c79c820d1dfa18562ad821384263c9a106cf390c2a21fc789820d1e4d185643f8f131146185441b48a3a9ca0d949768f5490ff00d430a819322263dd4322805509024a0c9eb483789022a5a30ac19303e2081479c855b04063bf22adc6691341076e3798f7083273c9c0ed8f671d1212042ad8f550c2a3ce443f88a31dfa01349db81931eea3c4c32281fd106d228e0ed8f671e4e156c7aa86151e7221fc2408e890c92080c45188371e25228e0ed8f6704063c9c2ad8f550c2a3ce424092c300d208340af9219152e3dc424186f31ec121fe33a866f1e263dc4034820d243118562ad8f5503b63d9c2408f271d12081430a8efd0662228c43f8f130cde0c347b8828922c918560ed8f67040a156c7aa84811e4e3a240c98f130cea13841a1888b2546002c12c94cd1ec21bcc30a455b9d12076c7b3848100663c9c339855b1e72081490888a30f56455477e86eb0c86002ca638259040e3c4c12886d70c2b49047b8455b83b63d9c3398e89090200cc79394e51dfa01349db8f750c8a152c8aa935103fa3adc78980650411134e8ca8f12895b03440c296a8842b120c18541db9d12076c008806300c23d547898033020a3bf4793821526de59946a9846b09a647dc7d441db9a86076c77e91b71eaa34f4789804d1d1200cc2358f27042a504c831936f2cca002c711823704aa092c26987ad0f561ec43db91e9234e3ea4130855b1ec2035c256809900fa061440c455b81c2122429393b50bfe44b2269c055292601cc79c80d326fe34320edce8903b613067898219a2de3c9a0edc1db1eaa12148f084cd1ec211f426941db9e4e00f40d48f6101c24eac711846b03ea015403b8bb30f56002c975801326f106a679381f50352119c06980dd0ab6139c71187ad1ee246bc14793290356002a082c1f5006a017c0318eb7295a3d52074c0e9020906a623e816b1ece3c9c0ed82191e7207d401a805500ee1eb43d591af0dd6229c7ba81a91d12444c24284c11ea906a60b58f671e4e076c10c8f39006a01540fa80770f623d443d691af05ae06a40d682370c2a465c139971889a700d40fa805500ee1eac8f485691f5246dc7aa41db83ea00d423e8055144a05ac7b381f503b612147aa847d0dd61306975825100fe09cc2738e231ee22ecc994800a83b705ac7b381f508fa00d402a865b1a86287c49a80d71c46011c03f84d3257210fc01684c10a6a171c2fd91e11eaa4bac512416b9e4e076c711807f01ba05ac6aa41db9a7e350423f80d70de6076a6aac6f50015354e02f806304c1353e0d3965c85ef0bdc9ba447388e6353606c80789a97005400881589a9303a418b81389a8f4aacb2d47478bf21d1a689c0591a2507961ad81e484a7001c1294193800e064a0e9c00703a51d1e0a68746801b16ec0064d3d800e4e9a69cc0072719247e2eb891e91d70d9447549658bf6259269ac3b92b19008e00a8022849b056c12646178caa185a454c3af115106be16f81ae923b1e3c48e499f833a267a699c6bf2a6d34960038d4e9a47001c6a64d03800e340a690c0071aad34760038d5a9a37001c6a44d17800e35723f7c3cd0fdd3456afd95848cef4d3433b433387620cca689c1fb29b107961ed81e49a1f553caa6438b84b25a8a1bfc37f0715343600395509a130f44ae1465186b61942680c3d122150826003820899f717f4b144cf9800e3e9267bc3712ca533d61ec8791289533ae2e78b170b962ef4b558ceb144e53e45504cf1884e4aca675c5cb177a173c58b8ceb1752538c5504ceb81a6172c5de89432d56173c58b819119d62f1c1f285fd15425a544748cedab4e5122675cceb17025494b438b9299d717fc1f387730f2e08dcaa24ce98792167c2d084f12822216c1c0952a91cf30149ab8d6c8f07067c0d0876d07b20e9a146c6d71ee500061468f7307ae0a341c983e50f2e00044b68990800308ec2ed817f287600043ae836f153a239a000c2cd03363be40ce8f0f03423cd418181f30eae1d2c7b28f71062a000422e847522263d12146c28d0f065a32146cf290c7218cc14686e68a9b153416e4b978c7218cc5cb4ce78f9e21e41f94cc58b9e0ebcb5b4ac19582034c0c8945699870ebcacd4cbb8a0e036a65ac5cf28bd31ee1d994e898b706740cd8e271c6207cc71d4c598bea1e2a368c6d12ba1227e28b889e975b1b5428696ac9733173c8744a9d833a066c7878ef903ee3d924edc6d522d60734b4d49cb8c7218ac87886c291ef06740cd88f70eba32fa4e1c3ff1e2926964ea896d92da24124d1c19f034234ec1d3496d84760dc44b68981828e05924b6c96d124618e4319898103162eb446d4981847625b44c083bd121d262e36b9410930325b44aa85f512461e3c48e8983078e3a5c7d189b492db24144b689cd033608ec60289c3068e06749708983069a250c2c895dd134925b611d89230c7218cc31e890506e225b40c589cd13ba236c97080cb0e92260c4b086e50e4e1b5483e496d84760dc4319863d25c21d2479c8983139a1c9c4ee495ba3060df24a8c19107e52536afe8f78929706740d0836529dd24be54e8904925b1d74794491f8be6182248cc5eb0ef5243e3b683e522810b761eb82dc880f) (q (ReplayFast.packedGroup 6 0xf8c46d86390c56005c0cf801f033600943e4914112de0ea41e082b90d8a255405f89d5032200e44c183c7057a0d241f5882903a60de448241d39e663bbc6978d31213902fe000876d0d7a0f8c0cf8025003e005c3e4823a8003025446d86390c6618ac31e81a113ba074c0ed89610dca1b5405f8d3b1ee6000445c823b0f2d02fe05f899083b727744c886390c660a6c4a186e30a1217c43699561117e1e9444b89d90df226d434c90f1153a25b456041d3812a264446d94851322277487b80bf832227544d28905287608ea04ac8db0c7218cc0ce823513aa02544a180bf13ba076c4aa82b307aa1b8c369946512460eec0f681d283b702fc4ee809512860ee414e896107ae07b40ed40bf817e0ee43c140bf91b608d44ea8517017e255204ac8db046a275428b82a712aa025405fc7830776518c491409591b608d44ea82a705420f5c04a821307fa0eec10640958c6618ac0ce863d034206344918905077602fc1b9951129c653bc3c191410e4625bc4e68749130627743938094846b1e544fb823a84331464916421393ba18e431989610dca1b5400089a2841b248c00b802512aa02ec0468e248413243c3cb420787c631620f6c3ff033a45046ba81f51a2d076e31c8633033a1dcc37286d503a745046908da503e635ba05fc3bf022a02fca0b41d1833a066c47b87b883530f0413741978e2e04120c9c92d1e3d05ae66b94e916ed04162ef848b2205038e97696c6812f06ec45b4075819e033401686ed107900fe2429112801f003c7b380971e9211d403a8097001e124401f40759e4e003c7b380750cda19d43378f131ee20a24034916528e245fa03ac0971e9201d40078f670c8e1b3403a806301c604148be8e22820b3c9c0078f6725621cc43638f1281c7025c7a48075001e4c347b3407d8c3e062201fc03f00eb350c0f8800f1ece3c9c1028f3903fa3c4c1018efd00ea002c3778f791ee221fc14493a100223a9c193832b27224e0a03ac66304b2504c0e1801300220bc417281ed050218b411a86ab03cd00fe03e803f1eaa003c7b38075020a3d8203ac0751c46003c7b380971e9200dc4439171299e129c79380e30a4501d60078f67012e3d2401b888722e2533c253888b068600fc7aa92851ec20c2c34a8f1300aa579c03a403f812e3d2401b800f1ece015c2308887111645c41a194cf00ea129c0698471007d04168dd81da80fb025c7a4800f1ece191c92f869d1eaa003c7b3867509a500fe2918f60801f05ac10c8f13012e3d2401b803f001e1fac1a19492807f064c77e80971e9211742318f550d0e0412007c2191e26025c7a48037001e065c41f400f83263bf404b8f49006e003c7aa81a91d6e019c8d492cb1ec23dd401f864d001601f417f8e891e4e4c7c83184ab1c4500fe04b8f4923d600fc25484ab1d12002c1328e228353064c77e82191e2607e402a80971e920c4c9bb81d10cf609cc7b8932900160bd471190631e4d003e10c8f13012e3d2401b800f1092065e3da949281d7017c256400f84323c4c0fc91c9061e0944139889103263bf47d4800f00164ca436b8f70801f015404b8f49006e0664326861d23d6003c3d6949280fb3bac793400f8bda3adc0cd80971e92103469f8d41084200fc74480eb0092003c03e80188327086478981f900aa025c7a480371a7e350432a819308323a240d487ad0f5645c48d786eb23d24bf4a709499035a174416782d5032e3d842668f5504a247247d48227062214b42f684991e0903ae29780eb0b61065e04b8f4925fa129c10c8f131e4e01540cb83831c46002c021825e8353086478980971e92064c01b94928327025c23b8f4882d73ce43ae8f78820b52f4793409782d63d9c0d48eb7012e3d5404cc067236d025e0c9816b1ece041477e93cf1e72012c0d48eb71a723c4c0fc80550332066c07d8d3f1a863504207846b124e0064711807d010e00c48be87992cd208fc3d687ab0ad61edc37591c906220c3c3df81870aae4ed49e18489094e3d8406b809701320ed411383908353064c0b58f67020a3bf49e78f3903523d548a18f1300c2074a0d4c19302d63d9c0828efd279e04cc0b28f390cb6012c24291b723724e3c88992b9003a3c4c7ba853d03f20d4416691b321e2049a082c16b1ece06a47aa848523723c4c0829174835305ac7b381a903ea13020d4c16b1ece13040c9816b1ece081c01a865b0096350ca568eb703523d8424484bb2572061c2ab41a9806a05ac0d48f66840f00d40c9816b1ece196c025938f087e3d542448f61040e3c4c0fa81a9a95a3adc02f81a8840f05ac10c8f668357194c01a949705b207fc9e8416b82d63c4c030820682d7083422e81930cea07f410482570f5a1eac8d791e9066210a40b584830992131c7aa8e23001649e40d58eb7049a3bf20b5c20d066210ac104819302d6084c77e416b82d63d82198c2570686222c0fe820d08ba064c9998f750c8a4f5a12bc05503fa083422e82571dfa00d403b4257841218540c9421384262682104c1fd041a11740c98f3906623c9c77e819b106e0824711825728ea3dd43228d13124e3ada41bc675041a11740c987ab06861bac44592f125ce3adc7ba80ed266651d487894a0841300c422e9492840f3c9c0c9804b040e08141018f3904123bf2103c8371eaa064ca728efd0cd2081c9a994c91c46) (ReplayFast.packedGroup 6 0x1efc4ab86bb096a4fa4044809113be05f446e83e50242134a3dfc5f707824e5c24588dd07ca1ede3db89de8e2f1bb44d3850b10964404429840f0822558427789df0d9e1a063c780c489631bb44d3850b081a104425884b30d7602248c58956871f1efc46e80cb0baa05a41c7868113bd0e3e2ea81690826103c20884fd12c6241c1e486d71a0a13bc4e788550bda207c1c794108d030f2c3b58413082217c434046ed8bee1a74376851f243a1bb406587e70dd2147c38b85c90bb6277c3b58413082217c436995611176207c0b48dd509fa2452407c14724da1d4c0b247e78e6e1bb646e87170f6e1f9c28c89b70e2e1f9c27b86ed13be24fc49247eb8bb60f048c584c102fd1f9e3f3924f12491f9e46e87170f7e494c4db47bf8a221bb23dcc2bf2b791ede1e58731a732215c3984799857e0d64a0e478d81f60224b3047178e2e237461789928f070f443b0c4fd220d1cde28f92508e2f1c5c91689928e6317c420784110da659b238bc4f70a321c5c4c989b7081a103c208870f0baa023c259884b10a613b42f889de8e2f264c28c89b709721b3c27b840d081e104438785d5011e12cc425885309dd1c3e23889248ddb103420888a90baa1e32372c6d30a12441a36dd5610d9b1b4c93a46c7a74a12ca35ec413081e1c9c2ba46ab8bb224a234ec5d923191a3e1a381668d032084442467b89ee184233cc5fb26c919de1db920484c70c64131466f8792141c0c885e919d2473c1f9838127f621da336c0951571197e1e5876b044e0eb43f34655a0ee07e480646518976495c8e2464d812a168475e464b90be31ea1edc4110826207a11fc3db1f890836106823e8c7f041c20d407b83e601ea31ec5f70722062231cc4c72a9d18ce0a2815d018e03240d040f181e2171a315c3ad2d6d18860fc8fe48c3f15c42b68ed0824f00b4093812d0142203a30ec0492cc918563c786368b33219c455454da73214248a6452f8da64372272c517196913565648a8301fe2baa23fc47f1a99065e16f8196835b1bf499b4197a40e06b2000c001032d0416000810480eb000403a44d3800233c2260c001124d05260008148895b000448444ab800225da254c0011289123e0008958891700044b44471800225aa20dc001083502ae00080aa8033000400c4463800223a2230c00111bd116600088c888570004677430980020c22213c001108d108600087608833000439b43a580021c5a1c8c0010dd90e0e00086da83cb00040f2435180021a3a19ec0010d010cc600086788657000433b42f78002197a178c0010ca10b76000864a8477000431f421380021662104c00109c9076e00084d483430004247419f8002122a04ec0010139067600086208337000421340598002226201cc001074900b6000802c804b01649644017809a0bda000c00103b60bc41958025002e076c000819d0342067c19e819b007257d42a6419f802e066c1eb83dd0071066e0008ae503b50096000819d03b6066c31d875105e1005e17881db000206740d0819b066218ec012839311c6076c0cf8017069a260a0cfc00103b60cc4572402585e2005c11d83e70411005e00086390c56005c012821305ba067ca6a96968427084c000819d03b6066c198863b05e2259c3ab81db000206740cd8ae511da0b6446c4213804a00040ce81db03360cc431d82f103421162012c39300020e642a68990802f084c1988017000239dc4c8401783b6000400b802505ba253c05d88cb1222023462d433185e2076c000832b833a066c3ae939a864f05ec0be8393062316cc0c4430fa56a1e5a01cc1db007223c217fc56d20710bd63ad8f9a85e3076c000819d03365822074c54b007a03a216ac3ab2d6d0b3e39d953e85030f44887421384262642132c51b01c909462ed926e842700045d782dc83b7250c000892e83a70ee4914419f8002067c0cd92db05b906a6a28820303ea401a014c3bf243d000600086390c6618ac0ce819b03520a9415682ab0dce00a410980bf03a61b1435481db11fa1bc428d8f430009084e00081a9055a250a014c00103520aac15683ff07fa0fdc4a1862b0c721b14319819d0342066c7be8f8722821aa43ab88fd0b8a0c0c9fc851b2a8e00a20d4c1a91321074628291ce835324140d482510002084c15481d11285095e8c183ee8353241411d890504a2000431c8633033a066c0d48923256a032c109818f028a1b9c154894120d257fca9f82d31ef906a64828251000206a4109c0010c7218cc5cb80cb0dce0ac4a9f875104250946482800104a2099412b898c84cb034c5c7425784a22774369968d000206742ff85050196252c4ae897322d622fc44b86f90d32084c49981cd0f2e4052128c25113ba248c1d7825704bf063c87b425784762752128c001035208ec06582b106f21e5c128894b0c6618f40b28763028e1d22128c62b0c7a059cb5c88d68353272c0d4423b847650ec4b6424d844e50e211fce1f1c3108d6a2a8dc108f243120d4c19f033602b40d4421386f25712106cddd1c3e1c3a0f6d0811fe607d47d541db833a066c80981f51fa5074e0ce819b202a07d47ea40bf90363e2c0fe8fce812b0f4444f4039869a23ba00fc5071ec5000646d80951322000435e83e3003e248c4d2818b075e173c28b85fd051e45842f4873d239e0f1c4c1401f812a2644000876d0d7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x236c48790f116e206342e78517187e008412a8ce2921f236c6708a710a2e2c04655890f032243c45b885cf075e5adc67185e9239e0f1c4688c8a921f33845388cab11fe30fa46dca711602334c4ab83b912362c045388cd312ae251c5e08ce10b9a145c61f88db16e20634047802119c617f4ad18c8b28460734b1d8e1291b730fc58083b914e2236c487495799c232ac0c885cd11fe30fc4ab8b7119ce22a24abc7fd08c6103c67149558c4e477a4a7c5d90c0a146441f494b810a57842e3494787720a9c8a24945839a1dda103c3e30f1e4a7410386df0476069c23183871762250e2198490928355c490d493b85ee16ec08392ac91a305149d9873d11a124061e58900926b10b426d47fd87821ff2499c3bb1222445a497c917059524b68b6969501460e0c9c04929853a25f2493c5e12d2a4b1c492c10705ed248e1dc891b853a4e2a2d7c5af09c509561bb83d72c5a1e442fe92b51bda09fc062813d255252fcaaa95a70d62004c695812f02cd092e1258255074d0c1e0d8821f0eae0c1a488c5b32ac5236e95a813d07ae17f4afd95a30eda244446d83f52b4e0e9c30c81950e0e245e3178635122b1b9ca9f4911822602cc30c490f90ae338a485d0ed16e20f2495a87eb18160244b0e969310591c5e2ed871692130ef4a8d8907856e09b20bec17d24d108361068ddc920b176428c939e92030f2462048ff8dae19ba47ed5b51f06056242bd12710ae45aa47cc87324460bda47bd58f2b2a0b2a47ac79113ed23c6a93955c8c9b141c32644e596e2139460548ef8f2242ea476c2bf2ca123a615f961491c706941a58faa91c30f840c488df827a0bda46ec3cb0fb918f61ee807f0c79236eafc941700fe0e0a46cc7912645221636e84fb23f921b61e590f52a29104e1e583ad2b7110461e491ce881f141436996ac87b7043cb2543d9853a0dac907438f90121fe41e381cd2b210e26216946c870f1a4496b417d871e05f41c483d882fb05f41c38993075e104c1f7438f905e2164209817d17320e3a1ecc41302fa0e3c2e781690bd20f6a1c3c41107b217f40c48413081e1e441c3827e882721b4208c38f02fa104c20889df0bd251dc42a88848c630ee4318486d871e17a40be818f0b9e05a4209840f0822236406294f10d9e1ce427a87a510da374c96b8dcc91b31e444c948a385564c8a192c31f03f60c9244cc73f0e6a00e2398c14705c510361eb85fb113105f60be840d13ad12ce3909578881b249420684b311b227142c78907139e1cc41e588a291b310344e288dd0b1e241c19389ce87b70f6c469c5052d9d12ce20684b28db7028c05a802c8967277c4e2858f0966241a206c6db13be241c2598907081a26dc08b8593134e592c29a94f9256a050ca24969505ee48fa206c90711b2234c08b85df08192366a7189930322512446e92b5027a235e053884691a7179c259cd05139d103628685cd081a1044469950f0d7621e44ab884d078255ec25948d3881a10442e6850d128d233e214851b2e02136236dc90729c61b6c4c948cd8f6e160a465c3e509a5217642e8cfc91930fc41c99468864f22ac19348b9844e0a02193c14728d20c9c1cd8393019205fc8bb841a9157044c42548858da62212451d5111325227e2989480913313040c441b58f2206d2448c53902a2043495e4885881e104428284ea90ff17a4276485f87e251241ca80a729e6211a42ed6951097041c423c0c9018e00b23f3c11707e25a54a248395014653ccae5802c8e1f0e0c95a46db8a0a1b6a376c0dd25c51b1e0cf92868d7b1e5c077460f8192183a33dc3bb07ae122a188c3d706224b1a0dac9f703690e3e0be89d6870f34a47ab417d870e273c33d8847071e1bb40be89ab0bea184430688f50bb24964070852282fb16440be467b82fa19ec36381690ba616442f7876b07b621741c786ed102604cc35e897925c223d2363c70f071d19ee1c783870fce1dac33d817d081e10440b485d30be20f6c42a884a8cf70e3c3ca867a82fb217c0be86c713322a6c4c4485f98a62712363c38f0d8e1e542fb84711dca245a425c6d309d51f9e238891a8d8f0e3c2fb87e70ed60e1c3ca922d24b24144a8584f701c226fc2ec88d30bde1b1c4d747e7871e0e1c3768c530fce2672363c5d50d8d21263ca893a8d8f1034209841102d2023c36343878be60e1c2ed860d108f1e541c7c17d13250e1e0be8387071e25244cc438f870e33d44ef4387908e21244258169070e0e3c48a484b8da617c43b5840f08220f6c42a84f4909324942ea89b6908f17cc2ec860b0a3a05f442388cd28e225d44a48999079e1cc2423c5d9284d1ede8dd8cfa8c1f031c0cf8cfc8abf068401684370abd05f63db884902fa1bb442385f50f1e183c772899b135e34142c889b0908f05f437688470bb2266c42589ba90931edc0be88f90a3a176437688f5273e2122425c5010db5212628086db1215211e90e817d09ee147436d89ba907f00ec2e347b7907e1bb45d887b6907f1bb446785011762238436dc5f1081e104436d483da4ee46943118011087d20de21f91049037019c8d147e791fe164448047bf8d220c2a38bc3c1231602840bf80b309551b36291924e896b49b42c2873f061512c695a8d15224a3c321c7c40f082213f42f886cd273105f61c786ed081a24944d385db0a161c5c25885d1138a) (q (ReplayFast.packedGroup 6 0x23ac5274c59ad4e280c2f4860311021ea423d96dc9857173c5ac4bb38942076c5d7d681136b1cfc4da4b9998de337cb2d8b768a2717ac28944b5828e17ec25a44d58a0e17fc29385fb103a13545728f6289ab141c2ff85270246207426a8b978f2e3d8a26acd050a2e04ac74184d50b2a2bfa5c7cca118ae31ec5ad4b8982562a5c7454aeb88621242572c5310f2e233639d88cc95a30ebc5084a6394de008451e4a39947200845314ac98e761e5a560c04b02bd132e26585c6937f1cec4df4a9d875e104254bd4d313e926661d584108cc3188c22143f589f629a20c1d4330cc212320aac6230c4e189416591e282470fd41e081550bbe54141718123022e2664050818282470b8c39d85f90a62160c03385df024654141e08a97021e049a54bc3c102fd1f4e39d85f9152d007e292801e82ab055468283f485cf459410f82b682ab0fd439d85f92a7e0b9c4df89b102aa3e4c3e949bf94861622173c3f507824ad44d882e702f5241e97a89bf0dcd0b9e1fa873b2a7e17e41f285ff256a2a5c3468e49136225943b683c121e2241c99991c500964e3c3b282e71021241e39d953f092a1a9c35189070c6a1c2c361861d0e812a5e4d887d38fa6160a483c49522ce1a8c4e584ad06a208bc4834a43a37654fa50cc6b112ef021c252496b859618bc96e48ebadaa465447547b986b61ee21faca1921e20fd42fd9469222e090c2a1897512d60f143928976946b13ec5324a2589f627ca50cc3f513f128062da93728fa716d43e949e9874254624efc6c10d7e00e24eed66513b7201424849d7840a19524eac52709b24ec426e430786de0c1a330c4432786196c3309552860b1d2c3a9830485d7001c17549cf8bd63ac41f949cd87960f4499249b1814226c20d9c1b3009d272e34f86a30071271629b8586937f0b2cac749bb85f2171a4dbd47f1a6526d629883a5113210d4b7d49b18166076a261c22b0536130a493c3cf15a104ee8ca91bb22ad04b6493813b0259130e1e084c288f70eac23d4999829626623fbc0a10fed268e2e589a2935f173466b49ab888a16221fad0f1103a17fc28b87972a950e761ce95fb07e9269e2fd83e10312054417b49a5856e3c724d1c5cd19a1267601c899b8dd234ca4aec02d2b921d4c4ae4999828200b24c6c4fb14d525be1fa83a692bb5114016488590a61f7240ec5fb28e225741e090f1110a0f841158189019a076c05995f902f61f4c02485b904de0e9c40e8194910b25744b7898d2a2222140da89fa910b43c4a388a51147e29a41e7888493230f44442498d92de26344c84993aa2217ec1eb818902a20f5cafd83c101a2569c00981270c312646a888cf5160d26364b7895d131354448788ac31307215c57c496f930625bc4fc498392de25f60c88ae692f3215c56f496f92ba43c44b789750e4a51c44b5854328d20f14682897792ee29d42f58779117e230c3ff87a912f228d45218a19039a34224bcc3ab07d60d3c1a48a1a92ef28dc52d888514ad25be4ae819112dd25d63fe81470b12259493680630b6a00b403f87d292e7018c016496f9a0a32cc878896d993e215c613496b828e377a4b4c02707560d245c4495d92ba0f84a348967a48a27e24aec95d24664db40a38ddf12bb51c44ae936d2c6634144b38191031a2d6c5a289591659259e4ae936d28e23414b198967140228144ed8a1292cf25749b68d052c6651c40c78a4d146e256452d49638dba5a6c8b5495da8e2544467a895d13f627b44f2895913d125760c6966314fe29ec5478959839a24ce2f595150daa5a6a493c01d002204b2487c6d3220d214628c842909191fde059802c896f1aec25b43db8e660d421c2c53507b5091e1d685170b9a024435d83852a1e169c25b88510f521fdc1234385875a21e444087f10f52091e12383852c39091e04886bb048d1fce36b925a8e0b1c1407a853a8fbb17a4272c6d713b10956349874884870f841e087fd05ee01f609e810700f9081e272825518162c0453887dd16e2243c655820719c6090c61f808d25c2322c2fb83d524b21e546159051054250942ec8cd9178231a466980ff0fe5090e1da81690daa0f44113876b07ae4b8464584e3057a31a41db942a840f29c45808255181613943ee8b71121e32ac103808d286a31a43c4872509721b3c40992e10266090c645490f84aa302c3ee8b71076a29c40c5895914e22c0412a8c0b09ca1f745b8890f040f081c61f490f831635a448747dd89ca11c412a8c0b16021394a1d8c6919564b8464583c7069224fc3ee8ce292171aec37b44e599c20954538895d19c617ac4858b71031a1392485ca71160209546058ce112ba338c9be8c3f0bd6145c485892719a624cc36986bb19160f3c8a5495d99c229c428b825518162574a318b7092bb2c046f6890b84aa302c65583ad19c229c40c88b0112b23384605890b28ca2dc2485cce1195623fc61f83ad032217f488b8463191617a4b4a83c70f9617346694255960209544ae890a92c3073413d495d87720f5ca154957abc622f2485ccab04aa29c4485895d12ae338c38b95b116e125760c5871716e1255e580820704a9242e655825514e230fc4858ce312ae2dc40c583af12b343dc6714957a1e2215c669490ba56a1fac5b8818b1216243e8708cd291b70ecc0ba4255921e095414e8e77160109566708a711602) (ReplayFast.packedGroup 6 0x1ee2e68af8805700ac00f807b06d6074a086c751092101ee878881d0bfe141c2928f63003e00acafc83f7054e01ec050846080f7007c1ec87b92b66007c30c810d077206042d9836b103a57e41ec839d05d632fc03d41bb89222774aa08268836309b43318266824f170c38483a68247173461a40eb80422a8a015c01f077217ec1eb9511031257ec4d881510c32049c02480eb045600aa075c993003d01ee00f951119ea2624551405187662d6200fc1b114b20144172801e80a3014403d944d03620b54091881d01d65a9c52d85050da61ecc3dc8a4c81d7007c03d82d5036203aa0c1c5ff0c8103ae115870b077a269c36581bb016e09bc57082670d7e1b044ef828f050e2264176407b836229642ff881d02460b540d8805100f6374cb0686e91a66060c4da899c80f7014451c401f903a01442ff801e80a3014407582d50bfe19f43cb4051836229643e380eb07c61db43b9822b05aa207411b85690e161f9439d8351037a1c7c02886a32b02003ca9085ff0a2e14940028f5f1eb20bcc37e86711d061ca40d782851159014616a80eb0fca1c2c1a8871f037a1cec3b683e32b6a1dcc11583bd103a08dc2b485ff0a0e149c002849b0d8220ccb50874104d20294144802d00a2003c7af8f090dfa19fc39488a5115a46bc3f681af00f63a0c1798f2e89371cec16682371212003c7af8f3f0dfa185c3ef88a11f65060e3368ae881d717fc0c182e501d634143cb42e589aa0b52075c5ff02460b543cb85f90eda2b241de947107ca4ad49b4953f286603acad391d905ca0c1c15b41838bfe1e5c3af82d50bfe126c39d876d05aa0ef409185ff0a4a060a3afcd0503620b542ff849b15c10e867b98d3313961bbc7b4426f877a44c20d8c1b104de0f84a3489f885db272c226869685cf17fc2829644836306c416a85ff05da0b9c4ce899b13690bb668282e784de27e2172c3a1077a099c13682e505da4ca43b241b1903a27a42ff82d50ebe0b9c091826f2d4e20740d889c711990b9e3cc87968363207416a875f0bfe149428289a506e206c4353849305ce4e12466ca5d1a0a23323afc75f0e761c94091826f2d4e2074282851313f51d7e3af8a39903a27a62ff85250a0a3d8a3afc2d50bfe1d7c24dc49b0f2d1d7e3af812304de5a9c16a83bd103a17fc29285051a6e060c20789fa830717ec95a953f1432178c2e3857903051d7e2fd82d504de27a44f885310cde1c842c191750ebd27a62fd85ff15ca27c24dac3711592226438f81a70ed126769368537028e16241b887970ec61d9c38f86871339253634886850925242621d86651a1d23365318595147119be298858300ce4a5226ac5fb0e4214c4add84530bba5bec43a803b0aae26dc5d9426f85aa09bc40e85ff09aa19f43cb866f003d19f61f085fb0a621db4ada82f7119a10c49b344d585aa09bc3dc8123103a17fc24d8c1d0f2e19bc26a83af2382207409182d504de17fc24d87970cde29541f9466f85aa1c8440e85ff2b761906283964489ab295428b8b770bd61354301449b8bf61c8429883bd0eda0b8c39d83e52a7e160c34680eb2b4e4b341d089e9121109be13785070b9e20741f988810f5221e43e7969f0112126c11583af0b9e0b541de881d0f7219044d381bb04ce0a3c1f796b70fca0f1c56d449b903a09bc2e785e9075e0b543dc849b183a1f2a24dc5cf07e622043d4887710a617a428383af0e763164a9f86cf07de19bc1e38ab684df0b541de867d07c208acaad849b024620742ff87b92c1a0fcc44087a9134e06ec05b826704de0a1c14789df06fa1f9439f83470f2e25345a6467d824623fc59a449b82462d8440e83f310ee214c2f4850705aa048c2ff85250cfa126c5cb4641a02e0dc40a382f70232058a24dc70b0fca0a541a88f090c821c7c0cc849b1ebd19f61f9887710a619f447f840f166d135643b910109a919f62f4873b2a7e23fc36784ff165d13565bb802716690b5616a84d514b113b62f4849909f613b226ac9b50cfa14c409182d52d4e2074a4084d511021ea423d8a50936b0b54524467d8cfa207409182d5142226d443c88810f9e1ea4b2d847b28e2293a4dac12305aa2074454d6a721d119f616a8123140620742f496a709aa21dc43c88530f9e439c54b8505081e316452544d5903a43a216ac4d5136a14c433e82d50246207428385e91152173c1f9887710f2440442987cf18f656dc07d964d15be49b4392948118b231c49fa8b8e936b207416a867d1152173c1f988790f9e596c65248a982460b545ac467d98aa0b56283867d09aa048c40e89b50b9e0fcc43c88810f9e1ea445490e708f603ec16a85312c9a520464142d58b9e0fcc43c87cf11021ea423d965b10ee214c2f48ad518b20b545cc4ad5a8e22b524dac4d50246316c333c5c90bf6583452a85312b7626dc4da86670749316e40e81230cfa0fcc44087a908f651c45a6467d98b620742e783f310f21f3c87380fb115221dc42991010bf617a426a8123159e051c62c867d0a624a54b2587251076319233ec5cf07e621e43e78877220255845cc449b8ad21dcc39d953f001e1b3c37e84f109e6126c33e817c98b7048c5a04c59828e1ceca9f85890d9e111427944d589aa2964282812309aa20745248c592d4e17a4301887911021f3c3d490e708f61f3cb2d8c5b0a6252045284c5b952e))) (q (ReplayFast.packedGroup 6 0x1db42584197877e1db41f285fd03364ad4afd91251a9622dc3e4841921920314182953e829f194c0cb411fa56a03240a7841b023d0b7606480c705ba1b1c0cf8395014e106c1c8939c83370f040cd488d8bfa0f94acf484590a613920cdc0ad256a352c0cd817a90870eb41d58bd690730f2462344c3945a544c5034075898601d2419d4912335207637488428fdf0eec97147c78f8e29aa3f2c5cf081d007e00f8af88f97145ca3047c7a8ca3002384caab13e65184542401f8f961c243e587c70fde007c3f285ff0a4a00ac35d86c92a6640f23f7c7cb28e212643f78ad90dca2c1a3f7c9ed13f61b4c1e791068fcb51c401589e70fca2a9424c8cf5156a1b961e786e48fdb024470e47c78f9617fc292802b0f8d1f964f38191154d1c560ab87148fbf50045ec43d387a60a4447247d38a4a432a3e5c0cb003d1f1e36486771eb51e7e04886bb2a711cfe0eb95d6803f007c67a873e8f3314342f4849913151d7e1e6941e8e7f2be439f8c470e7e1434a3891ad156d1cfe4c88b068e5306344fc47098a1e2892360c3d10ed62cfa33ec3b905564b8a33bc6bb156519b615690fa8a5313f4294438f869a0e3a17dc5dd119d0bae17d82ea8ccf062c87643d387a619da028c3ab00a1198e0158206801b170c0064277875a09da32ac3e50fdd19060c887ca8c43062caed44d38bae23ea1fbc3c907962902106c5071319074e28389f2803f141400f41558b9a2eb200fcae703a605541068c35003e2ffc2098cd6803f17a400f82690c0621dc880916b19ad09a652a905b233108360aa8c3502aa2b9c0e9820d0bd20f242fd8bff075a185c8e788270e760b3c2d0919910a61b3c29893db09d508361f2815515ce074c00f820d0782113495a82cf28e20544483868d0fa508362f48a55153a2d9a0aacac302aa074c57385cd0bd2543444087a90c2e2aca0aac1d315ce188400f815507ee2b0a0aac01f111a16e41e080ad02f651c422683e5256a134c16781510092012c0aa890704d218b407086c3041918862f48ac30b9a2a745464617879258722c3d561166d14a636b890a83a72b0c57381d3099606444fc83f7a8e211341fb44e983b606221fbcad9159e2c1c1a483ab15b9074e57384cb28e20b3c0e986cf089a2b0c57c8ad9159e0fdc26ac34907562d2c42d44cb95ce063c54644ad875a47b2226c89111ae224408fc847077e047c0bd41d3889a00ac0e944798ff21fca226c97d0a0e00ac2ff82b52c150f661e383c91835074e2ff8525056a14140e9426d88f224da0e9c6c9139240f209dc7530b0d00ae00f813b2176007c09d8923003e04ec1ec9471003e04ec1ea822b0772049c75785fb003e04ec1ea829d005620741ba875d0312038c78f89e48277007ca88813a83271884810413b84da064c0e9801f0772207467a84ad0dd213544f4844d027509b60c981d3003e0ee467a92b70dd256cc015881d05ce27a422690f117121c2c4ef826c895b4e1cad992d32cf21d0c1af80652cf5126e1018f9e85cb276c05f419383a612b440e802b03a6007c67a849b09aa132c374844d02760b941ff8192889b113434f840489ab1ba42ff85050a4e3d7402e846b090211dc7a68f5904723cfa265ca17145233ac28280208937007c0e9802b077220744f2849b25c656cc0c992288937074c24d84ada8e256ca24dc01f19ea1ba440e802b03a6279424d83ff05ca34cc87895eb13961c2c54b812b1cfe07e473d42e583a620742ff85250a0a51c4172449b805627c207ed5eb01fa32fa230c70712dd101639f869684c719fc13143f78bd24d721d0c2d910710a9e0ab8295068103ae264826a8057007c07590bb005509b61d08f6e8057007c07583b900564cb2116c16726661242100c00503fe07d47f441f783ee07fc0fc8f890a8e3dfa0fbc79f03ea3fc42a38fe6838f1cfc27441b18caa275c0fe8ff2830700140c1820103e640020c1d06b03ee3fa209dd5bb1a660e92015c01f07ae03ac1dc8405003e0daca88802b054e0d7c09d86670bf60f5c07583b9103a5554ad3822d024e060c3aa8583099a389406b8f6283070d7cad98cf513863da40fe83f6827703ac40e818281d7007c07580cd02763abc2fd83d5053a0f641158cf507720d7c1ba8753024e160c0c4846101c602dc46a889b0362454c256413b81d6007c40e829d0bfe14942838f1c81d7007c1eb80eb0772207409d8401286656541eb85fb07720d7c1b584612b4e0e740438e3f1a5a049c265826c827750cc01580eb0bfe149490d8e3e81d7007c1ff81d3027600ac67a881d0dd250cca8894710cce56cc0758d3307ee57ac65f86a313961c2c0e340eb8bfe1494283828501d50fde548809515450e2e311933084df189c31786a88277007c13783d5053a0f641dc840125c61d4c11585fb024e04ec2c1426f803e544413742e5ab660a1679781f91e1109be2ff852704de0a1400f8e3f016e0294230426f83a6007c0158cf5103a0b9413742eda72a1622172c01f14ba17fc294828503a620741af875d2b663d6478f848117690a160e9803b003e00ac67a881d0bfe0ffc13785070a4e0a1216ad5c70b050a1600f881d1e5e0a1429885dd286617ec89e8460850b0e2cb6d81ff000909be2ff852914ba3cbc075806f03f22aec4998af281d729540758a9084d3211413541d3a466007a0dec71d1891) (q (ReplayFast.packedGroup 6 0x57253cc19113f1298e87b8ac494bb27e447f8ac2949f0f2c9d649eb91fe30423a2c3f314a512b63f184ac847f06444f541d783ae0d8c39e8745047e0d44352822083471db41f280c529e2068c95a480b857a0f34a97880a944b0514455815c93e3044c42349e982ce51d43b4455f8bba157a0a4c149131202aa258c3bb162905d60ba84b1054a0aacb3b89e91819241e931890693d3310c67282270be20a020bac4b1055a0a940ba82ab01c227c45e18791018a48544f3898b03d9279e966862322b512c62588cae827f04fcb3842fb88520bec8e944b198d612c41a48c8d10622c12258c3ab13ce0a7c62191ed104e4404512829f055212c458249e7819630341d58c4307921ebe8f68479104d0bee24f84db2c8e0bea1efc9e91f9607f47c4417582ea0f7c1568bc282eb05d41ef82ab181905d64f382370d9205c41ef82a50f5e31ac11b81710d9206947e98a3907fe0d2c0ba959719191ebe0f881c3249659dc3d74a399fa60ffc7d347af83e21f0c3d790d303fa403a512d16b19c9285e1ca92d881f30e5407c49e793ce0ab41ef49ed874a24e24f3c9ed256a0f7c15580cb0d9205c45e189e70f8645bc7c349e793ba279cad28623038527b64f689f107bd27ce1e183a693e34ad41f2876d07fe0fe4a7880c5034743240d149ed85560f7a4f4c20303ea40224eec9dd040a07e480349e793ce07fc101907493cf3e9c1028fc8914b11f424088a493bb41d40fe8fec93af012c21f49b5a5ea480439149b183d63df24d2cd4b24c1267680b884688430e0c2da85b303120e6c0648847084203e24cdd1090ebd264e1b29614931746cc6cb4989858a042c9ce49878d8222eca00496f876a508249bc3b50d76024c272917327e124ce6228c8f039a2f12484c53112a5241e8d9940709bd23ee0b288e59a521d92425c501130d20c61b295969023146c214946c80e7117403947eb875a23923bec0c70752057227ac4990ed617540b4852d103e22ec42a877d0ada13d2319c3610c650f7e1ef8cd48ca7445c2f2828087bf32bc06583df0796310c36a8652815b0f043fe80ad109605ea3c1c1a51f311c363b5852d21ae2f7a32ac3cb1061168e1a696e28a5f1b5482b43df81e614bc65883df174e168c0658c248b471b5c68295a3195231d42f681cd0ca90f7e29780f30b460f7c65845a39962032c5f58c25044e568c63a83cd1a0a23ec654452f81e6168c29746e5871e0d342bb465584f637d427245a399ca032c1ef84b198862f0c1e492b52b4604cc2d18c8d071e209c8f680bd075e31aca7d8b7487bf032c1bc84b0849f0f7c12744b185524ad4ad193690192031c09e84b08a5f3394065852e8b4732341a68bc28a5f310c29780f32abe30341138d0511f63382297d5a301e512c64e9802c883f0dc488c43a98212046401640f3960a03cc0ba8af90752107c4fc947115b21264372441f92922c1a1d4caf918a60ea43ca89f708e2081c2f7876b13f22bfc5468acf0a5a05a4047870d099d0ea6238879513ee04ac2fb83d72bf6204c4fc8aff160e2a3456785110ba212e4a8085a3011e03fc892968b099e38243e89349109e37cc1d4417582ea2be4065841e82eb05d40798b0509621e0c06586c90cee33d456286e909fa1b5c86380e1209d12c667a8afa82eb03cc582878302ea03cc582879501961b2457c86770ee61ba4297441f8da612c456143a98cee34420bac0f3160a1e0c0798b0502ea11c42fb88130196031c3ca8c2f1ce227dc57c905102560bf43648b0709721e24a80868b297e352c31280c3087a0704354841f0cee195404983a91551195672c8e6729ca38b220fca79150e29dc35d8a83083e1a6c84b43a9812605bc55784471d3d0c1653c818b13cd03ce57c8ae702ea2c1418280f30caa1fac1d483e115851fae95a87eb120d1956139822f160e215c4fc43a98bee06243f58933121108be2fb92b507ca24744a48ffe81e70c1406580f315861b5c1e48653160d03ce58280cb0eda4ad41f2878f123a032406294f10b461ce4a5f80f3102208bc1d383a915862b64567834923da209c3fc88090ca924ce1e5876189321b4c3b04907951a062c4fc4305960a05d457c890715ce19dc4fc851103162a3418293e9160d0c1648e8304915b1444456490993f6062c547490795f22b9c0658ab3158619dc1e48227120e50fc583490781962b0c4a48b0111f717b424c84fd131523969f894b3095913e62f6849909f23762274c5fb09d1235e56c8727160123562eb8560919f0e5c1189564919b51c455b465f86920af432f48ada676167c98c48a588ee4242450c08f14ed226e23b902686cf1ba48a84175960a0d9c0ba47c98f9202440478a788f93278c04989e68f071e549e2465389321d821b3c79506cd12c624c878286cf0d9c4fc8af908e227dc5468acf011e53b48758c7a86cf4f1457c86c90cee3dba0bac4b1160a24742fa8ae715f22b6432983e501962b0c0c495fb018e04cc27e86d719d205d436486771ed63c849a48f5a82eb0f1c57c9397151a0ebc1f78827105220b41c787cf112e2a840ba86f70552022435b83671e3a09ac28f912e8ca72b641e38af913f2188454683058f1e03144a485db060912c658384b1160a194c57393970f91194e5738af90ca61f268c88ab28ca727e438b8857158512c65838ae72b622a32182c5fd07ca) (ReplayFast.packedGroup 6 0x9e662b946f0a2e009c13c88c1167221642e7818d0c0509e68788857189d083e0ee8a49041e09a401481dd07e22444a8882070bfa0f942ff879104fe031434595a72aaa1b9c4f384a304f234ac20b42798b1e09e2488cbcf28ca2ce21f8c20f04d207740148ded18a9083e13483f12a22077410385e7041e24440c68b1b26fa2d0a488c5071682173ca30809517ad083e1dd84210d92083c48883d70bfe141c29295a711ef3d6c06a8e5e88430ddc802892d0565105e5a0818d1c4a023c0468bd087e307740148c5726fa2f3a18ac3b90bfa54048e8879107ca23dcaa1427996762f4ca328a4684d3077456741b183da1f0c0d841dd84f20c5413481dc83d70e1c98b953e83bb0c5413c962d03d600a413c831514b20ef40ee841707e2341410385e70a0e2d642e7818d0c0621dc3fc811d0e4233cc63b8ac91751105e68282070b1e32920f5c279062a58b418a8279005210820eec2bf06b2105c7c294ef010a07ac0ee80d0884317f41f295ab08422962410c9c31e0119b606294f12cde34522a0c69b0df10c5618a88f504f113c628384f089c750442d684e288432d64a328bec87370f3492d827b039a2dea18ac02915cd09e601482790736108418a9511083e338c2c78cde862b0f442f583d708a619b4a88841f062a1de42a088bf0ffe163c4108c8682ab0da40aa482187ae43e4155866d0b1e301c36e875f177915062f583d10ef222fc3ff81e1191625845e04315883e114c18a87270b1e321a18ac3d70dd2114c33694232a220784645850506d215048378315200515061eb80e121f11086210899d195a107c2c78ca6884317fc3cb8420889b0f4458f877d16a510863748505133a107c2108aa70b9e1b740b4946f06e211342a08027117622fc3d289788a831b743b5946f193a328c8b58499118220840b385410a7e046487196d12141113636e8abb219e146c2264abb9946433c28d859519292a9e5ab858f16a925e62c78c9b09f622a21cdc02904f20e6c553897914ea25e4a8882071576251c541841f0bce06342e785170c0621dc3fc858f19122efc564c6d712c12aee4bc9511040e179c28b9461181d25e64bc9511040e0dc488c8ab78b1e29b2553c279005232cc1cd897914b125364a6874892f30634326439b873612cc5bb84b312f254445418947040e2ad401388bf0ffe2a9a55ac36922312a9e2c78d09168e073458949798966544410383692232163c9be8b2289670da4b5c439b87362d6c503897900562a0c5ab8b4520f222fc3d284b3224e2d4a259ca83168a41e445f87a50dba163c4ca8b5509662d424bcd37d163d0e6e08a95170b660efc1b880b3073656aa226c58f0b26324a13cc279089a25e2540c3d10ef925e613c8029156a2a0457489ef12f243c49be8aa6956b0edc5838a8d155227e4a938207156a215c2c78af4956b549c878937d0b1e2ab2557c4df0b76569a554c01f081b1784963840d030122a624c94770ad715ac2754279805222a457383d7076e0dac374840105562c1c8b588bb0fe209e457c896f156509e68b588bf112e1ffc36e83d1076e0f5c1b58401055619b45508ab304f2141437c81fb0d3641bc28d8af0953b1714ab948a993f206343268b06823f1aec9d64029823e00a4608411f915200a408f828d153a318c5518bd5015a2d02551c3c90f33089c3cc4a9d9152047c014828d10ba2d024d4c0fb02bd1df62f586d50d76505208fcacf0053047c45480290efa2b0c210841f04d226a4599858f16611df64ce801e8053047c454877d133a2a740148b330b1e107c5984a9d953a09a61f285fd04d12a764ce89a98dd2063c1f385ff0f2e3dcc0f0841f0b1e063c2e7840f187924d60c785cf081e311a3bec11f1585114e1ac814502ab03243be411f915205542fe83e5023e09a6afd81bf818e065e1d481be823f065c49a801f04d2047c00f8af9151a2c04286818f075e114a0cbc935003e047c4d48a8c823f047c0cb49a9831e2be44d48ab2926b00a41468a8c922b146c0648847015624d212bc18f075e095a370c18f2d85097e1d7825e88a7179c208428d875e063c48a415582aa22a4146818f08a60f9c2ff879708420ef44ce82c3152d114e146818f089a22a2146c3e70bfe1e5c374828c822314d4088845282ab22a40aa86e1031e10844ce841f152f2dc452ec58f16d91b860c7844d951a11344784155915205543708421a252505c053809b08411b8652e8c0f07ce17fc370499d933a04644f54a5d82aa0f242098b77198603ec0df49eb828e057a0aac8a913d60efc90f815508262c1a4f5c9eb164e104c5bb49eb9fd624562e7891482ab2aac0aa8ab4922b17a454e48a99152064452e89151492063c0c88371016628424bfc34d0ca92456454819113d62922399d2b5027a34142fe876d0bc21f9c4bf80870b8e14ec31786350e6624524f5ca5d115227ac89485b3077e505c08a83712b4e0e6e1cd8b9527a527ae0c8818f142122a652e88a9149229744f588a99152198c1b880b30bce2a5c51f8a112d4e0ebc54ec50508212a5e54185e711fe2cd460d83c71523173c1d7864091530b444548a3f179a519459a48a987920b447f583ef105e216447f88a8950b2ddc607946b14e92a0e1de837107ba0afc6d5957d2b1e084a161c3710e4233dc9a087690ec60b0cb1c40b3822a505c05980a10706)))) (q (q (ReplayFast.packedGroup 6 0x45ac2c341b983721274119897d0aca12744fc45818fbe2fba2b2c2cd0987032c014449d86e20b340848028893704640b34415a60a01b4248432b8656284c0c78a5a865706340c88b5a83730b3401481b906550d6e4ab907886570cac1db835b155223c21e9c877220241e456c435b8656259c119435796460634517432b86d25ae41db8233059a0f5c014946922b206e4473820714ba063455b4309964e06345184233859a08cc01442e9879e1d82173ca530f962d3a160c3ad0c8229b215fd50f17f50a565f3858f17d10a162f5826787962a42130d465168908ee97692dd0d12124a11ac4f7046a125428b8a1e82a71c6c0a9423380460dc4084c1670212046417b41af8c0622043d488790f9e21dc8808979035e2e0c83c8b788443321c83c8cde842f1a9c0b288e52b0d07ce2618a56835f51ac5868b0f16122c641e7961c824b179c52885e328c22f82088c727079e1414b5f40978b962bfa011c5ff059a00a41f080970e4206bc1788111003e07cc14d829f03a6033c14385250046198c69b8f6311fa1d4c75a8571001d008e092953d00461fda092c125050a387454c88a113c907ce065801f05e20ef4115872107c2033406781f319f2099c09295050611049690d81251a96011c0c485bb0ac907ce06780cd03e6541446241f3877a08acb11949b077a08ac1f080cd019e0bdc40c82c1000e4ce20d7c2cd0052032c0d741e58d12040a0dcc36b124106be088801f03a6081c2f381af2a4e025a088c2cd0052025c0dc872102220bda0dcc72110e9054e38f8152835f01ec3018879109a1c243e4867728e5025e16680290196025a0a9c26106a2031207ed1a125ad025e04b801f0371025e04b87b92ab9025e16680290196025c07e82e702a611746a282cd00520f8411b822b225656d467c82f305d23bfc7458f77035e1f848d8849d1e9610b417b415381fa025c1b789f72a89025e07e82cd0052025c0a982a31e51054e17381b90d4e0f842fd89a702a6062204bc1e501fa3cec6a282cd00520f8410b80cb225603340678287082a025c78a8eb91dfe0c4c0f98a92842f03f40f289f7059a00a406582b883cb03f479441b7893641320a9c42d092216043b340fd859a00a42ff80fd057e0d6c0a98331036e1e5c2fe8b8b052a093a0dbc35b057e0f841db833703ca0d5c569830323b2001c1e940fd859a00a410b876d11ea032c95a832b019e105407e836f0eba24b415c8f1f131503f61668029042e0cac06585ff01fa07c40db87510d4e209400787b70a4e141414a8f2f1e12224c7a641b7842e0b34014832b01fa032c0db828f059e06e64cd8206836f0b3401492b50372032c1118221036e0a544d3953f122208ec4e1823281fb0b34014876d01964ad42fe80cf082a23d41f0892d0572262c7ee88252be21b7c65f80fd26de272c3858d4a882b0f8401588fc84c31c7c38d874b125d085e16680290bfe085c4b88796842f0b3401485ff042e291c4908796842f0b3401485ff147a098415c836b042d098614e8796842f2ad43a88757147a0ae41db85ff042e081c20a89d104c110566a5912526de22dc0328cbf0829085e16680291122269c1438abb085a262c65f8049042e14145438aad28c627d255dc5ff0a4e1414142898a956b0b340148a3d019e0a1c1988ab4916f0cc445b4ab5abd6262a51ec5ff147a291e1b58796938717fcac389c2947b0b3401485ff241e1e5a4e1c5270a0a3c720dcc36f037126c63698ca6933715a4aae498b962e289ca328b8085ff0bfc82e41d38a1a074a45bc8b7222125e650d9079145124be1a8953e925b0a54aec95669223019c0f548919122516c17b47878c4e188c3a446e78b9e2a322f1c51714a112ce3c38fe4882f0f444cd891884d313040b2420f80fe00b20eed6750ec9048e8c88bca8117172c61d4029811607740148c11133a107cb6540298052022c0ee8c11041e309ca8882072c5a12cc1348a83082e28fc09185e7031a145c30188772202311c83c8c1a882f12cc59a426984d22cd2107cc272a22081c55a820f0b1e28f2107c20f031a09a455a8a830b9e58b4a8882070bce145c30188772202163c61e9079182909a651f9511040e141c2f394611799083e9a68b3483bb2b0c045c0290bfe0774045841704d23414063820f18aa15ae95a813d0bfa0f94afd876d036a1e448e8837722be109c50c85e32bdd128e07082ad1b31083e20b85fd011609a495a813d03ba083c3c8837704fe39c48af93c52646279c070891513164d8c4d88b92882f0774637820f04d2022c31881dd04f345ac45f87ff049a2f52107c1dd0052315204ac8bb117e51dc3d2856a81170774524820f04d20774014809504f2198c04583b92b464ad409e83e50bfa57ec3b6888d28660e9c230892e87e31e44a02408b9672179c2e7818d0a2e180c43d88970f7a21dc42987f90dae32ec13d86f90dee13cc045864303fa455213cc5fd07ca1db40cac7fd078201f488b95fb2c760e74230817b074e54fc97a8194812b0774637820f005609a401481dd04f2081c2f3837707e217fc283933b0d6e105c2518a55012a06345a044a387ae564c69580b7014a0e0c0b24417ac1a02542c7818d16750fc6134820f005207740158279128e17fc8789189040e1ba4292837718de141c36a802720de22fc3ff889704f61be40fd858f1719) (q (ReplayFast.packedGroup 6 0x351c39081b92a222914a328bce87ef127404a8233094600a4b2d87cf10f203fc2e583f307ee330a251c49d0b960254119853f0b62172c0dc84a309c61f3c414887907e6163c1038bb90e2a28a229fc5cb0a7e16c62f585b12cb6178e3e788d28b630f2c2f58a9103724644515453f8b9606e425187cf105221e4271847b0e89138e0dc8a4b28ca2f5a251d65b149653fc5eb449d849a0d865bb87d5164d0d5e3fb8b5a852b0f241e58b3684ef0d84a23424d8d96074604a872082470d744988340812b025468281d1049a048c66c83e7018e341406584a30fa1048e04a80cb049a0744682812318720a346514123849a074404a8233194a179c06580290766173cad1828d02463052126cb6d03a308cc0e880cb005208f6b2d87cf10f2172c87441d1812a341411e4123878e074204ac0952b5a02541ab80cb049a08cc14a812318422f9c11386dd0ca5048e01483b302d2048c88b85e5028a09dc36e9535069e446c5bf42778ed6185c41388290ff20d9413b4479a22e16f42d981450192211c055929709b10a5604a83570196093461e8ca70792330c07d836502cd02561ab8169019600a41268233052a544466f8095190a300c4c38c38812b0934065835719be11e466784fb012911e6119824d01960d5c14a85e306ad0c7e1e68478852b05a40148295093a329c18f8c20893b51a41e2839b828e0e6a209c1470b9e26a4314439b9352330a14ac02902d20e6c6538c21052a2f9a1cdc1690736336c6428c030cbe30e21cdc39b080e2f6c2098c14880f41e4879847a87370a3461e4357849a032c5988b6f164608cc209839b16a9093611985cb019600a41ab965b07661f3c414858f049a101c27195110a7e1c2c2d844078b1e00a438d8406849b08cc06583570bc600a4b2d87cf10520ecc24e94710e36309c5f6824d19651c6ea3483c5028e55241f6449d8052596c3e7858f10520ecc655840792020fb420383472b2d101e23d8c170c2e2f721abc39b019608cc2c7871b16ae2ccc5b98413164908ce203849d06ae08cc06085ff0f3206345328a350126149436489c91cbd1e665b6849d893a34143cc449d880e12745b6818d14d91ebe9be8b30893b101c3d78407093a1ee42c7858706561fde58f937d16591f569be8b348f731b2c3ccc4070e41127620383e70656101c0c889ff04661ee45054407846612740658d05018e1e64203818f19b21f463e885ff0bce15ac5f3893718411f462ff856b19351e6624e80c70196341411985ff0f32063c2c787d10ad62fa461185e9126d1f462b58c9c8f3312740658d052b4608cc2c78b3316922d8c59283cd0f311276119849d0fa2063c3fb88190faa54446668c0301962a0461c47d59936328c36587d49033329ca888cda8fef1f4424e823319be333c30080cb012b179c24c8c3b22d61b7404a47d5932230823e8c49d16d91f261a48654893b08cc5b0849d031e138ca88858f0a7e16c4065870b987e2a0460545b1aa22334a29fd51119c5138e2c784e30ed617ac29f85b128e232744c88c228b6306e438581690f9216c44c88bc88b6327342f581691fa21f343ea91010ef2246439285eb0ed620ac2d8852b24d91f266388be5130e307a29fc1b90e1605a43658c9d17d2024c7e884990f9a1f44435884f0a7e21f2385c0290d963142271c58f02d206e46568bef18ae51c4a3486cb076a0f142718c28893b08cc24e95110196163c3fb4587aa222dc224ec1b90e161f242c3849c8fef2dcc5b18991166512763e4849c8fbf264459047c984661b2c2c78b7316ae2d8c59287b989f6510a385c0290d96163c59e423384661c2c0c68a6d04661c2c0c687b91a0a163c53847b98e1606341198a6d0f5f063c0c681690372163c53894712a221b2c526832b145a29144c38a368e172db4119870b2a221c862c782068e3751c424e470b84661b7a384ca0303222ce236fca1103222d62119c2330dbe128e06581b900520ddc3c88409018a038425189b50a0a5bd236fc233080e178e2f186df19be56b40b495110372336406580290b261c241998c868e1354445f9837702ce146c8298165071204f409746df8bc6032c01495112b5a17a40b486df07a2163c0f0877b1176322c3608c0a8dbf163c67145e3819630ec06595112d91101e119839baa222a5a11ec58f16e108ce119823d1a0a063cb47423d819608cc0c7823d184d0c7e36f8406849b05a41268028852b328c1998c72849b45ac45d86c118ed08f62f4823d28e20934659423396b2032c014829528e2568c1194295819606e41e1802900a212743b692b507ca04cc09e8b3507922d3415e834907d6209c404831f0e4a54fc140d2f51a3d09361e886dd049a1dea11ec5e900520ecc0b4823d052a51a40a383c509c61b743bd88bf0ffe1b74140822717b2377c1cd44e38bd231e45f78505057a1b5c11384e2852b178c11e8027049b22fc3ff824d05291b7e5f386c118e5178e653858f195908f61d981691852304c5e48c210ed6273415e85050da6500445d88bf0f9e1f0444b84cf047a1bda2c3d471046705145538587046622fc46187ff0f52446c1e583ab07d60d3c585824d1611161e5b7858f16e512762f4849d163e2d6ca338b2c893b00a460e849d046622fc46187ff0f520eac1f5834916561fcc58e449d80520eac60e8b29169e2cdc1a487ae8467) (ReplayFast.packedGroup 6 0x27c0ae837708b20e0c1eb80bf2b2600a42ee82b3036e10a410b8aaf0ab906de1eb830d0bba06e42ff803b0a4e141419a96f507fa061c4a541af8b9e179c3e796cf031a1f34880907914e902fe04580bf02bb005404f85ff0f2e057415a81d082bb022c0ae80cf019a06840af415d811605742ff8797002a173c18685e7013e237c21b845906f2521c3ad82b9036e08d4b1981ae82bb005404f85ff02ba0ad43cb81d18dd23ca482b818f0656063436e8a36808b05240224015802a0d82085c2f70216058200ac08b002a02fe1bb845911be059200ac08b061a17fc0ae8797002a011646f81d0802b06e404583c30e3a1c641f085dd013e17fc00980150022046c21b855f0e0658442e08337074e1b1414884d72b8e149c0228b95139602fc58b415d811605240ae81d185ee042c0af415d8116237c0a4c11b086e158a055cd1902de33fa04fc09f018e032c045810710be06e42ff80ab256a04f41f285fd2bf6568c3b6856b084e0f0c14095fe8157027c95a80c707060f942fe95fb0116068409e80ab086e013c0d084270ac60de4a4341078192031c0d089ea813f20c40a48be1013e052408388310196320c5408c1a8293027c110810702ba07440a485eb0986063c1a48127082620bc42c82be8293022c42f80cb0fbe05220aec09f0442041c2f584c3057a0ec40ae81690466032c4118c3f2a22309a119c169079e063c1a484130cbe54240658c3282bb0884045885f02ba041c261808b0692032c256814990be2cd2083cc0f0116093408381488443027c045885f0466097c83c88bb117e1e941108b2717fe1b7427d82678bce22a2110c08b10be08cc1e6827300520af412f907911761daca97816907621f2404f844d0dd2088212fcc0f0116217c119824d020f027c66b8529020e2252126c85f16ed08ce0658bcd01962cd40a49079019622ec426809f186a024c9f941498196311a093c18f08f5041e2e7884d19ae024c35d8d10813f06e40458107013d048e1a5831c820f177488b80c9028a18cc2de80c702922624483802d034219aa04fc08b024e032c014885d013e041c091916b117605740b481d10d82322ca888c7683a3302ca888bec82bb161c5ac41238466338a083c1b924ce30740ae916b11861ea48f683ef0692063c5a6409f8116032c3748127005221740e8809f020e45ac36e8505117e164c44b8c7f0df210a428d86990929041e39390791176041c11081690d821b74282859302462fd2110cb270dba0ccc20b8d8d055a2c5a083cbed020e2d6204fc85d0116032c014812703a232cc1bb85931996146c17d845902ca027c1c141d18372499c0ae87c9051a2d320aec28d16ed049e0658c1b10ba032c59a8c470dd224d428286d3184e544461f87270b2630b4091c4290a36125420587512199047e5998c4104be308a083c169066502561d587c8811702540458d05023e036c08395a3040e179c8cc81b5180e32940938c86823f025404583e50bfa57ec95a813d108e044c20d8619020e036c08f8c07199e2a8c652411f819630ec083c0950116341406d8107036a163c61f8cab19a62a8c605410781163414065872081b7217403e87328117022c09180db020e337c61d885726fa2fe2045c1d1020e025409180db023e10840ae8507032209dc326808b0c55074606d8cde82bb30849be8be68247041c08f80db012a1b2c1038c0700fa333c04884990a0e466409182211176213425b4107823e29b406dc11f01b6041c0ae858f040e0254a3483932ac616d4a389511139a17ac2e5926d0e4a1de4460885903a225444b641d1947e2644534415d823e1b2c3904123828a0d94091811302b9041e08f80950372178403e81d128d256541c981810db6018ca348393028e54444c0858906f24fb43aa82af162a41347cf94e5207103e637482b50f2e48ea03ed69511be0f8417b8189020e01f42dd80f881b7036c0e88233aa2232ca0e8c11f0e41070643b888519ad036e0e0811f0372210c2c7820728d20f1453a819107de20b43de820d01b6303c0488cd68383047c04a96950bc206e43909511028e51a436595950726060436d944500c60d1c1bc858927da0abc0e082d3036e3ca45d581911451048e88b81451275047e0e88c07012a074408f885d19be0f443be8cce823f048c065885d187a2f2c6188c15079e047a0e8c09501960c9c42e858f19c61c2c669412386ca289204ac123012a301a0b9c79104f9025604a812314da51945b64127878e0b02091c1d1024606e412681472a220f9439d82cf137e0f0c93690c9136a049c49c93b2824705cca88812307ee12742038285094505ce133812307ee08cc24e84a3080e173c0dc946507e6300c5e9887710f20ecc88087cf20f205cc5ed80fb028a0d740b044a3a8ca2f9a24ec3f7012a29b2133c09504ce081a13bc64d1795099e2f3812307ee09dc1338407a8ca302213bc3f7012a08cc517919114dd048e1fb809504662c8c5b781232a222d541e5961d104e20bc880885310b220ec3928147141a141c1f985a1135621fa091c3f716de2c8c5b5827716aa1ebc04a8a0d0466048cb0683f282470f5c43b910120f22d1c0a28775024509de1fb8b6b16de2c8c0dc8b3b04660f2c203961d168e209c1b2910110761ebc0a2872506822dac13b92a716260d3c30f43f7812a08cc2e5849d07ee))) (q (ReplayFast.packedGroup 6 0x32aa08bcb67010a130c0288b5901962cd42f485050dae091c68295a3256a2dc45a68133022e209c3fc8853101209ec279884b10e2163c0e78864848f2cd436b85050bfe1e5c5bb86e9081645ac297851b117e0aa45ae88970a822c5a11ac3ab022d08ce3c890ca8463143ca2e42218d760244122421784d2059a104d2ed273507ce0c88246822f0f1cb7040bf8a1e02fa088cfd10fea25ba04fd257025d022e70482df1cc5021600a8085013e044404585ff0a4a141436494e301821e448658f631cca03544e44085802a0f942fe809f0116045c6768117002a0f942fe876d013e022c0dc81f3028e1d1c29885852b2a5a04031870701a202144f941f38a0a027c10381b90786044404f8117002a0f943b685ff0a4a1b2415a90432b2a07cc3bf8281208205142b88eca83e7209481f4117802a022c0f9811708c65124023820883e7022c00a87310222027c28285ff0a4a022c0dc83c3002a081c0f980cf019a06841f2876d02ce51b4aff8431085e0a4c01682c906a108262b181df83be0cf4a9f41f3819e022c06681a10222005404f81672bfe587c36480c11c7e27242c98a091eb5044600a81110116027c2ff876d0bfa0f94afd92b5027a03e429985c106ee1e4413f81731a9e0824ad38d2a8223022c04f80150bfa0f940f98731022107cea24807d2b4d077e19e88b28223141408841b7ab8e4602088c1b7002a04440dc83c3013e4ad41f2876d04b656820dbc111070e06da0e4c5dd0ac2158c29a843705ed06de0dc83c3013e00541f285fd0eda022c2ff92b50bba050c09e825b01f20cdc1d385c1046206841c184370ac61d34b23962709ad044604f8015040e022c0dc85ff036e54fc1e183e50eda279c15a92f503920744088959528660b2c92a93b306ca0d0469581df093e27b20e8c1452ca907261d38a9d265e34aa0dbc0152a7e022c19e81258292118a088ca430a4e40bc82085731d9503e62ee85c70942157a00ac09f002a042c0458015013e081c2fd8147252a232408880f9024a07242838a550e4a1d0c0db41c9824a022c00a809f040e23240c681910d960d5a0dbc5132d7e0f3c1308bd8824b044404f83f50222022c00a809f040e17ec0a392950e4a14c42c2844501f217aca3486cb078a1de445f87a509e61b742768a3a8217544410340f9813e044400a820701160834464810b0bd203e4594410b813e0054103808b1192042ca328b768223022c00a809f040e17742fd81470a62161494a8baf0ee2127c95f410b813e29d207cc5cf037228cc6008bd7031a02fe3258602802b027c04585ff002a02fca7186c90f2e03e429285171ec606445f6851721961aec28b8f630322327a07cc0bf0116538c2ff8797002a03e404f808b13921b24a7185ff021614343e9410b949e295a07cc09f01162724a7185ff0f2e1b244c687d2817f005404f85050bfe149406085e7017e03e40c694611c3a023c5ff40f9813e005428285ff0a4a1b2406089c91cbe3d6c05f8309012629a205fc01514aa027c28285e7142202fc301887901f22c9a05fc015017e027c52a8a1106ee06bc5bb907911760c2407cc84d0f3e2d9a05fc015013e14142ff85250182179c09280bf031a518470e808f0f8e04445f240bf824a173c0458015013e14142ff85250bce072405f81b70c0605141b2887908b23ad43e7810b0ae207cc28980f8839314142ff85250182063c1958a57145a024c35d81d0824b005404f85050bfe149406081250392085c0c88b96842f2d4c58f86bb012207463698e5f106639820e4c0c106562ca43f68b68824b284c4ff8a072886282a00ac08b0fce0052088c517198903e652d828d1481005607c81110bce049400a835d028a173c045845902c2042c07d80290bc656da092c01501f2445c2de835d028a04440c6808b013e17fc22c810b24aa34ac35b850514ea179c99d8a3e802b044400a809f024903e608880150bce027c07c81d1036f173c0db81c90b9e1f2c2078bd88393103c52641b785ce2f8a07cc015013e04440c7818d149a0514195808b0bfe0d9422c810b01f104460db8111002a07240e8c145013e022c2ff836508b2042cb1541c9969e2c748c88b44822304440dbc377002a06beacb8b4c82230054045809f065604440c88b4506ae05760a2836508b2042a088c5ff140e2814282911706ca4fa42de84590d6e11b205fc5e7017e044428385cf061a51843018877110244043d481270b01044605f85cf0bce26b443b888122021ea483c812714b502fe2e7811109c50206b0d82ef23010056186809f011606e40ae837708b202fc0db944f002a10a404082b328465aec3ab863b13150206353821f22ca124200ac1b7013e05741eb80bf2b2600a42ff808b06ee116400a85cf061a17740dc85270a0a06bc040816124aa5a92040c37708b2513c293800500760ecc1eb8569027a0e0c17e870303920224040817726460b5c3a590710ada41920e4c5dd09b2061c2a74081876602240408177074e0b5c1fe9072836f05741bb8165017e00a404f815d07ae564c2ff808b06ee116400a85dd0ad206e40998143070606dc9c5932307320744214855d0b7651b4ad384f71a5606bc0e48217021b34a40864217857a2a1439392271f3a0b6482c41d18bba06e42ff85270a0a0cd4002818700fe27541d08ea51ebe05bc73141b78116) (q (ReplayFast.packedGroup 6 0xa360da80850dce2acc5618a8d28ca27e401092b51602055c8748ad9063e21da13fc085158509f69fc808284d356bc231426785421cfa132c6db0301095e2f385eb1605093e6488803178d091e1b282130ecd08f6b808d2a84672a340ebd4651565070eb808d1483470af41e694110b5a068a0dec227034716bc2d440ab8b5613aa010c4c30ad2020c08b80210c1e5572010c0210156045c3738a8d07ca17f43b68569010643a443c88810f9e1ea4b2d8aff0bba048c5738791019658c43364123822e11ec1468ad91586075c09340ab859a045c26580cb0f2258c4aa193c51ce2068c56c862515662a840e18b9107f2238a010c5690106045c01093f915ce2c1c04a8ad905ba5572010c117160e02ac08b86e70a0a00840658ac28157045c58380ab0ad2045c3008593151a557457881690196020c214851b022e1b4c3b5856915861ba41e8916b081622ec09188d7219a1d4424a41238fe2146c33e835f15660bec837952f01120dfa054c7e30245020e0658233015206d408b827d0bd2020c03d8ac30c0621dc880916b160d02a61198083015206f43c88f288467032c08b8ae7022e00a404183ab00f617a413e84111585049e5dc8aa08187045c5734083810608f409381b5022e2be408b82ab04fa17a415280c31585049e041823d01530aac08b80a901c22be4364827d0cee08ca054c2ab054a045c00f80a9157a2bdc0938afa8153045c13e85e9018602a211ec23d0156020c06e80c701921b1a041c083047b045c00f955c839f17f412740838196020a055c1170995020e08b802904d2020c1eb827d0bd202ac82d89850cf617f4374837509622b0c0618afb0dba2aac3c18a9881872acc7a38b068157020c0de80a9256a04cc06385fd022e09a400f96310f2209fc6a589a5278a102439280c3068e02aa0dec117003e02a45838b01022e049e13e8a8d024e2be2054c1171585020e08b801f037a1db495a85fd07ca031c06489110996416c2ef82dd0d8e067c6a58d15052e020c4128493015106f608b85ff0f2e1ba4583852f158502ae5598ad9151a05a4055880a82df007c58041278dba099a08bc0850c620272058cca5047a3152054c5c10b6e06f4b60409d810a02a4058809d053e0aa426182cd022e049c0e792b51a0a0f9407080c701920e0c0408389048d049e1b283dd132603841628478822f02a404284c3059a02c40b792b507ca568c06383830102049c08b416f822e063c04e808509860a7c15485cf1062307416090e881530274054816f04ae4ad468280c701922444177838284af17fc042809d0f2e02a414f86e9184e32cc04e85050dba0384867416f810a141414f85ff0a4205bc12b8d052d1d095e2ff825682df17fc04285210076130c1668505053e0aa408b81071062099495a85fd07ca4da406e87b7018e032409e83830342109caff92f514320b2c1258005009e153c0458b9f13c23d0c0b7875d1d3a539475142658bfe148428282578dd2309c3cb86d7219d02a604e8117031e130c054826504ae4ad468280e1018e03241c1891128da124c9e1804b02ce1d6c3ae926484af20c40428117053e173c60e825684cb0b5c2f4826485af20c404284c3053e0f2416c4265820e045c2e786e1198613dc07d815f028604f4a368431108d02a626181170bfe148428280a904ca568c0934265810a0a7c08b883105ae30741cd40a9822e063c7b18085053e14f4083883105ae4da43db80c701923c242138f4d0ea601542358865001d027606580a9010a130c95a8d0507ca568c16680c7019204f41c1809d01ca0b9c184808104ca091e18e8117048e08f218ecc930b26328a184d2b5070624442ff852105df5a3c0d0842708621f145754127831e173c09390e885cf045c261828d05b3045c0c785cf21d2045c1d982d9078e306a133c2670f7502a60548c270bfe0b963cb836684cf22ec45f87a504cd02a6418811709860ecc60e80a905b3045c0c7887911021f3c3d490e707da03ec34742d7822e1ba40c78f5d00ba164c0f042c9939a30a41e68c78815317a408b818f0b9e021430184f701ca031c04480a9070655243894127831e21e444087cf0f52596c0938c8685830ebc0c788810f52049c1f6834f17390afe95a87b70192031c09e8383013a22c4026826a84a7337c66789911875048e1d593dc822f02143188085015a2d6408b80cb02462cd428286d719d1048e08b84c30756032c2f4850508222cd208fc2bd0245045e04280ad16b20214056811f0bd2568c06584c3022e2cd45a684d509c9045e04280ad022d047e04280ad022e032c2618253020e20c408f8b77052b02545a64253810a032c05682950bd2130c1d582531062047c0a38165068e0afc8f68845104d0afe3b08b36823f047c5a4896916e5094e04280ad098620c42c78b6f012a2d1a040c11b086e052402781b70102094a159c72706b50a8e1ac88ec852717a427842918bda212a0cdc0ad033509361ee824c83af0a8c0eb428187762aa2125c0070495074e0e980f284fb141407942778776103203dc07b01e509a6166802884c307c4172425f898a1942126c35911d1053e369854c807b00f40a74117822e063c64f8247831e073c68292b5018e032448883832d1e20440a48437084e325c3ac8710839f032c2ff8cb30f2e1ba4205851b192e16542c98ca5020e) (ReplayFast.packedGroup 6 0x1dac01183d30e4e41e42c785930c0622ec57f8af10b4a1f0433d8385001e08942df923480f701ec0b741c980ea054c0698663036a02c428b90f100f717ac03d83d30c0501d6058807503830704b4381b48383008c567407581622b9c03a801503820eec47c41c182a602c457380d30382070e04b8206838302c44cd4075836a02c4011815300f601d40588ae70776070c0e085df02a6034cab141c3802a02c4573829d0fdd0706058807b036a054c01181c115ce01d603a8ace838302c40da85eb02a60d7c0e0823306be01ec06981d30c0621e43f8801515f22bfc5598677012216541228af104ce2a820e0c015053a40120dac00101622c1a0cac9230109054e0a98173819600520a9c9f9016300541218084802b00540588127157e054c04b8a7b0b9e000456286d30a0a1ecc466415380520054058812715720eac0008a62824f021408b8662816300545618153024e00842f38015005202c40b9850706ee06542e7860310ee21e488087cf20f256dc07d8161028a306a0cac015166905ce00a8a3e82a7008400a80010bfe1ba40a986d30a0a3d7429290f104fd054e093801500022b14a718152824f05cc00a8001024e24d459a4173802a00a4000817305ae06d45624173802a00a40b98195059606d6b438ab8832b05cc01085050bfe1494000881c82e7005400081538b1e30f2058c0150161049e00a8c2680eb17ac1e58074802b00542f5916b118221644d683d10b421b542829106824b051494940bf822e296204bd5110501007e0008b76802b0054000801f160e00a40008085022e198c2f3812507920eac04b8df910521f3c2c98b771996173c3708cc311b613dc3c640978792198c2f3809700ea02fa092c0850246251cad68001178e00a4a118c91049e07344104123800232ca05fc0010173163c537401f8052005409180b90002020c00f8a8f15f627ec12b80be824702e400080830052021433185e7041a180c43c87cf021e2ddc1d9816a821f000453a40b98002173c2e68b68802b000400a82d7160d005605c800121e2005458340b98002268c041801f040e179c10681c10c0502c60008c46812f00042e785cb16dd01d61d58640800300043b68075012e06e41f28029256a033c06595b51f060bdc015815906e2054cad740978002130c0008173012e02c4042823f000205cc04b80b1010a2b1a058c00100520f942fe802b0782090c103848b0b1e2b2a04bc709031e0634522407580ea025c0dc802306e2054c134409d872a099204bc097022e000456740978002027404b81b51491025e000809d0cc6179c03a8097159e29245a08a91078e2344626409d800208cc03a800104862b3a04bc00102e6315203ac029000300040b98075099601d40b9809d00021b7c0c7818d14b101d605c809700ea02e41d580b1000214143738a8d13f217a41f991cf10f222041e387cf0f522b64b2d95b706fa073c57f82db067a0a3c792407580ea025c05c4075821e173c0b980b1017227e4561828d0a2e01d44cc410f817202c400089e311fe29ea05cc23d016302c409180b911a2173c0b9809d010a198c2f380010a0a180c43c88810f9e1ea4b2d95b708f603ec5288c87021e0b02091c0b90b9e02140b9809d0756198c2f38505082228fc54883c72b46306a05cc173013a02143318173013a0eac2f38001142223fc59a88d1169a0f1c320960d14aa077c09240b1800205cc1668085013a30ac3318b5914b20fcc058887710f221ec42987cf0f7a225cadb8c7b01f6327c05c8c27021f077c0e440b98bba141c2fe81730eda1b5c14982910852325a04bc11700021b9c5469183024501d62f386628003082c0008117010602bc2f08cfd21e2032c01088cb009614145618ab3160217a41e482270dae0b3ca0889e703c50006105819514f20b6403a81950bfa082c3b68ab303e62be404b800105b2065403a820b012e2acc0f98af90bc2145c1f285fd0eda15a405c8ac303be043c2c98af10852070a087c1df0bfe1cf40e791930d9e0d4421a810f0d6e195c37b889d0f5254a43b240b985b223fc1054097832a082c04b80b9040e1cec16788ff1586256c1a38349054e2b6205cc19513350006103873b237a0b3c337849f0942186c346800080eb0b6416e86630bce0654105807511fe02e456140758a2e0eac03d84110c82180c56183c711022b643d48075024d0b7601581952ab90b660ca89f885af4624042420b859a0b5c08b8083015e1784105873b05b2032c95a82cf21e233f40a889e7238a245426f87b70c350b6639d85f90eda14c48de8583093e12843378001033e1a34af98d0684170b5c041811702e617fc307820a847b05cc573410f83be08f405a810f1b72547c2e085272c6d0b5e0b9819515cd02e605c9505021f043c17b419587ca17f4166876d010a090c0ca42cba1e2021200fc01f00560212146cae713f22acc3d38ac282e705cc065828c846702140dc8ace836b06e45a0946517a905ce146879121760a340b981b504660b2a0ebc08503ad0b2e14688ef010a27e2149c6d719760a4c37b8089092e1adcae385c6851b0a34447828d00520b3418a42c5ab460a5a160cb4d18f6320a14bd2b5027a17f4afd876d111a50cc1d38461122e0742146c1b5051a068e014808515662b0c4b383b1044e008458094710bd2141436b81a315b1))))) (q (q (q (ReplayFast.packedGroup 6 0x45e5ca8ddf01da046c423410f96e220c45bb82951681042e00080db14e503be00f82070be61784306814728d21b2caca839301de1152011c01f040e008ca3440db803e081c06d85f30bb6183404b814728d21b2caca839308aa558c077c6db00c64fb4a2240db803e081c68280c380021af205fc001181902e60008ce4816713249e340b18be6212204bc07d003e042a042c0011886339488f877680fb007c103807d0e761ff487880770bb649bc0ce801b003a17cc306895d0a4501de000807680fb007c4ba820680eb0004420401f85a201d400f942d00ea176ca85801f00fa01d404b875d0bb6007c04288cf06f20ae400f85690bee0f840c4809d0d9a03f40ad8491008e492204ec5f711c1025e00f816702262492042c0750e2e007a041cc970b22329203ac061000201d400f83bb22b2021458a83d506ee2614539807d0105021600f892300e9020e0008c0d1786069466a86c902e214441108a390fe2225437d407b800203ba03ac00100ea1dcc03bc6bd14e501d6000801f005229cc672824300fa23442318c0d0d9205c466a8525191a004404885110692397c81e906d268a57fa014c001195d007e03a943b003e304403a893f2876007c014827918dd01d60008c4300ea0dc405995cd00024d345398cd5181a59ac6724075803e01860008c6a80570624011c3932ac5007e00f802325c211c449f8c1b184e025462340238002310c00fc01f059a008c9708471127e493c27b802b07560f2401482b50dd2018404a937d17c101866078c910dae0af46c781bc8053493c2ed950b08e217dc1e0819d231646243fe8029003a050c1ce806302ca0de43ae82b7037500ae1648cb318ee41e445f87ff0f4a449c64f90f10fe62fb2014d0f10a45009e35d87ea8047000400f802319ca009c60682270052178468087250e4e32341ee814506ca049419f813f00c20272014c001003e008c6728027181a59ac66a4027800217bc3b590f12312335466e852d0ba2449cb1a849910aa0e3440f40238002007c01180db19aa0004ad18c8d06924ad409983e507920eac166851107d6209c4168809112e21c4392953f0d9e242c60683c1052d008e000802319ca17bc3dd86d5117e1e94791800121e2276466a4023800237b4657402188ba01da00fc01f002a4b8449f8a51012a29d200fc01508e2296200aca730003005400f818f0002008c0138029019629ec3f18015003e063c014800100460084544856514fa51c411a8a7e8053008c04190f1004e17ac0008ab30196519c5614027800202c2010c0210047000400a8a79003d000600a801f0322063c08b8a11010a090c0148015003e064408b8085005629c40c78027000202544188a048003007c00083e70bfe1e5c0114027802a007c0c88117010a00ac538818f0002284c8c480b88047045c04280010bfe43c428286e90a4a04c200fc01f0046009c065801f0046009c00a816d00ea068c1eb8001055619f41dc840115b22c1c561837512b22a8203ac02315cd009e39480148047021401380230051009e04280270047248c0114027803e008c0428947077200540c68117005629c400083772c0a29d451f8a2707a21b54013811f117e29443ff8897028a445c3c08505221a09ec37c856f03f63b4a011c015003e063405f401f802a008c069801f00ea259c5ac80851246034c00a89672a22081c0428947162e2cd401486d506ee047c0d7407580ea2b9c03d8ac3012e0eecaae85df24464b1c09082f680f7260c878937d156501d60698085231243c4015820700ea06542c7800104a501d6069808500564624b47405187260622011c0231422045c5464023804609f44fc827d010a538c015872114d9008e0618a58803f007c06980010bfe32cc5bb8b07032a145c16594e3012e311c37489af19ae337c29285e9040e1b5c3ee852d1bae12646ea93bc803f00040878cb304fa2dda00ac01f00f61f9402881b90046045c0158127002a24a41de8075000217fc2c7879705862db203dc01f00a206e401180151506049c494807b0b9e048c0e08c76824701440dc8023002a045c4948a5880f701440dc8023002a24a403a8b58803f014401181270bce045c000801f0b9e01ec1d78153078e048a0a9c0510372008c54180011921048e3208a7480f701440dc8023002a24a4091405182e60144567815302ba014403d816b0b9e01442078a4482d70a1462a415d80a201d45a0405182e601440ae816b13f205bc33181d682df27e42e785eb002a1f2c142851715662b9c301829d077221dc880907925c62b620b5c0510369057602880b180022c1a028c085016201440b58085005605bc14285cf024e179c00a968f0a2e180c43b910120f2057463b416f810a005449185cf081e02fa0b5c16b00a2173c09385930b1e179c00a80850002337c6658a750852145c301887911021f3c3d488db2b6e022407d951f036e1c7438c86bf1396248c00085ff0f2e091c0b7416b80a20ecc2e781270bce01d40008cd714ea08c40b54051803e021400a892300ea014487b8b5883830f3c39389ce836b01d4546416f800232cc23d8c9082a70214058c3b91236005200fc075003d01ee0008c6e80eb02c40e081c9046602c40da807502a6145c03d81c915ce034c5598ad907620af40e181b500ea02c456c83cf0bd62b9c1dd801507aa) (q (ReplayFast.packedGroup 6 0x9e636a85ef11722c9a06ec3d10daa17bc36480dd09ea301a06ec6bb01b9094e36482530dae42dc13c904f01c209f486380dd08ce32e213ec44716bd09e62238bf681bb024c82780dd1cd9044666c8b7119a6302c0888c6884ef1e3c772424f8796243a0bbc17703632edc07941a58bb214749374177834a032c6238bb702ee032c17492e1183506960d280cb0e6e30b20d2c0cb034a2a6c61d41a59a0a032c2c88c3e82ef032c61a4161850e0a743ca81b08253089c14e812904ce09e405f807b04ee093c152829d02c205dc00c80610442074c0d283b1011a0d2c71480c10a1200142648fa1057a1e4405c83cf2802053c11882e082ef06d413b959682c309dc127801900f60ff41528791036a301411080b9038602341da85d30d960a8c10381d30a121c9c83c83cf229e22ec45e87cf101a05dc07d8161060204cc15d832484f304a406f426784ce089a13bc2a504ed093e152824f04ef0ffc134c07b0029093e14e824f04ce01ec1fe8b1504d202fc06f88150f86498c030817104420b1c04681c301fe382c1028e0484d30a7412794070f86037c14389dc84cf0a9400a424f854a005413383b7053a4d5c15283d50032093cab580df09b6149c1418287051e556c35a89cb04d209dc71b81f91c9509de143820503fa38ca134c0d503b1093e0b880c1049d099ea648167036904a6150822705420ab400c83d710262b0c09e8c5306e6059c3ca9433025102c600f80b1040d09962ec950a84af188c9fb4253981e1aec66b40198032544413b80f2849f034c292850911ed05ee87880f280330064103801f08e206d200cc3bb0032093c07092e2803300641298311019218fc0bd42538032026c053838302f74fe4079401987ae0eec0bd81810b66062406380190226352a127c47107760324127817b018e10640ba80e4849f0eec376424780ea0dea11ec89b209208f481342458bea184c3054001800259da121c001126505d6000817481e70004079423f800215f211ec0011f5d05c6000817083b300040ec42358002447a119c0012abd08c6000845a845f000455842278002310a112c00119a908860008b74841b0004533420b8002165a0f9c0010b3507a6000859c83c7000460c41e18002312a0efc0011901075e0008c7c83a7000464641cf8002323a0e4c00115f9070e0008cdc8383000466041bd80022b320ddc00118d906e60008ad6836f000454541b580022c120d7c00115dd068e0008bfc833b000454f419580022e1a0c9c001173506460008b64831f0004507418d80022f120b9c001198d05be0008cc882d7000452f415d80023172098c0cd0721049e22385012151020e0ae81311956049c041415d800232bc2fb93cd193e032c61381311956049c64b85d70dae13e43d288bf0f764fbc659413195ce000465785f3026218342da8127096904c6098852b024e12d45734131800232bc2f993cd193e12640ae8b590baa05a4098876b0be2207c45d916b02d505760008caf0be64f3464f85db272e182c5f684f70d76057465985f1267605ae0658c2682bb000465785f30bb6201a0a9c5f30d39049e5738001195e147c30881270b6a203c65592e118ee032c61385db16b205a42eb8ca50bb2327c2e484990dae17b43868737196504fe2fb947d095104c63c78cb2824f000441a8cae82471dbc3b88038818b049c353878f0d46045ca7887550e6e5aec15b80c52652550c35983e512f6048c48285f51dca08bca19959502ce04bc17595a91392100a093c6a70e6e289c091c12301a6247435386a3022e1e3c482812729e20f944a480c50eaa081c36796bb056e309c0988ba1039a12ca098c5ed09fe216c400827b039a2ea2093c1230d461a9c0698117123a1e3ca7887552d7631da092c125161202445884125811a023c5be4123923a1a7c35386a3022e07a43c780d307ce0adc09192510002121c0c990390eaa15f482e41238d4e048c49f8b1682471a8c08b86a7123a24145dd83d90c41045e3c7811702370f8c94e411787b650f2087c001128e043c0ec80012449043e069809681bf00045e140bd800232bc03ac001017a009c0ba80cb2b464ad4aaf93690266031c1c18c6b188601d464683ab0dae15dc00087f9071e496c5e18c0d06f2274a05ec0270f2e00040ba80cb000259dcb3e40958eaa3e72013c095004e1e3c308851f27de175c2fa891d0eda032406583e5256a53c406280e11f8e550c09e884701be1ce438392cd0d660e9c1e1811704d64d8c02482bf197a30b462f8c7f176a073407f8e90812b009c3c786110a3e24743b680cb07ca4ad4a7880c501c2550c09e87390e0e4b3435983a70786045c9b182bf16b9009e05e810f012a31bc41880cb176e3244623802719ad025605e810f012a31a441880cb176e322c61f8cd3004f0d240498026812b046c04a8bb710625104641411b976e510463140bd8236338c60580cb03c231a42f8811707961dec46187a9017a2f0208dc11b181e046c41880c901962edc374811703ce2f1c6238c9119ae073436b84fd1fc203848014117819603244188b950552377c1bc8117027a04bc4e9962f2cfd046e087811b07964e6446187a9017a22ec2f7876b012a2edc418816919062e742ea8499022e207c2968c8682372edc06588310bde0ebc0b48c63182231342ea84990daa25fc3868b9318ce) (ReplayFast.packedGroup 6 0x43c01781c103ae0acc0b7402f80da124c048832d00ca017408f8611243a081c2dc802f07ae0fec038815906524674aca407187ae0cb4032813d06e60da44b5919d281100be90e85d90bee4484308924f00da124c02e832d00ca01c41bc87530eb2574c9e594090c460e2c04e843b050e00bc81f827f047a15b43799034823f493c048806d0926043c19681cb02660d1c63f811f16be48b464c83c7075e0fa4413880906360af4630837115e5047e02e82b3040d043e1968065021e574cb00410f80da124c048832d06f206bc0808680812301b40cb408583b20052000c28d0f220ee448d8631128e02440009511040e06340c98727010900060488631002a251c0c6819507a2544410385ef061a00044b1850927ce053c8b58643117e1e944ca84f308920752048d5ad0772246c0878631002a02440e781e307a2258c0fe814e8123251ca11810f02ba0ee41a58127039a0ddc0008090821f047c1eb8631128e043c14683b9058a0f5c95a85fd018e544414e822b1d5e1d7407e89db273505761468791021e07843189511040e0ee40dd8727128a049e094938a823f047c093828d2a22244c3c8810f02ba0a343188207088e005428181e103761c9c29390ab0ea205da093c10f02ba18c4a8882071d02568c37480011226149c093411fab5a18c4a888207002a251c1dc837707e24e2c75785270252508c37480010a1241bc80181fb04861b5408f87bb0a2a075a087c6312a22081cb0c8129021e1eec05c87910519043e1eb88bf0ffe093487c88f51252000431880150252043c494823504f509363188015021e24a4126428d80f6228c00a40918dd23fba02fc05f2569023e069808f0122068a04cc5310bf21cec17187650b0602642b14285a03215bc76342819a0a3d4a13fc00b20aa1bc4820427da342468a13cd33d1f2909de10b825284cf4114378904684ab5bb45dd422f81520052106c01f0a86081a0c8c0d301b5063e364817120d90246048820d0126063a048c091011a064210fc837220a012cb74419b9aa21832047c08f01222c9a0bac76b017102f61d7818b11e637e2056c429092102a606580ad0152089c17281750152089c01481d3036a341405e92b503362e5409986e501bd066e1d783ad0442066c05f40ad819602a405680b900ea0ac40da80bd172905d6ad181b4815b02a43b9879700ea05d4056836f045e06d4013899d0d4e1bfc3b389e904aa087a117c22f02e902b60ba80ad03a608be22981b4815b01d405480df005202fc1d685a28153034c05480b90da609e40e980ad00ea0ab413380bf01be1d7c3ff88bf280102b6054827d04f2074c05c83d7015a018415e801904420ecc2f8816906ea08bc05f882304ed09f605480b904f2074ca0088bf0ffe1b4c06f80cb12c2089a13cc0a90cfa02fc05c85f10da622e413bc0cb044d08be03a914681531e4405440c780d648548b040a991ea05d49e28db3018e08bc065822711ea02a400c822103a60f343f987fb0fe225bc112851b02d21b5c11b80cb26d24ad42fe876d01a605d403082bd2a5e357c6c18d8f039a279c48a8d8901ca03d435c92c1125635f2129c51f01c9079e0f38ffb03ea3eda0f3c20303fa3e020dfd6c50009065e23e848108d6429a03ac19700ea06d20d2c0c52cae18520bbc69b02ed065e03a81b082ef1404853415587265752088c62322fd01d60aa80270a3e18449cb82ab106a16d4088880f00ea020a0aac17505520a7c155845306e2059c0b280bd28121e5c00086e9046a405208cc15f06e204ba089c5b725350326500926e815b0edc48640a9836a009e013805d01521edc0568791018f0f94a12817511b102b605e8167015a0dc4a7881750eaa094a05ec0c70e1e341408c8113017902b60b3875d06e205d412940a980ba009c05495110d96051c25a879700021ba406480c70a7200b45608477214102a6056817702aa04f41bb80a902cd05de01380ad10620ddc02e891302ea05dc5ca8ddf01da050c065884700960124458821b0d42463a0bbc175019600043749423046a3f82056c05d004e1e5c08880bd015a21740b886c90a421404865411186e2059c0b280ed01530464423402781ba069405481110192031c070924f032e009a088c4b501c2041e2da921c815303740d28bb7020e032402e80a922ea1e8423b846b2045041e42f8107138e009a054c05d034a06fc0548bb701924b840658177113604440f3912f273506fe87081be84a711ac2409030837f031c95a80cb07064b849b487b707ca17dc13b878f0f1653c4aa186110c4a038421d88b1260224f40248b94834b0374041405d82e6037464b8173036205cc0d28d05028e377c02e41a582e6032406e81a500ba2e546ef80ed13e2009c06383a8834b032449f81bf004d02a6054869902ef032497080cb06f22e544c08bb7234a22c4897821f266648c43b240a980ba1a6c0548111978e2edc0bb8bbb07921d82054d2e101ba032c1648bab176e1d845d0405d81ba325c065805d25c203240f386e902ee2ed49708c7f19960d340e68fef01520dc462f40dd81ba069406e951101e5037606585f701ba1e4c25c87892a8626cc34586250e6e27dc7388277136a1aa407983770ed1037661780cb0dd200640bb89130f2a27dc62989b3278a0444129827901ba09f45f8859117f109f636a85ef1171))) (q (ReplayFast.packedGroup 6 0x3dec9cd81f90eaa3e3214ec7551f29085e10b8ebb0ade0a8210bc2a505260a747c78445000a049c154865b0096056c77680d900f21eac3d886eb234e0a440f9856909ce085c7cc80e525f2091400a42a980ae3a3401980210f62469c1548f9b0a9607a2154c293088a1d340934291861a0ce414842a5853a3e3c24482a4854f09fc00242a58526015c7ca82a51f1a0814153888b0686008401882171c4d0a9e45a93111f350a9602b8f95054215bc75d829302b63a3401982a703e20a9401042a79d1a3e540358f7b27361384152c343111622d4151c74f1f350a86149829d1f1e015c1508489053d0a867cf84450ea2049a14fcf950ce607cc98d8218853b0a4c222841d09221d347cd82978a8e4b2c8b181e8852b1d4403d4293847e3e72148d1c91ef501663568058851b11fc7764281804a0c64441427f81b23bb213dc18300ba3e540488f8e839f02a40138379039d09ae2f985d70c1a5ba43ac819284cf176c00f9011040d095628c91d2849b17dc00a40598d160162121c3bd0e8108f62f9858527da16d430642358bae5a0a119d027031e40c20cec19d204507ce22e81f284531174211421d88ba47aa0f4c45d03d1086622e844a80f3117403c405d88ee0172106c69b00b9080623a805c80df01bc02e41fb88fa01720f6c59100b9078e235805c833b11a402e419988ca01720c7c45f00b9060e240805c827f0db40844121824204fa058cc2f016105f624081e882b30de4aee41158106296206fc57b0e09037606e80a8813317bc38640918cb6275a024c94900910216237805c809302a400a80490bf21cec298858300f619bc39882cf1f2602143ac95bb01e5021604280490e62045444f81590bf21cec29885830cde0b3c7c9868d12ca0f94054801500f64a543b680910132592c19e83a50eae1c0c2848525031e555c358906b20363a64838824b0306153c338827120c1024629885830d1a19bc04883a50ab251fa048cf93002a1d94353861d23521424ae9820101bd01f627985a709dd012608a80a91ba60f94167808519ea51a495a805f00fa0124079407d810a0f94a34811528e2056495a80a9059e0c8c00a8dd319ea1cec2b48773050204ac048800f06fa39ec73f8e7d104e066433f875d0eb20a3c3fc8e851d0e08cc11386450dfa08a40be404982a251c40ac8323002a0d4c87886db03b6587c94f80491c7e149c03e95d715c6067203ec75d00f9045667a8028810b252467a811503c60214a8b85e1041a03ca08ac94919ea045405481ec83bb1c7c0ee41ed8bf202141f295fb066104560798cf5129204540f18085802a0a0404241e3929202a203ac2b100ea0ada0f0c5310cde4a540a080f883af0874135939b04aa049436c41d586ca0de496e41cf8a3e05940b38127039b125499988e483971cd44e241c18ade15b476641ab8a36146400a419b9d9215c481b41618bb209ac85184dc81b728845148a1528822872058c0b101b6058424881270a324cca0b0c7951a521d9c1bb836b0032314c09540db8f2a1da41bb835f06d6072a058c6a7018a08640cd81cd245a121c058874d0f2a496491684f70eaa01ac3928699028a27dcb5d848f2a22187469a828f01b607040d5816104a906ae7c381251cde396471681ab1c9907064e481c103aa3e1c0e789fc83ab453c53541cd843203ca0cdc19b06ee0d7c1b5875b0397006409589a50bae24220cdc2190d4e031435187950ec64f240e683d51a6a4ff406085f713ee184420489b90d92231c26696910336081c0e581d503da09520eacf870016049411f8e5883831f5c0e08e6c839f024c51841cd8d4e1e54b5d419b8be6066a0e5c9c91f0e002c5148727143507263698bbe83831b4c51441bd8da629ba0ddc50300b906e64ca805c832f40fc0cb8266836f15e42bf94e6835f039400a4197a07e1bcc37a904e832b1a5403485f322fd064e0b380f2831b057c07941778b824afc2bc834482e7085c072416f914a125402e416b8a1601720aec44700b902ee0c48d15017613043ec40bba24a352c05d415983720d240de41278926065c02e41238dfa00f2081c067262d03fe458805c81c3021c4b9405d80ba03840d780e10f2a099407940e181fe48b4081932301c250bca8540ff81fe040e3ca817281b7095c4aa874880bb325c02e80db0206332a087c2b70e2e0ae206dc3cb01b62d749f0810e823f167c436410f875e0f2c08783ee81b7036c878811e81b7048c5ae812707ce017406d80f2824f0174530412380ba0f2c5308621196d047e89b90f7021f01740b9811f15e212d4083852301de043a08fcaf1040e007c087cb5d03162982081cbb102e503fe02e807b02d502460db81bd01fe072203ec21d06f501c69cb807c805f00bc0a3806d00e212540488103024610cc017832d00ca047a081c02f00e201b424a84930afe15e4081810f01e5047e4d3918e821f10b42ec92c129ce2bb40ed4103821e01b4038802f065a01940488103231e269cab88e3f0029043e048832d00ca032c8c7407180da01c48ca8196820310fc83f843c80e346540d7802f0bf601c4083858280e301c40e58133068e1c940808321101a22f457983cf0be21de2080c32d18fd0246017806d21fa1a5434981970bf6160c2da85fb0c1606ba038c02f065a1cec080953e805f4a9c036832d039604cc1a380910926) (q (ReplayFast.packedGroup 6 0x86c28c80f28243086c22a8393249205ec00c8121033e170429880cd055e016412a80f280b3244c02c4231a38a1544090420f899a03cc58385190236083c114c4bb0096155cb24420f8da6083a111d24f0435087610d81b101e5086e0548019002a064403980c282f743c40bd80f30152025a0bdc01900e205ea08dc6830d5238ac93e81a70235039601380e4843300d4a4688a6842f01740f18f3c841f40d40c7902a8417021c03f84de8413078c02e908e840319fc14041f980ba078c84141eb81aa38f20e7d2bf251d06de303883e823718dc08d92008363009c28e80af01c904d64eb85570037188c09a801b234506be7f590f68357152c74f419d9d7e07d4761419383c642220bec5f304d6500c298815b027505360c1814c81c717cc97680e3137905360f190ae827301740c1909681bb01740f19086804f009c065c1b10151009e01380dd019601d405485f70d3a04e20a2c0a90a3a147c01380f282731a9c0e741358c4a10d425240e780ba07ec84a40e180c607aa06fc1b51026037c06e820681bf037c3ca81b481bf037c07980dd067609a206fc0f302ba037c06e826504d1037e3ca80dd05fa07ec29380950f221b4c85486e904e604a481740d98976155a04acb0700e706d487080f280b308cc100819c808f3b3c2b79038807f54741bc876702ca34a4116403788ae008200fc01f040d00ce02384c9243500c62eb853126ca03842e3402f83f6078c8174003805e3aec02980331f1a00fc7ca82230306000c18683131ef64bb47c8856f053d000e0198f8d007e3e541028183005e3aec029800300421eac3d886eb234e4bc40f98f7b0ad215bc9538f90800700fc7ca8183005e3aec0298003006200dc7138f8f00b215bc7c88483000a01cc0be853d2a821bd47cb407380a604d443040598e5a07ca01fc0331f1a00bc75d8053254a3e7496f823f062e3e4401f81f3090a121c43088691f1e0014375858b0f6a00dc4af8d49027201cc7bd8e8d01ce035c0348e270086083a01fd2a51f3a08fc7c8803300ba3e3c8ca821b047100ce01981831f2a07ec0028095099a3e42019c0951f22037c01f8e8d006602547c8802f1d76014c7ca82311f1e120c00280d925be053401087b1234e07a42a586f504f23e6c02c8f9681b300fc7468033012a3e440178ebb00a607cc43088690b161ed477a8145004100fe04a8f91005e3aec01f8f95030603642418f8f006e191c1368f7b00d21a540c992df03e6218c8b8821d094e07540794193807e3e5404a8f91030603642418f8f052e0a8a0c3c2a90f610366002931301b105360f882a081b300fc7ca8183012a3e440178ebb25be07cc43088690b161ed406c4145861a07c410440d99dda3e540c1805301b211fc03981f12736000c03492ed03de0c3496f8138807f02547c8802f1d76346c0a281fb00ba09ec0028f8f0cb600fc02584bb1f3646e495c8f7b0a7a155ca298f9d25be1bf433f8319041616643974145812a3e4406fc4851f1e0a5c17a4095805e3aec02981e30ade08fc0f98f9d10c247a410c8673053900be06f8f91042e02547c7805d091a00bc7ca823f01e63e7428c82950355037e04a8f8f00ba00bc7ca8487000a019c01b81871c4e035c0a280df00e5051604a8f8f00ba00bc7ca8487000a061c71380d7029a07c434380551ef6559c0728015022645e40a280f2830f02547c7805d005e3e542438005006e061c0d781e910c645c411484a704fe00dc02e807300aa3dec260806d032506be2a484c11d19061e04a8f8f00ba00bc7ca848700ce037a0a6c0951f1e019c02e802f1f2a121c002946d0ad207cc43487b508e63bb206fc7b1234e07cc2b4946c812b00bc7ca814d012a00bc7ca8489054d02560178f95090a3e4410b8489000a025432d8d1b01e608fc03c842d08523e743d587b101be1bac8d3829103e6139c2b48f9925f2061c12292c1035d02560178f95012a05360f184251f2102560f8802f1f2a12147c8814d1ef607e47c6823f012905360178f95090a3e440358292805f1a6401781f1273608140358f8d1f3a4c1411f8f90805f0aac0a6802f11160d0c14682ac805f0aac0178183029a10a434c8d1b2bbe19143218f9b1f2e561c26381b7097e134400291d5265609e2017c1830d3219cc33a86711f223dec7ce8483005e088c035428d8062389c264828d00090ab6433834303060ab47bd81f3004215a495380571f210ab60c1805500410aae0a684a703063e3c15882b3006e191c8ee915d043905360c1869905563e3c24882b1056609c4746814d04da3dea0a6c699055a088c97680f3029a4a9a159c1830d3207c49cd8205082a3e32158c699030612443388d291f390aae0c18699055603cc10b8f91090600141588f7b27360adc15942b183060aac07982171f22120c00286650d3200bc7c68223040a01ac7ce86710562577c15bc64304f23ef47cb42b1840a060c07982171f22120c00288891116469c1a1817d00f214f406b8443008e389a155c1830d323e6c32282ab1f22120c033800505623e34111820501e60acc7bd823b0d2a05348bf42b3830619d4aef888b06860a32158c2ab1f22060c2418699005e3dec9cd86752bbe222c1a184e11d1a0ab60ad80f28557085c07942a9a34e07ca152c5f323790a86984939a842f078c149821703e20a842b78ebb00d6) (ReplayFast.packedGroup 6 0x444c0b34279936206f40c586d316dd09de1288522808b051c02281ed040d011602281c884cf071c13382ec84eb1d442c44235821e08d400989ba84e302ec89e426b89fa142453442558a620952134c07f0439066601382b8831f078c8584085831e06640429022831f40bc0c7902484cf19640d3876282372e8c0f68ba48003046c00041b7836e0002071c0e3000100ae015800082fb05f4000426584ce000211ec23d000108d611a800084ab4c540004253854a0002018c031000109461328000832b065400040b1816200020a9c153000105860b08000848b4c1c000423391aa0002118c6ab000104060808000845f0944000421f843e0002113c277000108969288000819303240004223953600020d2c1a5000108863408000820f041c00041138226000210ec253000103160628000822f045c000421b976e000204ec09d0001083ea1e800083bf241400041dd8d3a00020ecc9970001075e48f800083a7270400041c3aa1600020e0c91d000106ee48180008373134c00041b5867600020bcc179000106c613a800083474414000419fadd200020cdd0a300010606937800082ff11540004175a02200020b8cee5000105b69f7800082d749240004159a4e200020a8d26b0001053e309800082874874000412da2420002094d22d000104862f98000821f175c000410b8bee000207fc519000103f63c7800081f3184400040f18c1a0002077c60b000103b6304800081b7181c00040c78c0a000205fc5db000102ee2ec8000817300b427481db2bd101ae3ca800080b7188c95c4041800216fc2dc860d0b8a170c4a781b70a3e016cab1804080b700042dc804102fe060402180a101b5010605c806b000216fc2e285c30b7218340db83650a3e1dc43b7837713961d643a9837106f25bbc0ad805b172601042c18207017e02ec00385c50b7e16e42e192911a160b7c6e440bba9ca08fc68e40418002147c3b8876d0906537c97680bb0b1a0104aef8887111646bc1a180c71a0609c469140c7806a1e74010823700aa0ae46b040bb9b6a0a5c6f3405b800216fc2e285c3036e147c003805b09064bb41ef8297095e36d202dc5bf0b86160c10380bf040612bc02d8d2480d7000405c85bf0b8a170c2dc860d036e147c4a780c7000203bc22c876f0ee2272c2df85b90c1a1e542e186af000e0e7c3b6816500d608b40768067013a569c03a922b03ae02ea035c00102ca03bc22c876f0ee2272c2df85b90c1a1e540038c050eca01ac7be8b93013a01d41aa40ef8ede1dc44e580070b72170c0ac816501da15743b2842f11321102076c22d0d2a0e92063c001017216fc2e285c30b7218340db851f129e001c3b8876f073e1db41d187951396059406380671a521d94076849b03ba1b0c4cf81591efa0274ad3807524560cbc05d8b2716f6199c5be40ed8ede0e7c391862328d245fa063c16702ca03b4047822d00960c0c09740bf9b8615b46f440b9800217142e185bf0b7218344a780f2815b15b410340a7837605ac534408f892203fa03dd18b000101de428800080e701740f1902280c358243ae8029800607fc57140198eba01747ec4001800208ba00ac183206100060da807300520004030807b01a600641108169002a04a43c89511014e081a00ac02900f61e4405c80d3005200641108077017e00541bb808f08020e5c030937d0da6089c0e99511079e500410380fd029e22ec45f86990f9e1e9426781b9015a070a05fc029000202fa047c3d70051006600c802880ef00a400081710d9205d403080d302d205b404780c11c8604a405c88ad0daa01dc2a281a2814f031c05c8333017d00a6053802880c3029c03d8061005203bc3c880b881df029c01481b500025864094937d017d029e03d80d307ce1e5c0538773012a007c110818b03b2018403981d300f60f9c05380d30f2e1dcc04a801f0442062c1d783e50bfa1db41a483c721de18844138829105a20243e787bd112e596c11281c30a1203bc0998143027a21c407c87250b82458436786f70d6e566469540ef80f60f9c18740c780e6074a061c7db004102d60fd903a8153060c02e9098811b017478c403f8d4e00fa044cedd0ae2430200ac015011202348b6822080ef077c039c0c300e602a405a8076818702d405482692b461e5a05ad4712b5a037a053c0490185028e2a9935481375584369914c80e30a143a980598382066a028c05100b206d400c885d0215016602881b101de014487880190362178402c817f10e6115405184ab055e12a41f280db0bee493c7838519099203c436d8063041e03fa02cc051036243c42fb85e1072657ec0c48059016a487202cc5f7072606241df839900a206c487885e1253e03b4118924f0a32043c0388353010e082c8de825725120162038c05103620e4c1cb83bf253e17dc0c480ed0462493c28c95fb01a2048406382990236067a028c01901e604b403885f70bb6008c455924902fe029c04d838300a104b60798019032208ba087c019021d036e2ed839f073212a40bf40bb8d92272420180da8057176c2fb802a816b176c2fb80b50db612f431e80ed02a21e1405d41218436492407682230436492422a839304620e641cb85f7043a05ec1198245041e04840964245843605ec10e8233046217dc107819f82f608cc0cf827d01fd08ce00c82b8833f)))) (q (q (ReplayFast.packedGroup 6 0x484034815500aa1d041ca82150c460e6412985c7257205dc7be81f1009600dc4f5837a80d30ae402ac3ff01e100de7be81f1077a0dac3a04007803a12ec003819b04a6244a00ec01703e200dc00e866926a6076200ed1950039014605d8180806f07c48ca94c7003b07ec0df4017802e131c01b4017803a065c0f891951fba014400b819a80a346549cd401d803a18948eb868d00921b8a00ecf93002200748eb8121232a084495c80dd237900de0c180b4806b1234053402181aa3902004c699004e002401b818300a205640b780550106000c9cd8649006a024c0108068812729a403c89fd0f5a0d0c8d7888b0125020e402804d27860dc499a811d03a6020c0b140938c9200d4aef879d0cea08dc04980c11c61015602a800880d33f6c06b89411c61014602880090306120c02a8fe504da40b2028c0090306120c02a803700a21a341c580690dde40ac1368fe080a3002496b803713020dc43a9817d0012010406380db004e49b42e0857902be01443659433013d01a6814826d1fbd015697680690d2a4a9c0ea92e8806f07dc0c140218cea015401b95de803f03fc0a140098012007c4c0814727d9007e00496d5024215a434c8015011e007c1b88805000619240f98867111600849cd80e30b6a03c2010d5df0ce640e200fc699002a049c07f822a80131a64093808f0012201420f819a8013000c1018003004e007c34c8015011e049c0648237018600d43ce87e1068601e40108009006638f2061c699002a015e01a805701861e72064c027003e000c34c8015024e03fc060812529ca38f2057c26b09ee04e2041c067028604440a740278162009c0a28085043a080407c8269035205bc093957100c600b408380af06f20dc41b287530106091c0a080c8810702c40414107810a009c0a281a904d2049c031810701f208040d087590465090e12182b8833b06742b8900b03ea3f32117c4bb0b8e0364a0741ad9eae15bc75c4129817603ba058c37700d602c40949511035908ae116876881630ddc058412986ee06a4094822980d60942007c00f01aa3914021921a844f07e48248297204d04a609485230163059c0588164843f060c0f18f4e8403009c113808483ef042c0ee41e5ace6101401c40418732010200dc16f0036049a0e7c0bb01e1072e317881b039506ee05d81bb039a05d4000c1f1038e00040d180490242009c035875d00ea0ae487884cd042e064c1f08287019a13a405b82d504b207da0e6c1f10376068c01d80bb02ea023c0358075037a1b2c0dcc027057243c403a822b0242205c1f080cd09d2055c0dc80b706f633e402741bd8f7e1d920ddc1f1004e06ec04780a9232a01ac3ac807505723df49e48255233e0f8412541bb8eb61d5c13384250411044e0898244835302140a28027044e1d7407c40af828a02fc0578181035106e6179812a835b1d9c3b4928f04f6023a0d5c0a702de059403391e0824b0494a5441a98cc24b5a0d2ce391cd2263c706419f89ee03e20acc22f003d05361bc86a7172a049c0e68164827302ec0a1413783120f84a194123952a01440c58a7682030ad40fc40dd893e128401c8451005900f609080ec804b599c03a400b804a0534005802501b9002e012800b0ea2078c85e400b804a078c6e281010016444c9e78091018e1d8a005c1e3004a0404026800b007a05140dd82070ae23b6c69c8ffd225e12ec091875d0eb606e2091ce9f1b8a419c4578137217104060f18025001600f40a281bb040e15c476d8fb90272056409181012d8105660fa81ff1ffa419c0f290328273078c6e28091018e42f2091c53d1d3e04e409190b88273371409bc10b0a9d00f60f1865b276a59247dc804b007a42e4080c757217900f674f814503561bf401e81f100de4c040d281bd216d02461148090804b4e4c012841d02710096080818304fa465409b8159004a07c40d489dd276a005e00b855b033e244a012d195200e02ec04281fb218612ec0e7800b004a0bf410385711dc1009633f85690242171c2bc8ee1063200943f4927310de3bd40d68ea9222643520acc1370202060c13e96df22ea0044b2482530976056209bc183212e1a1c2128ed72dbe15a48ca8ff7020202ec13e81a7257e002c09b86a903e2080437e909b0eae427a09bc65d026e3ec437e81f50401069e09081cb093e09240d380388203060c13e8101026a07ec8494135828a148a080c83d024204d408080130022468c17c86230876153c10f427d9bc636dc32d842a84f3514c0e78691251e04d48d180110201073e05d84bb039d04d609a8f1a80b7016c185417383c6060c859410f875e54d2072c5312d65032e0fd81e321590216042814501ca043c13c812701f2009c3ae81730195043e08780bb278d02160a28027010a4e4c0a2816e84f305140778121122508d6085875d01e100560f1801483f3060c02e90268387060c02e8f408037052441e803b0a62048408785c7003610fc4eb8011046905263d0843b087a188ca6d8126814f07ec0fc4045804e029c29180bb03861d743ab80a7018e009c13e86a10572025c03a86830d0a54fc29186890c5e0f8404e8189029256bc13f81d1049602740a48217032601140fbc1f704f1029e01380f90eba042c0a1812d017609fc05381f884ff5924025816684fb01ac01382770251064e02e819284f7) (q (ReplayFast.packedGroup 6 0x11e39381fb02ba02ac2ba404583161b4201fc29700b900f605d820a806f1c040514035808234da018c0b1032100be02081b0805302dc040401d821601ac0588028803706d401f4015802250ccaca803100b5004e2ab84428007002481d4001806a000c09380010036000c01a80950ee61b4c3748183031d0006008852304520044291803500060054008800106c60dbc1bc8003006a023c2638347050e0a3c141829b0d6a007421c8013040e048406682f703b61e6a00ec0110216079400982068003000c01a808f0992131c000804d100a19a40e2872b05163432000c011000600d404784c9098e00f401b800100d2189c31a801d0e820a1c01781e70426285c0b98157015900f60018035011e12ec26380bb0076087c00a810b01e21d4c00880bb050e0a2c147828303321a5c35a90f1019e033489a802d086e10e401c9673040e046c0f68b130316288a017c01104860dea00dc003006a02c41bc801a803b131c075401b80ea0052009c09515ce499c46e86551549000e4898003006a006c0288003802200f41b783790a4600bc3a9875900760114023812b00a6004c00185c1094212f41248067036602e2001c03d06ea0de400186b70022007404a4003802200f41bc802f0ea600ec1b785230eb2011402980130176048426f80b7014a076c00140138022148c09084c7099212ec0cd816102aa0a6cafd80110242468c31192b900265552029c03d008e0de41ba83470022025457388dd060a06ba023c063002200bc01d8523024200f41bc801f21e20d8c1ba91a304ae011c09d85390db6571a023c12109ee15e40db8497012a093c493890e808b02ec09085312d0219bc138810512a500f601e8753008a014c1b88011007601ac0908523008e078402c8011024227ac0a3813712ca04ba02cc0110322289a029c011007a011401d875900d600d41a380470a46014c0d181b903f1014e0088523007601ac090801f002202544f28a9514ee17c43698123021d011e0088121039600042914045824204a401a801a807b048401a81cf0022148c00d403580221d7413b80f8805f011409a4029839e03ca013c10b00e60054048802e8023086c01380f28017002c06580e70022060c0fd90c480235b7c09081d701da02ec3d0400b8022002c014818303c642d2014c0a9007609e2005c0110152021401480350ae2081c0908589252a066c31c80b3001646540c18fcf1cd64034327824104c500d60c190d88023078c0428029006a0044104804b009a3a847dd8047040e022401e9362808f00a42c481c7007b1d340f880e9217d004601a8011235100d601a96492756021401e8e5d0cf2081c044868526c61d3416981f1217e011c06a81ac808f00a402982191f7652f4023403da5a2592425d803b04a65b7a01ac0850a46082405d81752dbd00a6693819f1dbe00a407f80351dc600f476e868723525b7c0088121034e46f402e96491db100f60cf8edf005203fc0f14035833e3b7c01480ff030500a60c680351dc6067c76f80291dba00f4a728ec0807b00d4771819f1dbe00a404793331dce3b74334803d116a07c410289a11da900f601a8ee3033e3b7c014808f033614f401e8889234e07a201ec19f026a3b7a01ac19f1dbe0514291819f1dbe121c76e8145006a3b9c3a68ee90b1202b201ac19f1dbe122414b8ed88053060c0a2869901fe120c01a8ee90d223ae40c68029007a059470780d500b215a4ab4917e80b329c4227818700f207c40fe81ef1d8900f607c818301fe00a40a2804304ca486a01ac4871dc6120c76c8725006a09b47624035a54e065450080f0805303fc079401f899205fc0b583bf01b2097a00bc0850201000e40b806304160342000c001003e03fc093805900de034c01a865b0d3e02ec01e8061036a1d7400b80a500da272c69986e9085a01dc08583e1136e000c10381db0051000e09389cb0ee215a429d80f501ee4abc0014061824e00d40f8819926ae018201ec01f00de034c01e8153040d00f60f88001003e03fc09380350d3e10b401e95a500ca04c411d403d8002016400f80ff024e00d403780831396034c03680bb012634cc37482890007049c01a81f1000600f41788804812707c40cc93570005020e3ae81b480df086c00f824d03b901b60ef801f80b2007c042806d0d3201bc4f7809503f6026a036c06f0002007c02c812709ee02144f7820d01360252034c1f10332005202cc0bb00b201ac0ba4059803e037a022c0bb02e9007e05d801f003100f60148207129a0162014c27500790066014800103e201a40f8808f0cba1554354804500320822022c045011d01a6402841f2769000e00181ff050900a609c8069004e00040f880ff0052020c036820711d6052c2b380ff041206ec00c406d80d203fc00080290106057402e8fad03fe07d482f806d1fe9020e05d823502c900a605d823501fe07c432d86a90d1201140144069800200de01b812701fe07c400a805581620a1c03a4037824e03fc0f181e6803b2b9c7b689f8802f02ec01c89df1c9d00060fb80011225001e03a81f88003000400381cd0002001c0fc4001800e46540f896df0d0e1aa432e801700c2196409080bb000203c200bc00703e25304089400783e208e40428017232a00740038037251e0bf41038183033900de8ca81f11efa132426384bb0176) (ReplayFast.packedGroup 5 0xdc40978075025a05c42ab800923520032001c10b00ce001c00081dd00ba0074079814706f2056c1b88103254e45fc31786230d3e0744005800500ea0024001904d090600363ac8226800b042c01180110062077402e83e1013a455c12580051282010495740058046013c2418431037e00143918b9301aa022a005c023002200c400e80c1057200240104007800e042c0338d29001603cc4c0891322fe18b434f816711f61d9c999800d02de010406d89770b8d002e085805d003a02ec0ee803b05fa051c2bc80950b8e125c1278ae6800f0044085801d02ca007c09b8189102e46d4aca8063073e03cc01681dd001612841388913061645d41298537037a039400a8623002e001c1838722803f042c0b2801d017e03bc020802b21e2077400f8817099a005a015c10b002202fc0778135090e120c015881700f60284ab480d0804b00940118011021602fc077803100ba00d400e817b01e605e400f808d042e070c15a8425102d00960238045003a00946594045808e01145bb8025803a05b411280fd0092070411092b500be02ec7948025269204d400d9124808b042c011804700b6077402e8095009a3ca407e804519ad013608581dd003a019403a83790036059c07e80fb00a2013461b40658216008c0ee828f008a083c66b405b8002025408589811226017401a806102ce087c10b80bb012203ba023c05b2b62011a030c10b01e604d44c0812d029206aa023c01d15ce042c00e86d3106231dc1e79401117a22fc3d187a5008e07743b08c9e808f00442f8804680b7016c5468831169a558487b88bf11860e041d587ff0f5250e45a094f5166a04fc58b405d802202ba02dc01d16b1011e0008165130204cc023820680a7008c06a8e468043008401140519072008c3108b76809b335c5b3801d193e008c1d7811f0179008e00e8115002201340118a3e809b00440268a69093209ac079805d00b629c4536809d049e07b453a80c501c2250c08b402380220134534849901e6017402d8a7114da008c50885d502d2014c02886d7013229d495a80fd044a04cc09a86e50036289a02ec011009a03cc1118a7500a60ba4534405b8022013401186cb028e2604aca94330231008e05f8011012e008a02cc4c102cd014e008883114a10136029804c80a30044568404d802229d402c805b00a200ec026405b8216054402c404d802207ec1e5805b009a081c24b82528017042c118800a80b30164085801103ba00044c089f880b307dc02e801100b229c202ec10b002229c402880bb01de13dc02dc15d2ac21b4c45f87a500f901660f68a6e80a702ec0b64051803a0452026c1fb121d))) (q (ReplayFast.packedGroup 4 0x340474005802200040b3801d1302081c41880250006001401d8061004e02ec0cc807502da0f8404e81092e2600a4025808f032609bc00c81ed03910016008800102ce26041038025000600140258043011e0024005800d8eae008c06a800d0ada394401f8e5a801b39cc01f8e528017008c06a8b8480130094001808f02ca04343a68023004a035400a40058216004401181dd02ce00744c0820702ca00c4001809d00ea002402c8004800f042c00940058022008c02980210ea2003c2b681ea8003008c0858011004a000c00e834700020774002803106f2001c09b8817047a486c03a820700e2014a003c01100460094002837106f200c40008003003a051c0ad8207000e01d402a827307c20034005875d0922049c019802301aa06942b68e071cae263c71a400b804600740cc82370002009400180f901aa002c244875b002e42fc01f908e802f08fc852803f21c9005673a803f1ca9002e008808f04c22014019800a801b008c00e8199046e00041a380030ea60b4c12d802f04c2092c95780d50017397473580571c5d001e1bc83470012001c3a982d32099001e012800305fe1d74818823f20950016085800103ba03ca001c10b000e00040ee800301e6004408581890726018c40b80d100fe05fc043839f2b2a04dc00e815f06f2) (q (ReplayFast.packedGroup 2 0x104116808f0eca012c3c38383010e001a004c10b02ce05944c0803b00c2009c05d816d01e203bcb89800b09820022005c10b01761d44117808e8013004408580bb01de03c401d816702ca04f44c0801d001202741c182b504e20e746998037030a1d9404886a10d4a00f401c825d23e9002600882070096) (ReplayFast.packedGroup 1 0x10216025400e80f303ba017457381830135000608580011302059441880250006059c002800903ba006c0a686a701fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40481 : (runProg 6 (evenMask 217) (s40481,get4 s40481 0) p40481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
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
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h12 h24 h39 h44 h56 h62 h64 h68 h71 h79 h80 h103 h108 h120 h124 h126
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s40481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3543,Z7606,(R u1 Z3 1)⟩,⟨Z1004,Z4754,Z1004,Z1004⟩,⟨(R Z1653 u80 80),Z5480,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u44 Z2453 44),(R Z6708 u64 64),(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R Z7731 u64 64),(R u65 Z226 65)⟩,⟨Z1175,(R Z4910 u12 12),Z1175,Z1175⟩,⟨(R u44 (R u4 Z1838 4) 44),Z5675,(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨(R u49 Z2591 49),(R Z7192 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4099 u12 12),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1354,(R (R (R Z5045 u12 12) u62 62) u126 126),Z1354,Z1354⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6100 u64 64),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2927 113),(R (R Z7411 u24 24) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4494,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5325 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,(R Z6460 u24 24),Z2235,Z2235⟩,⟨Z3245,Z7492,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R (R Z7642 u24 24) u64 64),(R u65 Z27 65)⟩,⟨(R Z1040 u68 68),Z4790,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1729,Z5535,Z1729,Z1729⟩,⟨(R u49 Z2505 49),(R Z6943 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z281,Z3847,(R Z7765 u64 64),Z281⟩,⟨Z1232,(R (R (R Z4950 u12 12) u62 62) u126 126),Z1232,Z1232⟩,⟨(R u109 Z1906 109),Z5724,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2663 124),(R Z7264 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z503,Z4172,Z503,Z503⟩,⟨Z1384,Z5093,Z1384,Z1384⟩,⟨(R (R Z2077 u103 103) u120 120),Z6252,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2988 124),(R (R Z7429 u24 24) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4568,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1493 93),Z5364,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),Z6512,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,Z7512,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R Z7665 u24 24),(R u1 Z45 1)⟩,⟨Z1114,Z4825,Z1114,Z1114⟩,⟨Z1762,Z5576,Z1762,Z1762⟩,⟨Z2522,(R Z6976 u24 24),Z2522,Z2522⟩⟩,⟨⟨Z297,Z3885,(R Z7796 u64 64),Z297⟩,⟨(R u93 Z1286 93),(R Z4974 u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1957,Z5774,Z1957,Z1957⟩,⟨Z2779,(R Z7319 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z542,Z4294,Z542,Z542⟩,⟨Z1410,(R (R Z5125 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u44 Z2139 44),(R Z6343 u80 80),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z3034 124),(R Z7447 u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z930,Z4652,Z930,Z930⟩,⟨(R u93 Z1534 93),(R (R Z5406 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2322 109),Z6572,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3410,Z7542,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3725,Z7689,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1138,(R (R Z4866 u62 62) u126 126),Z1138,Z1138⟩,⟨Z1821,Z5616,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z7012,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u71 Z389 71),Z4047,(R Z7848 u64 64),(R u71 Z389 71)⟩,⟨Z1328,(R Z5005 u12 12),Z1328,Z1328⟩,⟨Z1976,(R (R Z5855 u62 62) u126 126),Z1976,Z1976⟩,⟨Z2831,Z7383,Z2831,Z2831⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4414 u62 62) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1447,Z5158,Z1447,Z1447⟩,⟨(R Z2185 u108 108),(R Z6404 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3100 124),(R Z7466 u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z972,(R (R Z4732 u62 62) u126 126),Z972,Z972⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5452 u62 62) u126 126),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2364 109),(R Z6628 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3495,(R Z7574 u24 24),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3572,Z7620,(R u1 Z10 1)⟩,⟨Z1017,Z4758,Z1017,Z1017⟩,⟨(R Z1657 u80 80),Z5493,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2482 u108 108),Z6909,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z247,Z3797,Z7737,Z247⟩,⟨Z1181,(R Z4915 u12 12),Z1181,Z1181⟩,⟨Z1856,Z5692,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z7200 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z488,(R (R (R Z4116 u12 12) u62 62) u126 126),Z488,Z488⟩,⟨Z1358,Z5073,Z1358,Z1358⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6192,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u113 Z2939 113),(R Z7415 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4527,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1476 29),Z5342,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2239 u108 108),(R Z6475 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3260,Z7498,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R Z7647 u24 24),(R u65 Z31 65)⟩,⟨(R u29 Z1057 29),Z4798,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1749,Z5541,Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z6948,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z285,Z3855,Z7772,Z285⟩,⟨Z1239,(R Z4956 u12 12),Z1239,Z1239⟩,⟨Z1936,Z5738,Z1936,Z1936⟩,⟨(R Z2677 u120 120),Z7278,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z507,Z4254,Z507,Z507⟩,⟨Z1389,Z5101,Z1389,Z1389⟩,⟨(R Z2082 u120 120),(R Z6300 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3020 u60 60),(R (R (R Z7433 u24 24) u64 64) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z904,(R (R Z4584 u62 62) u126 126),Z904,Z904⟩,⟨Z1500,(R (R Z5371 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u45 Z2305 45),Z6528,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3339,Z7519,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R Z7675 u24 24),(R u65 Z69 65)⟩,⟨(R Z1121 u24 24),(R (R Z4836 u62 62) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z1783 39),Z5588,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2526 49),Z6984,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),Z3988,Z7810,(R u79 (R u71 Z331 71) 79)⟩,⟨(R u93 Z1299 93),(R Z4981 u12 12),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1963,Z5782,Z1963,Z1963⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7334 u24 24),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z546,Z4314,Z546,Z546⟩,⟨Z1414,Z5132,Z1414,Z1414⟩,⟨(R u44 Z2151 44),(R Z6356 u24 24),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3051,(R Z7451 u80 80),Z3051,Z3051⟩⟩,⟨⟨Z934,Z4672,Z934,Z934⟩,⟨(R u29 Z1555 29),Z5420,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2329,Z6592,Z2329,Z2329⟩,⟨Z3427,Z7552,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3732,(R Z7704 u64 64),(R u65 Z130 65)⟩,⟨Z1143,(R (R Z4874 u62 62) u126 126),Z1143,Z1143⟩,⟨(R u44 Z1826 44),(R (R Z5641 u62 62) u126 126),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2558 113),Z7025,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4060 u12 12),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1337,(R Z5011 u12 12),Z1337,Z1337⟩,⟨(R u39 Z1989 39),Z6052,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7397 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4430,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1451,Z5164,Z1451,Z1451⟩,⟨Z2189,Z6420,Z2189,Z2189⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7478 u64 64) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z984,(R Z4737 u12 12),Z984,Z984⟩,⟨(R Z1627 u24 24),Z5458,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6668,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3503,Z7580,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3581,Z7625,(R u65 Z19 65)⟩,⟨Z1024,(R (R Z4766 u62 62) u126 126),Z1024,Z1024⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5519 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6932 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z263,Z3823,Z7742,Z263⟩,⟨(R u71 Z1186 71),(R Z4938 u12 12),(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5707 u62 62) u126 126),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2615 113),(R Z7215 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z495,Z4146,Z495,Z495⟩,⟨Z1365,Z5079,Z1365,Z1365⟩,⟨(R u56 Z2046 56),Z6216,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7420 u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z797,(R (R Z4546 u62 62) u126 126),Z797,Z797⟩,⟨(R u29 Z1483 29),Z5347,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u44 Z2244 44),(R Z6480 u24 24),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3297 124),(R Z7503 u24 24),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3619,(R Z7654 u24 24),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u93 Z1082 93),(R (R Z4811 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1753,Z5552,Z1753,Z1753⟩,⟨(R u113 Z2513 113),(R Z6959 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z289,Z3866,Z7783,Z289⟩,⟨(R Z1249 u120 120),(R Z4961 u12 12),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1945,Z5746,Z1945,Z1945⟩,⟨(R u113 Z2719 113),(R (R Z7295 u24 24) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z511,Z4268,Z511,Z511⟩,⟨Z1396,Z5108,Z1396,Z1396⟩,⟨(R u109 Z2110 109),(R Z6307 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3024 u60 60),(R Z7438 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z920,Z4599,Z920,Z920⟩,⟨(R u29 Z1505 29),Z5376,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2312 45),Z6536,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3355,Z7526,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3679,(R Z7680 u24 24),Z88⟩,⟨Z1127,(R (R Z4847 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1811,Z5602,Z1811,Z1811⟩,⟨(R u49 Z2530 49),Z6992,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R u71 Z349 71) u103 103),Z4012,(R Z7816 u64 64),(R (R u71 Z349 71) u103 103)⟩,⟨Z1315,(R Z4991 u12 12),Z1315,Z1315⟩,⟨Z1967,Z5801,Z1967,Z1967⟩,⟨(R u56 Z2791 56),Z7344,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u79 Z551 79),Z4346,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5138,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2171,Z6372,Z2171,Z2171⟩,⟨(R u124 Z3083 124),(R Z7456 u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z957,(R (R Z4688 u62 62) u126 126),Z957,Z957⟩,⟨(R u29 Z1568 29),Z5434,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2334 45),Z6608,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3455,Z7559,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u12 12),Z3739,Z7710,(R (R u4 Z162 4) u12 12)⟩,⟨Z1147,(R (R Z4892 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1830,Z5654,Z1830,Z1830⟩,⟨(R u49 Z2577 49),Z7029,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4078 u12 12),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1344,(R (R (R Z5019 u12 12) u62 62) u126 126),Z1344,Z1344⟩,⟨(R u39 (R Z2001 u7 7) 39),Z6068,(R u39 (R Z2001 u7 7) 39),(R u39 (R Z2001 u7 7) 39)⟩,⟨(R u56 Z2843 56),(R Z7401 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z692,(R (R Z4464 u62 62) u126 126),Z692,Z692⟩,⟨(R u124 Z1455 124),(R (R Z5181 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u44 Z2199 44),Z6440,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7484 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z989,(R Z4741 u12 12),Z989,Z989⟩,⟨(R (R Z1631 u24 24) u64 64),Z5464,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6681,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3528,Z7585,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z7634 u24 24),(R u65 Z23 65)⟩,⟨Z1033,Z4786,Z1033,Z1033⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5527,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2493 49),(R Z6936 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z270,Z3830,(R Z7758 u64 64),Z270⟩,⟨Z1196,(R Z4943 u12 12),Z1196,Z1196⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5716,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2628,Z7240,Z2628,Z2628⟩⟩,⟨⟨Z499,Z4166,Z499,Z499⟩,⟨Z1380,Z5087,Z1380,Z1380⟩,⟨Z2067,(R Z6231 u64 64),Z2067,Z2067⟩,⟨(R u124 Z2975 124),(R (R Z7424 u24 24) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4551,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1488 93),Z5357,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R Z6491 u24 24) u64 64),(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨Z3319,(R Z7508 u24 24),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R (R Z7659 u24 24) u64 64),(R u1 Z41 1)⟩,⟨Z1101,Z4816,Z1101,Z1101⟩,⟨Z1757,Z5566,Z1757,Z1757⟩,⟨(R u113 Z2517 113),Z6969,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z293,Z3881,Z7788,Z293⟩,⟨(R Z1253 u120 120),(R Z4968 u12 12),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1950,Z5760,Z1950,Z1950⟩,⟨(R u56 Z2747 56),(R (R Z7306 u64 64) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z536 u12 12),Z4278,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1406,Z5116,Z1406,Z1406⟩,⟨(R u109 Z2122 109),(R Z6328 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3030 124),(R Z7442 u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z924,(R (R Z4616 u62 62) u126 126),Z924,Z924⟩,⟨(R u93 Z1528 93),Z5383,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2316 109),Z6556,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3392,Z7534,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3686,(R Z7685 u24 24),(R u1 Z102 1)⟩,⟨Z1134,(R (R Z4857 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1815,Z5610,Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z7004,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u4 Z371 4),Z4030,(R Z7842 u64 64),(R u4 Z371 4)⟩,⟨Z1322,(R (R (R Z5000 u12 12) u62 62) u126 126),Z1322,Z1322⟩,⟨Z1972,(R (R Z5841 u62 62) u126 126),Z1972,Z1972⟩,⟨(R u39 Z2801 39),(R Z7361 u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z562,(R (R Z4364 u62 62) u126 126),Z562,Z562⟩,⟨Z1442,(R (R Z5146 u62 62) u126 126),Z1442,Z1442⟩,⟨Z2181,Z6392,Z2181,Z2181⟩,⟨(R u124 Z3091 124),(R Z7462 u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z968,(R (R Z4704 u62 62) u126 126),Z968,Z968⟩,⟨(R u93 Z1583 93),Z5443,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2357 109),Z6616,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3488,(R Z7568 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R u4 Z166 4) u12 12),Z3759,Z7725,(R (R u4 Z166 4) u12 12)⟩,⟨(R Z1170 u24 24),(R Z4906 u12 12),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u4 Z1834 4),Z5662,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u49 Z2587 49),(R Z7188 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4087 u12 12),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1349,(R (R (R Z5027 u12 12) u62 62) u126 126),Z1349,Z1349⟩,⟨(R u39 Z2031 39),Z6088,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7407 u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z714,Z4475,Z714,Z714⟩,⟨(R u124 Z1459 124),Z5315,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2230,(R Z6451 u24 24),Z2230,Z2230⟩,⟨(R Z3234 u64 64),(R (R Z7488 u64 64) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z997 4),(R (R (R Z4749 u12 12) u62 62) u126 126),(R u4 Z997 4),(R u4 Z997 4)⟩,⟨Z1643,Z5474,Z1643,Z1643⟩,⟨(R u109 Z2420 109),Z6692,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3536,(R Z7596 u64 64),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,Z7608,(R u1 Z5 1)⟩,⟨(R u4 Z1005 4),Z4755,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1654,Z5488,Z1654,Z1654⟩,⟨(R Z2459 u64 64),(R Z6712 u64 64),(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3767,Z7733,(R u65 Z227 65)⟩,⟨(R u71 Z1177 71),(R Z4911 u12 12),(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨Z1845,(R (R Z5678 u62 62) u126 126),Z1845,Z1845⟩,⟨(R u113 Z2602 113),(R Z7194 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4104 u12 12),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1355,(R Z5046 u12 12),Z1355,Z1355⟩,⟨(R u39 Z2037 39),Z6180,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2928 113),(R Z7412 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z722 u77 77),(R (R Z4506 u62 62) u126 126),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1473 29),Z5326,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2236 u108 108),(R Z6463 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3246,Z7493,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7643 u24 24),(R u65 Z28 65)⟩,⟨(R Z1041 u68 68),Z4792,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1734,Z5536,Z1734,Z1734⟩,⟨(R u113 Z2506 113),(R Z6944 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z282,Z3848,(R Z7767 u64 64),Z282⟩,⟨Z1233,(R Z4951 u12 12),Z1233,Z1233⟩,⟨(R u109 Z1917 109),Z5732,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2668 124),Z7266,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z504,(R (R Z4182 u62 62) u126 126),Z504,Z504⟩,⟨Z1385,Z5095,Z1385,Z1385⟩,⟨(R (R Z2079 u103 103) u120 120),Z6272,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R Z2997 u126 126),(R (R Z7430 u24 24) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z883,Z4570,Z883,Z883⟩,⟨(R u93 Z1495 93),Z5366,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2300 45),Z6516,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3333,Z7514,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R (R Z7666 u24 24) u64 64),(R u65 Z66 65)⟩,⟨(R Z1116 u24 24),Z4826,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1763,(R (R Z5579 u62 62) u126 126),Z1763,Z1763⟩,⟨(R u49 Z2523 49),(R Z6977 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z298,Z3886,Z7803,Z298⟩,⟨(R u93 Z1287 93),(R (R (R Z4977 u12 12) u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1960,(R (R Z5777 u62 62) u126 126),Z1960,Z1960⟩,⟨(R (R Z2781 u120 120) u126 126),Z7326,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4306 u62 62) u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1411,Z5126,Z1411,Z1411⟩,⟨(R u44 Z2140 44),(R Z6344 u80 80),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u124 Z3035 124),(R Z7448 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z931,(R (R Z4666 u62 62) u126 126),Z931,Z931⟩,⟨(R Z1552 u126 126),(R (R Z5410 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2323 109),Z6580,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3413,Z7543,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3726,(R Z7696 u64 64),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1139,Z4867,Z1139,Z1139⟩,⟨(R u4 Z1822 4),(R (R Z5623 u62 62) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u113 Z2555 113),Z7013,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z395,(R Z4050 u12 12),(R Z7850 u64 64),Z395⟩,⟨Z1329,(R Z5006 u12 12),Z1329,Z1329⟩,⟨(R u39 Z1978 39),(R (R Z5862 u62 62) u126 126),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7387 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4415 u62 62) u126 126),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u124 Z1448 124),Z5159,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2186 u108 108),Z6408,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7467 u64 64) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z979,(R Z4733 u12 12),Z979,Z979⟩,⟨(R u93 Z1594 93),Z5453,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2381 u126 126),Z6656,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3496,(R Z7575 u24 24),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3574,Z7621,(R u1 Z11 1)⟩,⟨Z1019,Z4759,Z1019,Z1019⟩,⟨(R Z1658 u80 80),(R (R Z5497 u62 62) u126 126),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6911,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z258,Z3799,Z7738,Z258⟩,⟨(R u71 Z1182 71),(R Z4916 u12 12),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z1865 u108 108),(R (R Z5696 u62 62) u126 126),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2612 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z489,(R Z4119 u12 12),Z489,Z489⟩,⟨Z1359,Z5074,Z1359,Z1359⟩,⟨(R u56 Z2042 56),Z6200,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2942,(R Z7417 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z791,Z4530,Z791,Z791⟩,⟨(R u29 Z1477 29),Z5343,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2240 u108 108),(R Z6476 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3261,(R Z7500 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R Z7648 u24 24),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),Z4800,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1750,Z5545,Z1750,Z1750⟩,⟨(R u113 Z2510 113),Z6951,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z286,Z3856,Z7774,Z286⟩,⟨Z1241,(R Z4957 u12 12),Z1241,Z1241⟩,⟨Z1937,(R (R Z5741 u62 62) u126 126),Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z7285,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z508,Z4261,Z508,Z508⟩,⟨Z1391,Z5103,Z1391,Z1391⟩,⟨Z2083,(R (R Z6303 u24 24) u80 80),Z2083,Z2083⟩,⟨(R Z3021 u60 60),(R Z7434 u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z906,Z4587,Z906,Z906⟩,⟨(R u29 Z1501 29),Z5372,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2306 45),(R Z6529 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3351,(R Z7521 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,(R Z7676 u24 24),(R u65 Z70 65)⟩,⟨Z1122,Z4837,Z1122,Z1122⟩,⟨Z1789,Z5593,Z1789,Z1789⟩,⟨(R u49 Z2527 49),Z6986,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z4006,(R Z7811 u64 64),(R u79 (R u71 Z334 71) 79)⟩,⟨Z1304,(R Z4984 u12 12),Z1304,Z1304⟩,⟨Z1964,(R (R Z5788 u62 62) u126 126),Z1964,Z1964⟩,⟨(R Z2785 u126 126),(R Z7335 u24 24),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z547,Z4318,Z547,Z547⟩,⟨Z1415,Z5133,Z1415,Z1415⟩,⟨(R u44 Z2152 44),Z6360,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3079 124),(R (R Z7452 u64 64) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z936,Z4674,Z936,Z936⟩,⟨(R u29 Z1557 29),Z5424,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2330 45),Z6596,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3430,Z7554,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3733,Z7706,(R u4 Z147 4)⟩,⟨Z1144,Z4875,Z1144,Z1144⟩,⟨(R u44 (R u4 Z1827 4) 44),(R (R Z5645 u62 62) u126 126),(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨Z2574,(R Z7026 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z429,(R Z4062 u12 12),Z429,Z429⟩,⟨Z1341,(R Z5014 u12 12),Z1341,Z1341⟩,⟨(R u39 Z1998 39),(R Z6056 u24 24),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7398 u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4448,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 Z1452 124),Z5172,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2191 44),Z6428,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7479 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z985,(R Z4738 u12 12),Z985,Z985⟩,⟨(R (R Z1628 u24 24) u64 64),Z5459,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2385 45),(R Z6672 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3505,Z7582,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3582,(R Z7626 u64 64),(R u65 Z20 65)⟩,⟨Z1026,Z4767,Z1026,Z1026⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5521,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6933 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z267,Z3826,Z7743,Z267⟩,⟨(R u71 Z1190 71),(R Z4940 u12 12),(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5710,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2616 113),Z7217,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z496,Z4152,Z496,Z496⟩,⟨Z1368,Z5081,Z1368,Z1368⟩,⟨(R u56 Z2047 56),Z6220,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7421 u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z798 u12 12) u15 15),(R (R Z4547 u62 62) u126 126),(R (R Z798 u12 12) u15 15),(R (R Z798 u12 12) u15 15)⟩,⟨(R u93 Z1484 93),(R (R Z5350 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2247 44),(R Z6484 u24 24),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3300,(R Z7504 u24 24),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3620,(R Z7655 u24 24),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u93 Z1083 93),Z4812,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1754,Z5553,Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z6960,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z290,Z3868,Z7785,Z290⟩,⟨(R Z1250 u120 120),(R (R (R Z4964 u12 12) u62 62) u126 126),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1946,(R (R Z5752 u62 62) u126 126),Z1946,Z1946⟩,⟨(R u113 Z2720 113),(R Z7298 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,Z4270,Z512,Z512⟩,⟨Z1400,Z5109,Z1400,Z1400⟩,⟨(R u109 Z2115 109),(R Z6308 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3026 124),(R Z7439 u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z921,Z4600,Z921,Z921⟩,⟨(R u29 Z1506 29),Z5377,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),Z6540,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3357,(R Z7530 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3680,(R (R Z7681 u24 24) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1128,Z4848,Z1128,Z1128⟩,⟨(R Z1812 u103 103),Z5603,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),Z6999,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z353,Z4023,Z7833,Z353⟩,⟨Z1316,(R Z4992 u12 12),Z1316,Z1316⟩,⟨Z1968,(R (R Z5805 u62 62) u126 126),Z1968,Z1968⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7349,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u79 Z555 79),Z4348,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1438 u12 12) u60 60),Z5139,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2172,Z6380,Z2172,Z2172⟩,⟨(R u124 Z3085 124),(R Z7457 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z959,Z4692,Z959,Z959⟩,⟨(R u93 Z1580 93),Z5436,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2336 45),Z6612,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3456,(R Z7560 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u12 12),Z3741,(R Z7711 u64 64),(R (R u4 Z163 4) u12 12)⟩,⟨Z1148,(R (R Z4896 u62 62) u126 126),Z1148,Z1148⟩,⟨(R u4 Z1831 4),Z5656,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u49 Z2578 49),Z7034,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4080 u12 12),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,(R Z5020 u12 12),Z1345,Z1345⟩,⟨(R u39 (R Z2002 u7 7) 39),Z6072,(R u39 (R Z2002 u7 7) 39),(R u39 (R Z2002 u7 7) 39)⟩,⟨(R u56 Z2846 56),(R Z7402 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z694,Z4470,Z694,Z694⟩,⟨Z1456,Z5182,Z1456,Z1456⟩,⟨Z2209,Z6444,Z2209,Z2209⟩,⟨Z3211,(R (R Z7485 u64 64) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z991,(R Z4742 u12 12),Z991,Z991⟩,⟨(R (R Z1632 u24 24) u64 64),Z5466,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u109 Z2409 109),Z6683,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3530,(R Z7587 u64 64),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R Z7635 u24 24),(R u65 Z24 65)⟩,⟨(R Z1036 u68 68),Z4787,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5530 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2494 49),(R Z6937 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z275,Z3831,Z7760,Z275⟩,⟨Z1228,(R Z4945 u12 12),Z1228,Z1228⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5718,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 Z2647 56),(R Z7247 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z500,Z4167,Z500,Z500⟩,⟨Z1381,Z5089,Z1381,Z1381⟩,⟨Z2069,(R Z6232 u64 64),Z2069,Z2069⟩,⟨(R u124 Z2976 124),(R (R Z7425 u24 24) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4555,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1489 93),Z5358,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R Z6492 u24 24) u64 64),(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨Z3320,(R Z7509 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R Z7661 u24 24),(R u1 Z42 1)⟩,⟨Z1102,Z4817,Z1102,Z1102⟩,⟨Z1759,(R (R Z5570 u62 62) u126 126),Z1759,Z1759⟩,⟨(R u113 Z2518 113),(R Z6971 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z294,Z3882,Z7789,Z294⟩,⟨Z1254,(R Z4969 u12 12),Z1254,Z1254⟩,⟨Z1951,Z5768,Z1951,Z1951⟩,⟨(R u56 Z2750 56),(R Z7308 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4280,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨Z1407,Z5120,Z1407,Z1407⟩,⟨Z2133,(R Z6336 u80 80),Z2133,Z2133⟩,⟨(R u124 Z3031 124),(R (R Z7443 u64 64) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z926,Z4619,Z926,Z926⟩,⟨(R u93 Z1529 93),(R (R Z5388 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2318 109),Z6560,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3393,(R Z7538 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3688,(R (R Z7686 u24 24) u64 64),(R u1 Z103 1)⟩,⟨Z1135,Z4858,Z1135,Z1135⟩,⟨(R Z1817 u103 103),Z5611,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z7006,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z377 u7 7) u24 24),(R (R Z4042 u62 62) u126 126),Z7844,(R (R Z377 u7 7) u24 24)⟩,⟨Z1323,(R Z5001 u12 12),Z1323,Z1323⟩,⟨Z1973,Z5842,Z1973,Z1973⟩,⟨Z2802,Z7365,Z2802,Z2802⟩⟩,⟨⟨Z594,Z4366,Z594,Z594⟩,⟨(R u124 Z1443 124),Z5147,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2182,Z6396,Z2182,Z2182⟩,⟨(R u124 Z3093 124),(R Z7463 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z969,Z4706,Z969,Z969⟩,⟨(R u93 Z1590 93),Z5447,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),Z6620,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3489,(R Z7570 u24 24),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R u4 Z167 4) u12 12),Z3761,(R Z7726 u64 64),(R (R u4 Z167 4) u12 12)⟩,⟨(R (R Z1171 u7 7) u24 24),(R Z4907 u12 12),(R (R Z1171 u7 7) u24 24),(R (R Z1171 u7 7) u24 24)⟩,⟨(R u44 Z1835 44),Z5666,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2588 49),(R Z7189 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z459,(R Z4088 u12 12),Z459,Z459⟩,⟨Z1350,(R Z5028 u12 12),Z1350,Z1350⟩,⟨(R u39 Z2032 39),Z6092,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7408 u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4476,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1460,Z5316,Z1460,Z1460⟩,⟨Z2231,(R Z6452 u24 24),Z2231,Z2231⟩,⟨(R Z3235 u64 64),(R Z7489 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z998,(R Z4750 u12 12),Z998,Z998⟩,⟨Z1645,Z5475,Z1645,Z1645⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6696,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3538,Z7599,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R Z7611 u64 64),(R u1 Z7 1)⟩,⟨(R u4 Z1009 4),Z4756,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨(R Z1655 u80 80),Z5489,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2469,Z6906,Z2469,Z2469⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3793,Z7735,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1179,(R Z4912 u12 12),Z1179,Z1179⟩,⟨Z1847,Z5687,Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R Z7196 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4114 u12 12) u62 62) u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1356,(R (R (R Z5049 u12 12) u62 62) u126 126),Z1356,Z1356⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6184,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2933 113),(R Z7413 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 (R u71 Z767 71) 79),(R (R Z4508 u62 62) u126 126),(R u79 (R u71 Z767 71) 79),(R u79 (R u71 Z767 71) 79)⟩,⟨(R u29 Z1474 29),Z5330,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2237 u108 108),(R Z6464 u24 24),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3258,Z7495,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R Z7644 u24 24),(R u65 Z29 65)⟩,⟨Z1042,Z4794,Z1042,Z1042⟩,⟨Z1735,Z5537,Z1735,Z1735⟩,⟨(R u113 Z2507 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z283,Z3852,(R Z7768 u64 64),Z283⟩,⟨Z1235,(R Z4954 u12 12),Z1235,Z1235⟩,⟨(R Z1920 u103 103),(R (R Z5736 u62 62) u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2669 124),Z7269,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z505,(R (R Z4183 u62 62) u126 126),Z505,Z505⟩,⟨Z1386,Z5096,Z1386,Z1386⟩,⟨(R (R Z2080 u103 103) u120 120),Z6276,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2999,(R (R Z7431 u24 24) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z894,(R (R Z4582 u62 62) u126 126),Z894,Z894⟩,⟨(R u93 Z1497 93),Z5367,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2301 45),Z6520,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3335,Z7516,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R Z7673 u24 24),(R u65 Z67 65)⟩,⟨(R Z1118 u24 24),Z4827,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1765,Z5580,Z1765,Z1765⟩,⟨(R u49 Z2524 49),(R Z6980 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z299,(R Z3976 u12 12),(R Z7807 u64 64),Z299⟩,⟨(R u93 Z1292 93),(R Z4978 u12 12),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1961,Z5778,Z1961,Z1961⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7331 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4308 u62 62) u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1412,Z5127,Z1412,Z1412⟩,⟨(R u44 Z2147 44),(R (R Z6348 u64 64) u80 80),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3038,(R Z7449 u80 80),Z3038,Z3038⟩⟩,⟨⟨Z932,(R (R Z4667 u62 62) u126 126),Z932,Z932⟩,⟨Z1553,Z5411,Z1553,Z1553⟩,⟨(R u109 Z2325 109),Z6584,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3417,Z7544,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,Z7697,(R u65 Z128 65)⟩,⟨Z1140,Z4869,Z1140,Z1140⟩,⟨(R u44 Z1823 44),Z5624,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2556 113),(R Z7015 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R Z4052 u12 12),(R Z7852 u64 64),(R (R Z405 u68 68) u80 80)⟩,⟨Z1335,(R Z5007 u12 12),Z1335,Z1335⟩,⟨(R u39 Z1982 39),(R (R Z5868 u62 62) u126 126),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R Z2835 u120 120),Z7390,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z4416 u62 62) u126 126),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u124 Z1449 124),Z5160,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2187,Z6412,Z2187,Z2187⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7475 u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z980,(R Z4735 u12 12),Z980,Z980⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5455,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2382,Z6660,Z2382,Z2382⟩,⟨Z3498,(R (R Z7577 u24 24) u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R Z7622 u64 64),(R u1 Z12 1)⟩,⟨Z1020,Z4761,Z1020,Z1020⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5501 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6915,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z261,Z3800,Z7739,Z261⟩,⟨Z1183,(R (R (R Z4919 u12 12) u62 62) u126 126),Z1183,Z1183⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5700 u62 62) u126 126),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2613 113),(R Z7203 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z491,Z4126,Z491,Z491⟩,⟨Z1360,Z5076,Z1360,Z1360⟩,⟨(R u56 Z2044 56),Z6204,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2946,(R Z7418 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z792,Z4534,Z792,Z792⟩,⟨(R u29 Z1480 29),Z5345,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2241,(R Z6477 u24 24),Z2241,Z2241⟩,⟨Z3263,(R Z7501 u24 24),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R (R Z7651 u24 24) u64 64),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),Z4802,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1751,(R (R Z5549 u62 62) u126 126),Z1751,Z1751⟩,⟨(R u113 Z2511 113),Z6954,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z287,Z3857,(R Z7775 u64 64),Z287⟩,⟨Z1244,(R Z4959 u12 12),Z1244,Z1244⟩,⟨Z1940,Z5742,Z1940,Z1940⟩,⟨(R u113 Z2708 113),(R Z7293 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z509,Z4262,Z509,Z509⟩,⟨Z1394,Z5104,Z1394,Z1394⟩,⟨(R u45 Z2084 45),(R (R Z6304 u24 24) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3022 u60 60),(R Z7435 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z907,Z4588,Z907,Z907⟩,⟨(R u29 Z1502 29),Z5373,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2309 45),(R Z6531 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3352,Z7522,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R (R Z7677 u24 24) u64 64),(R u65 Z71 65)⟩,⟨Z1124,Z4838,Z1124,Z1124⟩,⟨Z1799,(R (R Z5596 u62 62) u126 126),Z1799,Z1799⟩,⟨(R u49 Z2528 49),Z6987,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z4007,Z7813,(R u79 (R u71 Z340 71) 79)⟩,⟨Z1307,(R Z4986 u12 12),Z1307,Z1307⟩,⟨Z1965,Z5796,Z1965,Z1965⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7341 u24 24),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z548,Z4322,Z548,Z548⟩,⟨Z1418,(R (R Z5136 u62 62) u126 126),Z1418,Z1418⟩,⟨Z2156,Z6364,Z2156,Z2156⟩,⟨(R u124 Z3080 124),(R Z7453 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z941,(R (R Z4686 u62 62) u126 126),Z941,Z941⟩,⟨(R u29 Z1564 29),(R (R Z5429 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),(R Z6599 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,Z7555,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3735,Z7707,(R u4 Z148 4)⟩,⟨Z1145,(R (R Z4887 u62 62) u126 126),Z1145,Z1145⟩,⟨(R u4 Z1828 4),Z5646,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2575,Z7027,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z434 65),(R Z4070 u12 12),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,(R Z5015 u12 12),Z1342,Z1342⟩,⟨(R u39 (R Z1999 u7 7) 39),Z6060,(R u39 (R Z1999 u7 7) 39),(R u39 (R Z1999 u7 7) 39)⟩,⟨(R Z2839 u103 103),(R (R Z7399 u24 24) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z671,Z4450,Z671,Z671⟩,⟨Z1453,(R (R Z5176 u62 62) u126 126),Z1453,Z1453⟩,⟨(R u44 Z2197 44),Z6432,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7481 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z986,(R Z4739 u12 12),Z986,Z986⟩,⟨(R Z1629 u64 64),(R (R Z5462 u62 62) u126 126),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6676,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3506,Z7583,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R Z7629 u64 64),(R u65 Z21 65)⟩,⟨Z1028,Z4784,Z1028,Z1028⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5525,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6934 u24 24) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z268,Z3827,(R Z7747 u64 64),Z268⟩,⟨(R u71 Z1193 71),(R Z4941 u12 12),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5711,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2617 113),Z7224,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z497,Z4155,Z497,Z497⟩,⟨Z1369,Z5083,Z1369,Z1369⟩,⟨(R u56 Z2049 56),Z6224,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2970 u60 60),(R (R Z7422 u64 64) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z799 u12 12) u15 15),(R (R Z4548 u62 62) u126 126),(R (R Z799 u12 12) u15 15),(R (R Z799 u12 12) u15 15)⟩,⟨(R u93 Z1485 93),Z5353,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2253 44),(R Z6488 u24 24),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3309 124),(R Z7506 u24 24),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3632,(R Z7656 u24 24),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1091,Z4813,Z1091,Z1091⟩,⟨Z1755,(R (R Z5557 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6962,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z291,Z3875,(R Z7786 u64 64),Z291⟩,⟨(R Z1251 u120 120),(R Z4965 u12 12),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1947,Z5754,Z1947,Z1947⟩,⟨Z2731,(R Z7299 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4274,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1402,(R (R Z5113 u62 62) u126 126),Z1402,Z1402⟩,⟨(R u109 Z2116 109),(R Z6316 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3028 124),(R Z7440 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z922,(R (R Z4614 u62 62) u126 126),Z922,Z922⟩,⟨(R u29 Z1508 29),(R (R Z5380 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2314 109),Z6548,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3359,Z7531,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3682,(R Z7683 u24 24),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1132,Z4849,Z1132,Z1132⟩,⟨(R Z1813 u103 103),(R (R Z5606 u62 62) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),(R Z7000 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u4 Z364 4),Z4024,Z7834,(R u4 Z364 4)⟩,⟨Z1318,(R Z4995 u12 12),Z1318,Z1318⟩,⟨Z1969,(R (R Z5809 u62 62) u126 126),Z1969,Z1969⟩,⟨(R u56 Z2796 56),(R Z7352 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4362 u62 62) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5141,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2179,Z6384,Z2179,Z2179⟩,⟨(R u124 Z3087 124),(R Z7459 u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z960,(R (R Z4702 u62 62) u126 126),Z960,Z960⟩,⟨(R u93 Z1581 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2338 45),Z6613,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3458,(R Z7563 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z164 4),Z3756,Z7718,(R u4 Z164 4)⟩,⟨Z1161,(R (R Z4903 u62 62) u126 126),Z1161,Z1161⟩,⟨(R u44 Z1832 44),Z5658,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2579 49),(R Z7035 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4083 u12 12),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,(R Z5022 u12 12),Z1347,Z1347⟩,⟨(R u39 (R Z2003 u7 7) 39),Z6080,(R u39 (R Z2003 u7 7) 39),(R u39 (R Z2003 u7 7) 39)⟩,⟨(R u56 Z2852 56),(R Z7403 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z695,Z4471,Z695,Z695⟩,⟨(R u124 Z1457 124),(R (R Z5185 u62 62) u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2215,(R Z6448 u64 64),Z2215,Z2215⟩,⟨(R Z3232 u64 64),(R Z7486 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z992 4),(R Z4744 u12 12),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1637,(R (R Z5471 u62 62) u126 126),Z1637,Z1637⟩,⟨(R u109 Z2411 109),Z6684,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3531,Z7588,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R Z7637 u24 24),(R u65 Z25 65)⟩,⟨(R Z1038 u68 68),Z4788,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1712,Z5531,Z1712,Z1712⟩,⟨(R u49 Z2496 49),(R Z6938 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z276,Z3832,Z7761,Z276⟩,⟨Z1229,(R Z4946 u12 12),Z1229,Z1229⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5719,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z2652 u60 60),Z7257,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z501,Z4168,Z501,Z501⟩,⟨Z1382,Z5090,Z1382,Z1382⟩,⟨Z2071,Z6240,Z2071,Z2071⟩,⟨(R u124 Z2986 124),(R (R Z7426 u24 24) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4563,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1490 93),(R (R Z5361 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z6496,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨Z3324,(R Z7510 u24 24),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R Z7662 u24 24),(R u1 Z43 1)⟩,⟨Z1105,Z4819,Z1105,Z1105⟩,⟨Z1760,Z5571,Z1760,Z1760⟩,⟨(R u113 Z2519 113),(R Z6973 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z295,Z3883,(R Z7790 u64 64),Z295⟩,⟨(R u29 Z1255 29),(R Z4970 u12 12),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1954,(R (R Z5772 u62 62) u126 126),Z1954,Z1954⟩,⟨(R Z2759 u62 62),Z7312,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u79 Z539 79),Z4288,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1408,Z5121,Z1408,Z1408⟩,⟨Z2136,(R Z6340 u80 80),Z2136,Z2136⟩,⟨(R u124 Z3032 124),(R Z7444 u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z927,Z4620,Z927,Z927⟩,⟨(R u93 Z1531 93),(R (R Z5401 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),Z6564,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3395,Z7540,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R (R Z7687 u24 24) u64 64),(R u1 Z104 1)⟩,⟨Z1136,Z4859,Z1136,Z1136⟩,⟨Z1818,Z5612,Z1818,Z1818⟩,⟨(R u113 Z2552 113),(R Z7008 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u71 Z382 71),(R (R Z4043 u62 62) u126 126),(R Z7845 u64 64),(R u71 Z382 71)⟩,⟨Z1325,(R Z5002 u12 12),Z1325,Z1325⟩,⟨Z1974,(R (R Z5845 u62 62) u126 126),Z1974,Z1974⟩,⟨(R u39 Z2807 39),(R Z7369 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4378,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1445,(R (R Z5155 u62 62) u126 126),Z1445,Z1445⟩,⟨(R Z2183 u108 108),(R Z6400 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3096 124),(R Z7464 u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z970,(R (R Z4730 u62 62) u126 126),Z970,Z970⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5448,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2360 109),Z6624,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3491,(R Z7572 u24 24),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z194,Z3762,Z7728,Z194⟩,⟨(R (R Z1172 u7 7) u24 24),(R Z4908 u12 12),(R (R Z1172 u7 7) u24 24),(R (R Z1172 u7 7) u24 24)⟩,⟨(R u44 (R u4 Z1836 4) 44),Z5667,(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u49 Z2589 49),(R (R Z7190 u24 24) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z466,(R Z4094 u12 12),Z466,Z466⟩,⟨Z1351,(R Z5037 u12 12),Z1351,Z1351⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6096,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u49 Z2895 49),(R Z7409 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4480,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1468 29),Z5318,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2232,(R Z6455 u24 24),Z2232,Z2232⟩,⟨Z3237,Z7490,Z3237,Z3237⟩⟩,⟨⟨(R u4 Z999 4),Z4752,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1647,Z5476,Z1647,Z1647⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6700 u64 64),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3539,Z7600,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3566,Z7618,(R u1 Z9 1)⟩,⟨Z1016,Z4757,Z1016,Z1016⟩,⟨(R Z1656 u80 80),(R (R Z5492 u62 62) u126 126),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2475,Z6908,Z2475,Z2475⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3794,Z7736,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1180 71),(R Z4914 u12 12),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z1850,(R (R Z5691 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R Z7199 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z486,(R (R (R Z4115 u12 12) u62 62) u126 126),Z486,Z486⟩,⟨Z1357,(R (R (R Z5056 u12 12) u62 62) u126 126),Z1357,Z1357⟩,⟨(R u39 Z2039 39),(R Z6188 u24 24),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2934 113),(R Z7414 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u79 (R u71 Z768 71) 79),Z4516,(R u79 (R u71 Z768 71) 79),(R u79 (R u71 Z768 71) 79)⟩,⟨(R u29 Z1475 29),Z5335,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2238 u108 108),(R Z6472 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3259,Z7496,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R Z7646 u24 24),(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),(R (R Z4797 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1736,(R (R Z5540 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u113 Z2508 113),(R Z6947 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z284,Z3854,Z7770,Z284⟩,⟨Z1238,(R Z4955 u12 12),Z1238,Z1238⟩,⟨Z1924,Z5737,Z1924,Z1924⟩,⟨(R u124 Z2674 124),(R Z7271 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z506,(R (R Z4184 u62 62) u126 126),Z506,Z506⟩,⟨Z1388,(R (R Z5100 u62 62) u126 126),Z1388,Z1388⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6292 u64 64),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3018,(R (R Z7432 u24 24) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z897,(R (R Z4583 u62 62) u126 126),Z897,Z897⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5368,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2303 45),Z6524,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3337,Z7517,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R Z7674 u24 24),(R u65 Z68 65)⟩,⟨(R Z1119 u24 24),Z4831,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1770 39),(R (R Z5586 u62 62) u126 126),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2525 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z3986,Z7808,(R u79 (R u71 Z328 71) 79)⟩,⟨(R u93 Z1293 93),(R Z4980 u12 12),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1962,(R (R Z5781 u62 62) u126 126),Z1962,Z1962⟩,⟨(R Z2783 u120 120),(R Z7332 u24 24),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u79 Z545 79),Z4312,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1413,Z5131,Z1413,Z1413⟩,⟨(R u44 Z2150 44),Z6352,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3044,(R Z7450 u80 80),Z3044,Z3044⟩⟩,⟨⟨Z933,(R (R Z4668 u62 62) u126 126),Z933,Z933⟩,⟨(R u29 Z1554 29),(R (R Z5417 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6588,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3422,(R Z7545 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3730,Z7700,(R u65 Z129 65)⟩,⟨Z1142,Z4871,Z1142,Z1142⟩,⟨(R u4 Z1825 4),(R (R Z5636 u62 62) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u113 Z2557 113),Z7022,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z406,(R Z4058 u12 12),Z406,Z406⟩,⟨Z1336,(R (R (R Z5010 u12 12) u62 62) u126 126),Z1336,Z1336⟩,⟨(R u39 Z1983 39),Z6036,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7396 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4426,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1450,(R (R Z5163 u62 62) u126 126),Z1450,Z1450⟩,⟨(R Z2188 u108 108),Z6416,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7477 u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z983,(R Z4736 u12 12),Z983,Z983⟩,⟨Z1606,Z5457,Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6664,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3500,Z7578,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,Z7623,(R u1 Z18 1)⟩,⟨Z1022,Z4763,Z1022,Z1022⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5508 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2485 u80 80),(R Z6931 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z262,Z3813,(R Z7740 u64 64),Z262⟩,⟨(R u71 Z1184 71),(R Z4920 u12 12),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z1867 u68 68),Z5701,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2614 113),Z7207,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z492,Z4138,Z492,Z492⟩,⟨Z1362,Z5077,Z1362,Z1362⟩,⟨Z2045,Z6212,Z2045,Z2045⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7419 u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z793,Z4536,Z793,Z793⟩,⟨(R u29 Z1481 29),Z5346,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u44 Z2243 44),(R Z6479 u24 24),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3296 124),(R Z7502 u24 24),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z35,Z3618,(R Z7652 u24 24),Z35⟩,⟨(R u93 Z1077 93),Z4806,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1752,Z5550,Z1752,Z1752⟩,⟨(R u113 Z2512 113),(R Z6958 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z288,Z3861,Z7782,Z288⟩,⟨Z1248,(R Z4960 u12 12),Z1248,Z1248⟩,⟨Z1943,(R (R Z5745 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R Z7294 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z510,Z4266,Z510,Z510⟩,⟨Z1395,Z5106,Z1395,Z1395⟩,⟨(R u45 Z2090 45),(R Z6305 u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z3023 u60 60),(R Z7436 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z908,Z4595,Z908,Z908⟩,⟨(R u29 Z1503 29),Z5375,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2310 45),(R Z6532 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3353,Z7523,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3675,(R Z7678 u24 24),(R Z87 u68 68)⟩,⟨Z1125,Z4842,Z1125,Z1125⟩,⟨Z1800,Z5599,Z1800,Z1800⟩,⟨(R u49 Z2529 49),(R Z6991 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),Z4011,(R Z7814 u64 64),(R u79 (R u71 Z343 71) 79)⟩,⟨Z1309,(R (R (R Z4989 u12 12) u62 62) u126 126),Z1309,Z1309⟩,⟨Z1966,(R (R Z5800 u62 62) u126 126),Z1966,Z1966⟩,⟨Z2787,(R (R Z7342 u24 24) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u79 Z550 79),Z4326,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1424,Z5137,Z1424,Z1424⟩,⟨Z2170,Z6368,Z2170,Z2170⟩,⟨(R u124 Z3082 124),(R Z7455 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z953,(R (R Z4687 u62 62) u126 126),Z953,Z953⟩,⟨(R u29 Z1566 29),Z5432,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2333 45),(R Z6600 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3452,(R Z7556 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3738,Z7708,(R u4 Z160 4)⟩,⟨Z1146,Z4888,Z1146,Z1146⟩,⟨(R u44 Z1829 44),(R (R Z5652 u62 62) u126 126),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2576 49),Z7028,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4074 u12 12),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R Z5016 u12 12),Z1343,Z1343⟩,⟨(R u39 (R Z2000 u7 7) 39),Z6064,(R u39 (R Z2000 u7 7) 39),(R u39 (R Z2000 u7 7) 39)⟩,⟨(R u56 Z2841 56),(R Z7400 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z682,(R (R Z4462 u62 62) u126 126),Z682,Z682⟩,⟨(R u124 Z1454 124),Z5177,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u44 Z2198 44),Z6436,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7482 u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z988,(R Z4740 u12 12),Z988,Z988⟩,⟨(R (R Z1630 u24 24) u64 64),Z5463,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u45 Z2394 45),Z6680,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3527,Z7584,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,(R Z7633 u24 24),(R u65 Z22 65)⟩,⟨Z1030,Z4785,Z1030,Z1030⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5526,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),(R Z6935 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z269,Z3829,Z7754,Z269⟩,⟨(R u71 Z1194 71),(R Z4942 u12 12),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z1871,(R (R Z5715 u62 62) u126 126),Z1871,Z1871⟩,⟨Z2626,(R (R Z7237 u24 24) u64 64),Z2626,Z2626⟩⟩,⟨⟨Z498,Z4163,Z498,Z498⟩,⟨Z1370,(R (R Z5086 u62 62) u126 126),Z1370,Z1370⟩,⟨(R u56 Z2050 56),Z6228,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7423 u24 24) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4550,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1486 93),Z5354,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R Z6489 u24 24) u64 64),(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7507 u24 24),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3633,(R Z7658 u24 24),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1095,Z4815,Z1095,Z1095⟩,⟨Z1756,Z5558,Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6965,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z292,Z3880,Z7787,Z292⟩,⟨(R Z1252 u120 120),(R Z4967 u12 12),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1948,(R (R Z5759 u62 62) u126 126),Z1948,Z1948⟩,⟨Z2734,(R Z7305 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4275,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨Z1403,Z5114,Z1403,Z1403⟩,⟨(R u109 Z2121 109),(R Z6320 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3029 124),(R Z7441 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z923,(R (R Z4615 u62 62) u126 126),Z923,Z923⟩,⟨(R u93 Z1527 93),Z5381,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2315 109),Z6552,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3373,Z7533,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3684,(R (R Z7684 u24 24) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1133,Z4850,Z1133,Z1133⟩,⟨(R Z1814 u103 103),Z5607,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),Z7003,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u4 Z366 4),Z4028,Z7835,(R u4 Z366 4)⟩,⟨Z1321,(R Z4997 u12 12),Z1321,Z1321⟩,⟨Z1971,(R (R Z5816 u62 62) u126 126),Z1971,Z1971⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7357,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4363 u62 62) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1440,Z5142,Z1440,Z1440⟩,⟨Z2180,Z6388,Z2180,Z2180⟩,⟨(R u124 Z3089 124),(R (R Z7460 u64 64) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z967,(R (R Z4703 u62 62) u126 126),Z967,Z967⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5442,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2356 109),Z6615,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3471,(R Z7567 u24 24),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R u4 Z165 4) u12 12),Z3758,(R Z7722 u64 64),(R (R u4 Z165 4) u12 12)⟩,⟨(R (R Z1169 u7 7) u24 24),(R Z4905 u12 12),(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,⟨(R u44 (R u4 Z1833 4) 44),(R (R Z5661 u62 62) u126 126),(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨(R u49 Z2586 49),(R Z7036 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4086 u12 12),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1348,(R Z5023 u12 12),Z1348,Z1348⟩,⟨Z2030,Z6084,Z2030,Z2030⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7405 u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z696,Z4474,Z696,Z696⟩,⟨(R u124 Z1458 124),(R (R Z5192 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2229,(R Z6449 u24 24),Z2229,Z2229⟩,⟨(R Z3233 u64 64),(R (R Z7487 u64 64) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z993,(R Z4746 u12 12),Z993,Z993⟩,⟨Z1641,Z5472,Z1641,Z1641⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6688 u64 64),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3534,Z7592,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R Z7638 u24 24),(R u65 Z26 65)⟩,⟨(R Z1039 u68 68),Z4789,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1723,Z5533,Z1723,Z1723⟩,⟨(R u49 Z2499 49),(R Z6941 u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z277,Z3843,(R Z7762 u64 64),Z277⟩,⟨Z1230,(R Z4947 u12 12),Z1230,Z1230⟩,⟨(R u109 Z1905 109),(R (R Z5723 u62 62) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2662 124),Z7260,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z502,Z4170,Z502,Z502⟩,⟨Z1383,Z5091,Z1383,Z1383⟩,⟨Z2074,(R Z6248 u24 24),Z2074,Z2074⟩,⟨(R u124 Z2987 124),(R (R Z7428 u24 24) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4564,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1492 93),Z5363,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2297 45),Z6500,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3326,(R (R Z7511 u24 24) u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R Z7663 u24 24),(R u1 Z44 1)⟩,⟨Z1112,(R (R Z4824 u62 62) u126 126),Z1112,Z1112⟩,⟨Z1761,(R (R Z5575 u62 62) u126 126),Z1761,Z1761⟩,⟨(R u113 Z2521 113),(R Z6974 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z296,Z3884,(R Z7795 u64 64),Z296⟩,⟨(R u93 Z1281 93),(R Z4973 u12 12),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1956,Z5773,Z1956,Z1956⟩,⟨Z2770,Z7314,Z2770,Z2770⟩⟩,⟨⟨Z541,Z4292,Z541,Z541⟩,⟨Z1409,Z5122,Z1409,Z1409⟩,⟨(R u44 Z2138 44),(R Z6341 u80 80),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3033 124),(R Z7445 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z928,Z4651,Z928,Z928⟩,⟨(R u93 Z1532 93),Z5402,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2320 109),(R Z6568 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3408,Z7541,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3719,Z7688,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1137,Z4863,Z1137,Z1137⟩,⟨(R u44 Z1820 44),(R (R Z5615 u62 62) u126 126),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2553 113),Z7011,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u71 Z383 71),(R (R Z4044 u62 62) u126 126),Z7846,(R u71 Z383 71)⟩,⟨Z1327,(R Z5003 u12 12),Z1327,Z1327⟩,⟨Z1975,(R (R Z5852 u62 62) u126 126),Z1975,Z1975⟩,⟨Z2828,(R Z7376 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4388,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u124 Z1446 124),Z5156,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2184 u108 108),(R Z6403 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7465 u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z971,(R (R Z4731 u62 62) u126 126),Z971,Z971⟩,⟨(R u93 Z1592 93),Z5449,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2362 109),(R Z6625 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3493,(R Z7573 u24 24),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3763,(R Z7729 u64 64),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1173 u7 7) u24 24),(R Z4909 u12 12),(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R u4 Z1837 4),(R (R Z5670 u62 62) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u49 Z2590 49),(R Z7191 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z478,(R Z4095 u12 12),Z478,Z478⟩,⟨Z1353,(R (R (R Z5040 u12 12) u62 62) u126 126),Z1353,Z1353⟩,⟨(R u39 Z2034 39),(R Z6099 u64 64),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2921 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4492,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1469 29),Z5320,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2233,(R Z6456 u24 24),Z2233,Z2233⟩,⟨Z3242,Z7491,Z3242,Z3242⟩⟩,⟨⟨(R u4 Z1003 4),Z4753,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1650,(R (R Z5479 u62 62) u126 126),Z1650,Z1650⟩,⟨Z2435,Z6704,Z2435,Z2435⟩,⟨Z3540,(R Z7604 u64 64),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40481 ok40481)
