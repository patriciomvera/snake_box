import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s30320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (node (lf 88255274414894044227608610) (lf 819734304535265296) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8389107765) (lf 963865985285799982) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 7305793433487435923464) (lf 7852564549) (lf 7852564549))) (node (node (lf 79790579942186610048679940) (lf 79172353941520) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 828755251310133384) (lf 810731500642664472) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 98531217821732469624815622) (lf 1135012667535720512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127393965) (lf 9076536752677232869390) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745222791) (lf 864786790463569966) (lf 11745222791) (lf 11745222791)) (node (lf 4362461201) (lf 7896017203845363302440) (lf 4362461201) (lf 4362461201)) (node (lf 5704933395) (lf 140754333794312) (lf 5704933395) (lf 5704933395)) (node (lf 974953) (lf 8707755005684329529380) (lf 974953) (lf 974953))) (node (node (lf 12282159251) (lf 7516831811) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 1135001672419442732) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 1130538759554515012) (lf 1810643) (lf 1810643)) (node (lf 3162391) (lf 9076843027138708570180) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 918813496337596432) (lf 30239724216359) (lf 30239724216359)) (node (lf 516151) (lf 954862082686779444) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 1153049057083326472) (lf 7047274535) (lf 7047274535))) (node (node (lf 756688309946753158) (lf 107212584845336) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8633859947400709554314) (lf 7822284261949826400280) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047028745) (lf 1008911877164236864) (lf 7047028745) (lf 7047028745)) (node (lf 131407344877742) (lf 6125057704176870785044) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 79724123619464) (lf 1008905279020490804) (lf 79724123619464) (lf 79724123619464)) (node (lf 11216124835160998084624) (lf 954855485617012776) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 121510330671253) (lf 1130531059349127182) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088509751603462204) (lf 8707691956389057855526) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 3825410069) (lf 6420151563962208682000) (lf 3825410069) (lf 3825410069)) (node (lf 31339772715033) (lf 9298122878036193493036) (lf 31339772715033) (lf 31339772715033)) (node (lf 761941) (lf 140754334613612) (lf 761941) (lf 761941)) (node (lf 3162407) (lf 9003074066341757288518) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 7084306412609045069848) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 1008905280094470196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266164902) (lf 7305649320498383061004) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167521805) (lf 810740302842593320) (lf 5167521805) (lf 5167521805)) (node (lf 1062952877763674276) (lf 918817894384107544) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939107644646129676) (lf 112157702864972) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389566549) (lf 8707908119275567382548) (lf 8389566549) (lf 8389566549))) (node (node (lf 5704687637) (lf 105557948653632) (lf 5704687637) (lf 5704687637)) (node (lf 93091568025198314593337364) (lf 6641611587432091074604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 1130537656955863062) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304157438144) (lf 1153052357631524902) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 101165338640520) (lf 8264898028930557345808) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115288719513) (lf 7896026214343152943150) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321431) (lf 1152999579059339272) (lf 15101321431) (lf 15101321431)) (node (lf 3424567) (lf 1153052362329145452) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 810737552788455440) (lf 4764917767) (lf 4764917767)) (node (lf 57727112224777) (lf 7895981166252251250712) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926090784102505085681668) (lf 7896161326730020814902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906726091) (lf 8707754992490189996044) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891447050372) (lf 810742501865848876) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943849737030778894) (lf 7527046293573482151976) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61029271330887) (lf 1135023662652325972) (lf 61029271330887) (lf 61029271330887)) (node (lf 9298262528114529304756) (lf 8707610890496253411364) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47832447000599) (lf 13086867528) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 7822239236948668891180) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 712777) (lf 1130537658029604902) (lf 712777) (lf 712777)) (node (lf 3178761) (lf 9003074058645175894072) (lf 3178761) (lf 3178761))) (node (node (lf 532497) (lf 783705504831881232) (lf 532497) (lf 532497)) (node (lf 1548459) (lf 1008901980485648430) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 9002749773083725561864) (lf 1990887) (lf 1990887)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 95119098552453) (lf 7896071233846752313360) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559221) (lf 1135002771931398190) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 9002893888271801679880) (lf 16443580645) (lf 16443580645))) (node (node (lf 79791760605869320014209028) (lf 756694357796782104) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044936279962468488) (lf 8264952076524132401176) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 117661100425350) (lf 918839884616663104) (lf 117661100425350) (lf 117661100425350)) (node (lf 1135037413930401964) (lf 7231952417295469838350) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1140973581) (lf 1008901984982138926) (lf 1140973581) (lf 1140973581)) (node (lf 3020234769) (lf 7896026211044618059816) (lf 3020234769) (lf 3020234769)) (node (lf 16309215443) (lf 1130504670935449612) (lf 16309215443) (lf 16309215443)) (node (lf 7852597305) (lf 9003056033251550101540) (lf 7852597305) (lf 7852597305))) (node (node (lf 14429905047) (lf 1008922877850550356) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 8265060173910305767468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 1130534361642156102) (lf 1827019) (lf 1827019)) (node (lf 3440925) (lf 9076861041537218084932) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 79172354031632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581247) (lf 7822338320538517733428) (lf 1581247) (lf 1581247)) (node (lf 7986798631) (lf 1153051256106614792) (lf 7986798631) (lf 7986798631))) (node (node (lf 2885804043) (lf 963859940656201752) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964965) (lf 9298023787849274884120) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214667) (lf 1135019264605519944) (lf 5302214667) (lf 5302214667)) (node (lf 62129856946281) (lf 9002749779680795328532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570224147) (lf 864791188510081078) (lf 5570224147) (lf 5570224147)) (node (lf 12282405043) (lf 1134999473396187176) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364884) (lf 1130494775867523092) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445872513900345131228) (lf 8707745999584586399782) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3825410069) (lf 684626313029550096) (lf 3825410069) (lf 3825410069)) (node (lf 35737953542169) (lf 7084360467899201519662) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305045) (lf 1130538762775740532) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 9076870049835984470086) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 7822176175558769311768) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 7822284278442500816950) (lf 565315) (lf 565315)) (node (lf 7584161833) (lf 9002758782482003574796) (lf 7584161833) (lf 7584161833))) (node (node (lf 81000834017446539126980612) (lf 92369916067880) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 83570400542744) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 1008918474234003532) (lf 13758980237) (lf 13758980237)) (node (lf 68727329169461) (lf 9076861015148939018260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136283283) (lf 105558351306816) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573477) (lf 7822203208151649861676) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568553951430) (lf 1130512369127571492) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162371) (lf 8560172056890246201400) (lf 3162371) (lf 3162371))) (node (node (lf 499725) (lf 6641602564839673528336) (lf 499725) (lf 499725)) (node (lf 101716973658265) (lf 864786790799114286) (lf 101716973658265) (lf 101716973658265)) (node (lf 794719) (lf 6789068426640514777096) (lf 794719) (lf 794719)) (node (lf 3391803) (lf 9076897093423981297774) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 864780748316999696) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 6641611576436974796824) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377247941) (lf 8265105215404137693238) (lf 125908377247941) (lf 125908377247941)) (node (lf 9224444023324234301610) (lf 8781695091172493295628) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43433863536651) (lf 94568939323436) (lf 43433863536651) (lf 43433863536651)) (node (lf 855780147877691534) (lf 774711502401011752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322920480632667160590) (lf 1135030259722092640) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974903) (lf 1153012775078117412) (lf 974903) (lf 974903))) (node (node (lf 84023517546404981246148614) (lf 10939662408) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 30239992635415) (lf 9297978762848117375020) (lf 30239992635415) (lf 30239992635415)) (node (lf 794709) (lf 1130512370469748792) (lf 794709) (lf 794709)) (node (lf 3293449) (lf 1153052358839484472) (lf 3293449) (lf 3293449))) (node (node (lf 1297089473536000016) (lf 8264925050528321617936) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 2056383) (lf 7822338317239982850094) (lf 2056383) (lf 2056383)) (node (lf 1925315) (lf 8560036922513145774088) (lf 1925315) (lf 1925315)) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 79170072281104) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091061) (lf 864790089333997620) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 8707754990291166740488) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432581) (lf 783715955561054232) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020251147) (lf 7527091320773662916632) (lf 3020251147) (lf 3020251147)) (node (lf 57729259987013) (lf 105560633098304) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211047) (lf 8560172033800502018062) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140957193) (lf 1135002774548742190) (lf 1140957193) (lf 1140957193)) (node (lf 7583670289) (lf 7527136365566029725736) (lf 7583670289) (lf 7583670289)) (node (lf 7852433477) (lf 1130534357749841932) (lf 7852433477) (lf 7852433477)) (node (lf 2072827) (lf 9076861023945032040484) (lf 2072827) (lf 2072827))) (node (node (lf 13745439023113) (lf 117655261069379) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 1008900880974069804) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 1130533264412213352) (lf 2056395) (lf 2056395)) (node (lf 3178785) (lf 1153055658179723332) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 96218610196615) (lf 963849492611383312) (lf 96218610196615) (lf 96218610196615)) (node (lf 1581121) (lf 98963563331636) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 1153055654153191432) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 1008913529116033048) (lf 13624254603) (lf 13624254603)) (node (lf 7315234829) (lf 963853888912949272) (lf 7315234829) (lf 7315234829)) (node (lf 1053954476615417994) (lf 1008922871206674504) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1657386792662171752) (lf 7305739396888977145876) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013723795) (lf 963870386754863158) (lf 12013723795) (lf 12013723795)) (node (lf 16308953267) (lf 1008898681950814248) (lf 16308953267) (lf 16308953267)) (node (lf 5839151175) (lf 1130531059751780372) (lf 5839151175) (lf 5839151175)) (node (lf 210014640652382) (lf 9002902911963730853926) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 3825410057) (lf 7895891089861657165840) (lf 3825410057) (lf 3825410057)) (node (lf 4362543145) (lf 7896017207143898185774) (lf 4362543145) (lf 4362543145)) (node (lf 16980353237) (lf 7305541231908302716936) (lf 16980353237) (lf 16980353237)) (node (lf 3178801) (lf 9076861061328427384936) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 31338833174537) (lf 6420241640352802766872) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 954863182198407222) (lf 1614019) (lf 1614019)) (node (lf 128108541542568) (lf 8560117989505461846028) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95117487743109) (lf 954855490918711336) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154436111) (lf 8265105198911463276568) (lf 3154436111) (lf 3154436111)) (node (lf 15906480325) (lf 1008923970718318670) (lf 15906480325) (lf 15906480325)) (node (lf 139104664461525) (lf 1153052356423565332) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283269) (lf 963875879145463872) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025301) (lf 9297942734051098345516) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553853078) (lf 1130538757407031332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260675) (lf 1153029269094957112) (lf 3260675) (lf 3260675))) (node (node (lf 12751913102) (lf 7527046280379342618640) (lf 12751913102) (lf 12751913102)) (node (lf 833265998702641304) (lf 7896071250339426730030) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 843877) (lf 8781316786604770230280) (lf 843877) (lf 843877)) (lf 3522875))) (node (node (node (lf 13355835527) (lf 107212047974416) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 7527055291976643887128) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026932878448541828) (lf 9298167919530025418806) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68727060930637) (lf 9003074034455920082956) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 81605370723237347941498886) (lf 1008900885470511148) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1071961176664227982) (lf 7084333443002902364200) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101173905) (lf 1130504670667014152) (lf 15101173905) (lf 15101173905)) (node (lf 135805928259766) (lf 8707691955289546227748) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 100615582834835) (lf 1008918473160097859) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 7896071249239915102252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794697) (lf 1130537659237564472) (lf 794697) (lf 794697)) (node (lf 3178765) (lf 8560181070686570725444) (lf 3178765) (lf 3178765))) (node (node (lf 417827) (lf 810727102596153360) (lf 417827) (lf 417827)) (node (lf 1126004373065187498) (lf 954858784151945262) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8929278100447367282850) (lf 9076545756577952743432) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391821)))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 79172353982480) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592311) (lf 8265006135112823734324) (lf 4362592311) (lf 4362592311)) (node (lf 15369543845) (lf 1153030365385375752) (lf 15369543845) (lf 15369543845))) (node (node (lf 6198790635083801870468) (lf 819738699561877528) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611234443) (lf 819738702581776408) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 9298113881832055013440) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449731119) (lf 9076861011850404134926) (lf 7449731119) (lf 7449731119))) (node (node (lf 79724190736521) (lf 918833290969448500) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583834129) (lf 8265006128515753967656) (lf 7583834129) (lf 7583834129)) (node (lf 134704470319301) (lf 1130494775464869902) (lf 134704470319301) (lf 134704470319301)) (node (lf 1711436585663037532) (lf 1153056755543883812) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 31337759301641) (lf 1135030262339436640) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655861) (lf 954857686519414828) (lf 3825655861) (lf 3825655861)) (node (lf 8389402717) (lf 140754334580840) (lf 8389402717) (lf 8389402717)) (node (lf 3227941) (lf 9003056051943247773766) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 1134986279256981520) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 141300197744825) (lf 954862084565925940) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911015) (lf 8707529812508821061644) (lf 16040911015) (lf 16040911015))) (node (node (lf 909820592747806859) (lf 774711505823563816) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 103915460010125) (lf 918817892102406168) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285601153092) (lf 117655261069384) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577880275) (lf 7305793440084505690132) (lf 16577880275) (lf 16577880275))) (node (node (lf 3556941843) (lf 100066497790006) (lf 3556941843) (lf 3556941843)) (node (lf 64325255864357) (lf 9298122875837170237480) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232641372183) (lf 140754333892628) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720439936224313406) (lf 1153049059096592422) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 101715094446217) (lf 7084306408210998558736) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719541) (lf 819750794525327406) (lf 106115288719541) (lf 106115288719541)) (node (lf 794719) (lf 7231763262812585050120) (lf 794719) (lf 794719)) (node (lf 3391797) (lf 9076897090125446414440) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 756694357259911184) (lf 1543626759) (lf 1543626759)) (node (lf 2751766537) (lf 774702703623634968) (lf 2751766537) (lf 2751766537)) (node (lf 1613893) (lf 7896125297933001785398) (lf 1613893) (lf 1613893)) (node (lf 15638233256) (lf 8560172032700990390284) (lf 15638233256) (lf 15638233256))) (node (node (lf 774698310208405636) (lf 92369916395560) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 25841409253391) (lf 9298167903037351002136) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 963886876006727764) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135041812513980628) (lf 8560181045397803286550) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7822230218758660702340) (lf 1008913531800387648) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 7896017206044386557996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 712789) (lf 1130512369261789222) (lf 712789) (lf 712789)) (node (lf 3449251) (lf 1153030368606601272) (lf 3449251) (lf 3449251))) (node (node (lf 122058542596238) (lf 774698308261478416) (lf 122058542596238) (lf 122058542596238)) (node (lf 417835) (lf 918829986596061230) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 7231862342004387381256) (lf 1990885) (lf 1990885)) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 963849490866397200) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168319113) (lf 783709905562746904) (lf 101716168319113) (lf 101716168319113)) (node (lf 47834058006599) (lf 954868679756546112) (lf 47834058006599) (lf 47834058006599)) (node (lf 110016382146554406048989228) (lf 1153052355886694412) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731956871) (lf 1135001675037114412) (lf 9731956871) (lf 9731956871)) (node (lf 7583686701) (lf 8264925063722461151272) (lf 7583686701) (lf 7583686701)) (node (lf 1835152) (lf 1130533257969762312) (lf 1835152) (lf 1835152)) (node (lf 1112522164304265398) (lf 8707745998485074772004) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14429659287) (lf 117653516173379) (lf 14429659287) (lf 14429659287)) (node (lf 101717107957911) (lf 94563235069996) (lf 101717107957911) (lf 101717107957911)) (node (lf 778315) (lf 1130531062973005892) (lf 778315) (lf 778315)) (node (lf 3162383) (lf 9076689904751377694788) (lf 3162383) (lf 3162383))) (node (node (lf 1466531) (lf 7084369458605781860368) (lf 1466531) (lf 1466531)) (node (lf 532541) (lf 7896161322331974303790) (lf 532541) (lf 532541)) (node (lf 7047258181) (lf 8560117987306438590472) (lf 7047258181) (lf 7047258181)) (lf 3359055))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 864770298124697616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 499757) (lf 9298122879135705120814) (lf 499757) (lf 499757)) (node (lf 7852564517) (lf 8560172030501967134728) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605864921497911300) (lf 1134996725959720976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044936279962468516) (lf 7527082313574408159256) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 98531217821735768159698950) (lf 7822338327135587500096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135037413930598604) (lf 1153011674090078222) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 783705509597364358) (lf 107214061240366) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7583834159) (lf 8264952085320225423400) (lf 7583834159) (lf 7583834159)) (node (lf 14430150867) (lf 1130484879725854732) (lf 14430150867) (lf 14430150867)) (node (lf 7986815033) (lf 8781541981979301953572) (lf 7986815033) (lf 7986815033))) (node (node (lf 14429642899) (lf 13087146062) (lf 14429642899) (lf 14429642899)) (node (lf 135801968320663) (lf 918828887218683948) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 140754334285892) (lf 1810635) (lf 1810635)) (node (lf 3277079) (lf 1153049061109858372) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 9298077826646756917264) (lf 56628540203047) (lf 56628540203047)) (node (lf 516143) (lf 1008905279020531764) (lf 516143) (lf 516143)) (node (lf 7449927751) (lf 8781713103371979554824) (lf 7449927751) (lf 7449927751))) (node (node (lf 756688309946753156) (lf 918817891968114712) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1417261) (lf 7896071238244798824472) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 9298167925027583557696) (lf 1663051) (lf 1663051)) (node (lf 16040935598) (lf 8560027921910960783380) (lf 16040935598) (lf 16040935598))) (node (node (lf 1204243) (lf 98966986162228) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 963862685005971496) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 1130534357884059662) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224719085) (lf 1153022670817132582) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 204821) (lf 6641512492847125954576) (lf 204821) (lf 204821)) (node (lf 3825655849) (lf 1008900882047959084) (lf 3825655849) (lf 3825655849)) (node (lf 8389369933) (lf 1130537662861443182) (lf 8389369933) (lf 8389369933)) (node (lf 3211559) (lf 9076861042636729712710) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 2751782949) (lf 756688305114120216) (lf 2751782949) (lf 2751782949)) (node (lf 140750441922748) (lf 9298167918430513791028) (lf 140750441922748) (lf 140750441922748)) (node (lf 1908841) (lf 8707601870102859120652) (lf 1908841) (lf 1908841))) (node (node (lf 42334217707533) (lf 819747502097350696) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 9298077831044803428376) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124504285601103884) (lf 1135019264605536332) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8389566517) (lf 8781695095570539806740) (lf 8389566517) (lf 8389566517))) (node (node (lf 83418980840614172431630340) (lf 107215269199936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025196665124454420) (lf 6715398563727063498796) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068487) (lf 140754333909014) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304157438144) (lf 1153055656166457382) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 101165338624136) (lf 756683909751963664) (lf 101165338624136) (lf 101165338624136)) (node (lf 101717107875993) (lf 8264961095818015064110) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843423) (lf 5534689829625983565832) (lf 1843423) (lf 1843423)) (node (lf 3522871) (lf 9076897092324469669996) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4765048839) (lf 819744752043212816) (lf 4765048839) (lf 4765048839)) (node (lf 3825541129) (lf 8264916047727113371672) (lf 3825541129) (lf 3825541129)) (node (lf 97926681079912863791333380) (lf 8265096208204882935862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726059) (lf 9002902897670079692812) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891648401540) (lf 819749701120606252) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131403384971431) (lf 774711500119310376) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197523471) (lf 1008923971792142422) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135041811574325428) (lf 8781397866791225835556) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47832446984211) (lf 116561319460936) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 7896026213243641315372) (lf 1499191) (lf 1499191)) (node (lf 5839069209) (lf 1130538757541249062) (lf 5839069209) (lf 5839069209)) (node (lf 3211529) (lf 9076861034940148318264) (lf 3211529) (lf 3211529))) (node (node (lf 794641) (lf 783705505234534416) (lf 794641) (lf 794641)) (node (lf 2056381) (lf 95665028399150) (lf 2056381) (lf 2056381)) (node (lf 1892547) (lf 1153011673687425032) (lf 1892547) (lf 1892547)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 8265006115321614434320) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559213) (lf 7084369478396991160372) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 9076680864566774104072) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432583) (lf 756688304778575896) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044936279962452104) (lf 810731503327019032) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 126457193447558) (lf 954868679756595264) (lf 126457193447558) (lf 126457193447558)) (node (lf 9298226494919463764140) (lf 9076626824669780443150) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1140973577) (lf 1008901980485607470) (lf 1140973577) (lf 1140973577)) (node (lf 7583670313) (lf 8264961092519480180776) (lf 7583670313) (lf 7583670313)) (node (lf 14430134419) (lf 1130511268005314572) (lf 14430134419) (lf 14430134419)) (node (lf 958521) (lf 9076843009546522525732) (lf 958521) (lf 958521))) (node (node (lf 7896026202252887867526) (lf 1135023665269669972) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 918828889500385324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 1130537660177088582) (lf 2056415) (lf 2056415)) (node (lf 3473693) (lf 1153051260133146692) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 8265096187314162008080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292335) (lf 8265060178308352278580) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 9076870015751124008968) (lf 6912794663) (lf 6912794663))) (node (node (lf 9814001136676590682123) (lf 963853888912908312) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 4094009381) (lf 918817891968155672) (lf 4094009381) (lf 4094009381)) (node (lf 15772262603) (lf 123151745400904) (lf 15772262603) (lf 15772262603)) (node (lf 7584211053) (lf 1153011674492731412) (lf 7584211053) (lf 7584211053))) (node (node (lf 10109185075051545919507) (lf 878307492667850806) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 12148170899) (lf 7896125290236420390952) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 1130504671472320532) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445872513900345000124) (lf 1153029267886997542) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3825410057) (lf 7526956208386795044880) (lf 3825410057) (lf 3825410057)) (node (lf 4362543157) (lf 810743595270570030) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 140754334679156) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 1153052359779008582) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 3825541159) (lf 7895963151853741735960) (lf 3825541159) (lf 3825541159)) (node (lf 581699) (lf 7896071254737473241142) (lf 581699) (lf 581699)) (node (lf 7047028777) (lf 9076545758776975998988) (lf 7047028777) (lf 7047028777))) (node (node (lf 95117487743115) (lf 107213658587176) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154468903) (lf 1134990677303214104) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871749) (lf 9298167931624653324364) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664576213) (lf 1153051256911921172) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516071190661) (lf 107215269249088) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447589) (lf 7895990184446622285868) (lf 103916265447589) (lf 103916265447589)) (node (lf 999917328870719638) (lf 1130531060825522212) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3187075) (lf 8707746009480191049784) (lf 3187075) (lf 3187075))) (node (node (lf 761869) (lf 6715389541134645952528) (lf 761869) (lf 761869)) (node (lf 106115288604825) (lf 7527136368864564609070) (lf 106115288604825) (lf 106115288604825)) (node (lf 17248821471) (lf 7231790284410349322248) (lf 17248821471) (lf 17248821471)) (node (lf 3440955) (lf 1153055660998295662) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355786375) (lf 864770297789153296) (lf 13355786375) (lf 13355786375)) (node (lf 89464347826474012186542088) (lf 6715398552731947221016) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 117111747289221) (lf 963870383332311094) (lf 117111747289221) (lf 117111747289221)) (node (lf 1941613) (lf 9003056020057410568204) (lf 1941613) (lf 1941613))) (node (node (lf 43433863536647) (lf 107213927022636) (lf 43433863536647) (lf 43433863536647)) (node (lf 1071961176664260774) (lf 9297933724652820332584) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879339945998) (lf 1130480481410842632) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986667575) (lf 7231952429390097743908) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044238889312262) (lf 13087146056) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638307581975) (lf 864785691287486508) (lf 34638307581975) (lf 34638307581975)) (node (lf 696393) (lf 1130531062167699512) (lf 696393) (lf 696393)) (node (lf 3326217) (lf 9076897063737167347768) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 783705507516235792) (lf 303139) (lf 303139)) (node (lf 1466539) (lf 7896125293534955274286) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 8707610875103090622472) (lf 1925283) (lf 1925283)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 954842291477479440) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 7527136372163099492404) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 8781541966586139164680) (lf 15906676901) (lf 15906676901))) (node (node (lf 92918464454789) (lf 878297595049787416) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154468875) (lf 819738700300075032) (lf 3154468875) (lf 3154468875)) (node (lf 40136939708425) (lf 7896161332227578953792) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211023) (lf 8707745986390446866446) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140957193) (lf 819754099167117364) (lf 1140957193) (lf 1140957193)) (node (lf 4362412049) (lf 864783492666884136) (lf 4362412049) (lf 4362412049)) (node (lf 5704818709) (lf 1130537656284774412) (lf 5704818709) (lf 5704818709)) (node (lf 2056435) (lf 1153051257985663012) (lf 2056435) (lf 2056435))) (node (node (lf 1677910037) (lf 1135024762163740739) (lf 1677910037) (lf 1677910037)) (node (lf 35737953558581) (lf 94565516820524) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126021967398977738) (lf 1130534363923857512) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3244321) (lf 1153056757691367492) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 127005875314855) (lf 9298122862643030704144) (lf 127005875314855) (lf 127005875314855)) (node (lf 532543) (lf 1135006070466002996) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 1153056753664835592) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 89620399128600) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 1008889885857742872) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 116555749425224) (lf 1679437) (lf 1679437)) (node (lf 7986913395) (lf 8560117993903508357140) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 963870381587324982) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 92366493564968) (lf 1482805) (lf 1482805)) (node (lf 7986667591) (lf 1130534358286712852) (lf 7986667591) (lf 7986667591)) (node (lf 210014640652350) (lf 8707908129171172032550) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84122774184073) (lf 8264825971336519286800) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543129) (lf 8264952088618760306734) (lf 4362543129) (lf 4362543129)) (node (lf 16980353229) (lf 8559919828922833928200) (lf 16980353229) (lf 16980353229)) (node (lf 3211569) (lf 1153051262549065832) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999399) (lf 6641602569237720039448) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630403) (lf 963870381587365942) (lf 1630403) (lf 1630403)) (node (lf 128108541542568) (lf 8707691942095406694412) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 112709673787525) (lf 963862690173468712) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468967) (lf 963853890657894424) (lf 7449468967) (lf 7449468967)) (node (lf 13758931085) (lf 117655261069390) (lf 13758931085) (lf 13758931085)) (node (lf 139104664461493) (lf 1153055654958497812) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 810731505810817156) (lf 963877535526600768) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996881045) (lf 810742495758942252) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 140754334023716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 8560181064089500958776) (lf 3293443) (lf 3293443))) (node (node (lf 14899396750) (lf 7822194185559232315408) (lf 14899396750) (lf 14899396750)) (node (lf 864792845495894168) (lf 8265006131814288850990) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 106994141370981130044981282) (lf 8707538817509052563464) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 89619861979152) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 783709903281045528) (lf 101716168335497) (lf 101716168335497)) (node (lf 1026937276495052932) (lf 1135007169977909302) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727060930605) (lf 9076861010750892507148) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593105863934074886) (lf 1008900880973979692) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3154485289) (lf 783718698971414568) (lf 3154485289) (lf 3154485289)) (node (lf 1835212) (lf 1130511267736879112) (lf 1835212) (lf 1835212)) (node (lf 135805928128694) (lf 1153022670682914852) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118207768879251) (lf 112157702848579) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104703966975552176150) (lf 8265006130714777223212) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 794649) (lf 1130538758749208632) (lf 794649) (lf 794649)) (node (lf 3195149) (lf 8707755023276515573828) (lf 3195149) (lf 3195149))) (node (node (lf 1351843) (lf 7896017190651223769104) (lf 1351843) (lf 1351843)) (node (lf 1548349) (lf 963865983540903982) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 1153012773199069192) (lf 1876069) (lf 1876069)) (lf 3457357)))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 1134986279256653840) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592303) (lf 864790092018352180) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 8707908112678497615880) (lf 1892455) (lf 1892455))) (node (node (lf 684626317392527492) (lf 864780748853870616) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15772000427) (lf 864774696171208728) (lf 15772000427) (lf 15772000427)) (node (lf 7047028805) (lf 8265105220901695832128) (lf 7047028805) (lf 7047028805)) (node (lf 110620845065368920025317422) (lf 1153052356020912142) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731956877) (lf 98966985883700) (lf 9731956877) (lf 9731956877)) (node (lf 11215908652483279650832) (lf 864783494948585512) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 117112149942421) (lf 1130504671069667342) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711436585663037500) (lf 7231952430489609371686) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1677910025) (lf 138549404860528) (lf 1677910025) (lf 1677910025)) (node (lf 35737953558569) (lf 9298113870836938735660) (lf 35737953558569) (lf 35737953558569)) (node (lf 794717) (lf 1130534364192292972) (lf 794717) (lf 794717)) (node (lf 3260709) (lf 9076843028238220197958) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 6346436649659320827928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728441) (lf 9298113875234985246772) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781959) (lf 9002677717688710758412) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 878296496611885096) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 7822338305145354944536) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249052438445024641036) (lf 123152819290184) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2007157) (lf 8560172037099036901396) (lf 2007157) (lf 2007157))) (node (node (lf 3556974613) (lf 107214598438966) (lf 3556974613) (lf 3556974613)) (node (lf 64324987297813) (lf 1008898683024703528) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 1130511268676403222) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224555201) (lf 9076861025044543668262) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 828746454143238280) (lf 756683907067609104) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974313) (lf 7527091332868290822190) (lf 101717107974313) (lf 101717107974313)) (node (lf 6376054863) (lf 7305550239107557474312) (lf 6376054863) (lf 6376054863)) (node (lf 3424565) (lf 1153055660595642472) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 774708755769425936) (lf 2617368583) (lf 2617368583)) (node (lf 7046766629) (lf 7527046284777389129752) (lf 7046766629) (lf 7046766629)) (node (lf 46734412161093) (lf 918834387058524214) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449976939) (lf 8781532961585907662860) (lf 7449976939) (lf 7449976939))) (node (node (lf 918813498284261508) (lf 107213658914856) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61026049810471) (lf 1134990677303492632) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 9298122900026426048596) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135041812513980596) (lf 9076861016248450646038) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 954862087049461892) (lf 105564055928896) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759956) (lf 8264952087519248678956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167513) (lf 1130531060959739942) (lf 5839167513) (lf 5839167513)) (node (lf 3482023) (lf 8781695115361749106744) (lf 3482023) (lf 3482023))) (node (node (lf 204817) (lf 9297933711458680799248) (lf 204817) (lf 204817)) (node (lf 1414164371881738282) (lf 95662746697774) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1876163) (lf 7305649318299359805448) (lf 1876163) (lf 1876163)) (lf 3227973))) (node (node (node (lf 1122313) (lf 1008895936393117712) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 9297942723055982067736) (lf 128105521160357) (lf 128105521160357)) (node (lf 56630151028807) (lf 963875879145504832) (lf 56630151028807) (lf 56630151028807)) (node (lf 139104127639725) (lf 1153055654421626892) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96216999387271) (lf 810743601377476654) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362461225) (lf 783718701655769128) (lf 4362461225) (lf 4362461225)) (node (lf 1728595) (lf 1130534357481406472) (lf 1728595) (lf 1728595)) (node (lf 7986913385) (lf 9002893903664964468772) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615582834823) (lf 123151745400899) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107859607) (lf 963864884029227052) (lf 101717107859607) (lf 101717107859607)) (node (lf 680011) (lf 1130533261996294212) (lf 680011) (lf 680011)) (node (lf 3244303) (lf 1153030369411907652) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 819734301850910736) (lf 1351717) (lf 1351717)) (node (lf 8389140541) (lf 954858786031042606) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 8707691939896383438856) (lf 7047258149) (lf 7047258149)) (lf 3408207))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 864770298527350800) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107757) (lf 1008901981559586862) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 8707745983091911983112) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869319544422404) (lf 1134986279256612880) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044928033423917192) (lf 810731501045317656) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 127008023044231) (lf 7896125303430559924288) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135037413930598572) (lf 7231871352502177021966) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1187857) (lf 95662746656814) (lf 1187857) (lf 1187857)) (node (lf 7583686673) (lf 7084369471799921393704) (lf 7583686673) (lf 7583686673)) (node (lf 16309199059) (lf 1130485979237498892) (lf 16309199059) (lf 16309199059)) (node (lf 974905) (lf 8707908128071660404772) (lf 974905) (lf 974905))) (node (node (lf 12282159239) (lf 138546787237955) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 7822338316140471222316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 1130531063107223622) (lf 2056413) (lf 2056413)) (node (lf 3375389) (lf 8781713136357328388164) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 963849490866487312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 98963563282484) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 9003074032256896827400) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 83568118751256) (lf 1138699) (lf 1138699)) (node (lf 3020251173) (lf 8265006119719660945432) (lf 3020251173) (lf 3020251173)) (node (lf 5302231115) (lf 1135012667536048192) (lf 5302231115) (lf 5302231115)) (node (lf 16040902830) (lf 8707601874500905631764) (lf 16040902830) (lf 16040902830))) (node (node (lf 1543675923) (lf 1135006073083625524) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1008898681950765096) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 1130538755930636302) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141304224719037) (lf 7305793449980110340134) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31337759285257) (lf 6715299469142098378768) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655833) (lf 9298167914032467279916) (lf 3825655833) (lf 3825655833)) (node (lf 761933) (lf 1130538762373087342) (lf 761933) (lf 761933)) (node (lf 3227943) (lf 1153051260267364422) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174565) (lf 7527028270378879615000) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441922744) (lf 1135006070466281524) (lf 140750441922744) (lf 140750441922744)) (node (lf 7584161895) (lf 9002749775282748817420) (lf 7584161895) (lf 7584161895))) (node (node (lf 5167489029) (lf 864783498371137576) (lf 5167489029) (lf 5167489029)) (node (lf 1062952877763674252) (lf 963853888912998424) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980293) (lf 954875278705459276) (lf 13758980293) (lf 13758980293)) (node (lf 7852564533) (lf 9076843000750429503508) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516071190675) (lf 918839888039215168) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593222676) (lf 7084333445201925619756) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976533143) (lf 1130494776941264932) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248813248) (lf 1153056755678101542) (lf 17248813248) (lf 17248813248))) (node (node (lf 172045) (lf 9297915697060171284496) (lf 172045) (lf 172045)) (node (lf 106115288703145) (lf 819750797209681966) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827031) (lf 6051198663690790535176) (lf 1827031) (lf 1827031)) (node (lf 3277113) (lf 1153055660864077932) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9597689991) (lf 819734301515366416) (lf 9597689991) (lf 9597689991)) (node (lf 7046897705) (lf 774702706307989528) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115941660810297348) (lf 954863184077553718) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943819) (lf 1153030365653811212) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 864785697394393132) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 7895981175048344272936) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322920488879339946054) (lf 9298167937122211463254) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2023543) (lf 9002758795676143108132) (lf 2023543) (lf 2023543))) (node (node (lf 10256632912558071889926) (lf 117660831105096) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339772698647) (lf 8264961094718503436332) (lf 31339772698647) (lf 31339772698647)) (node (lf 712729) (lf 140754334040102) (lf 712729) (lf 712729)) (node (lf 3227913) (lf 1153051259327840312) (lf 3227913) (lf 3227913))) (node (node (lf 794689) (lf 7822203192758487072784) (lf 794689) (lf 794689)) (node (lf 1564851) (lf 1135002771931070510) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 6789149491433807593480) (lf 1892515) (lf 1892515)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 99517145063557) (lf 864770300809052176) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980123837) (lf 8264961099116549947444) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 1153029265873731592) (lf 15638241445) (lf 15638241445))) (node (node (lf 92918464454791) (lf 774708756306296856) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 7084369463003828371480) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 963875879145553984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135037413527748780) (lf 1153022669206519822) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1140973577) (lf 95668451278894) (lf 1140973577) (lf 1140973577)) (node (lf 4362444817) (lf 819747498674798632) (lf 4362444817) (lf 4362444817)) (node (lf 8929188018558074372242) (lf 1130512367516958732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 860217) (lf 1153049058962374692) (lf 860217) (lf 860217))) (node (node (lf 1253401) (lf 1008923970718318659) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 9298077842039919706156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 1130538759688732742) (lf 1728715) (lf 1728715)) (node (lf 3490077) (lf 9076870048736472842308) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 954842293356625936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564855) (lf 918833287546896436) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 1153052355618258952) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 1008895936929988632) (lf 9597722763) (lf 9597722763)) (node (lf 3020201997) (lf 83568118792216) (lf 3020201997) (lf 3020201997)) (node (lf 13758980235) (lf 7516831816) (lf 13758980235) (lf 13758980235)) (node (lf 7584211049) (lf 8781397857995132813332) (lf 7584211049) (lf 7584211049))) (node (node (lf 10134659219) (lf 107214598111286) (lf 10134659219) (lf 10134659219)) (node (lf 16308936883) (lf 918826690477129768) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653250196) (lf 1130511268542185492) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445872513899808129212) (lf 8560181054193896308774) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 204809) (lf 684626313432203280) (lf 204809) (lf 204809)) (node (lf 3825639465) (lf 7527082325669036064814) (lf 3825639465) (lf 3825639465)) (node (lf 16980386013) (lf 140754334695542) (lf 16980386013) (lf 16980386013)) (node (lf 3375401) (lf 1153056757825585222) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 2751782921) (lf 8264898033328603856920) (lf 2751782921) (lf 2751782921)) (node (lf 614467) (lf 8265006136212335362102) (lf 614467) (lf 614467)) (node (lf 108807456308923179341512744) (lf 1153012773467504652) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112709673787531) (lf 918826693899681832) (lf 112709673787531) (lf 112709673787531)) (node (lf 3154468879) (lf 8265096191712208519192) (lf 3154468879) (lf 3154468879)) (node (lf 112713566560397) (lf 1135019264605814860) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664576181) (lf 9003083046053221351444) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108257235077) (lf 954868685058244672) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973625493) (lf 8264925065921484406828) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 1130533259848810532) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195139) (lf 8781532985775163473976) (lf 3195139) (lf 3195139))) (node (node (lf 1279072875734794252) (lf 7084324422609508073488) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 864792845495992488) (lf 864786791201767470) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 17248821469) (lf 8559955857719852957704) (lf 17248821469) (lf 17248821469)) (node (lf 3473723) (lf 1153056760509939822) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10134610055) (lf 878307490117713936) (lf 10134610055) (lf 10134610055)) (node (lf 101716168335525) (lf 7084333434206809341976) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026937276964839618) (lf 9298122883533751631926) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129722712141) (lf 9076842996352382992396) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9961448974183116652550) (lf 94568939372588) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1071952929991475342) (lf 6641611585233067819048) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879339913230) (lf 1130493675550572552) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986667575) (lf 7305739405685070168100) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044238822162438) (lf 138546787188803) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 65424633159703) (lf 7527136367765052981292) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704851481) (lf 1130533261190987832) (lf 5704851481) (lf 5704851481)) (node (lf 3391755) (lf 1153055657374416952) (lf 3391755) (lf 3391755))) (node (node (lf 319523) (lf 9297942718657935556624) (lf 319523) (lf 319523)) (node (lf 2056371) (lf 8265060175009817395246) (lf 2056371) (lf 2056371)) (node (lf 1990851) (lf 8781397851398063046664) (lf 1990851) (lf 1990851)) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 963849490866438160) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1135012671898681516) (lf 7822284277342989189172) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16443547845) (lf 9002902895471056437256) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001325701) (lf 810737553325326360) (lf 92919001325701) (lf 92919001325701)) (node (lf 7181033515) (lf 7896026202248525037592) (lf 7181033515) (lf 7181033515)) (node (lf 7047028807) (lf 8265096213702441074752) (lf 7047028807) (lf 7047028807)) (node (lf 7584210991) (lf 8560181040999756775438) (lf 7584210991) (lf 7584210991))) (node (node (lf 139277) (lf 864790095440904244) (lf 139277) (lf 139277)) (node (lf 7583834153) (lf 7822284270745919422504) (lf 7583834153) (lf 7583834153)) (node (lf 64327135043605) (lf 1130538755796418572) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056427) (lf 1153052357497307172) (lf 2056427) (lf 2056427))) (node (node (lf 1677910025) (lf 123156241973344) (lf 1677910025) (lf 1677910025)) (node (lf 31339772813353) (lf 1135001672419491884) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 1130537662458789992) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 8707908146763358076998) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 1008885488885170192) (lf 100617059360903) (lf 100617059360903)) (node (lf 532541) (lf 7896161325630509187124) (lf 532541) (lf 532541)) (node (lf 16577847527) (lf 9002650696090946486284) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 83570400452632) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 83570400493592) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710733) (lf 1135023662652096584) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 8707691946493453205524) (lf 16577896691) (lf 16577896691))) (node (node (lf 945853788350218387) (lf 1008906383028650038) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 29140480991253) (lf 8265105207707556298792) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839052823) (lf 1130537656821645332) (lf 5839052823) (lf 5839052823)) (node (lf 210014640521278) (lf 8781695105466144456742) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 101715094462613) (lf 684626315713904656) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825541145) (lf 810743597954924590) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 9076428662987640897544) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 9076870068527682142312) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 6715389545532692463640) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 1008906378532159542) (lf 1663171) (lf 1663171)) (node (lf 128108541542568) (lf 9076626823570268815372) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 112711552868493) (lf 1008898686447255592) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243471) (lf 9298122867041077215256) (lf 4228243471) (lf 4228243471)) (node (lf 14832738445) (lf 123152819290190) (lf 14832738445) (lf 14832738445)) (node (lf 139104664330421) (lf 1153056754470141972) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954846693886673028) (lf 1008911880586788928) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322458773) (lf 810742496161595436) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272597) (lf 1130504672680280102) (lf 6510272597) (lf 6510272597)) (node (lf 3326211) (lf 8707755016679445807160) (lf 3326211) (lf 3326211))) (node (node (lf 14899724438) (lf 7895981161854204739600) (lf 14899724438) (lf 14899724438)) (node (lf 864792845361676440) (lf 864786793483468846) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1892581) (lf 6125057697579801018376) (lf 1892581) (lf 1892581)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 79170072240144) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160359) (lf 7895990173451506008088) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 918839882200711232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129722466349) (lf 9003083041655174840332) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956875) (lf 1008913530458210348) (lf 9731956875) (lf 9731956875)) (node (lf 4362461229) (lf 783718699374067752) (lf 4362461229) (lf 4362461229)) (node (lf 1671312) (lf 1130512367248523272) (lf 1671312) (lf 1671312)) (node (lf 1112522164304265398) (lf 7305793448880598712356) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10268893319) (lf 1135019264605519939) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 864785693971841068) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 598041) (lf 140754334187576) (lf 598041) (lf 598041)) (node (lf 3244301) (lf 8781541999571487998020) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 8264952072126085890064) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 1008901980485697582) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 7231952413996934955016) (lf 7315726437) (lf 7315726437)) (lf 3490125)))) (node (node (node (node (lf 1597579) (lf 3228009) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 7896125277042280857616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 532543) (lf 9298023803242437673012) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 8781695088973470040072) (lf 7449944167) (lf 7449944167))) (node (node (lf 756683911430455428) (lf 864774695835664408) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11745452171) (lf 7527136356769936703512) (lf 11745452171) (lf 11745452171)) (node (lf 4899512329) (lf 963875880890449984) (lf 4899512329) (lf 4899512329)) (node (lf 16040935654) (lf 1153056754067488782) (lf 16040935654) (lf 16040935654))) (node (node (lf 9731956873) (lf 954862087988478004) (lf 9731956873) (lf 9731956873)) (node (lf 11216124825265393434640) (lf 918826688061177896) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 134704470319253) (lf 1130511268139532302) (lf 134704470319253) (lf 134704470319253)) (node (lf 1711436585662906428) (lf 7305739406784581795878) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 3825410071) (lf 6198790635077291409424) (lf 3825410071) (lf 3825410071)) (node (lf 35737953558553) (lf 8265105209906579554348) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820749) (lf 1130537662727225452) (lf 6241820749) (lf 6241820749)) (node (lf 3309861) (lf 1153049061244076102) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 6420223625954293252120) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115624304824) (lf 8265105214304626065460) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781927) (lf 6789140486433576091660) (lf 16577781927) (lf 16577781927))) (node (node (lf 5167489035) (lf 783718705078321192) (lf 5167489035) (lf 5167489035)) (node (lf 130303739076749) (lf 7896125281440327368728) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124496039062568972) (lf 1135030259721961544) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7852679253) (lf 8560181044298291658772) (lf 7852679253) (lf 7852679253))) (node (node (lf 5704458261) (lf 1135007172595253302) (lf 5704458261) (lf 5704458261)) (node (lf 93089501971846011145191444) (lf 9298167911833444024360) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038389123694614) (lf 1130512368188047382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249042656) (lf 1153051258119880742) (lf 17249042656) (lf 17249042656))) (node (node (lf 84122707067016) (lf 756683907470262288) (lf 84122707067016) (lf 84122707067016)) (node (lf 101717107974297) (lf 819750794927980590) (lf 101717107974297) (lf 101717107974297)) (node (lf 778327) (lf 8707502788712033533960) (lf 778327) (lf 778327)) (node (lf 3359031) (lf 1153056760107286632) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 878296495001272336) (lf 4764852231) (lf 4764852231)) (node (lf 31338833158153) (lf 774702704026288152) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336097181701) (lf 963870381587415094) (lf 42336097181701) (lf 42336097181701)) (node (lf 13355938164705535279146) (lf 9076680866765797359628) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 7527046280383705464964) (lf 1134999476013858856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637770711055) (lf 7084324435803647606824) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 1008922872280514644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135041812513849524) (lf 6789149506826970382372) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 954862087250813060) (lf 105560633008192) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002839869819446395028) (lf 810742498443296812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510272585) (lf 1130533259983028262) (lf 6510272585) (lf 6510272585)) (node (lf 3514795) (lf 9003056044246666379320) (lf 3514795) (lf 3514795))) (node (node (lf 532505) (lf 6715398548333900709904) (lf 532505) (lf 532505)) (node (lf 1564861) (lf 954858784151896110) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 8560027915313891016712) (lf 1876131) (lf 1876131)) (lf 3260741))) (node (node (node (lf 22541666230281) (lf 1008885487811190800) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447385737) (lf 6715425574329711493144) (lf 128104447385737) (lf 128104447385737)) (node (lf 43435608825863) (lf 1008911876090298432) (lf 43435608825863) (lf 43435608825863)) (node (lf 130307900154029) (lf 7231799294908138962958) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745239183) (lf 878301994572759086) (lf 11745239183) (lf 11745239183)) (node (lf 3154452497) (lf 9297942731852075089960) (lf 3154452497) (lf 3154452497)) (node (lf 5839167571) (lf 1130537656016338952) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 1153029267752779812) (lf 974965) (lf 974965))) (node (node (lf 118207768879239) (lf 123158389325902) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669479) (lf 1008900880974020652) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154291384394) (lf 1130534361507938372) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3424531) (lf 8707908145663846449220) (lf 3424531) (lf 3424531))) (node (node (lf 29140078370853) (lf 7896026197850478526480) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074925) (lf 9298113871936450363438) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 8781478916191355863048) (lf 7315693637) (lf 7315693637)) (lf 3457359))))) (node (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 7822284257551779889168) (lf 99517413531813) (lf 99517413531813)) (node (lf 1024061) (lf 9298167915131978907694) (lf 1024061) (lf 1024061)) (node (lf 15906709733) (lf 8781532959386884407304) (lf 15906709733) (lf 15906709733))) (node (node (lf 79791760605869320014209030) (lf 756688302966595608) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8560118005452542083208) (lf 7896017195049270280216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 126458200121538) (lf 8265060184905422045248) (lf 126458200121538) (lf 126458200121538)) (node (lf 1067481769849749676) (lf 1153012773601722382) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9346855575561) (lf 963865983540813870) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362444841) (lf 819747495990444072) (lf 4362444841) (lf 4362444841)) (node (lf 14295916691) (lf 1130494775330652172) (lf 14295916691) (lf 14295916691)) (node (lf 958569) (lf 8781695104366632828964) (lf 958569) (lf 958569))) (node (node (lf 14429642887) (lf 1008922871206674499) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 7896125292435443646508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 1130533262130511942) (lf 1827027) (lf 1827027)) (node (lf 3391773) (lf 9003074065242245660740) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3162479) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 1008885487811280912) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575599) (lf 1135006070465953844) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 9076861008551869251592) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 954852741401444376) (lf 1006739467) (lf 1006739467)) (node (lf 3020251149) (lf 864774698855563288) (lf 3020251149) (lf 3020251149)) (node (lf 7181279307) (lf 112157702848584) (lf 7181279307) (lf 7181279307)) (node (lf 131407344877742) (lf 8781388850795878055956) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3422740499) (lf 864791194952532022) (lf 3422740499) (lf 3422740499)) (node (lf 3691405331) (lf 92366493515816) (lf 3691405331) (lf 3691405331)) (node (lf 990909030104334484) (lf 140754333843470) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304224653533) (lf 8560172046994641551398) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1677893641) (lf 7084234350616960499728) (lf 1677893641) (lf 1677893641)) (node (lf 35737953542185) (lf 1135001672419770412) (lf 35737953542185) (lf 35737953542185)) (node (lf 1024093) (lf 140754334629998) (lf 1024093) (lf 1024093)) (node (lf 3260711) (lf 9003083073541012045894) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 756688305516773400) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441906360) (lf 864791188845625398) (lf 140750441906360) (lf 140750441906360)) (node (lf 7584161865) (lf 1153011673955860492) (lf 7584161865) (lf 7584161865))) (node (node (lf 5167751181) (lf 878307491728326696) (lf 5167751181) (lf 5167751181)) (node (lf 1062952877763625100) (lf 1008889885857792024) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906480331) (lf 963882477960216652) (lf 15906480331) (lf 15906480331)) (node (lf 7852433461) (lf 9003074038853966594068) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108257235091) (lf 918839882200670272) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740197) (lf 783720897994670124) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 1130511269615927332) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304157438144) (lf 7305793459875714990136) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 761877) (lf 6420241635954756255760) (lf 761877) (lf 761877)) (node (lf 106115288703129) (lf 9297978763947629002798) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843297) (lf 6124985639985762959368) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 1153056760375722092) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 864770297587589136) (lf 10134560903) (lf 10134560903)) (node (lf 7046766601) (lf 9297933715856727310360) (lf 7046766601) (lf 7046766601)) (node (lf 97926681115943859833552900) (lf 9298113876334496874550) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772246187) (lf 8707908114877520871436) (lf 15772246187) (lf 15772246187))) (node (node (lf 43433863553039) (lf 878307491996762156) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384938639) (lf 8264916056523206393896) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322848423038629232654) (lf 1135024762163953750) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 974935) (lf 9076545771971115532324) (lf 974935) (lf 974935))) (node (node (lf 10256777027746147745798) (lf 123158389325896) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 65424767508519) (lf 819749697698054188) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510256201) (lf 1130511270958104632) (lf 6510256201) (lf 6510256201)) (node (lf 3260681) (lf 9076870042139403075640) (lf 3260681) (lf 3260681))) (node (node (lf 6510092305) (lf 7895990169053459496976) (lf 6510092305) (lf 6510092305)) (node (lf 1564843) (lf 918829986730311726) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 7231871349203642138632) (lf 1990891) (lf 1990891)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 918813493921644560) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685058221) (lf 819754095744565300) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 8560181037701221892104) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001325703) (lf 878296495538143256) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154485291) (lf 819738699897421848) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 1008911876090347584) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 7305793436785970806798) (lf 1957999) (lf 1957999))) (node (node (lf 139279) (lf 95665028358190) (lf 139279) (lf 139279)) (node (lf 7583834157) (lf 864783492264230952) (lf 7583834157) (lf 7583834157)) (node (lf 1744981) (lf 1130531059214909452) (lf 1744981) (lf 1744981)) (node (lf 1693418338862825528) (lf 9003074047650059616292) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1677910037) (lf 1008923977362178134) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 963864884029276204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 140754334302278) (lf 2056403) (lf 2056403)) (node (lf 3522845) (lf 1153052359644790852) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 100617059377319) (lf 8265105194513416765456) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564847) (lf 9298077846437966217268) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 9076897037348888281096) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 1008889885857701912) (lf 11476770955) (lf 11476770955)) (node (lf 7315234853) (lf 954846689523990552) (lf 7315234853) (lf 7315234853)) (node (lf 15772246155) (lf 963886874261880904) (lf 15772246155) (lf 15772246155)) (node (lf 7584194665) (lf 9076545763175022510100) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161191059) (lf 100060793167926) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 9298077839840896450600) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1130512368053829652) (lf 1761367) (lf 1761367)) (node (lf 9335178535360133824700) (lf 8781541983078813581350) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 466969) (lf 7822104113566684741648) (lf 466969) (lf 466969)) (node (lf 3825639449) (lf 810743595673223214) (lf 3825639449) (lf 3825639449)) (node (lf 14832804045) (lf 6789032397843495747592) (lf 14832804045) (lf 14832804045)) (node (lf 3457327) (lf 8781713156148537688168) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046766631) (lf 756688307798474776) (lf 7046766631) (lf 7046766631)) (node (lf 680003) (lf 864791191529979958) (lf 680003) (lf 680003)) (node (lf 15638249700) (lf 7231952416195958210572) (lf 15638249700) (lf 15638249700))) (node (node (lf 112711552835723) (lf 92369916117032) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228243495) (lf 954846691403137048) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871693) (lf 116555749425230) (lf 130305886871693) (lf 130305886871693)) (node (lf 134706483601589) (lf 9076870022348193775636) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136316053) (lf 954870336271843392) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025317) (lf 783720900679024684) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108003719927611542) (lf 1130534359360454692) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3219847) (lf 9002893914660080746552) (lf 3219847) (lf 3219847))) (node (node (lf 14966513807) (lf 774698305577123856) (lf 14966513807) (lf 14966513807)) (node (lf 864792845495992472) (lf 7822284274044454305838) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 140752589668572) (lf 8707529810309797806088) (lf 140752589668572) (lf 140752589668572)) (node (lf 3506491) (lf 1153056760912593012) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 89619861930000) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 783709902878392344) (lf 92919941079177) (lf 92919941079177)) (node (lf 954875284410613892) (lf 1008906379606097974) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129722662989) (lf 1153049057351761932) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9961593089371192508422) (lf 963864889196724268) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071961176664260750) (lf 6715398561528040243240) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644899552838074382) (lf 1130494775062216712) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 135805928259798) (lf 8560118002699601379364) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10268893331) (lf 112155421147203) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123407855654) (lf 7822284272944942678060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 696345) (lf 1130534360702631992) (lf 696345) (lf 696345)) (node (lf 3457291) (lf 1153056756886061112) (lf 3457291) (lf 3457291))) (node (node (lf 352291) (lf 7084360451406527102992) (lf 352291) (lf 352291)) (node (lf 2056363) (lf 9298077843139431333934) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 9002758780282980319240) (lf 1990819) (lf 1990819)) (lf 3375437)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855906) (lf 1008885487811231760) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564735) (lf 7896071253637961613364) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 9076689871766028861448) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001391241) (lf 819744752580083736) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745468587) (lf 8264961083723387158552) (lf 11745468587) (lf 11745468587)) (node (lf 4899528713) (lf 954868681635692608) (lf 4899528713) (lf 4899528713)) (node (lf 62129856700463) (lf 1153049057485979662) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 139273) (lf 98966985834548) (lf 139273) (lf 139273)) (node (lf 7583637521) (lf 7896071247040891846696) (lf 7583637521) (lf 7583637521)) (node (lf 102762974726246480931749908) (lf 140754333827084) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2072701) (lf 1153055656032239652) (lf 2072701) (lf 2072701))) (node (node (lf 204823) (lf 123152819290179) (lf 204823) (lf 204823)) (node (lf 31339772813337) (lf 7896161321232462676012) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321741) (lf 1130538761970434152) (lf 6510321741) (lf 6510321741)) (node (lf 3195173) (lf 8781695123058330501190) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 9298167898639304491024) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 532537) (lf 8265096207105371308084) (lf 532537) (lf 532537)) (node (lf 16040911047) (lf 1152999579327774732) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 1134996726496591896) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125901) (lf 1134990677303164952) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 1008923970718318664) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 9002839851673342902292) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 1008906378532118582) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 963862686750916648) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986667543) (lf 1130538756333289492) (lf 7986667543) (lf 7986667543)) (node (lf 210014103650366) (lf 9076843010646034153510) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 101715094462601) (lf 6420223621556246741008) (lf 101715094462601) (lf 101715094462601)) (node (lf 94298575369917379513745432) (lf 7084369475098456277038) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6510338127) (lf 6051171642093026263048) (lf 6510338127) (lf 6510338127)) (node (lf 3375413) (lf 1153052362060709992) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 734170311808974864) (lf 4764803079) (lf 4764803079)) (node (lf 3825541157) (lf 7084324427007554584600) (lf 3825541157) (lf 3825541157)) (node (lf 1728707) (lf 100063074910262) (lf 1728707) (lf 1728707)) (node (lf 15638249640) (lf 7305793435686459179020) (lf 15638249640) (lf 15638249640))) (node (node (lf 112711552835717) (lf 1008898681950724136) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468943) (lf 1008889886931681304) (lf 7449468943) (lf 7449468943)) (node (lf 15906480269) (lf 138546787516494) (lf 15906480269) (lf 15906480269)) (node (lf 134705544077493) (lf 8560036930209727168534) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087250813074) (lf 1008911876090257472) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 6936804533563976614036) (lf 7822230229749414133804) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167561) (lf 1130511269750145062) (lf 5839167561) (lf 5839167561)) (node (lf 3350935) (lf 8781541992974418231352) (lf 3350935) (lf 3350935))) (node (node (lf 14899724430) (lf 8264916043329066860560) (lf 14899724430) (lf 14899724430)) (node (lf 516147) (lf 9298023799943902789678) (lf 516147) (lf 516147)) (node (lf 1925349) (lf 6789140484234552836104) (lf 1925349) (lf 1925349)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 954852740864573456) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 8264925054926368129048) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 105558351347776) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 9076870017950147264524) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96216999387275) (lf 94568939651116) (lf 96216999387275) (lf 96216999387275)) (node (lf 3154485265) (lf 7895990182247599030312) (lf 3154485265) (lf 3154485265)) (node (lf 15034056848) (lf 1130531058946473992) (lf 15034056848) (lf 15034056848)) (node (lf 135805122822326) (lf 8560172045895129923620) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 12282175639) (lf 117658683621454) (lf 12282175639) (lf 12282175639)) (node (lf 101717107957927) (lf 918828887084433452) (lf 101717107957927) (lf 101717107957927)) (node (lf 761931) (lf 1130512371275055172) (lf 761931) (lf 761931)) (node (lf 3293453) (lf 9002902928456405270596) (lf 3293453) (lf 3293453))) (node (node (lf 1400995) (lf 810727105280507920) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 1135002771931119662) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 7305739390291907379208) (lf 7852597349) (lf 7852597349)) (lf 3539277)))) (node (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 8265060158517142978576) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 918833285130944564) (lf 4228309039) (lf 4228309039)) (node (lf 7047274567) (lf 9076842994153359736840) (lf 7047274567) (lf 7047274567))) (node (node (lf 756688309476966532) (lf 878307490654584856) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15772016811) (lf 864774696573861912) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 9298122889031309770816) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407344877742) (lf 8707538824106122330132) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9731940489) (lf 1008905283517022260) (lf 9731940489) (lf 9731940489)) (node (lf 11216124835161132302352) (lf 92364211814440) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 134705007206597) (lf 1130512367651176462) (lf 134705007206597) (lf 134705007206597)) (node (lf 1711436585126035516) (lf 8560118003799113007142) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1677893641) (lf 6346364587667236257808) (lf 1677893641) (lf 1677893641)) (node (lf 4362543159) (lf 963864885774172204) (lf 4362543159) (lf 4362543159)) (node (lf 8389369941) (lf 1130538762238869612) (lf 8389369941) (lf 8389369941)) (node (lf 3326245) (lf 8781713137456840015942) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 6715371531134182948888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151800) (lf 963869283820683316) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 7231862344203410636812) (lf 15503777959) (lf 15503777959))) (node (node (lf 3020038157) (lf 878297596123529256) (lf 3020038157) (lf 3020038157)) (node (lf 846771849111306380) (lf 8265060162915189489688) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124504285601153036) (lf 138546787516488) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852679221) (lf 8781541973183208931348) (lf 7852679221) (lf 7852679221))) (node (node (lf 3556941829) (lf 105564055601216) (lf 3556941829) (lf 3556941829)) (node (lf 93091568025198314593337380) (lf 1134999473396514856) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164807) (lf 1130531059885998102) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249042624) (lf 9076870032243798425638) (lf 17249042624) (lf 17249042624))) (node (node (lf 101165338640532) (lf 7895963147455695224848) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288719529) (lf 7822239238048180518958) (lf 106115288719529) (lf 106115288719529)) (node (lf 778319) (lf 9002650693891923230728) (lf 778319) (lf 778319)) (node (lf 3408183) (lf 9076870070726705397868) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617434119) (lf 783715955024183312) (lf 2617434119) (lf 2617434119)) (node (lf 57728185999397) (lf 7822194189957278826520) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115943860034904130) (lf 100063074959414) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040960235) (lf 8560181039900245147660) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401546) (lf 783720904101576748) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 61026049777679) (lf 774711499716657192) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556295) (lf 9298167936022699835476) (lf 61028197556295) (lf 61028197556295)) (node (lf 1103514964915290292) (lf 8560036937906308562980) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1237015) (lf 1135012670153392192) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 819749695013699628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794711) (lf 1130534359494672422) (lf 794711) (lf 794711)) (node (lf 3383707) (lf 9076843020541638803512) (lf 3383707) (lf 3383707))) (node (node (lf 794649) (lf 7084333429808762830864) (lf 794649) (lf 794649)) (node (lf 1548467) (lf 963865983540854830) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 8707601867903835865096) (lf 1925351) (lf 1925351)) (lf 3293509))) (node (node (node (lf 40134926082057) (lf 89619862257680) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160329) (lf 7084360455804573614104) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217785703672605851654) (lf 105560633049152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127590573) (lf 7231862345302922264590) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222795) (lf 864786796906020910) (lf 11745222795) (lf 11745222795)) (node (lf 7583686697) (lf 810740296735686696) (lf 7583686697) (lf 7583686697)) (node (lf 7718215763) (lf 1130538755527983112) (lf 7718215763) (lf 7718215763)) (node (lf 7986913337) (lf 8560181053094384680996) (lf 7986913337) (lf 7986913337))) (node (node (lf 118209782161559) (lf 10939662414) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 94565516771372) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 1130537660042870852) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 8781695121958818873412) (lf 3277077) (lf 3277077))) (node (node (lf 88253503491431971867082756) (lf 8264961079325340647440) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 499765) (lf 8265105211006091182126) (lf 499765) (lf 499765)) (node (lf 7315693605) (lf 9076626821371245559816) (lf 7315693605) (lf 7315693605)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p30320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fea410c7d310410ace386870b1cd5080e0f580310566080a86ac0ad01b91bde09680ad00451bce37985e10ded434e340873ca1a3076c0f18ad6a017402c2c950cf83ea433631e823ea197109c82a50c987ce0b02863c3e107ce110a862c8550fa30f6c3ea87d0a1870dc4860c84f0f8320d43e050bf8de21bbc1c1854a8e5b078c39650bd815a036a85dc1f70532008a84bc057212d42e67e983cb02a542de316869ca16b0d9c11550b3884e10f2858c2c90d4142be00a85f0a15b18ac23fc44b08fd3dae383870d1ed542ae31b869ca153112c0318480a14f07d431c85f0a14b1a943b050a384e618e4034823aa14309e415f509f85921a8a84ec0830f2f1e5c84dc8390ec51ed641887b4a133193411486a510311ec641b87b0a12f112c23f87e381061f8c41b87609be3093c1338df0a12b0a5c17446b98be21c4c35c8592a12718b43284833949e192c55a47598eb220ca231c44908c5424641b87e2a11f07ac101508d83c2076c553508b83ba2832844c0670135421e17486a0a10b18b432750838e261adc2c94ff1866e17ec01a82048e631b5439540e3825a055206fc0df0012038a368c42d1fe11b2e36886cb0be115de37387308987101433b871e897b12f42bb84c28e5b076c0f08aa4888f16cc396415d8e221cac39686b50c1e17c20abc15700160572222c1f3007e185c1a782790435028e22383dd08890286051800701414206025846e8e9f142c01080130a9a152c31d848a8e9b00143a7874c8ccb1994258448d80ea114c2a3863b091941fe305846ca0fb18341388652a0f707d41bd8275047941e62fd82028a3f146428f859286630cc41f850778096148c0ac5075825a062a3e2c8290f8941ce22881f3009a008a838c5030b25209e41b8826a0df348c2c9506d8c32013423847df901e1f7a835c8390f2d41a631890668f3f04b4024835502b11d5e3ab879e8913114c244506788a6122a832c6370c7e0baa82ec45320b9418e10480229fcb169c2cd8ba48ffb3f943fe50618cbe1a7282fc7f91075417631f848aa0b718f411e505983ea08fa82bc147029a008a82ac29705dd414e2d78526a0a3114c246504f88a618fc246504d83ea18fc11f477590621dd2825c40d08851fe642587f88eff20a43bf50498e221cb2823c8390fb13f9e31f823c8eb71d6c3fe4fe38eb2200a7f0c7df101e1e725bcc5b309b9278620590208f131eec41a878890df1f6441c881a8ebf13c47f1886f0ebe3f8439d8b7913c20c5c1888af3168e102c21e81db079629ba5bcc4230d2a0c1417f8a11143626ec2df8fd316f13f864248fe71405212618c8fe08ebf28646568be301ce16fc21186990e6e2124428875f0eb620ec3fe84eb0aee411c1808c7ea08f1cec65f9045184a3f4c17e8b26a08b1b0c200871ca087197c34250418f7620d4420503f8eb21f041b8503d8c6a1a7281dc29705d540e6317864ea06f182436d90358bc2193a49fc5d50de119662b78cb28caf195c2ea865890df24fc39d8fe309e2172c2d5886ea06717842f3869ca06317542eb869c9fbf16fc7ef502f8eba2112816c6350de127ee316865692d30544816486f90de25a44b58a19195a32fc0ed85bf080e2ad47f881d503ae03fc8068c5713f605bc2108735004621243af883b1fea405435d86c1184a32cc0a7902d88d614b2416c75b1059401620190049ff30e647fc502b8e6a40a67ec883a96f31cdc4f88a8f909a20f480a486f83aa075c07f900d01ca21bc0ed831706222a3c41d875f10922de44fd902496f32de458f9011155940962df86930e612a3e5479025202a2ca48088b80a04f102c21e501587fe4052812cab716a62bfc808c40b1ffb0f2c21e4ab7878e3f42547cab71486101c7fa8fd30d862a024fdc6e70dd227ec547817918a527ee7f88189156121be5088a1b0b7e1a4c43787310dce1ba450a818913f521be203886f10e221247ea875f0cd619cc41d89cf1fea102c81086bb0d82134c06b8a130a4a141c011493f9fc613c42e5873f127e3ff40f089fb143228440ea84210dd20e7c2df869302be1cdc42787590f82404c80d90111ffd24fe5018c7f03aa075c07f900d127d408e0fb81f907e124fe4a1893f0e220c445b584130d020a5c160902107e201140988022a0430a5c1624fff9ffe28641868b7ea03f12b42c9501d87c20baa80dc3150626286280cc71108261a0439750178ebe1ef41b850158b4e1b0c38e501388323fe2808c4f113e240444dd4787907e1e1a808c40f052e081c80784d70581403e103840f057d36be0d68daea01b04040eb500b826607523dcc83f0f71402622a84570b25401e1928340a00b169c339871ea0070ca4800c297081e0fc27ffc30f0632273a7fecff11ff707740f089a89ff30c941b84ff7878607027fac5a70e393fce0a781c29fe305dc0ea4fef8c12193a7f6c61508e53fa63ca86a5906e1e82351c6a30bbe1a927f1c4f108523f8c7f481e118fd3fa627884291fc60c647f44feb8d2a1ba439948138d2616fc37487308e971d2c40985d29fd310bc7f3c30517913f9641788509fc72864501842f1fc30c0c4f047af905e1eba7efc6930e6d3f7609680229fb7140c294483d907e20f27ecc84b10913f5e1ef83869fab2124428875f0eb620ec3fe871f0aee13aa7e9c3c51fa3102421e478d881e0b023aec75d0f19) (ReplayFast.packedGroup 6 0x43e63f687ab045143de132824b1dbd43c631c823a800b1dfc00250bf83ca2a9a84cc63120a141e68049170a02718f485f500d80ca419a4b4c24d2299212e03090fa907f016c87848398c42426241bc5f522f520d6311910e9063125c87c482f80c644ea411c4512319205e02891668cf31aac33c481580aa4442408c0632255203e22590f6901b018c8a1480b83d641e2398c7110e6115de2de8576900f16bc4b4420183d608020ffc1eb03fd08160f5820488bf112422f446188921182233c44908cd20161c99012845b07b4116422583da0892240c44b090108a60f68228844f07b411347f5885e4032241c44b09051f5624d91828f871f543e1478f8faa1e3a3e4c8110f911f4e40887f48eab1f4c3aa476b8fa61daa3a9c80f0ea51fae40787ea8eef203c3bb40ab905e02aa3f9c82f0fe504ae41a812a8f7720d43dd465d907e19723bec83f0ef91d4641f87508fe320fc3f847cb90961f2a3dec84b0f791e4e41887928ee720e43b94749906e1d2232ec8230cb9174e40b85d28f9b20542e9457d901615f23e5c8050af91f26406857c8efb201c2be43db8f960f6a3b7c7cd07b51d463e483da82571df409540ab8ede02aa002c75100091d263a480048ea71d4c00247558eaa00128c8c637090d451602e9144a227018c8895127892e449a1b0c45306c143960f990e4840717fc10150ad80c642b2332c4550cc9111e38884469fe3097c7f8508188a242028c7c427204d41fe228907ea0fb18cc83e42a183ee0a8211dc1f5047508e60fa823889631154258421d83e6087210dc1f30435085e0f98216843307cc10c423783ea08da237c45108dd11d622884748cd31c54334472b8e221caa394c7110e51143622b850c842b07cc10a472f8e221cba7fac4071fe911c6228847088db1144236505b80e6416a83dc07320f5413603b904ca0db114483650198b6640628c6c4d308e1462e17386a2a313140c2a4518782de008a8c2c0f500450b1e139916885870b0c1f082c68f9f15f41ed87cf101943f624d90fca30700dc87e5099849e42628c0c06b22ff18dc833505d80d64172851c65f0d05136e30884daa00710ac80147cf90221f3a11ec27300d207d4851863905c60b9411e517d8666056288ec06904e644723d5c7d30f5545ee1329156a2f30d8c297818a847b08f41bb83f0a2ef18d4377509983da0b4c3569098a2eb0024081505b83ea0e0c82d423f83ea08fc0e8517383ea0df431e8238a23b07d488e50fd889217e487e5105889644128b8d0830b2604cc286516f80ee413a871c12f0b25148629090e285bf07b416f822888cb1124232422b83da08aa887c1ed228a0b7c887516d820e020a866c07303ea0e0c866516983ea45a28b5c029034e0212882c53509013f9e0f69104901307d41be8fe6900715f44018835101145a61bd8fe6a2cf188488851658162164a8b1c07120a145862fc861d0d5a19328afc1130105447631e911c8edb13ac05587fb107e1db28aec63d0ddd456e3308592a2b3045c04148218ed6208432651578d5e19328a7c1b9229d44a685280808a87150c89451558b5e14a28a9c6310917114c035848aa2a3114c03b848a8ef320dc3bc4679856217f425b86788f431e8418e47b183da1ec28a7c03d013d20ae34d87ab0fa620aa0b2c00302c90c7e21b831e8f8f212c3e383daa29b07b408682d1010e4294112477b832e1dea8a5c1250326144c01b8142a293103c1af511183da09348885147822e021a89dc5352275451631184e308fd44ee22582510c5644ec8a1c3652225450635a86f0a27f07d47f3452d8366027a295c52b0b0214b2898c063226144f620582be8ef701742258535090243ec3f3800310621dec076447388a211ca89dd10b09011ec6114831f0f431ec43d0513982fe1bba89bc3e105d144d6212838507be10f2899c63304ee44823c0c8370f01136e22884daa263189c88590b583da42d233cc65b0cf144be1bc83f0a25b0b24081512b88960db487b91132217442c3f544db808e136c23851298a7e164a893c0570c4d44960d68086a24707d411e51218c16195288fc01901c142d631490b48113197c3434087810e0004044511d86fa08f288dc449005a119283ac1b520e9440e31686a0a137440c34147d9a1361f6288cc02d0aa1445e0f6862906da08aa88ac6b50ddd444e0f6862b045541ee319907aa2230b44114510f8fd6442c11446278896189c2998480a21b411c3f2510b901e1ea2883c635220e40b2884c6350df2441e2f386a6a20b0b4c11451038bce1b622a8c4490c021444232454f8a9e161c2a8510180ee417287fc5030a9943f628984649fdb11447f6482986da20a287dc44b0902059c3c187e8a1f3066c29a8ab0a1ef189c29d84808ed3203c3b4438d80ce027a1c5c38b07ca0e3286ac03b0232435287ac05902cd43ce30486549fe307ac7f8482983da20a2878c1ed05a208a407690ef8f4a43b6418877a9053188402f822a890f114c243478390521e0a1b0c07109150d761b083df06b93f9e03b8fe6a1d705e42e2854ca1d3182c32746e383e6011410a46dd825a054a346c6e30bb21b72344c68d0bae1a22873c6c30d8e3262872c6190439438e28d8592a1c3197c34f50df8d6a1b6a86ec3dd21b7170c0eb423f885a10bc11f50d988560e1286bc5d50bae1a7a735c7f1107e)) (q (ReplayFast.packedGroup 6 0x3e240b481270116475c7c480ef1d92144c0b4803923f20ab43d340ef824e06e4077412782d63b6c7c481fb02d2047c73982c3055a065c51d808d23ae2962077c16b1db63e2401c8605089207ac0b481051ec6067408e811f1d3239cc02c80a7055a10dc84787950f321de43a487750f2603bc0768129024e03240f484a505aa0b340e581c90b921f3a0b5cf8902d205ac3d3c11f1ce505ae3d8816b00ce00e430282ad211e1e743ef91d722f21194764850f0366038a0b5c1fb02d200f401d809301223b2473982c3055a068c51d416982d205ac7d187e910963c443d38025008200f401d8f891d9239cc2478513055a47e23d3c16902d63e8c42587a71f62019c4f8848f01363e240d9860b1d92208c0e28e7293e305a40b58fa310961e9c7d88f110fd2019c4f885d10be618143018f891f8643d48cc919f1d923cec01a8063211207fc3ca86a5234e3a640e291c7015a39ca844c2ad23bd27c63d38fb11e221fa4033908913e243e47c4812d00723b248bc87e10eae081482e833723da0262844c7a71f623c443f48333211206cc0db8ec906ba00d430482050f2a1e7435287df22f23e2489990851e763efc8e8c0630c563f9a8bcc51308c943e63f4806723a21e8c3f289f11f1200e487c87e10eae081482e809904ee3cec031862b222645e4240505d836606dc82e49f18c1643d44f8811523bd47463f48067208e41ac87c8f8921ea026c10281b3006a3b2287cc03908ca143c2898ec90366056287ac06723aa026c13f81b320bb3d8c19b8ec88f4f3c443d3905d239d1e9e0128041007a00ec7c48ec91ce6144c15687a6a0bb06dc844484b82d200fc4258fb10e1a3d8c13c91e2909700fc0b4806704fa02723f4c0671b3e09043d88f11007e478c7b18265049647ca3d8c25b0486095c7d88f3b20f63d8a0b5c16900ce05ac0128041007e00f401d8f891e223b247398513055a1e0c3d3c25b093647e23c1d0691f6105ae0b48067013606dc7b1816b23a508f602d82d10c421ec20c9c6ad23b905ae033906882d33b6c0c98e73007605a474c80590fd23e8c035823d1f62467c84c809b013a3cec297818d048209fc1688f6306ca08943d3878302d508f60b4884b0c423cec30e8fbf239e367c11e83dd03a1212e3f48fa3109614bc8cb484b8fd23e8c0358edb02d23a6402c81931ce600ec4258f3b05a2093c11487a30f4e411c3c1809b031a41747c490f5037246647b5505d8faa4742425c7e920ba3e8a3f4cedb02d23a640c98e7300761fa479d8069233e02744258fb08fd314d402c803b05a218ac87c8fb123ee1fa43f687830f56469c40682411ec602840c681b921eb43d476451f78a6a12048ecc48f225b3e243058822a1f318ac24a824f21f21202425c273239d05a60c98e730076019404e8edb032639cc4e78f1100ca00ec04d818d02d23d8c139827f03723cec7d88ec900be18842fd8125225a3e8c24a8535109544b6896883923b944b68eb8f89104617541b0416980ca00ec04d818d048202b476d870d0e163ec47e182770c123cec02f8365225a1e9c3c1864f0bc6179431880231f46048c29a8168a25b44b4112479b84ee3cea0c9cedb03263a648fb879b139f09e413e91d88f3704548fb824100ca02ec78882c300620ab44e791d71f12010404d879b1ec606e48f8479b831a01043cd91990e163f0a3cdc3911e223b240928337139207fc1ae879b0c2a1dfc239850f028547e6302908f1fc211928fbc06501760274020803f1f123c4416182ad23ae47d608a89cea3af126c24791d71f6147ce7d891e71e7547c60e28ec8a3cf18cc30691b7a24608ec10d90030431285630c821a832704248f38193236e28548f7c565135146de0508edb232e3e8c24a91b71f6247b613f8f6283273b6c2a785c500d6153404d8503008200f47c48ec90a26064c4d751e7821203940e28ec903723d8c21b91e6a3d7102c21e91e987ce0b128f3c1d103a6466c21485c51406282c2ae8a08a3cb186410c51e380ce06dc04c51e1807e08528efc8231ce547768bf8fbea3b700dc2248125000a452a8ecd1cf1f6147468e88ec8a3af41a47d151d5808202728e9c70d1f610e2e1c8838b06ca2c228e8c70d03723d8a8e7c70d1ec545f601c8465040a143c8be51cd8e0e3f0a8e5c62104aa08a28e4c7bf06e1471e3158063238b1a948968228a3870b9c31c9058a1e30b9c87851058666055a331c06122090ade1e0843c815f0adc33180aea36f14d48db429f853e17c28e0c13500451c96392868c8543177c34140af815e0a82079c05901e52036125880ca37f10a422151bd8ae6157c56951bb8a4a056287ac12521e946e63bc80eca36f06744d851b58c0e19428d9d0330df11ca62d6872886f30de40c551b18b52149a8d7c5730abe26c28d6c149026946ae3008464a35308ac8858480a34f0b4411451a587ba0e3a8d1c0410c1611c2877c2d121dd468621481d0a33f09dc034809ca1ef43dc777824f1db946768868480a337170c0e951998a463fb28cbc06b091146560359098a32712b405c46659a92164a266c0b1099a19928c6d1710bf200dc40d904708c9460e2af8573156145ee02d82d10c4208a28b8c5f90c99459e8859112a29b181c3275143a1f242b289dc61108e144ae1328efea22340c4842510fa06645da87dc42d21b543be07890ef0451) (ReplayFast.packedGroup 6 0x1e04270852f0306059c76d504f80b2389c02980551db63cec0c1904ea25b09b47b1416da25a3a6408d80591c4e011426f8fa308a607cc8968e9900e202b4011812d1db6014c7f3879b231a020c3b087810d4a048c0788fb102061384164852f02ce472c0b681991e760d8c7b1826d227d138603880591c4e040c82882c90c7e13828c6c059022e389a896c0451fce016471380511f7e03c47d8861d0f361ab416b810d01061d943b487b5103e0c748b8864d05463e242fb90e506aa3f0a26fcfbf01e23ec430e879b00b2389c26f8105225a3f9c84b512d89c6046c74c44df9f7e03c47d8861d0f36137c02380431f123b248778513231943be0788fb10d5a3efa270d1cb1e75137e02c8e271f7e03c47d8861d0f36137c74c84e31fce042c84b44df80b2389c26f802d2389137e7df80591c4e015c0788fb10c3a44b423f84e109be120405d879b233e3b240cf80850ec6411c87791c59f12134c85e519fa25a02b48cf50ef8bf243ba8cfc0591c4e015c7df80f11f6218743cd81ad0cc6021476d87610ed201b4096881f238e3cec0fa802308a21ab48b88f88a25b016471380570f361fb43b591591fcf0164713802b005a3c447c48adf8c32208a3e7c523239903c602c8e27022e03c20ffc60b104503c602c8e271fce3e8c24b8fbf1fce3e8c31180591c4e015c3cd912d1f12182c0788f3b05a608a43d487691046020c0138e7281e344b47c48fe71f460164713805701e21e6c6cf806f03fe01343e741ff8c16208c73980591c4e3c4401580830ec641ac16182ad0aba07fc56f860304ea3f0c7b183371d9245d602591989047011c411512d9f7e3f9c7d1862300b2389c02b879b005a425c04184df09c21d8c3b0904720d61a9484880f309023cec83e8f110c0a1574877c46508c6167427e84bf0afb1fcc2be4fe794b203c251dc6030ab91f3e13891e681e718947f340f19f7e01647138e9905ae04340788f6321de1a943bc8a3b1e7641ec76d80f309c61f3a877c0f11ec643b402c8e27021a01443cd87610ee2020c04090ef1ce6029c89691338fce3b22896d0ef1ce6016471390f521f312747c450f5a1da182c025908908e23c4425982ad019143be3f38ec9008644b402c849d1c4d43b602c8e27004a00ac0148f111d92422613d860d063f0d3410d40f180b2389c0788e73063e0094015802d1e223e2430688228f9f1f3c7d1431f81e239cc02c8e27021a3efc028879b214a1d848489089063e3e8a844c9cf228928ee31288148d230ce451d431f9f7e1e6c16b80591c4e043402890a50ec21d943da831f0d4a1a448d387cf1e7503c602c8e27021a3efc16b80510f36009c05390a50ec21de484480f0a14b016471381b10101422602c8e27021a01443cd8fbf09c642247d18edb20d2066403b80811e761d8431286a5102942262718fa320bb01d48344a598c620d8251dc603040919a6255866893e30ca41c449cf80b2389c8ec8493008e3e22437c0591c4e009401582191e21212e3058f888fd3429411447e780b2069c71347cf80ee41a23d8c63f04751e6e02c8e270f36096478847a780b20654713479b80b2389c3cd824d1e751e6e12080591c4e099c7d8860d0c6619423c1c069013d1dee08e917501351dde32b8fb08e93118c437864c8b9312cc279416980b605a22aec031055a423a16ad1c50f290b3602f8365045505a6053810921dd059630b821a825315fc2a6405982ca04a403580591e2200fc0b4821b033b17548334169825201ac1668fb102ca0164788803f013e06740b482d520ce18fc31b8f3b1f7e0b4c08f8af30aba175410c455d881e408216ac265049e3d8c79d83bd227d0b368a98128833b04a4035819d0f050b1e0a78fda833b04a4035816500b23c4401f809f08a605a424d8f890c3211cc08f821b0432053c2079197058a140c1f590bb02d705cc09a416580b2273c7884129825205ac7d180591e2200fc0b481051b3e09f4306821b081e067479d862b00c605942478f8920da047408f84f11d3239cc810865305a2029c3168fbf09c603c45fa90ed0aba1f9c24141659b3e0164788819d1e7605ac13e803f0c1a086c2078169058e3a640328119013e0b141f38ab702ca3d8c21b824b161d0596739805902ca3c42163cfa31b3e0164788819d1e7618ac0b5827d007e183410d840f02d20414168811f20422bcc3bd824b1db63d8c0e4c067036e027a0cec27d007e01a48f3416b80b23c444e7816a8327109c7e9416b80b23c4401f82190c1a185c8e68fb082cb0d348f841299f62016478887071f861c342228f6280b305a408e805881df41ac40d864c80b305a40828e9901de3b6c03387b1023e39cc01882ad00b23e8c8348fb10326202c3ca87990d4a1ed48bd83211e7610dc09440599d3205a408f8e73014e0ab401881fb058601640778edb0f62019c020810500ba05947d891a3096603243b887770d4a1e7484781ff0ba241748d3879b013d0596405861f092a1e5456f9091012e12042b28a5882530b1c7b140ef82be07ec0b4811f1ce60b0c1568197038a3b24077809703723d8c12b843723422b72077ca5903a6466c2e28a630aba298202cc1eb02d23e240b58edb01de090412d824304ae3ec479d8f6300d218cc08e811f1d3239cc8a790f300b2029c7648fc30676476a093c0590ef21e040b280ec81df))) (q (q (ReplayFast.packedGroup 6 0x1d943c982d9073e07a2193c19b00b2389c74c8051000625a479d42d98b8e1d147e3412780b2389c0cd8e9900a2041c7c4802d1016020c3b19047024e15447e141278862066c02c8e271d3201440838f89005a202c04187650f6a04340018f3b05b2049c78880490c2e08741518724824f066c02c8e271d3201440838f89005a202c041876305ba41ac84782a305b2016471381071f1200b40cd8e9900a2202c0418763208e0b7423184b3021a049c19380c702b6447c73942d985ba066c02c8e271d3201440838f89005a202c041876320d6043419982d8864f016471381071f1200b40cd8e9900a2202c0418763208e118c835810d0092010c7888e73018e423a16ec19b00b2389c74c8051020e3e24016880b01061d8435280031e7617448d342d9840a0d54788419b80b2389c87c8107821a012c0858106824b134c23a410b821a000c79d80591c4e091c12882551e223d8c8448fb0820f041c739810b03fe3ec2085c0591c4e3a64250810b024a01648928e26824b000c79d80591c4e3a643b086a5024a04ae40b8fb0824b0494083c10d0096041c7d891992399041e08680591c4e066c7d1849700063cec315844b0c1603c43168e99020e029c013804b026e07b402884710966194c12090ef0ec61d843b9874d0d4a424406482292226198c240840305b20b74193853102560f6a0cdc10d0c1603c43168e9900b2389c08380a7004e01443299069048201d476d86a303360b2404087630ec21dcc35290f5076e3d8a392c2d106350ede0018f3b00b2389c1288e9900a21c94114410d9d92016471383b71ec606940018f3b04a200a474c8051021a0b443f380811f621d8435291a70e4b089431583650e4a3e8a1dbcec9076e1f9c7d8480b90163a62418c6191fcd1f9e0018f3b00b2389c12a80291d320144086917b0f521da40d38080876f1f9c1db47c5892643a47c443b780b2389c3e28f1100523a64028810d076e3f0c304908501e1202e02c810b1c4d1f1613d87678c1a424c0784725a0ba3b6a1dbc2590c060cec0408797040903a602490888007000c7d880e91ec6064613a865681d3000c7d880591c4e098c0748f1100563a64028810d214a1d8c835869103223f0a1c0c60522f90b962e281d681d3000c7d880e901e10b8e3069092847f001c10d41918c1203c431c864e824f0164713802d0a1e1274232412583fe39ca074c60d04e2424a001c0591c4e3a6408680f10c72367c13380031f7e03a40c680870ec61d843b390470f8a064411d912305920b941718363024a08fc7c485f908ca143c0938edb20ee0e047b183f1086e0edc19986c71f8e1c947e142b98086056a11fc0f10c723efc02c8e2704ce04340c680870ec641ac6cf823f1e22454473988230c2a473211fc619009a46da092c0f10c7201647138d9f004a00ac0168f111f12186443781250435064674c80771f46187c7df80591c4e099c08680e9031a021c3b0909100e6198c76d41258476400c89140e980060164713826701e218e46cf88311d9208fc78880e900e641dc11d91231ec60b941718381034a0fc402c8e271d3204344ce8121086e011415c8a4108120852074cfbf00b2389c74c805104ce04344188ec90052020c3b1800301e23b6c0c88125110e222c3a68a4701d228f417281d0847f3efc02c8e271d320144133810d10623b2401480830ec641ac00180f10c7217ec7f8820510163d8c19990771db6064452782f9147a0f4411a823ea0ef01cc1bd912290633efc00180591c4e099c74c810d01e218e40288d9f106201cc096823b22460b94171837b07020fc47b183531e2200ac2fd916d01061d8c823906b22fa1a441028f891f860ccc83b435380920d4c36e4fbf81e218e402c8fbf1c4d20c676d80591c4e08fc03b8fa30a9e20c28b6c0591c4e099c021804b1ce63e248a8849f0f3a1da487744df8092185c1aa821a847f03c431c823e800703c431c800309bd45a6023846ea25b2b7c73940038c3e016471384991d320434028912d0ec61d8482390910902000c7c4802d0bf21564232400380b2389c24c861f1d320144086912d0ec242443318edb00e61de43b1906b0896099c07886390e1a3d8c136837b1e2241640f5802b1016454416482a31ce6011c2699169000603b22a2c54520a145a63a680a501c144b612080591c4e020c043802b036244b478851518bf6157223ac619009a11d2425c0591c4e124c42586529f7f126426fd1511f4505b6016808482cf179c2eb86de81e33efc3cd80f11f62059c73984df02da3c44077c5fb0c3a1ab4077855ca1df009c028916c82db05b43b086a51f7e1e6c02c8e2721de3cec02a80f2a1df43bc0b68769103e137c7df80f11f6218743cd91710c9a3e242f985f70e1a01347e18f63069e09b410d504f84da45a20b6c4df02ce39cc3cd80591c4e04440b680869fcf01342394821832a02123c0c82101051386835855c89bf016471380f109423ec20b3c0f11f62016471384a11f7e03c47d8861d0f36016471381671e2217ec0b686ad0c9a207c3b4914682db01640d68e2682cf3f9c3cd80591c4e059c74c805102da042c041416d9f7e03c47d8861d0f361da440f86ad22e219347c485f31045059e0b68ec9008a07cc7f384df1f46114c0788fb10f36016471380ad00e2008c091811b0fce413c04287610d4a) (ReplayFast.packedGroup 6 0x1094278811b00fe11d439d85cd0b960494205843d0782073c15980b28ba341b43088539857e0a6c34142b38566133428185158a521494270c04b227502ce16282c307de02cc14d906d0962164c171852b099b133455a856b159d13362ba865885c7012417142b3856612a655a856115a50ace2b285751971073e0d382c5058602cc14d86170962420c36d41a78c1e1b6c2f38682824b13c41b5811b023a01fc23a85cb0b9a1cec1dc8125077e0a24145822f20da12a436886890566073c2668daf034e2a2a266c0c707010ace15980c716ba0ebc53244a98d1a185c10e86db00921adc29343b9884a0ee47e8412588ea1cec34486d10249073e5bf8cbf018e19dc72941258952073c26685750249133659383ad184912a609284030aea2dfa23ac4250886028c1f98409081610341c883c1077e1a240e7c5a5024a15d45938c2516fe32fc361813b03fa031c0e68789068904965328adb1066049203fc11d06d610942788ca708ea110c051840908160f041df8c2d17162b0459681cf03fa04ec03f8ddd1b9a11fe024821488eb13c465385cb08e90dae21284f10556028c21e873b0b96102420590db023604741b58ca708eb1b441dbc57515810dae81b836b184a1b442ba8a8a86d71a241b586d1018e2dfc1c0c57514c90dae1b580fd034f1a8c3688ac9034e2b6a1b5c3af1b5d069e3618e711cea19dc0d34369845e0ba2193c8430fe60b9e06384be85570efc32b41cf994e192c59641a78d322d3a0b1cb93018e3302092c0c70cee399a088c0750911042e302855c820f1834078c03f043102ae304860b1f0d01662c0851d20f1000e0788003020e042c0cd8fa300b218ac79d8275039d0166173851509c211d4078800303363e8c088810b020e1e6c07280591c4e069c76d8125039e09d479d882103d6112c3b1876120d61a94848908f222611fc24082ab054a0dac1b481630ede1d3425480aa839f000c02c84e103f6041c078918b0501069e0788003064e1d8c8359047034e3b2409682e70a2a13840fd84750222042c083879b00b2389c6cf81251ce6010c0e783b71f120e040da817706a60a021dbc0430c1613341db43278a2a11d4088832685cf03c4085862d0be6193a0d3c0591c4e069c078800303363e8c085851508ea0444316879b00b2389c04287610d4a0b9c35085d70c9d1456078800303363e8c085862d00b21f1471344e19e2203c4085860d210911d6078800303363e8c085810700b2389c012802b005a00a401390ed1e223e247648e731ec607cc1388451015a273c79d882f1db60f6e0368fdc876f148423942e782221e6c00180f105920b9c79d82938c5608a2092c55d02264272088c0f100060164713805703363e8a085c0591c4e3ec40858f110222014c02a80571db63cec7d1904f239d044609281111f4504960858f111f6201647138293005a00a40138f891d9239cc3e78124852701647138fb10932187c19387612122198c149435380de470a149c0031f62187c02c8e270932042c78883270ec24244240852f1db61e6c35283531e76444c1b1806d076e3d8c83a8ec9038a39cc1ed80ad20e60a4c7c443db9ce63b6c3cd800300da006408d91c6876f0164083839105110d4e0858f111f62041c13691ce864f1e6c02c91591c4d0b8e09781528217041c001805903f6042c037828482173ec40888fa3021639cc02c8e270f36015c24c82dd8056044c84e9150821701640fd8107000603c4056828505ce042a16cc5c503a90446078863706c2000a086c111010d042e08d8102820f1ddc086810b1e2217ec083810509f213d43af8fc6820f043402c8e2702163c4401580f10006041c79d80550f3626ec041811b0ec61384739410d800603c402c8e2703363e8c24c810d1f61066e038917e821b03c4316884a821703c402c8e27021604348bf8fa30932066a086c10b01e204348bf8fa2852700a48b587d921f90436078810d03370b8c7d8412b8a2a46aa093c52f06c646a2086c10d1d92137c8e6410d821a03c400181071e7618ac02c8e2700aa1e6c01480850ec21a9484f8228821b0164713810d03563d8a086c0591c4e04341a6819f1d9104360c687a71db644cc08581f3000601240968353043608542ed8023217602b4162410b80b2389c001806d1db6065402c8e27000601c47d187671f6212643cd810b01f226ea085c0f10006041c79d80711f4618ac02c8e2700aa1e6c0368edb0ece3ec424c810d0f5208a4889844b03da03943478b1f021602143b187612122120429c81630e9a12a414981110ed9042e02c810b1c4d04363cd80591c4e1da4042810b805a009c8968f88820f01bc878400380b2389c0018f3b021a041c123810b00923c42083c127033601647138e9900a2041c7c4802d1016020c3b086a5021a000c79d82d91e220124844812a85b3016471381071f1200b40cd8e9900a2202c0418763208e049c08682d90aa20b740da8edb031a0e44835813700063cec847820507fa0a944b4836906d61f1c3db834085b3066c02c8e271d3201440838f89005a202c04187610d4a000c79d91a7024e066c02c8e271d3201440838f89005a202c041876320d6411c08680031e76174431586211f463ec40748f110aba39cc0218381002641a2093c0591c4e3d8c0d58327024e066c74c8051020e3e24016880b0106)) (q (ReplayFast.packedGroup 6 0x129425f5017812e0f240e15007883a399e2de8e669fe3107439a42b7884a0ada7f3c3bf08793f76103832b06ad3f467ec87c58b721f127dfc0d11f7d3f1e319864e9f871a5439b4fbf8196008a7d8c61108e53e8e37588049f130c947c3c6c91b5d12e60e784b89ec7129425c4f3b894a1a4c2754f11864a36be2008dae9db718542384ec98c7208e274cc83b0ff213aa3e4c6e90e6a1f243874e7589e231d209ac507026939ce08f82c49ccf1b9c39a4e27907641126e0c2bf0c26086a6d7c3410f76210438e4d9f8cd61c7a66bc2071982333639182c09983081c1ac4c738a06152a62fc22106dd2cce19286e904420dbc3e0884f0f89286603f8a18965b12942754a478b4619c44e7c4070e3d260e047828a92ff045c6e049698d821b0c610493b85960dba32cc2790cb1202e06a82c48f27167c82247678c6a46ca1dbc5c30da10dae376832506d50e06217879282c718ec243407f80fe058c2058381076e31cc39d91be876f0e0427883b710161cec2d28ccc876f058c2058767070213c449d83b7237d1d363fe84e4876f102c39d8cd7199a338437485bf094a108439a884d0f721fc43be83b709f61494293874d026e1aec1c88351188a0ffc803493b82c6102c1c0842908861cec2b58cbe927316fc445c4a509991d9e0b1840b0ecd0e060b1840b07021d9e2e691be8703058c03f84f10702202c2e585a70ece317c62d8c0f0b7e129482284291076436c3fc80e501fa13ac34c8bc48ecf169c21086e90ece16fc6188325208a0e6421481d51076057c80b484b8d321cda3b3c5a71116212c3b38c3091171d9c616484b894a169c3e2884d107a41144258ff50d8230e2437d04106811c66426883d20890e060b1840b070246fa2e8cb330d322bea266c7370ffa13aa1c0c38109e201fc0b185cb0ba21334333c429156d02de16280b70cce12c22e8c40b0e2e1c644c1897f18be222c2de8cd30a0610a40ea818310de0844068815105861744293488b880e168c3e2884d0f0e20f44258ff50e3e12d435d866b039a04dc295906d110f0d7c429c3eb05811c6638c84a50b4616fc42988870a5214ac27d857d076d221e49d893902a20524437c42903aa436c036918490a7168c20586bb1fea20ec42187cb0fe613ec1db852706a21d36214843c8e3312942d1840b0b7e1f1442687f1107a0edc3a686bb0e3219ac3be84fb0a4e0d441aa90c908790ede22c83b70cd612e23a6c74d0a49212e41e87f10b46101c7fa877d0e3e1aec27d866b0a4a0ede22c906d097602ec161438182c601fc2788c5b194e33042d38407076e16fc3e2884d0f0e20f47fa871f07021aec33585250a5241b409b82c3106702ec0e6480b82c61f4e20591be876f13c4660807f18b63314154c6e90d8216fc210873520523fd20b1c07f09e20aa4405873b0b9a1f4c0b18c5b19822e2c21084050dd216fc39a884d107a0edc66287f78b3e1b0438e43b78b7e316c21086e90e6a213441e8ca71fea1aec1c08529029e0eda1c0c50305cf158466341638b461fdc1c08677098620ec4218fd90fe60b9c62f81630f8a15e425f42e78cee168c25282e68703168c5bf8b93094a101c2df884b109a20f43be871d09f61aec294814f07011fde4198b93199e058c33b84050fed20ce41988430fe620ec7ec85a3094a16fc425867705cd212e3e28b669067168c2618b99105f1b047fa47d399ae333465f8c73174e12942df84210dd21cd442687f1105e33842ce845b0fa520be3f887870b4a100c063877d0976073427d882188b204dc29348178dd23f32405c2a9081246fa3fbc5a30d821c8442187f3097e12f4252845b19591f4e06384ba8f931d64427478fa0521f123b7c7d310a51d3627d877c868713f439c83278f92214a154c07f05521cec1938c570b5a1e9c2b08c6a864f0aa439d85ad0f4e0aa4206873b08420c9c1a18c01173e334c61f8699051e16fc1fe83250dd20daa1a1c2a9081a1cec21083270b7a1bb42b08c2516fe2f8c1a183fd064a0a3c1b5d0c50e710d0e656869917c50c9e2138442855301fc278876f064e316c6608c2d199a16fc21083fd064a0e6436187c5109a1ee441e833f0e360aa43a843278ede0dac2528327188a16fc03f8c7308420ff42d280c70e9a33842d4878f097e12ec22c83430f0a073409b852709f6140c3be8ce7109a1e263768734868716a403f8c7308420ff419287cb0f8e13ec15485270a4a04dc35d81cd0f120d0a3c7c5a907fa01fc639832509e21fbc3fb87cb0f8e1e3c27d828f039a302409b813b15b614a42938615104611c404880fd02410c9e1b584a50ede01fc2d18677064e303c2df80c7097e1fbc3f3cfd90f890c9e20286770b46129436183270e411f3e2df87c588421ba439a436b80fe1dbc66b8cad09e219dc2d18c3118be058c261884307321b0c3f9836b093612f23d3c5c10b9d1d362ce83fd0e9a19dc3648721108a1d743d3474d8b3a32fc22d80c70f4e1d3425d47a787fa1674063879b828207323c9c0fd21b51e2e2d485ce8eef0f2c051476f80fe13c45c58b6717262e9c5ae85a30edb16fc3b3c4210dd240ac82247658c6608e21b5c6e906d61c3c3ac884080ff109403f90da8e9b1fcc3c54659807e027a23ac09702410dae2d184c3208a2d72159c63b0915073e3e98844824b185c10b40b38962164a03fc3b906d6) (ReplayFast.packedGroup 6 0xe6c60c40998016004c04c4daf8b4e36ba95ec2c505824aee0228164a573006c00680da81c7012407152738dd249ca95bc41d1fbd493e1e4924ea56b001c0aa52b3803a003c06c52b188221b542d8872ea55f11ac0a89052a47348e49575291a52200fc1ab4acd959a498e2ba856f19612b36566856b156548e691c9262a55f48e462652ad881242ca955c67719914aa626b86888deb18f437a52a780e60bb2952c1f703ea0baa948c35725220862951c68509b94a863768738a53f177c3424185830a0604011529da52e01cc174524f8652493a94dc83b0fcf16fc3f352998a06062a94bc2ef05d218e631c9122a0e316bc8385295800e040a949c50b0b254a461ab861706b548561949214a51f0a0c145806920b14a3601e8154a4a3052c928528b909a3faa16dc41f1fb21ef416d87c6a51317140ec52878b8a06240ec4dd58c761bc2037c06f0711097e6f28dd504be37a2942c57f0a4d4a0e2c785850a4d4a062df8c8ea4ff142c2a5521fa43e075293ec7450e6149ee3a29048899b16fc266527980ca01a4174434987d60d241605237a46e2c641da8aa49fd7107c7f5527784c6099c1268f1ea4eb388412d8de2a4e71b9c634504f8842413a423c8470e4149c60ea806d03ad49be41d8fd90f1133c6678826519ed49b636c8358a4af00ec04d4df3a4ae37ca037c63d00de08ea935c62f0de149a62868592a4cf1a6466a526580ce062a931c3a5154949863e0837290a700ec15f42138426214a92fc069224549762148fd2a4b70a2c1418069219d49662179000a4af378c1248e20a4ab061c0e942db85b61cca929c179037d335e2088cd682bb40240ae5251841a0d72927c22f240d212e2df884aa49b011c293524b80ca01b40de52498b02163426e52478e2a0a6c1f8518782ea461a922c0650139490e103828285b70f6416d836ea45b20f438f5217820248b20e7c4c3039e485a920c211217948fe0eb80ad244948f60af8372a4771b641ae523987660e7c54b523787620ecc52652178b4619dc90b5235a31a0752919c30106323012918c04302a90a7e1f583e1053d48be1f583e106b148b607f8022a4570514011500b83aa402c0c552298ce62e22913c32b00450a7e811829f07e1106e20d8419178548960ea81d700da040a911c019031548860348236a43f057c1b8521d84220b0a90dc34707e148661a682c2a42f030c8154669853619a290ac42d07e142263389088a3f70a5c16040598b1a01623e4c4210f910dd62488374a21718ac8855129849a44a28edc62123b51e5e24b87968fc7125c3f142dd84b60b7211ec24f04793f0e2118fc2a3af180c8fd51798602475a660c40f198103be12d80ee806f00dc8bc437982620de28c1c5712305469e02d91a68f1310843c4521380d6477a149c0630525085e30b82168157181c0555119893a4462095c0370255151631b8544a2f7093c8bd480f80c2203a908c42921b53dae3808f6a89b3184c26c51e5809a4792849c40d2125041e13e8106a1cb0134872520f885245aa906c5c30b9d482e83684db057d4826208814f0daa0d6a86cc22f21b11e262de8788805f0f9c1ee82c0800b029c017800486d310ac1b4520782ee10b41c2520587d60f7c10382c090a7103c4298358a4070fec3fb44478d02111a8cec2070515136602282bd0439132e26584d90b250dd601685f90c3e0dd404287630ec2411c84884650ab2429a1bac61f005a17e42b78565233a11921b9c37507ae0dca8e5c05523954806020809ea3ff00e43028464a3fb019c09681b30315442e331910b0599426e307909aa3f70cec10251f987960a028fbc0d50d051f8603187e0906b018c41a51438072181484750af802e42ba3f0c62b2285021e3f0876b010d47ce31c869c88c717e423151f189a241b28f6c6370d41479e0228613057a08628efc11f0076027284ed09d211d47761238082a3b717d412a864c939f169c4e747b180ee1ec23d0c7b30639050e16987a101e500160028142a357184402091aaa3b306ac043512980aa44a407951d3a3a6475c4e682f91419475e17a830313b1474e4e389eb061e277a3f1c0570fc6449a8e7c0631071454612d9150a39b42c411450a780ae120232fc65f214d47161be86f0a387177c34351bf84220afa8d9c61123571344238479780ae09740d8808481031e5c0404109814e042406451a984fe195a3c0c0570d5e17d413384990c3e1e02412c8250fbe118a3d9d06b0f6541be169906ea33f17942f5869c8e6316c42088730842f0d3c10b51998c22183c292518d8306061c011518b8b72166c3be46d3853a0bba2cbc59720551b3636686d30be1461621685c5031207528bfc5e10baa1b7a8bec42d02ee07428b6c5c502f2074a8b5c5c502f207528acc42d030a0742899c1e310d10bc633084b085db0bc41f382eca25b1d7c27a51258c1a087288fc6e709fa12942ce83270e6932d636186c71969424e2d69092a21f109c17550fd8d323d9a87cc599208943d63648340a1e3109c7fe50ef881a1cec221444188120f1c22050ed80de08da864c2eb221e0e1a862c73d014542962138ab6a1271cec82450898b461c7a842c6e9064a431439a50738c26085a820d041067d40be839902f0399420e2d487a6a0f318d434f50738cee168c390504f9fb23f7a261c5a3098540de1eb833ea057)))) (q (q (q (ReplayFast.packedGroup 6 0xe1c31b836726f30bac6c982d3177135b638a85910b1616140f98d6d08a6367430c86b926fd367638a8d9d1ace45848558d6e9b3b114c38a85910e26162c2c281f31b3a1ae42f8863726f24e163818d80a6f345843818da4a2e3366c8b08d7a9b3b184c30b8d9d0c421c246b04d9d906e1c246ce4d6da6f24e1438693870e2a1c446b391710d5e40c46ba8d6d0e7a1d7c34153878c3e18846ac53858e2a1c4c0f984510c3217c431a937ea70735549c0c7031ac54dfe386937d8e0235ca9bcc3ef07d20bac9bc537b8e1a35a29bcd3790e1a35ba9bcc6ad26f20b4c5f153798e1a35523f0c2d30fc1348e8a28d1f1a32473c6915145a1221a948bd8d5f228a35622fbc5f90bee35fa9bbc62b0486469c7f49142a33310348cc42d585aa450a9bac2af211d4dce034803f04de0272511ca23147219dc5104a238cea19cc51149c393b2270c1838a0ca6e3170c21481d4a57700b42fe8464a2170d3c95d4245848a442a296c067007a14b29b7d36f26e238623d2d1a702121dd43d25371893a3dea9b7c48f092e38329b6c0650135457e013824d22bd477601591dca15301541268082904b18ac8544679896e00cc4128678a6d73d642478f50a5fb4bf462053698b521492775ceeb091e3bb29b3cdf5091e37da770c1370a5537ee2c685830a4933165cc8677198909461288ddf1bf609146f54251a6ce09741288ee0a6cf3bc41238f20a6cb16bc29252b580264ad29b1c0d505853f8601c86911fc2119a9b0c67515d548d62149234a3331cec3954fdb8b523f6a8add1990d061c548ad52cd864a4b329afc40b056d4d763188486847f1d142234239847208dc2ea823e86eb015c1ba479780561e5a964c3c325914b662dc92d8a4a30f24928484b8846212a8ebc5a9241900d601a91d68a8b01d42a2436b88420daa842c42121090e2e0af838aa6b710845db42138c12084a98fc573263d4d66202871ca45b0fec91653578022001c070416b828a05aa9aac55518f54d4e31f85f0a0a3175482853518b1a160c294534f88221cba9a6c3e507ba0d629a5c12f02a949a60f99268a483103c1609241058926a62b889a8a35b141c8d649a98ae626a2678ccf104c6099c6b552778de21522934c1f7058105ae285816a9bf31824306835888e7182c2394349881e0d226f2c8b9061a2312366c4110d9a1cba196d277065a093c1328de4865b49dc6f4824b1bf10cae19583ed065a49a2866d0cd0a914cce0f99332a69311c400685f0a68f4d1c42f82f510b54d1e186830111bd4d162b88c7aa687034c01151ad865646b29a0c5dd0bd61a2a99fc61301e105ae195816aa67341b499c5327869a4c9a99ec55f14954cee8f293398a4e0d54292533783ca078c501533583ca078c4dc533383ea0a02443c40f110d4cc6308846ca45700f4915809ea4370cac1af51c18296013a777c1b9036e470276ec06b007e02726ebc03f24890d2e1a5921a947f28fc1cf8a4084bf06cc0ea42539dde094c6eb824904c2097a129ceef04d2094c12f4dd79bae095476e4eef9dde4cc4122825d04bd4cc678f82471bf13bbe7778edf04a23772997c5c703ca1cb40ef89a6a65b0fac1f0835ea6571784286532985ee2f42993d06d069e14aa913d023244e0fc2921c3c924854c962f085d50db149b60f981f90bde17749364a498ad229223c0c02702261e02991c41906dd2a862b98aa0a64315c42b48c7898bf107c62f4aa18ad22a8298fc55f14c1488e0089222a63b004c003815a9ca339440e28eb2a6370bfc1858b4ca6333f0c81490889b5f1b0c6d750c186e243047f55317864a4bc21bbc3f106ee0ba297dc6170db54b8e97d92e318854bee36192fa874f0e9c5858b0307262c6298ac1e112a94c4e01d90bca52b002494a5311836e0752987c64f05051e6e1ff879a9cd739ac596479b8b421e6a986c6e916154bce7ec85769c4f4bcc713530b820a13e2984d1c70f294b260b892c8911716fc349888aa60f07846505305851e1d52981d26f20094c061e080a2966705f403281c0872b0e542118b32a46b171491a52a188424a8297fc5c521fd4bf659d81fd17454bee3608c36a5f30fd41a052f782be201297ac3fb0e3d4bce20082da8d6b450435a92c090df21bc95546b98c761ae2978c28f07fa1d42955c4010e4148a63518640999748a46658ba50cea33a2914d2ab0ce248a2955d2ab1745111e2098446a5c3082497052ef88260fc2976c22f0786481a975c6130d054ba600c801302054b9e235804ea5cb0e5c1b852e38d8e337a970c0d7057d4b7e2098681257a406296ec42125421bb40b090c2a5b745ac37952a5885e17942f5869d25494b662de85bf19a13f9e2128fe6a54316f495042db864a0b6a96bc40121114b56104809505154b4e0f981f505054b4610480d70585499e9338c05259f1a4c5fa52678d2a499a7fec4291ff94b360b0813e85b71ba416d47578eae423a362c4271fcd1afe37986408ba71afc36285d2a59718c42f8433f8d760cfa943c42d250d4b2619790d88eab107c34a85bd06d504fe21086ed21861e2209cc139027e1d52037d17d02ee01bc90352c7865e0fc219fc1fb067d4b1680a90291ccd4b0e30682c2a1eb050487a529ba53640527c3c5a702823e1a960c5d50db54afe4098c8e942b013450a4c0d8c121b6a1d3d2bf181a0e9c62652bf872a) (ReplayFast.packedGroup 6 0x1540798621045607b485487630ed2411c23184a722351af63898d81205a35f232ec6a31b45129e35e87cd094e1974945509f8e261c4456f4d2580e2040a56fc34f25f5204612086f700aa03cc408881f0ed2457c56f909f23952b7e30c88231a212046120805501e6117c02686f7024e09ec40a88110c6a46cc6cd4811902a0154079845f15be18dc4084adfa3e2366a40ac6af23b5204622f91cb059248a237bc12704f6068412081f319ee356c9c0938921aa1144026845f0c3618dc31a8d851b2e204469f8adf0f52205469086f71a492b7e02a8adea1ab049c13d81a119ee35e401693892702356c1208d250f521da486a4d2580aa1c549c88d970c5208a411582c90d4e18dc6c28d250fda1dac86a53918e2a1c4c31a902d0d4e0d8c1648224a7134e04093827b034233dc6ad80550482364c07987a90ed24e246bc938f805a43529c4cd5b00aa364c07987a915bf1da48af8adf1a1d4e1e1a690e48def01b401380291a1e1bdc6985381824e09ec0d08cf7270212746bc50878e2a0fbc1f486370336421a9c0c12704f6068467b93812707125c6c241438d56050a9c0c45f024e09ec6ad81a119ee35cc31b90e51b260d3408b8d310052067c894516795be46cc16250d5822e42a26b9c6191ae6208c6874d7387de0f8c05d91f1058935be38986ef0de214bc1b18482824f049c0d08288824f049c898858b07d20fb42c781f30c1a4b2c69b862f0c5a0e1c6b785491aaa35cc629903d8dce36b26b9c6e91b5935be1f683e9070e07cc30692cb0b16163c24b8d8d0a9235ca69bc60d0c9d23f63738483a2ce2092093d0d5226206840f98cf70c1a4b2c67a848308be049a241ccef0c56018c12083ef07d20fb4317862d070e33fc1758cfb216a0d9c16987a9178a35bc3f5852f0d26120a093d2cb19ea33bc38a87130be223f467f8d370c56018c12087130dde049c37848fd99de1c541f483ed0dca0e1c47e903ca5971c54389845325954dfe38a85910b1616146c08d7708a61ae28ddc63519f545163188288a26335546ba47e185a61f84884c69317c523f61f783e90d1e0b4c17586e911f943560d08643051142c638a90aaa07b1a7467d416d893e05b26b9c3ef07d20bac6ac8d8906ce0b4c6b7c6e7178135b66c184931a0135561f183e90e2210f439f4d379a6e33cc24b8d769a6f123c24e8cf484171c4c93541a184de09e40d0820b05660fb41f483850b16163c2a586f2841709e410542cd9aea1c0c6d641a1834209e4246820ba6fe082a0d0c27903420b3410548358b160fa43cfc11d03ad151e24a849b1aed0b3624a937a841709e413e83e307d210f4388873f1b31068613e879f0342151c6c241a18f3e09f4120820b0d4a09e46b5826f1ab60b3469f909100c618ac1499113104a03cc8d382c906c6068429791091b25151e3cf827d0482082c35282791ad609bc6ad82cd1a7e1c4c41a8d2105a2016c8d38225216a186c1b185471b2d20d613e826f04f21e7c120820b0d4a35ac6ad82cd1a7e00fc1f48834859b1c5402f82cd06ca03cc30d82252162364a694c63b06c11e7e3cf8d1b8b160fa40ea479f848209bc13c8d6d1036411c3cf861b0c4234a49c3479f8482082c35287130f3e35548bd822904560b241b181a11a3618ec2a3c5470df1346e84882410d4a03cc115836304520b2437987150a5e12049c741a186c6090410586a501e6424413c81a11ae6346c6b7819b1ad2349637688248343090410586a501e6424413c83e30b160fa485a8d251b4a066c21e8d8d086e209429791fd1a6e068454d8097247e071468a4d558f3e09bc13c820b212240f46ac84810a5e35549c490d49aab35541f783e30b160fa417591451abe3464356843d023a10dc91f8d07022a283286ac26f04f24e0a81ec26f04f2355424693809a5309bc229803f0e2a1c4c2c2858f03e6117c2f88d570c2e083c6b0812b1a5206cc09691ba8f3f435424690d50002090413782791ada206c8238715207a018c3cf913105a64e3e83c8d88a26344c41f183e9087a4e3621b8bc88f3f0fbc1f482eb0c6a117c6bb85f908ca143c3ea85511a5e362c0d9879ea07b09bc13c90d5007e1c541f783e903e64e3481e82eaa71b4e346ac805d1a3244c403383e307d210f421b938f1286026c07a8184a71b356402e8d1922620f8c1f4843d086e4e3454d938f8b160fa404b8a03022a48fc683538d80ce06340d08d2923fa250c04d80f523194e2e3818d8ca26335a40318d54a1ab09e49bf483580ce047404d916b0221082e40c87d704f209bc13e82411ada35ac6ad820b1b0a44c413e826f048209e440c8d6d1ab61f5c1058d850c56018c6cb90d504521ea43f588250a5e20d49c4c635271120d66ad83ef07d20bac6c988351a42019408e8103015a343c6b583e307d210f408a843713bd4e2638986eea6f3175437750d584fa365c1378d5b0e2a0b2416990791b25117e38a871303e6114430c85f0841709f41378d5b04f21c541f785910b160fa42c2858f03e6114c9c48d7926f2365c35c85f30c2e082c2928d950a22154422f80330966343c86a82e91a420b445ee537984fa09bc13c84531ad61c5438983e907da07cc372838726f217c430b86ff1b294de66ad836707de0fa431b9378a713114c6ad8d6b0e2a0fbc2c887130b160fa42c283ed03e6186435c85f11b2e)) (q (ReplayFast.packedGroup 6 0x44742228d1c80a702140298cf5267e0a8c8f38d0d006619746c2812302b212cc23187db0eea042468f811d1bad014e04291e71a1a00cc32e8d8502461c54133811300a645846c4815923e612cc6ac84630fb242a2029c5f9010a479c68680330246206c40f90470ed2119408680830a1e06340298d3d027a038c69740058246021438a871303e6114c043819d1af236448f386131a1e13642f880331ab6186c31b8d9305a6083c67b803f00d63b74002821a841f093408980550fd242a20cec7152156067488081c9810a162c1f4824f04ce33bc3cf8edc833b067404c81f31af6184c138937e833b114c09187150b22162c2c281f3033a45c48b0861309b21ae46ce8da5213e083a0cec81b208e048c042819d1b36479c68880330faa1544381419d824602143568b2682b31c5438892ea813306740e484a70b1e161429281c902b2048c04283750a6a2c84288851319fa026469a453588c207260ac865d024602142c2858f1af206742928d950a222c820acc65d039235e409185850e22163c0ce85251b2a32d438585110dfa30846b58d97069a05620e4c1c908ee1c4c2c5858f0e0e1c040ce8cfd1b5209548098d608393067432e85850b1e14942fb8d791b2a07243858d6a8393144430084770246162c388858f013234c401b87dd0efe07242a58d3f0a6a452c3618cda839300fc04281c88bef163c2c28525007e048c04283ef07d2187c2fb87071afe1e043318d4108c218f41278d608f03048c3f29047006e34d404c870d1ae10266042831f069a0264309849f08fd1c262998d628c7b01a48f1837b06fb047494b9220845b1c4c31e91c482b335e4698812b0fae1a94848822d0c3618f431a8d5b1b26018c41290ad0a5e0564379422d8e261bbc378852f06fa20946ad415986c61a641164099807e0d340dc809902b1067630b819c863f012418f419d810a1c4c38884df03391c0e6d184df1a651bfe6c08003096e345230cc6990d2a32b224fc3ef07c639ca0ced2830db1048e32e819d0c32048c9c18cf683431cb499789b303ba282a0cec619033a126424881a0833b048c30c8cf5093e06746bb461987d21864032858b03b3019c0ec465d810a195a30cc03f010a20d404e41a58b160fa40eb41238246069422fc085007e01ac04f8edd08a60fbc2c881f32426047405c802308be05ac8cb445f810a0fbc1f182150436184c16241238246021c2508d79010e02146b991e484e31c0c37d8d67213e35fa107c6fb1b45069609181a199e6067604281998cba4792091c49b0245049e229808507de16441f181f32426027c05c82c5004605ac10a4123810e127467b806b033a0214043849d19ee01ac01f8edd08a607cc26c821b1ab600160f68333013e063422483ef0b22047408f8d211a1e02e402d80232456048c69885130009021e0f9860d259502160939101010e02140938271034233d42508d84810f066422f812704e202140438d8504da35a41078241034a362437f91608333045c1074087841e045c043416d80a606640b640878482049c138826d041e07cc26c861708be11840168d6b1b2a06c4043855088c31c343838d7088bf117c042812704da09c40f98d771ace35e426c861708c1117e042812704da09c40f9861908be136431e8d692716361237fc81f0ed2476226cc7150e26114c9a944618e1235fa042c085041f0684093826d1aaa3402042c4970109069638a91f2810b049c138826d041e35ac04286170e163652042c12704e209b41078d6b00ae11dc389858b0b1e13646bc80851b2a1bfc8098d96810b00b4093827104da35ac12087150e261c4497d86d9040e0d542878d31034a02143b19047257611846c884b30d151366093827104da35ac22f863d0e0a365a107c70d024e083c22f863d04da4df2107c12704da44c4107824106e9083e0d8820f1afe126430f8057048213643c090a689b31fb43f5876b103e021408688370052342c6bd8d2d06aa13623c0c52f024e12643c08d3b270a1be6389863d07061be23c0c52f0e26203c8ae8d80841f049c136820e8def1c4c8ae420f8e1244c2093c1a104821bdc1078cef024e355c3c083751ab11e0622987150b22162c2c281f30e02358c35c86171021049e10781270dee1e046ac858b08a207cc30c85850e2a164435c8d63213e1bec6b048118e0e35823c0c20f0dee06846778619104647c468387811ab908ae3898dd4841f068410786f704561c1c67e422ba13e049a107c20f0f521da43d190470dee049c120822b213e17dc02a84a7005a127c232856f02d9129e3838d7e84571c4c3888adf23e218641f783e30b0a163c41888230a520b149c3420f80aa1bdc0938241094e127c24c909f1022083c1158d7701e62052115c4510c42015411583630e2607cc0798829210e40b468ecd8b0df63632414c7150b22162c2c28da31b121ae437d8da4902303cc4088d77102b421c6be4811a1ca197602683ef07c6459a253c1270e261c4456f86f71022129c40f8769271e015412081270dee204440f876922be206484880f322f61884115836323960b246be8d1d1a1602b432e88291a7601b435e8d77104a471c297810520ea020c0148d2c8d7b1c548f6465d9afa1c5483c8d80894f17dc120805501e61884115836323960b2440a864d0cba1bec35e802d0892472c18282cb0482) (ReplayFast.packedGroup 6 0xabc09180dc8c9b003c01c860508a6126c6c2801d22861e743ef80a304d2193447a80dd0ace12cc233464d8bc6005c8c7935f20b11886229831d001e005c04e8e5f055a045442e861f88163ff211dc5e308a6005c08f80971cbe231c11d82ad231e22ea253c49b063a114c00b800f03723af4289861f094e027230fc31d037205641e5894f0c3612e62b88958894f047c04b865c893f087c0fd849b02b20c742298017001e0e4424f87990f6a0a0c04e91df020a047472f8e95055a1c9224fc391043e126c18e81fb08a6005c085828323be397a0acc4b9092a129c30f8451093e085c6bc826902b210dc2fe449f886e0c7408f811d020a12e424a84a708a21884120864d093e09cc7488e591e4e029c329c62b107d1936120811f023a178c22984510bfa393c744827d04ee3fbc7758f1b1e9e18ac8d38fe9147518862f185db0c42194c2fe4621802e0c7408f84b9092a129c228849f229e39640e28eba8973129c18e8453002e114425c91df086e395c7a3914f038a3ae225cc451094e114c3268f710c3e35dc134831d048210dc7a3827904e63bd4792862102b2047408f8e8f0972395a0acc31d002e003c04d81b7037215842b8856b02b11936253845308a2127c21b8f46894f193421b800f002e0c7404d849b091e187c22984a70bfa36140db81b904d23af42b085130ae20562253c00f002e0c7404e845304fe35a4253464d886e0c7408f811d020a126c24784530c9a127c72f8e95014e1974120827904e63bfc796810b00b60b448dc87948cbb114c72f8017229e071475e449f863a09fc24f464d8936123c2f185db08a6193c7a9461f8c3e127c31e461f863a187c13f863d88a218f230fc4370c3d18f631e848f092a3e0a31ec45308a23dec24d8f9c8c3f114c228936a8c37114422b91b082b3114c228898902b2263a300c5ff26e917f622885fd091e12547a445fd88a611447a9849b1e8d17de15791428aa30abc9bb4535885e45aa10cc623043112e625c91a689bf1ecc18d44b99fd24542253c26909f1127e2f185db0ca90c762288453063a085c232c497094212747b84463891e1254701446188f2252a22fc47912f90c762ed85e308a6117c247831c88bf176c2f1845108a6380424a864f1c050dd624d8e0e863b126c3278e0e84e310bc0eb426988aa115c2e585cd0b25098e7f486908433018c169882b01e5085e2f185db0c9d07c60f781f10ea1083e2d384b9139d07b621781d483b3102422141c988a2115c9b4419d8baa470a0ccc36705a6089a0b6c069229d015e02b802b21390566281928518e504ae20286730b321c7a093c3b725b5048e26b8f9482270ac40a1410d8a4e3b6c2944107814610f4206873c81d303a459d8647164903a6324864b1975038e01c8464810b16b48cc4001810a066400040998ebe173a043cd750e1a3662029cd890a663692016c055049a050a002c2c90d79000604c80050cd60004029802d1b0a117c67b402d810e33d4083849f0059014e00080050132048c04280531aee361422485fd0c1a038c074909f1a5e362c09587d70ca2186c316862f0c6636246c68d590cb61acc0f6874a81c702646b480e30c5e1c146c640e3813235a43068005010a1c5438981f30be2098c46d86ab0d3a3622029c00100a6021c8588d93024602141f783e92202356c17582d315e5014e043824d2202356a000c0990002014c6bb90b11af9014e00080530132038c9bd87150219038e38a80e3021b117c8558cfa81c7427c04c811280a70264091805301c6043484f8d8b0b0a163c29285111965043604c8123010a35a41348b2681c71abc00240538002014c84f90b10e0e368a029c4530e2a1c4c0f980530c3617c430b846080a7190c03d8cf1000a17d40918053208e206c8ab40538c8601ec67880050bea048c357864d103e1da4091911900a606c48a34053810a359c6b887d509be34aa016c03f010a162c1f4924503b20272000c0050cd602140298001007e01ac76e811d093e049c82882188003014c30e80050d5217d4091800119e6099c32688190d4a00b48808d56805b0b4c8e5400180a600142fa8123010a19e4086802d19d6442c67e8001208e206c8b081c90df608b467f4001824602142a886fb000233fc41c880919dd00b609185f50cf21aa4347866b010a1c44016826722c2206c40e881f208e1ed43b4846301c6048c04283ef07c60b1410b8d130256340c1a6847e821b001409185f50cf2014c321808519e2458440d8819103e411c3528769021a33ac684802d02da118c682815905920b4c3d88d0682b30014335808503e6472c68384d920b6185c37f86fd1a250436091864319e2458440c882700a6187400286a90cb602141f783e9021a06740ac869a833b0b2416987b119dd04363888085024600143549161103a1ed440d9047005a118c3478053103e1da4071c0e3022e04320acc68f0d3244041758af2821b271433b89bd0d320c72071c3ef07d2041408d90a901060bbc02887b11a31014e002868f0bea02640918d770cf2343402991611032207c3b480e319ea00b40ac810d020a046c04180511a3d0566042910b02271c1c6c5410d810a0f8c1f48d69087a10dc08b89b881c700142fa8123010a477c03280691a45014e04c8265049e099c6b48d5901c633d2002c099000a35dc0298d8681c7))) (q (q (ReplayFast.packedGroup 6 0x6643188202844f1c046d64203840636b20ccc0871b5a0664101c7011b31066638a87130c1642bc83340878b160fa424681d4800b00146ba80870416089a002c087033207d41018d8f09b235d40008d53000a340412e802b0c12182c6d58d830d221e743ef91188407003c0cc81f5000a35d40008d530e2a0fbc38983e307da080c6cc86330be2182430586071bf236ac6b68da105820ce41578b52840711dc0cc87130b160fa41f6858f0406404c1c4420383320e0c166419986c635d40008d53000a340412e83e907da35941c38385091a363c88987a90ed21e5a002cd750002354c1f7858b07d20fb42c78257000a0194034806b00ce349c1748d651b1e350c1c282d106ca1bfc6d685530a762f02002c0051aca4404389858b0b1e066480985488333346c6ba86f9044d00160008d531aea095c0028d430332363c40682450f4641ac101419987d20fb410f83850456350c10f80011aa635d412b858b0b1e36b42a6853721320a0c1c540059aea00142468226800b35d400287a320d6087c0008d5304ae0f8c1f4843f07de363c1b381991b4e0bac169938d040700046a98495091e36646c181ff2356345c1018da08dff00043898aef24d6496a1b3cd75044f1c146d641998002354c12b86351ade18d424a848f1b3243a46c140058002354c12b8715000a363c031829301e642d41648da720f236b2002c0011aa6095c2468dad0c520d9c0cc8227000a369a37dc6351add05b60008d5302da095c6ba416d848200046a98259048634040b68d648d7b32d44b48c268d73140c29246a9801e0b1416080ad20c51a8620380c7205d1a761f583e106ad1a6e00780cd268509a600786130cbd007665b85591961005e2168177077a27c2007c00f002e07941344017802e00744a1467981fa45f2331c0fd085e41522edc53b1b590c6e2e28270802f005c2ed800f0fa60c6c39e465d8b723f0a0acc4272075005e00b800f003a0562326c429020d09866f9824704c23ce22f1d0f704ae096c1218f1e802f005c2edc00f09f1005e00b865d0c9a1dda00bc65d0796025c2f185db002e103487882b720b2193c144465d803a23ac465830b12d51936007873c8c7b1294073c4230d32039c266446187de1182310d0290985186e21681d48bfb0964121825b1bd117b63608e708bd303f494344df8782463a26acf0d049e3ba225cc5f90072096c3a4427181fa09c2253c0fd03ad127e1f0837b05d10c6e18d84f288c3000416043fb87f6422222fc47909c9115e00091b688ab48648f54453855a0732228c40908520c8639e8442863b3b941268de086371154228868101aa2de2172c5b10a4d09a600e8966842f10941c241c98dde40f20acc8a103be259a007c2170392003c0ac423b9fb24ada0e4c00f003a250c4b583810606240a0acc01d10e207844a1400f801e028c0078159087a0fa4134415987c609a203ec3251f0d00862e0854a801f0074007920f26e225940da85590c36258a007c01d0bc6005c2f688a102b2003c4388021119601f40e483b9224624b437886e91be2387a0e4c021003a22842ed85ed07a215bc212896321de1b6c0e4400f80fe13c4007811b2421003e00e89610bd2178c2f680211196003c1dc892d0de21a7432486e90d263ed2007c8cb0bd2176c007821b061623ac161840b057e1a0c1f390ee804300744508021001e0f140a9861b0ade258a0acc017001e026c05fc11d242100762f185db0c9e00742478451092a02fc6bc82690c7902fe2b880bf131e117c00e40bf817e15c42ba88b0817f483c05f40dd88520b9205fc1590972056405f85a90ad6253a05fc159003a02fc2e7845508ae164c388873e817f17042308952803b085c0ac845108a600746bb80bf0ae225641348f7a817f00742298451001e005c18e815901ba026c04e8f71079602fa06ec45108a63dc46bb85e30bb6005c007811d023e3a3c72b80dd013e08ec77a821b236e3c9412782d1118e429445f423b88a2114c2f1801704b6454415688c70f2a22ec352840b22f60adc8918f2481bb114c228811f1cae04147b885e90bc6090406e8ef522a20ab43cc87b506420c6c35682c90d423dd206ec45108a63dc413c80bf8e1a17f200ec159063a176c2298017001e126c00e809b013e041408e811f04823a5472f80bf1e5a0b4406e8eff04f23d4c0d7889f1126463c956821c81bb0ab426f810a817f114c72f827304de3d4c77f81af055a227c447840b087a0f9c15f401d88a6126c6c285e30bb6005c00784a71ea60074120825704963bfc8db8f2c803b114c24d8d8502b20c742f185db002e003c06e8eff003a047404b8e95118e086c8db90a51e5a0b4445f401d8936056418e85db08a6003c9b9801d043a08ec43688e7256602fc72f423b801e005c04e84091ff90076229849b1e5a003c00b831d013a187c00e4123884e425200ec45309360564436801d022a397a00ec15910da114c24d84a71ea60c742288457003a048c75e90530a26253a091c45303663b640f1836512b20edc495401d801e007406d40dd88a6126c2538f531b0a056418e800f003a181401c849f1e5a08ec091886d022a397c06e82a322861e743ef80db0966135423390090ace170c4ac40dd88a6003c00e80dd11cd048e229849b063a129c7a9849f1e5a003c0ac823b003a188432682a301bb) (ReplayFast.packedGroup 6 0x162c1f481a52622047403280011a9602840cc809b048209cc68780090082356c1568d790c56018c16a408780a600dc0348cf701c634840878053006e01a467b80e31a4242c46c980011a960fbc1f4910105d6082c1148d5b01de047c04389dd04561ba46cb40ef8c4a469c3d1906b0ee6016c0008d4b07de0f8c3888d0f057e00c40b482ad0212044c08584a5041e2d42071c58b0b1e0d8431d91970a9a06dc07180ee80d301a41168d97220236140008d4b04b200ac08b87e280d3356c03d8001050a352c12c802b07de0fa408b806905d6364c16991290aea2bca034c11700f600041428d4b04b2162c1f490b11b0a125c1014053806e0014000871100a601a403d82850942066c39e875f09ea162c1f484a70d45066e03083ef07d20bac579819b06fa357a0cdc00100aa066c1698d4f05ba045c688811b1375080e0eb89bb01fa1a8a0c8c05523b901a6034803700a642c410183ef07d20bac68d81b70321080e1f783e905d601840008cef050a33ec35682d315f506462c583e903ae03be035877a810f01ac90983c3033101a6034808700a61c0424a87130b16163c67a8d8d01de40b41b2917681df03bc6ac83ef0b160fa42c782eb1b120b4c0c886f30aea29440db854a8323162c1f482cc81df00046a48711055e0ab46c392a91a19021e0b6854680d3014c030800107de0f8c2c583e900d2021c10180ef1a8a07540eb8067036e04740cc82bf0322341a101c00107de0f8c2c583e91a9207540eb8067036e04740cc82bf1a1a064615691f481df1ba4029806111f9021e6778cf50dce1ba4241406980c200040348cef19da33fc67a85fb1ade473c8dd406980c2000403480ef010e17ec2fc85f51a8e46ac6a640ef80021c4c2c583e91a8a075403381b706fe06648168d0701de357a043c0010b22162c2c2858f010e19946b791cf0c6a353a043c7130b160fa404381d500ce06dc1bf8199205a34340778d88810f162c1f48d6f239e179431a81d503ae019c0db811d010e026c688800926121572034c0010e2a0fbc2c883e30b160fa42c287111ac635446c680630bf607540eb883900ce06dc08e8da50332026c81882bf00824a8c27a40618002096c1278d4480a701a48808053040608b467f800119da162c1f481d503ae0dec1a98cfb0d5a03bc675819100c2136c679419180020fbc1f182c103220972101c49519e9014e88084a1040600141f18711048a08b4029858b0b1e15240d68ab080a70fa42c581d506f6075c1a98117000a08b4388873d0e22014c3568a190e7d09167fe873e840701a42c583e904060dec0ea42038406162c1f48245022e12840eb89bb01fa43b2122d13f040608b467f8cf5092a0912101c00104b6099c67640698b160fa40ea806904e60fbc1f4837b036e080a114c2d703363462105c25b0486356a0cdc5910b1616142c782d120dd06460008ced055e33e20b6c00107de0f8c15f84db08c1038e1f783e903360bac31f900c810f003c01d83ed0b1e04640568eef0135018667d800119da096c01c85f90e2a1c4430e91610972206c259904720d6038c8a1820505461a2c30786c719f900de0c8858b07d200dc52c81d6806f1c5485b8005006e021c32b827f0e22162c1f183ef0e2a0004030816d07d20bac2c7854907221cfc0e4822705560f141e5820a82db00041f783e30582163c2c5854919f6014c0b6849716f5089e11386990d263002113cbf30d2a334a105c47904160b4c384420b94e62ef49668bae839318648848bda82db00046a782af1b35021e01b8d591b1a18a432b80011a921c541f783e30e22090413f8cf5005601540308d870bfe0abc84787950d4a08a407982c922063622030c6070d0a1a0c26b82be806f162c2c7820a800b00046a980871b1e089c6cc806102da34e41b38d830c0a123c01b87d7212200146b28063104a189c29781c91b59001600280871b1e089c6cc806102da34e40008d5306ce360c302848f006e1f5c84883851a02144c2c785850a4e41ec1b6911d1a86176c65743858002354c12391271aca08b46d6436780c209041138d990002354c890863304863592105c20b03920d961bf854a80c301841138d990cae089c6cc80871b1e001413f84971a010726389862f0ddd0186030852f0392359437b903c8393089c6cc806106ca369c316852f0e2607221b2c68f043e021c6c783ef07d20bac3f04061844e36640438d8f000a0d941b38da70c4601843f687ab06da47446b2437d8d322c7a1b6c58b0b1e0df2030c82509023594030907b1a850d9e0078365044e36640438d8f000a00046a987150e26162c388858f0c5a0d9c4648b2921e617c46d585f30c16360c1b687e5104a35941bed07b045a154a1b6c039208e41ac07186c904090d9e316871504ea35943158063104a1fb43d591cc86cb089c6cc80871b1e00140008d53164609d413f8d651a0218ac031882500561fb43d5876b045242a41828cb8844f089c002822d1aca021c6c783651b4e12540008d530bf6473a1b2c0871b1e1c4c2c5858f06ca3594809822686cb089c0008d530492125437d42cd86fe075212ec6e916bd09163748b0684070df40504199823e495a043c0871b5a162c1f483ed0b1e06646c182031a86153429b916f1aca0e3c1b68c53093612746cc91951a01080e0438dad0e0241746cc4199810e)) (q (ReplayFast.packedGroup 6 0x976361855c84a310ec99988dd117219cc46c4217a04610243a4825d054a10ec99987732666094419b85e503ea17bc0fc821684a317ac2ee81f503e6094219bc5eb0bba07d40f988c104a31a1412842a588120fcc19b8769054a2384460830b12450a963b482a50b2217e4185871e854b17742f786db0ed207d40f982a511720c7637f831c854b17742f786db01460f043b482a511ba230c2d3872110763f643e788ce866f102419b801f001a054c051839107e6005432a83bf0d4217b419d868b116e17d444b85a70e420c9442087bb21ea229c841818b26e11a2e2f585dd0d0a04ec2ee85ef0db6003400d8ec70e261dfc15687808bdb17742f786db003e00340a985eb002a006c430892511c24dc4278818b0d16038448c8fdb018e17b448e46a1803e00340a985eb0bba07cc00d87150d42218447084f10d16038448c80c71c851c560f985dd0bde1b6c2fa8f168d4317742f786db03e604ec7548ea50e261dfc9a046558812177405185e50d4219440fa85fd0ca91a8646088dd1172216435088888cab10242ee85ef0db6007c006815303e6195446088dd111204ec3618ea88cab10242ee85ef0db6007c006815303ea07cc3d8831d0e2617d409d8796870f03f4174433781460e4420483f30bba17bc36d8337077e19541c385eb0bba1a147e24655923e22b438a8999126a04ec2d3832510dd0cde05185ef0bba102436d87a908120cdc32a877b0f2e21823bdc387054919560ef8888854b07d40f982a4870f077c2fa433783ea07cc48f871511aa0a960fe831c84bb408c3a4840907e617942ee833704ba09fc32a425da04610243a483f3066e10ec1c382a50f3e09743bd47a991e2077c446477b91f217742f786db0d8622e4474864b1f7509761c885eb0bca17742f786db0ef606e40db93010f52237446185a7064a1b0c39088410f7643d4468852b04ba45542c381d48ef717742f786db03ea003400f81f302a61eac3d988890bea07f43bd47b38f66237446a86a18276169c36186a109e223323d9c1fd02761ec60fa81f31d42093c75147ab83be22243d4c1fd09ab07d40f984d48f3f102446085eb0bba245c32586850f3307d40f98f0504863cca3cbc409087617ac2f285dd112a077c48f838109e2246c47d86a70d161a647e042a5a04610243a483f3066e10ec1c38391001a007c04b83bf21720a9444a81df017e247a152c5dd0bde1b6c81183f30bd607cc19d82a50f2e17d43bf813b0d163a923cbc1f31e2d0cee47c85f111c6169c19286c310dd0a962f585dd001a006c15285f506760ab43bf868b0f03038471c477f83be13c438a42a5a0460fcc2ee85ef0db607d40fb82a5055a39ec08c82e91da60cd409d88b7112e22440e3841f0fa2211a1c3c5dd001a007c2f781f300360364430885b070e1dfc1e590b910ae1b6c389813b1c760ab4754477f90c217740fa85ef03e621640fe86db0e261dee784824f1dc90e1e43085dd0bde07cc13f86db10b207f43898f16866f003400d838701b2218419b8859075a1dca19bc883139e21143ae85a710b621842f585dd0bde07cc9698685181a1dd438983368eeb3bc41568e52870f17ac2ee800d003e17bc0f983870ee64b4c04b8685181a054c7b08ef11d6a17c419d82ad112a394c0ef81192422247a3b9c7730bd617740fa81f30d0a3bc41218f208ee717ac2ee85ef1182237436d86c30d0a3d821c3c5e503ea17bc0fc81f30ed64b4c2f188c1042f0ebc1cc88891186085c89c8386866f3c3c19b84528ed717942ee864e8ed307d40f991f88e93408c204800d0036041406c85dd0bde1b6c3a48769022a1c7c73847698bd617743424749801a006c08280d90bd6177434285ef0db6045418885f91ce11c960fb81f908160fc238fc9230d86266a38ac91f0d862662389c8830d862182386c681082649a2384c4290e07103481146ff84b2090c6f746fb8282225237cc1df03ba255237bc1a3035a06bc6e44197834606b40cb8dc28d9b06b40d793668d9707744af46c983ba21a2348c1db03c2226a347c91512b64b5c4a2466582be04fa32fc30d063223da311c95b0c3b0c1447f4619864a0e4c7c34605812e4cca10bc1f503f2085a2ffc6ed0aa517ee2178910873b0e741cb839311350e7644a839d122917e647086c311f117d644a86c3116d17c6470813b1119176e46085918d8623722c2c9250d8e262a2aec6c11239154e19292e4858f1b5416345478dd227fa29dca2313a2276433889da8a270bbc0cd82e889b7118c70044d98506178c45c44b9885243ba1f6c011000e0fb2253c5610ebd120e21790da88c316ec23c84ec887f10bc07e81d087db170c11480f903a509a614b826887b70a5c82a826985d2408413482be8717170c3fa43858d3224e21bec5c321b6003c0ea42bb856a0aec1f8436d849a03ca1b3c0ad0086003a1b2c07109110d4e2e0918885bb05c40bd869a85ab185439742cd8cc202c4258400f801e0f6a14fc00f246909760079348848b003c366422d801e489a115c00f2455061600781848453003c8c34203801e485a0d2c00f053d066e007865e82d3003c8c64113801e415a085c00f1f7d042600790ba81df003c36540e3801e17c2011c00f0045021e83385df096101a608e9244806f01042374005800a00dc6aa405383661b7201bc03700a6021c6c2806919ee) (ReplayFast.packedGroup 6 0x41a541a587de069219ac5070a4d0b3e2098681101500561d481f900290b2e1cc85fa82b321a400f81e510f5005600a83a9059617b41678159121a217c18b81db117a3ff444842cfa54a082a165c1f503ee0f742058359041723fc0f2801f121100561d481f503e610542f1801509aa256c0fc85ed12be0fcc20785a7041617ac16180bb01aa251434786711076211479e8f130eba0b2c16781cd066a1f1a2f5c1f912be256c2f585dd0cd61a0c4e7883b1fb213c432e895489ab0c0c26a801b83f2007a00ac5e3059217ac2f281f5002a006c08186a70499178e20a861d059217bc4ad85e310d1187620a861d03f217b230ec4130e7d07e60fb81f9087610d2302c8c50be3079446a4415881649a433584150bda17c44e7883b1fb2181418282fd03b623647fe88b28c0b212c439424d849a3a6c1688f408be3220c182899a8bdf0c04181887e886b1c44977415983ea467c0ac43a9817e239421a88b907520bec42d838711bd10d605f88e50be202fc4728433086a187446f93470c0a0f0c1e488e103ea238c19285eb0bca17bc47686f10d4e1ba442586991e7e215416587d08c3b02fc472838703c2216a2fdc325027d17b62f585dd03ee07cc15f91f724d113560f28994887710ec20a800d0bda0f7420a800d0bca17740fa81f703e60e1c19d82bf023e13522fac8c503ba22222f6c8c511b20c0c1c388bc8bb717942ee81f503e6025c26ac64f050910ee2f285dd048210ec121c65103ea1354121825b1e71157608e919a8a6f176c37c889a887717d42ae824107ba105400685e50bba17bc3288387085a10ec37883d30bda17940fa801503f207cc12d85fd1e6e06e40db835f1dae1c8c833853724d21e642a782af11dd17d62ae824107ba105400685e50bba07d40fb81f30ca20f34215833b057e10ec2f6811f0bf910ee2f585e50d3e07cc121824f1e0e10ec1698315121917b62f585e50d3e07d40f98ee31dbe10ec35682fb12190d5e39280be801b105400641e787260c9497c40d986ae036498a810503ce44ca2f1c3190c390ea66f283130612239206dc50d01650036006801b0bc6036c1d4443b92b61a5447f40d981b210ea2f1c1f703e610ec1d48413057d10ee0fb81f3081a0afc05f44158e221c221cece79038a3b421abc5ad0b86173c39d92a503c2188a06cc105001a006c06c80db8e1a036a152c1b70a99082e105891480c349a48da8060841717b400fc5fb0416178c15286550bba003400f85ef03e6055491d42a586ae178c2fd820b08621774006801f0bde1b6c0a984150bea3f6c1ce82a5087634d4216902286af17ec105843106ae197c8c2839c8cbf178c105840f24da195621885f886af19542f185fb04160d5c2fac5dd001a007c2f786db02a63f6c15285f48cab17ec21886cb116d178e2fd820b08621774006801f0bde07740f0918510ae0c6c44885f9079e055436c85e305ea17c22fdc20b0b8210c42f285ef076e05e4378854d0b021cfc2e745f588763ada2f1c1f903e645221acd19f05d50d5e2d383f903ee07e40f9840f06b20d5c35d81370e3a21143ae8833057d09762e181d48417082c12e81dd076e22da12ec25d03ba0edc454425d883a07dc0f981dd1cce213441e89cf1fea19ac0f083b70bea215c3c68381111a0bd4448420b84160e440ee839f0762225c2f186051185082e20e820b1cce24c43e789768417213441e84310bf6082c34281e10cbe0e042188ff504ba07cc0fb89cf0cd61e3419d45fb83c217bc2f286ef086219542fd46858e7e475a32ac84d107a17ac2ee81f30caa16a42d5865f07021a0c19d811b0585197e441882f10ed195639f920c8bf7213c3e0884d107a005400f919b21ba436c0af818b0caa49a433589cf127a17ec1b9880505f60b4449288dd07923a2a32ac48308620cea2fcc73f210517c60ee888c8bdb079448f45e383c2218a2edc6f903ca22b22c8c83d21f10e1e0fa81f7085e0e1a26cc5b90e6d10ee21d86fb114d10ee09e813b12390ea61d4865f10b60c3c43f43a990d2256c18888e4873b0e7448989270752225a19dc33b11be23fc187890c86770c74472830311ed0c7617a82f912b5093616b82d31d0d02fe21480be842f0ff4147908484171ba449e406183ea07cc030820b1a9502fe00287030bba17bc10b824d0876408c204831d0db600340f9801b0bb617d405f86730e3d02fe19d81db017e220a18ec24d063a408c20484d90876085c2ee85ef0db6178c15285910a55178e2ee85ef0db600340f9801b0bb7094408f80d88b230c741e5824d036e00548ea8585823a468221dc1f703f210ec20483f088770c74126821703ee07e421d83f089b3003400f81b902a510ee21d88f70bba07d42f781f30db617e47a18f170d5e090c7dd827f11710c762f285dd063a193c0fa81f309b10c7618e855d83e607d419bc5e304820cda19dc1df13310c7610b833b0ce60c7446c433b91ba0c763b592d284a30ac41578e44849b085c128855d0146102419d824d0bba07d42f781f30db60c7445c82af1e2d09360fa81f30bf2176c1578de3049a3ba219dc5dd001a007c2f781f30ed242e436d833b0bf217d42c282af1d551616157819f1bc50cee0f98f1706763b4a2aec25108850cee15785f084a3085c0fb81f907e210ec12881f303ea178c99983378bca177432842a58b0a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x462c42687c503be22648c288aa8873157c0e543db889e11340e5918b100216e40ef81e5113a10fc18d867902be25441ed892886fb0a7408941cb86fa072c4ab843903ba22ba21cc37d0b2a11241be81cb12ae078443e84390cf20f0c48582fb11ad10e61be8439126d11261be81cb12ae112446b81e105f60c1c43e890b11e610bc21f80fd0cf20a5c0ba929688930df421c8937089221f404b8177038111261be81cb03c2255a21cc37d0396255c3748ff1109e3f8c0f0887d0872242c18d843f131a057c26a443986fa072c4ab8303132d0d5e3748ff883970df40e5844b115d072e28b837d039625c42d2856506ae26320e5c37d039615944c641cb86fa25ec28b8439130e1124214831b06ae171406e81d524e2242c0e580f50306007c34c818508d61a8c72d451786fa21f428b81db115d145e1be844b8d220df44cb86e712f615f43fe902488730df421c856f115d0d5e1be844b089a037418d80e512f6242c2df869906ad10e6214837d08722adc49044398b420df436385170ffe10e4348d20f131917d633090488a2f112422781410a2d13be21485c509de0372047c0952592023c00f45dd815a06f4925803b003d16562df897a89df080c0ea435786ae1fec277453781f203d400f443b81f245621b9c22106e510e6227844d0b7a1f2a1bec43906fa10ec2b0894088770df49b8815f0a6e169c2e185e50ac225b21bec37d08760edc49989790bea264221dc37d0872254445584b91326169c0ed843b10f114de227844d0b7a200c26a443b87020df41f6c9070b3225e21bec37d0b8210e4224844f089a10ec29b83ed128e030425d87ef0f9616fc4a443ed8a6e17041be843b03b616540608449089e11341f685bf0bb9165690788a28a6f10e429b895d0a6e01fc44045378b820df421c859512920df42e085370bcb16b439d85ce8b2b179421dc5950876173a2f2c6930b7e112c22683570ff6139221dc43908761cec2d289468877169c2d2897486fb17042d585cf09e210ec21c85e50e764614907869110ea221443284210b4e0df2348c6910bea076c452469183b622622f2c94910d6076c44e916b082e17922fac4210bc910ee278843912ba22040ed920f116910e621c843b0be910e621c843b03c221d204cc5ab01311a3e2e090fe8d1702fc00f846b0a4d19f636a90188cd348b4426443b887613c44b9843912dd189e0028592887316fc225844d0871181624384890baa001c23845ed88e20fca21dc43b0bda10ec2fac1e1110117c6694854a8bdb112c2268381121e260442586990b7e1d322ccc44f089a166221dc1e1086210ec2d28381060617b21bec44f089a0df22f6c44f089a241420e837d8b7e0df221dc8750b7e10ea2f2cfdf0ffa15f21c3c77d070d177690788a48bb7108c2664599909616fc193457d8b7e112c226869309c914de224844d130a25bc107898089ab113c22586e70a79133e34984cc8877112c226887510d6220421cd2b70d261d321f6c57d09750f6e227844b0dda14f21c3c84d1ccd0df61938fde841f19c410743678b8a31ca1abc44d089e1df219dc39f074a0e6453f43378b5a1cba18ec063091e189c88691fe85bb170c08981d4853f134499842618b321c643e2425f82ee45f40dd80f501f202fa122c1ad1bf9090e07e82ec846b08d409d8141155d08d6540813d184108ae08f9312844b0b4402d8224845309bc1ed400d801a08d2101c00d06cd07e600683ec83ef003416e41f5801a0df20f9c00d0d510616006869a801f00340074169801a0a7a0aec00d04890566006822a822700340c2410b801a08a2077c00d0405038e006815c81b300340b440bf801a044a030c00d0215013600680ee80470034071401f801a008a00dc05f222d005602684d4801b00340fa801b03e60cda006c01b003e003400a830b12b5007e00d82410bca02fc2058061003e10e41ab401f803609042f285dd0485006e00d800d003e05640fc80bf01b2176c434415981b207e405f88690a6e0e0419d401f803600340ac801f017e102c0f981f70582098426b92b8803f17942ee81f503e6007c987420ba69a097c1ae401fa266255400f8927099e226c1e48915064a257c1e4891507223e1c342894c82b305642f680be82b300341c388ff063a0052006c431001a05641c3820b05ea00520acc00d070e10c40fc833a801b0784218800d02b1007e899886912aa0edc348401b8c0a23142f8801b11720fdc00f871101b221641c388bd051e236421d90230bea10441db916b1182230c3aa88d2803f17c4302801f1189006e30288c5003617c2302c0bf054600522f6c40b0bd917c630285f111aa19a40f188588cd3046c13045f18be2231421483570b16075a130c1f703e644f405f425584c237cc77482551e19197e901883b1fb2401a32ac42f086919468f28623809214aa30ec5b30e5d011602290bc8bdf1c8c84d45eb8c020abc3d045e387821bca26ac34f02c910ae005800703150f6e01f8782866304dc0e6423588560a5c17482350e22104c19892c702150cc6209871108560a5c19883da899f076c36442bb80020aea231c49708c510561cb92cc80b3161c02c436d80aa0db21f9c5a90d7106961f381a4859b133c16643ef8cfa19a21d4d27120150576388815c86ef10ac1bb436b87fa4c121acc5bd06d5084e30382128697) (ReplayFast.packedGroup 6 0x15f61f392710211137e2e2842f03ae07540c180ee88970e8c62f417382e6007a1a0c84b14090b8632e884b15910a56038801e84470acc2a64031a30a1714018842f0fea45ac0eb81d501fe060c06c81e30b8e06848c7840b052e077c4d289ad052a0f441a582230f190a56205829703e60824111c66b057e02ec06b89ab0b2e3f443f74031a30a17141708031241e102c21481d51fa610f40af839103c6077c4d189a513420c9420f81cb8dd2430c3e2403183c60b84151932f03ca46144fc87c5109e1f0442687b90f0e16e4374886713be166c8b5841702f2090422581bd038204dc1c883c913de0ffc1929085067a07341a0836f052a180c01882230eae072a225d32f266e112c2b38a06889705e42e28c7307b30acc87f42e183c6112c997933503ca45b4072916b082e46144fc89df0dd21f141d18221109e21443e087af18be0f6417086991409112e8c285c5241e10a40ea815f0816078c21e839103be26944ce89a10dd21f1411086fa87db103415b438b839e039c39d840d042a0e2c1f68ce308962b44878831716690e2e0e780e70e7608540f18ce3060a2ffa116c69d199a0d72073c2150d4e137c0e782150b2a07841db84130e2232746258c8d01ce406434086bb18f6191c2df87c90dfe15f41cc842f052e40841c592d1182e033c11640e7993a0edc6258c85094a108426780e701ca120c5e8459583c2076c55143d78ad22e5a1c4c67f0cf6008a0e7c215039e0e245d0831119cd0e261c481cf0b2a085420583d719ce0c5c8788b3887af300c1828ce687131be40e7c2150b2a1c6435081cf0e3e109c39283cb21e20f7c1f08389045e43221c4c71f084e1c941e58ab7022e0e2404a921107ae4dc21c4c6f30d520c446358721071230fa354c6f316c61a445ac8389873237fa0e7c38903c22dc435481cf19191b263748c4a8d4f1c24381438987121c32350c7190b2a0854350840b056e1c4c8788749022a045c213840b21e2463c8528297056e1bcc2e1921126e24c4407f81b51b6a042c06b80470d9214ac3538e2e8e931c8418b87148e27165435082150c3e1c4a390c6e918d51a8635085a70e421c6414b8595042a0edc24186a91896323408a8c850f9e21343f8883d205640543359241182d15f62be8b17062e3272390c6ff04291c662ca821509be1c6439083ed173a0c2459a842721e22adc66883df187a16fc97690150f1e31a2392c72515ca0c4459b4725862e0c245cf472183c62e7417b8bfe8e3f1c7c600831116951c7e18282f7173d1c6626f8595042a0fb438c8bff214a30f4547840b056e31a43e78cd08e33102c17e8ffd16691c563748b088e271c4c57b831718011c4e18282fd166d1c365a5830116e11c26186831119391c0e5b88319173d1bfe37f8bd10632300237fc301060a327237dd261109d1be610a81e1193d1b2e2d585cb0c4d1b260d392bc8d7340145cb46a98b8610bc1db81d703aa312c07f810b191a1f3c426883d1fea405441786bb182e201c64941cf839e321225dc45b09751a9e36186c11869137e26f86a183c2085234fc84b19a1137e10a81e3193511ae23584de8d3709845e046918dd22d8a2e9c6e918b116663388673170d165610a81e1089115f618c8313166d145e4258cd28397072c2e94139839604e226fc1cb0f9913560e5874a88d7072c3a944538dd23172224c449042a112c551845315a611ac1888a6088d70a5c205842724224dc4080918f06f200141f844538896085453a830515a5113e213840b052e44bc8c7444d827604f461a444b83b60852224c3ed042a076c56843ed83c608521c4c30d26510d5e194806e868b43b411b80732341085610a834514120e244f983571462170c1db89fd083a1ba41f6884f0f822014181815f03da279a1c4c3890e220d14504821506ae170c1db89fd083a0e7c3748a3107da213c3e0830f060627544f39259085e0c8c90f438994660d5c10a85a7076e27f41c489f30eda289221cc42f090607541ebc16f01dd0e261a28a0906ae08541db89fd0de60e7c374834514120d5c518873f1ede0f2418a89be86af0d1450481dd13610d1610a84b914660d141ab866713e50d5e10a901510761ef49b883b702be27f42108356868b28cc20385a713620e244ea83d713e604ec1d790150d86210442287bb0eba114c1a243d793aa10a47e98448871326c4214840b146210f41c8838913e604ec80a8daf10760f5c7ec83ed9fbe28921c4c2150852102c2e1927126e210f41bc8a311fa60e240029258871326fc17f89e6842b28bc1f6821513ce28bc21385b903be26c455b89f307fe10e44ea844b1466098480a86c313fa20ec42082b702ee0f047ec87bb07be43641c489bf0dca07f41d690370e69112e21c89d503be26c42068ffd089328c418589be8873289421381df13622adc4f985b9052e102c26f918f1ffa27f41c88421064a1f143748261109e214451987c10eb64b7c1b78a31143a087c3498b2d01ca048a10aca2f042a0fb60f28a08842b28bc2dc81df136210a455b89f314620be44ea840b056e3ff44fe8395137d049610a81250ca10f6e30a846c8397072c2cd844f089a07940f1843910d6462c1ed83ed109a240421687c50b3224ba21cc42907db072c0f1859b089e11348c58439089221348b587c510f224cc33c83ec889310e40e5844f089a)) (q (ReplayFast.packedGroup 6 0xc0c53840c3801a0b4406189a7154e2a7c31e86930b7e29b424180e512722cb4210875b151a21448c2857701cd030e168800d018604140f4879121220e045368aa70d2a108c54f84a5109624e42df885101ca03ac3ad882d09ca12ec297845f09021fea25dcaa305762a6a22fd0db21ba466c1f3818703061f2a168c00d05a2117c18184bb085e1c7a25dc41d09d61a4c25d44eba1b6039449c84ba85a300341c084f714f22b242528699109616fc42788510f821d6c34b8ad3230a2a64374839f09d60394168923d23351a5e15d8ab489ef030c00683810d2e1eec1818a7314d6214c27b92b70dd20394427831521b6466c3e08a3d07ce057c0c38183100a01848078a688f7710741818a731fbe1a4c428875b0576216a34bc381085a436c072830309ef29cc20e888a87f71aec3e440c3801a030c55383fb08bf07844da43fb87020fec53c40c388be030c54e84bf83c226aa061c45f10c6295c4d38675018612fc17b8a6c897f120c54f80e5094a16fc34985a51cd612fa25dc1e11359117e22f838107f629b222fc381061e0fec52844358b3a129425d43fb87f61ffc55343fb86060be452b433d826e20ca15dc5bb094a117a05dc5c50fd5003627b83fb086a102c56b8abf0d2e109c14b918f0722169456384a5001a2b643388407148e210442187bb0fe640ac05d81c513c20d2c15f8a8903f60cf415d400d95ae16fc349886510a21d6c27580e5001a048a34bc3fb157e2b1c2528ad714ee2b1c2df84230d2e1cdc266885101ca1d6c27280dd15a211e455948698dd20e644338325127510d656b8a63086a0c444d94435886a2b5c55f8a630cea16940638ac720561fbc7ec88658d2615dc18d8ad0886b298c56b82f914ed0fee432886910d60a5c5528ad7157e10bc07e843f05d22b1c039841d1fbe213441e83fb04d204c421a486b954a2b5c1818a7683e704c40f94869954a2b5c1878a62857b0af4142485990b2121a1c3c4fd070d219e1ff908490cb4c2c4d94863861e0c644cf486188261cbc95892bc86930d2495e485f882619fc304872e90b30d9442c485d8632290226dc46509b5216e54d830314dd216631b910105d9215e42b871f94da1c7c4d0485786060c144d347af8d2a1eba3dacac526e206247f58a928c8b484453980e50b7e3cea2edc4a50bb514e629c83eb0f69120632286470901214e568838114e90fee56b8ad907f62a92423c29d003d1f563ea91d2867f0b0419f872e86fb3314670419b86fa4852091c0fd0852102c14b918f2196048c41b90332062066c13691fa907f074c8fe8120906f03f494e843e8d53077c41b86a90636078c4d54269a0aa0184209903304d120de0ef88370b8a1aa421781d701ca461441f84a503c6269442389b4907f077c41b883e908f1084267483f83c626b241cc675194920de2e282710d5120ae5ca8671172520a607b80fb003d0cf6191833c8d531aa40ef857115550dce80a86e9150610247e9843d148a0e441b946a990521aa4415918501ba03940ef8a6b14e620d6210888a9057077c53c482983be1aa406e80e5070a15c455648278e7a1f4a40fc1df03c6268240ec1e31345206e0e684591dc12066049828487430e841b9481588464c5a36bc6d70a5520462b9856914bd203e9ab8120901b19c433a8b688fb715cc2b88569155d1e3e025878e870b108c1c241cb8842072a3eac7db020a1f522ffc40f1fb90b7621682dc82c310840b040598b1e01621a5d18f052e109c205834a82c305842ff480b8172007a404c1df1535200e33892f490030a6414d84b08c470344161906d0c451ffe17a8a648ff719ac35847eb81b207523f4c03d02411aa60f286a88fcb42243f0d05f16591f2e03082c48d5346140ef85b90d52171c54e8a6d151a2a7c34c87c5094a13344288aa101ca1d6c28185c509ca074c23b87cb0a92441c3a2824c8fbb28a434a89e28fb71f6c5ea831116891f6e18282f716e91f6634a8c908fab0c648bc830d169d1f4697087a08f9b18c42a447cba09a4332133d06d24160b0212cc26704b23c323e3c109057d1ed6307835e8f67102c86382be8f630f2c1444045852e102c02247278e4e19ec059434b86960afa3d7c69314e50b9628182e48f5715cc52447a98c0e4b0a3d0c429241e46141e8843c8f3f176449f478d8a061e343c1809a8f3318ec8a04797853202e23c7d13b22ea1cba3a5c7230e951e36020803d0a4d1e0e033806b18e51e06103822c8ed744043c04683858a1dac3414781a28a1dfe1448d37050101164f0804505811dee2bf858909b90a862ea82a08ee70a5c93c809d007e214a29cc53905851db682690cf0a9d1dae1628613057d1da682092aa858f16c416345978dae165a3abc5030a9201d487f45f586320c041898afa8b6f18c42a744e78b6e129427340e38bea038a3aac831058517c60bc85c50be243aa32ac2970ca91d4e020913a8e9b010402581bc84a741b430582528e970b14161804902111d2630b82848e3f0c0418c8a788e2702d4258433b8e260cea386d24709610cee19d870c8e332edc1cc8ba88e270cec1d983ab14f91c3654683af18151c268738c1d0d823052381d22f057d0e961d28b048253160409446ff8ad215cc4d746f9883a1aa6211935a8d4f042405c46a1942a0594292459788d24d922cac0190a1602ca0b9c17d02e5) (ReplayFast.packedGroup 6 0x1a6433443ad87923dba1d3c09725210d661fe828f06b103869ab80e1017e493209ac32f028e04d21bbc56b18f90dce18382f515f108f61b98377194208f41e883c7214a30141d68c6f074e2cec1d186e9241e335435186f321f90f461bb8ba315ae0e9c1e88c050636159467143d185e62cea1d6c37306ee32841dc823c874f08f41bb837324ba328211ec37718822e8c1b98ca1047a0e9c59d83ad07a231bc1928415180a483c21f866519c5105619286e9082a112a1e8c37706e632841f6823c874f0dcc1bb8ca109ee08f61bb8ba318820dcc650840d15ae0ebc1d38b3b047a31bc1e886e9064a42cc6028c5f082b20543df423d86ee0e9c97e83731942103408284152166461407e843f19c61edc1bd837f0aee1b9c7738f0b047a3a0220ac377074e2cec5d182f318090e9e1bb8c4115ae2e8c1fe8373194210347f38c6f074e30141478cd50b7e42121d3c4150636338a1bbc3a7081a0ddc2da90a521660adc1c8871f16b62d9419286e908422e44409884f0f821dba38fc30b0e3d1ede37191e102411c7e1d385b5081a42cc1c88377056e43c48528b0b0f6e213c3e0871e8f6f1e249078b348e3f2c2c21086e90e3e1dbe1b8873582be10fa2dac5b50e6a16d417c931b15f11cd65a682ff15cd1c7e5818325161516d61bb83a709ef10347fe4377874e0ddc2148fd309ee0c6c2da830b0f92298a2daca4d0aca2cd22bbc9fb20f6090a27bc3a706ee10a47e9931b0aee2b9a1bbc3a70e3e1034859839104e20c6c21f85b502be0ddc93984f708421cd442a87c306e20c9461e856118450dde38f82710b0e10fc07e83a7081a42cc27985b30e2210ec1bb8181053a061400f8121007a01042938acc8e3f0e9c38f8a6316b62d34214869708461f2c5b28325072e4b745ce85c503aa057c37490c08e3f1c7c3b782f917651dbe3b782f90aea2f823b7ca77152e2b1c14787ba8e3f0e9c2068fe7061615de17c8af8874f0dcc5b9871f031a030c2d983a70aee03f43db876f06162c621d3c71f031a030c1b98c19074e15da3f5c0971fed1c7e1b98aa50e3e30642bb831b1936156c93e8c948e3f0dcc3f58c4d154a0e5c192871f06e61fac6268b7317a6205442692be8fd70dcc8c28c9b0ac231f22bbc3730aee2f4a3e5d1850f9315945ce43a781fa0c6c138843f0cf2326c2da815f02ea05bc6268c8f0dda061419284210d261ce423a884f074e40fa3ddc5bf10cd1c7e18d8c8f19361a4c96e46978d2a4b3a1b9c71f06e633245d1869701fa077421f8ad702ea05bc0c28475060e2cea34bc3730d2e30121b9c71f061e2e243e487bb01fa10fc0ba816f030a0dca3e4c30f0d2e2d323ddc1dd14c51ede208927a8f6b439483984dc8f2305141ad476f89ae11d238fc43109660774061469786060bd45d14669a5420aee3fe82ba8c8b17c48b6433f8f720cfc3a845a38f6e079a19fc28d067d13de62a856118d10d6634c8358897f03d404b8145037509a604b83c304bd030e0618c8719920034134848106062fb2134ccc9061e2e22061c00d018609a46508ca3080e422441d8fd925024c645e985350cf2326c3c48c4c84d3030c0068269097e33a42d185350cf212046718c6f199619a43c444bf897e120614b8480897f12fc2d1880310763f6495b830f172112fe1878ba484d300341348c0509ee0bec59d433d886e3da2134c0c304d2168c401883b1fb24adc1818bf484d30c0c60340c3801a12fc061833d04d2176a310c0cb00c205cc04581c08bb72c645e982ff19410cf658c8ca106162dca061c4bf001a0cf413484bf001a32845e984230d2a1a8c64780c3189a1d1437489391f9a03948b686f28187025c64785bf094a0f0c8c2825f1936030c64a433d99422dcc33a85db17a60cf42d285350cf2326c6478c4d0d2640ac3b792a08bb732842bbc2f916e512fe00684bf0bb613f4134857689fb2cec17d8c04864f13f419392a08bb715dc13483428aef15dc59d8307174515de18a830f15cd12fe00684bf04d2003425f85770e8a14d421f867919c61bcc939815f18de0e7c7b7813f07920c946204577801a12fc3a28535087e19e437992d902be49cc7f8884f061e10dc3e08b651ede20141e48b5a897f12fc27bcc050d46335434c85bf083a1d14425884f086e1f047b483c3079231bc4348c4089d7039444544bf883a1d1418186a317ea1a4c49c80e522fa45b45e186f3102d12ee0308120890310fc33c842f01fa05bc0ba883700c211d222ac08b003d09a621f842f01fa05bc0ba8268867f104c19f41e78282079a1b9c3150242025c5734145828a052c00f41e78d8e079a1a1c31506062be219ec0c716e5003600684f483d30e6471340c38b3a1b9c1a1400d8186003403f8373018600341c084b90f5e07a45388ab91586108c2df873705f2213452d8787107a0cf20f4c3812422039425c852f03d2120420385bf211229cc41d8fd90f690cf64e7866b1fea1aec20385a70d82411455d8a831fb60cf422a437381860034214921126e20e0425c80e502be0dcc5608ad3159229e434c884b0ffa1a5a1b9c4bb0f5e120455e8a71158615dc2d3884d109e20f43e0904506e62a0c1dc8a90890307a42038480897716f42df8ac48903422498c883b0ff21912168cf8f09363eda0f4c7af1596176c53d40eb8c42399a061c00d01862a7425f8ac10702))) (q (q (ReplayFast.packedGroup 6 0x4d411f801f017e024497340e380de09b400e80e3072a157c1b585b902550e562b88be481c70f5c037826d003a171c35181e50abe16e421180e3241e10341138ffd09b221343df8815072a2b92071c74501c61bcc3a287b481c71c442d780e287af01bc13685c703ca157c1eb920f081a30045a58ffd06162bda1ebc7110b5e2f443a280e38b8a45ac0bc85030a9643ac83883dd0c76038a1b5c5030c8909b6138843f019a09b2197c84b0b222132153c7dd0d321a4c4f5406f80de0a9c0f181e5065d0a9e153806f80de15cc2b481e50abe0dac9078b9707ae2fe417c8cd887af483c61a84db087e03f433c815f02de318409083250572070c1c881ca86d7320c649916d0a6a03945e7838519150d66827883a868345f48c280e5190a2f441c28c8c80df07940f1806f054e0cbe3ec8a06854f07940f185730aaa08548c2920f0a6a27e44e689ef13be2054426834080df0a9c3cd806e825731b410b8ba080df16e42b386a908520cbc03786a9003a483c1ac8fc3109a20f409586b919b504ae354801d07ae0dac0958c6687af483c1eb432f8ace1aa400e920f08521cdc037d17d078205dc3f581c100de024419785368e6f16e42118555044e1cdc426883d0f2631b440a8ba08f37483c2b386a9003a0fb42b4835905f20f5a1accb99199e31941ac8cd88edf1a4c80292f31075159e354920f0ad2157c5fc42a78d52079415391850ace1ff417c8c9d0aaa325a2b3cbcf0aaa2f42153c5b9003a0a9c3b7916b082e1eac39b884d0f3620cc2b38b6a8edf0a9c3b7884d103a1e6a419c81505f2313a3cdcb6f102a31223b7c5b90ede3f0c28b42a787fe2edc5a28bcf179a2f5437c8325102621343c38751054e1e6a40ec56726a91aa626d843f01fa05d40b78185024115ce3548573103a4cba2b9c333103a0074354831b03ca15cc2af8aa2903f31fc63b8813188d09b60ba816f0b0e09b240ec6a903ca0ccc00e842f22d61eea408c5c709e51bee37d87888d530ccc408801d0d52205e18d91828d7f0c2c52546a990221aa40f191ae8d530ccc408801d09be1afc35448118666429400e480981ca20d22cccb9f0b322e823fecb6f0aaa2dc21ebc55f07ad194603692a689b710fc0ba816f0cf203f42178091012e1ff2232c0fd0242118e0c284f2853b0d3c32840f7861e0c2c4dc40cd853a03dc25680cd017108c6046823100f10dd626d846508c60dd2403d06522c5200e1868ae884b3096493a425b8d5e096c57447ff85da0ba431681a48ffb211c94b47fba2de1fec176469da3fa1a723fdc2e9206640c431b81a48dff0a5c20791be8d7f11540f186fe88ab140c957432b81221152101c20303810c86048801e81bb128c195401d83ca037400e83211752483c2af8bb08643199c2b88bc8803b03740f287fd0ffe007435486be803b1fec20484290b8e0c842148fd30b8e00740ef8a79147a0c2c52847ff83be29a23fec0dd103d1fee0ef8a6c8dc720c491744458bc24b0206ec7fd088a483c06e86e30c3e1fec2af82ff16011fee2af8c3e8fd32d7461684c318891b8e90787e905f21b8a3f4c5711849111606e84450d521fea3e4c55f150d111621187fd01ba1f243ff840b085210f43e985c701aa1fa434c873d21a61c4480c9363088a048407284cd23061f6c400c4a30b8a41c23ffc7ff05f215cc52947ff83be2a2a3fec0dd03ca15c460847fb8abe077c54347e983be2a123e4c1e30f9203740f289ef0fb3483c3e5c55f04291f2606e87808f870c1417b8b5c8f6f4a549b6478183be2072291c731029e103c1e4878081bb079406e85230cce1eda3dfcc6b05fe2c223ddc55f26891ede2e38745097e1a8c1fe86f30f6b1b247e687ab8d321f62364c6e70d911dbe32e8789189d148e06e86670faa00c429140dd8e3e07943b781df01ba171c3a28731154103762148fd301ba1aa48de82ff2679037621485c7003a10a47e980dd10220bcc3d540dd8daa1a2c403853701ba4c7c17c91bc803b4064340801d26c51dbe0f2876f0ae220223b7c4290812171c190471f83c626a2371c55f16b11afe2b9855f14e91a2e8d681490266455225fc42d065245f41de817700de10ec25f45b38dce1c821fec3fd02960ff40bc80910379148e2af80e680871b7402187e8877f2a5c3768ad085370c9420f92f1239109b62d7868a83ef07dc09a8184847f1b8c3da423d87be46920d8c04b08e100569718f6c801f08f420984f30d0240640d89363059e0f9c007834f0879003e11e84f303620b3c14c829b07ce104c06a8681204216cc3519363203200540c691eb088a048407c800f24c6013411f8a152492149a11fc3bf25a209ec136816909121afa007c1570092148c0078b790b1207520d8c23d047e13ca0d4c1a9036237422edc0d1243913f62ed8343868613f2334c42b0db916d600381528aef06b46e840b78b261c9c05b41719002164a061c17b02e2018200ac23d018613cc06a868120320b3c16183e7002a15dc00ec34f020d005611e82cf07ce1a0406a82c32032185c20982b723d640442228015063e0484924865701d2483c93986f306ca414c70f8465003915de11e80c309e60b3c146841301aa1a048108ac715ae29dc54483ff0b7e421454b8fe705fe293227bc2811f8e0a2a225c073038110562d88860818708f411f80c287fb45b40b5853687a3) (ReplayFast.packedGroup 6 0x1fcc3ae84c11042073200ac01d00fa0054014800f187a339480a883b0f7a0bd45ff8679087e31a40e592f68053005403e83b70702159c1d581f90d46089c244830f09b1005600e80a9001e01f41fb82a3020a1d040ef83ab002a0b2433c843f01fa09c426d81cb0de605bc0ba8e9d0242161c2bf8e331ede06140288307036a3b542b085590052020c3b0877901da02940e380e125c609841018c62802b00741d5800f05b209a400a83c306e50b6600e841b05ea4b146034269803a09a41b941df803a003c621841d0cbe03ac61b8c2b04da0bd419740a9876e1bcc0ef8381076e07e408284f1091202a20efc07d03be0e0429841df87020bd45da407d87a2077c16c801d07ea01f467283810606300a03ec01d07ea0eac39f901510763f6418192b719a20edc1c091d700f90fd600e83ab07ea10743738e6706062134427883d0eb2157c2b48ba50902301a2b4c5590e7e0e048eb8bfc8abf1b0c38d86af0e1d0b6600e81df05b22d6c2408303065d0b661e881df05b20e042af42d98e7e10742de856909e2475c16c4569883a399c426883d0cbe291c27891d71851077e1e881df0a4a00742b48ce5173a405441d8fd909021a7c5ff4569803a10742de8e670ab2213c3e092c519be2e942408c0705f621a459e826918e1149600e8c4083bf0f440ef873f188a30fc32f91d71871077e1e881df083a2e9c9628b9e80fb2fe4601807d1781077e39f83b70902475c37981df0d1a1b9c7e785590d8633821e8c3d10a4a15a4240855f0a6315842984569987e15846124567987e157e1818bb08a630c0c5d541df87ea31ac6008cd903be168a292c01d0902003c2d686a303f2122427883b70de604141d580a9044e1364292853106062fca298c647075610741fa8fdf109a214441683030d622f043358325067d14961818bde89b31bcc3908cb91f523d9c24b83cd089f025c71540a987561a8c20e83f50dce16f4733884f10a21f043ad844f06060c542b08bb917b207245ed8325210a4c8c5968fa90152194a227ce67109e1f042de856117c621a462b43d187a20074278800e87a300740078381076e113c1e883030ac22d1a1e8cb9317162dfc5b383d1169d113e5cf83031695112621c8f6b1eba1c147dc44398d761bf47b5870b1ebd0dde00e83771929005600e868d00290fae00e930c8643007491942db93ee0c3c4e442d9986630bc88f8c3a859f170c21c4261803a156466f4203a4de1c720f2c789176d078e66286730ce22e120efc39905b5072e00e927280bf19cc3388b6c809b00749858a0a8063323c00ec1e5003a072c0188816803b157c0e5803103be007416c805f230a149200ec03103be00740268a6d040613620e5c031009a077c0f1855f089246142b989a504c21e02026c0310e3e077c0268573087e0c6c2af815f059e2b54569844f0396048c206853114c21b1435f404d80621c7c0ef855f009a0b648c28321081a2b5216cc05f03be0fac16c8a9887d7077c1f582d983be157c00e87c5039621340af82d914ea205453043eb94d60be452a43218abe46147f38a7515a60b8617f8a4a80bf0c8440885c701aa102c3e990d3058a0a648c1840b0f424b440b4404d83be00c42af83211022171c5548a6d0e8a0b3c21182e1088e461442683eb151900c60f1804d00be00c43e5455580e201d48d045298f5614a2091c43f04e2162c091444f809a1f22091c44f024514c6026855f06362a52294cbd50d262f32292cad314c20be453a44e78d024b42186c863136a0c3453242d988520b6226cc1df217d132e244811100e2074225fc5310ef912ee8cb848907df01c409043eb94da29fc98b8a5687af15ec272434588464b12167c1e51545051600c81448407080c80a428d82f206f211fc4eb22d9013602f84810b72017c1f5935f081615c42cd85c7047e483c3e98ffd07ae1a8c379873d068a195c07c84890c82204406a90d30c3a0b3c1f782c3051a013441888670ace2de46288c530846128c1c3447f8dce1c52232c5b10a521e3c29243eb83ca1eec1b5932087af102c214843d234205d40b781b709750e5621b8f50828b0f240a285fe8727190c35843858dda1bea14ec21105390d261f5834884bf167c7c44231885a097a092d33b024903ee07d823086df1f6c566435781a21bfa1a0c679097d0cbe00e8bb286430ccc00e42918e221c9a116c4130459097e1de8356847f120400e4217a072153a101d0290cb907de23f91e1038507be10181c282ff19dc41c413982fe3fda09ad0e302b501be268804e80bf01bc02f84290abe483c1c5904b039d01be037805f0abe0dac073412b8a0617140bc854b21fe18ec3889071095601349b285f109964a241ee861c81c70c941c9813e80bf038c037836b0b8e017c2af81e5025604e409a834082732d8c5e082f918d504d68be843b02ee0f0407a81350642097a02fc0e300de0dac2af859b0b7210840f281f7003a0c9411f821707321ba43e2886703962134427885102be1e1c3e0875b23420dbc072805f02722d2c1c28b8e827307bc1ff80c705220a3c0e6813917e61fb42b8882509cd085e5c3821717d508fe5b8821717a107de2e3812a83970e6419281ca825710fc0b7817509b61192071c06f0ae609b400e812b01c60dac2af869b04c20cbc62e412b8b5e1b448be843b02ee09a42c480f503ee)) (q (ReplayFast.packedGroup 6 0xbfc761813b1601091e0cf81ab1d863d6c025804906f63dfc7838f350926091c5914025886a0e043518657242203d407c93710852020c3798025085607d404f8695064e113c7618e1d033e0b82227c6470c922c8a193c6570dce08dc7158ecf0c8e19240cf8a42846f1b9c7da4025886a484407c8381046e10a426586a301ea03949b88083020a05bc085832b004a13c437986570d2a108c22782ff11162cac2b08326889f113c79f8fa91f6a38ac31586470c92425a227c6e708a510d68c29211241e020c278800d01ca0bfc2ba8327963a2c1c41a8b1e8577108c445884b109a20f417c8b85105e2e3211fd3310ea908ee27885630019020e062823b000a020c0f8c5a9242203d407c85c3230a140c27885930962021c2f385df0de20d4a041c4f1018a12e490880e501060e0400681f1047e15945f9423f8aca2fac1138a47094a16fc74c41f197ee2f9460186e703e22fba11dc4350702031490880e5047e13c4041800d05760c9c11d86930b7e11ac8c2844f177511ae5f5844f8fc220ba21ac381018a484407284f10106003415d8327177e08ec8c28bf8864f15bc41a8be88577020c278800d070215bc5f8423f818a12e490880e507022fdc11d8c03230a2f1c41a84f117dd08ee2ac80c5097216f490880e507022fc45fe84070d2613c43f28be883e31a4c15d9024818b020c05e8381018a15d45e440c58106077405ec4f10019020e27880bd070203145f5920f22da020c5e540c5870203142ab8bd8817b03141db8381017a2ef425281f1076e15645e041f1a41e45b437c80e5099d02f61c080c5017a15ac5ed40bd884202f40f884eb242102f625285bf0d261084062859d111603948b68327018a0e0405e8bde83e31a4c21080c5070207c411f8bd083e312942df859d064d03161c080c503e22fc41c080c503e20edc5df84210ac22fe48b684f101ca222c5f441f183f20edc1c0836b09121bcc0f88561178107c635181e70ac22fca0f3c6470dd21a4c7d48fb5092e113c32b40c583f20edc1c08bb917ba1084374836b09e21bcc5ef8bd90d4612240e48bdb1f5216f473385a5094a12fc42640bd87f2116c25285a504761fbc21a8f63018a02f4336866f1fbe1a4c2df884d10a21df40f8875b09fe1404272847b08fa11aa041c0e50702170c20e8083256e1a4c42688510f721d6c30c8bef0e2216b45ec8461099a2fac25191850b262eec28181dd17d200341fe81e71759186604192b710a21d6c34980e5070218645f5846117b118668c2838117760774006836b07fa2fa430c8bac8e5b1b0c3608b568897497c225912283c7078c5cd43318b4e1e24101884d0d761e1c198835c8dff169c3b446998baa4a7a29dc53b21261ed435c86750f7d180e18282f70cb90f463f583d1230a149637f85610d7d107e21b804c802f0ca400b9185240e493c11987d905ea445466086b887a306341d983d10e5a1eea1e8c18d0fd61fa41c883b3075e1c14194800f04c24614018877507a220ec7fa89cf0d76330434d86730e3d0f463738fd9204a1c7a1dfc00f0e8d0cbe0f085f085371de42ac879a8443169c0f442058ae208843d0419180c2007c161829f009d015e24b802b048e064430187e300ae1d8c3b0906b0d4a0814149829b222501160228a8b0a4a0cbc4fb81dd077d0cbe02281db1515011619789f707a2011461c920f0ab230fa022c525008a475a197c32f183614941db8c0f07022ed420f801522da039461884f10d3224e461643bf80fe306a00ec01d077d205e00e92668d2f007434b4343803a0d0a27ec01d09f90dce00e8372801f0074007400d803a00322a3c01d0a8d03a600e80e89023007497e47fd803a4b8a3f6c01d19951fae00e92388fd3007491b47dd803a298a3edc01d13fd1f6600e89e88f9700745a647c9803a29da3e2c01d180d1efe00e8a348f7b007467447bb803a282a3dac01d143d1eae00e8c548f430074626479b803a32c23c0c01d14551de600e8cb68eeb007464d475d803a338a39bc01d19451c9e00e8c868e43007463e471f803a328238dc01d16b51c5600e89f48e0b007460c46ff803a2b4237dc01d15ad1b1600e8ad88d7f007455946b9803a275a354c01d16c91a7e00e8ba48d3700745b9465d803a2e8a329c01d1669190600e8b028c7b007457c45ff803a2b9a2fcc01d161517c600e8b188b8f007459e45b9803a2cea2d8c01d138116be00e8b248b47007466a459f803a2cc22cdc01d144d164600e89b28af7007451b4573803a30122b8c01d17a515a600e8cc88acf007466e455f803a31ba298c01d158d136600e8cbc8987007465d44c1803a32aa20dc01d142d0fde00e8c2287eb00745f043ab803a2df2022c3ab13ee011490783d183c2306a022c01d18820edc607838b07a2306c9088789109a20f400e8c410e7631144e7866b13ee30c42538c2d0fd218f40228bb487a307844fb43ab803a31041b5807f002a306a197c01d00fe310216cc79f207109a600e81dd0019098664082610ac2327a130cc8104c215ac64c4261803a17e465141df85fe0bec50641c787ba47a2076c01d260d02a63ba82af056238f2052c01d002a326c00e80a9189a003c60c8421014902a600e800f183219e45e98423014b00749628ca281070e045f3407d822212248cb931d037900a62d380c7098619dc2528843108a) (ReplayFast.packedGroup 6 0x110a013c00f0e7a1a8c34b801d0076003c08c87d30146009c7d580431f6e0aac02e8fc1014e09ec78a82af0e361f2c34f8fe503d21aa2053c1830309017634c914c8087124435784991f1e3f048d58e2c804f155483390690d323edc3578fc0803b003c08c8743003a1a5c351812309e613f4013866b09a2010c4e78843105a0e4c16840438e6e0c0c3e24027801e1d0c0748fc126c61abc7db827b07a23da200ec00f0e860b2421780fd035240c4819801d052e0ba4289910109e60a8c0748119020a12cc06a9363045241f40cd8e971f3a39bc710805d014e009c0d280c8803b00ec0d480e909e6033400781592062410c07e874304e210fc18d8043003a10ec08980d302421dec0499200803b1d9c0ec867300063b2c187801d02761c120d4c0e90232090c27991010cc6003c3a181c91f5605643a181d90ce606a20ecc69b03ba1f720d4c9cf1f82210c268882d1f1e1244358403b81d200ec34b81a903931a4c0e441a9885e003c0d4403b801e114401d41a98e7a076201dc0e9007606a409141598e6e07743624123824605620d4c4fd040e06a20e4c03103ba14c20d4c00f024605640d48737006215c42d38407109616fc98c884d0e4e20f46cf936283530c0c0ee87c882b31f2c181869a82470be418785708077003c3a180e90232048c07e82ed22023eac21786d305de10fc18d86510076048471684f309a6124c7c7403b845200ec11782730d3900ee04f815900760e720d2d1b90ee1066e3578fa50d5e12647144123a06640c407e842f000a048c14b90012006144c9028836824710fc13885890afe40c400780e90232410c09180670336027c020803b09ba13ca0cdc43f04e2151418d9033206203f4217800f000a1d0c04981a903360ba41b482730dea1fac0e58f6e83370f840d2819b0c6a072c7d684951f7906a613b87fe824710fc138854501fa003c3a18119024213cc269936e82173e7c3578f9681d30464091800f01d2483c29a817922da19143a186970d4603e407a850b0656007c716874d093a3e3a074c1230216003c39e80e8832303f42318474830b1f2c185863c83070bfc17c85fe81d31ddc98080a30bc603a40c1410b82460294091800f0e8604641a08191035207240e18ff3038204b40a581750222042c29b818526de464c8ba86e28393136c04b84fc8353048c2794191879203a437981838396195c7de4161874e070a091c1a9024504c67ba84971c0d048e01281ab07021a8c01283b703f2122408c81230ac23232091c5610de6079c62541198246020c1818123004a020c2118119085a436c63b80e5046a072208cc1230106009434a81f1188e04c454d8c770b7e046463d92230ab64a8463c884d109e1f040b08c1109e2048c0128c770106170c63a84a50b4a0be43be8b6b09f6064495882910e6104660c381830246009463b8c4702be020c11a8c75047608dc030811884773fac62342378b7e048c04186950846009442788510f821d6c59680e521b60f9c17c86e905fe2dac2a98b0f201e3042098c123004a07c40bc80830d2a0e0435181110de613c4098423589e2048a0f8c1230b86074c07281d5082e0094041830318ee222c73a41c9911631d20d5d185070207e48b6817907fa191407a876d0a16007c195828d038201241e6881914b20b642a7412383560fd40e483ab09021afc09181dd0e4107260d583f5001e13640e487ab0bd21de43b784c08393003c26c84c106b240120d5c00f09b206ac260884b109a20f48028827075506ae1818720832313c404180250352212c426883d032106a61818082832332045238c74826331ec40f8c7718ea16ec373884d0b4a129425f8fa882330be45b54025810610a425c80251fa604643238131241e187c11d41318702046432381ab085200947e984b926e206a433481310d1a1a8c0e486bd032104c69b8921101f206ac0d4818b026204643238429004a3f4c07a84b90106170c2d4800504760ea420584f10e1906a61c086a30232191c21480251fa612e404181f10d7a1a340ab8695032308d47664119885200947e9921101ea03e49b88119241e060c0b4809303e2055c0d48209032106a608c920f085200947e981f102ae484407a816901260e04351808308461a540d580e5097208dc372873309e2213c00682bb0eb206a438782f90e5a2e520f8c00503e108de34a8157046e1ba417c8a550ade2d8211bc68d1c563b3c7e482f9033e1cb453341198106108c34a81ab085200947e9921101ca12e408c824704761ccc427885105f21f043ad823708c216fc5b1886916b104661c086a308523f4c90880f501f24dc4205861f087a19a41bc924705ba046413f8e69038a3b0a16ec669000a0e0435185c309e200342588565075216a42268576848f1b9c17c8690835700947f3840b230a10a47e984b9010606ac11dc42305f22dec5c092c516a506ae04184b9085200947e985c30da23f9c20591852422039421181ab05f208de5c78b95258a2d520d5c4230476222c17c84f1170d009690880f5097210a49b880830702170c21a84cb004a1b4416e8247046e1a540d542378c8e19245948423258a0ee457f41ab8702020c9b89211086a10a426580250b861b4407a82dd048e1a8c32b811d1c3a02f40d58f5b06fe08da123c6a30cae089c2278f9705c2091c70e852d0772)))) (q (q (q (ReplayFast.packedGroup 6 0x1eac0b7c5c3013213d2076c0ed02034c2c00b40ed801e209a047cdc1038d005e09287bb01da05bc0ba86b903421b44219858b011e1c5480180170461023e3dd9185042a4b142ac857b0f02104c04787d906060172047c17722fa10b407f8101017e06ec047877282eb04943dd830f014d05be07681250f76107c2a381a1014e0c0c3a287d91ede14d437940ed824a03b40b785b081db05d43ed81250f76151c0768ff10342213442783c9107a1f0438a9015100a15ec0538303061e057c3ec86b90e8a10bc22381d10b3620243da4175824a05d41e181a082eb16c4092816f8f7604de18a805c824b049410a920f0b2215d420d41258ac2106a083c2ab008903e636a932c81db16fc2cd40c98b8a03e492a40a78192029c868805c814f041c2af80c90df603b41cb8325014e04ec6d740ed81921bec16f804501da0174007845081db4344064c0c926160172064c1070abe03240228325032215cc064816f00890326064813701da0f241e3824309f9032635185350d4604dc00780ed0eba05d41e483c70b721d1c06482710902136c4fd85870afe049412a41758eba1a8c07682210e3e0f2c24081070abe01142ac8567014e1b0c20083250d46003c0768391102205d437f4221886200520c8c0ed0722041c2af85350eba1cd409f4137843e03b41c881070abe06443ae81370e6a0e1209bc19101da15cc09b871f05f616e41e480a48323003c29a81370e8615cc07681070abe1ba40b78045079245cc76488171f9905be05381070442157a09bc00f01da041c1e383cb0e7a16e491082390eca0962076c13700ba1934076413782de029c00782db0eba041c2af8789109a20f409b8573214a463c0228793139e159c0bac26d0fd904de0b781370cba10a48134137820e157c16d875d0f12213441e878702de029c210828f080a169c4e78ff50ea2205435d8323008a10241ad8137056207320b7c16f001e1d0c38f86a3102e0cf20b7c00f05b61d74083855f0e3e1d0c21f85a302ea05bc08881e7032211e42dc839b1eb10b6e16d85350ae50b6e164881705b60b24351800f05ba1c7c3a1833c85bb003c86242db80ba0c04907871e820f0b9c16e842505b6041a173c2db05ce109408342e78e3e077437d83410e3e0b868c2801485bb03b402e42db85b60b7437d82df83ba1c7a16ec2db0e3e0f0c98585b900ba19e417d857285b70f0437d91850aca1d72026c04d0e3d0aee15d800c85b3201c3fd42d5832a373a168c5d926f10aee0ab86f685571b0c3638ce0854716b4007403b854613c401d42a3870213ca14cc29905464d8459742a38ce619c4570429981a62ba433b8b3e84e7091c2f642698c4a0b7a124cca90cea2e02123c3f300963f6a11dc23b1d72126c75e423b892a123c75d423788da4cc416a4235860a0c645e7422f834606bc75884951d6508a637487aa809b00740264211881e176c1088539057d07c6349869515e9079e08c84c283b3123c70941c987660e920d4c35f06520f4a0d2c5ad10bd066e0d181ad1b8e37341248dc4830b185419b41838d2a1a4c5f34159819232e2091c5372335044e7d8846f1fda187205cc299019602e4257868281fb022c048811f023a1a9c19540d381be32242b480fd01a6076c00640df84d2034e06f804501a6037c333804481bf037c08980df024615a421881aa8247037c2188333002a037c089c1e100b9037e644920f0ad2322406f83b718b5037e66383250732037a07ec07f00b9037e2b4866526e103561b5801481a732240f0805d07fa0b9c65340c98ab2158465940a7801e1ef202ec05d014e1564516405d8f7e017451c80c909722832064c215019214d48c28a01083245b407287bf0b86029c5168a29054e13342528a210ad60262053c7bf00ba28e42d687110b8612e450681dd136a034c10a8503014e05e48b685930a9602d469240d38f7e017451c84b9141a07744da80d3083a399c42687f101aa011436a92b1029e19f4335852b144211642d28f63145103563df805d147212e4506841d1cce213c3e085bd03ba26d41db8a010dd2170c402886902be07b44f540d38f7e017451c84b9141a034c1db80c881a71efc02e8a390972283406480d30f7e475c1b584a70429034e4ec87bf00ba28e425c8a0d01a6029c17a89ea81a728043df805d1472276451084b9141a1ba41cf81dd136a031c06f85c3042a1bcc3c48e550faa270c427842f07921f040ea82db02be3e8a053c53501910176053805d141a1efc06a8a2d240620ec7ec80fd136a0edc0698a0081fb017484540d5a3ae1efa064c1dd1369029e02e87170e7d017605380450d8601744da83af0276169c0648f111401032602e89b5230a159410a40a7814e28b402e856f1369029e3df83b91402029c0649083042903263df84070b4e029c10a80c91fb61aec38e883b1fb2034e3e78a2881931efc05382150a0610842d484072422039421485c309de05440fa84df016a28a415386a30b261b2c2df87cf099a344451084b51fa9029e02e856513690176214805d156e011202ec7bf076e280490782150087101c2d386c30405009e03087a8803b0074214800f01d2009c07e831b087e00ec215804300ce027c39e8107088609cc89b4043803a10a4013831b099603f40078119024213cc269873d26dd00ee21f80fd0852003c39e8107093e) (ReplayFast.packedGroup 6 0x8dc059804f0e22015c0e0805902e20b6c16082ad06aa45fa02bc0db0e46003c02784f10546104c38882bb00ae0d5409781710581036e15185cf001d02ce00785c1009e13c415184130e2202cc281846502e20b6c36a826701b61dac15592bc81b702642a4903906e902ce151800f082613c411b85c101321c4405980190026165494985d70bbe021c32783748167003c2e082a30b9e0a540d58057809e003c2788413001a0aec37b815501a201242ed87230e05013e14a800f09e20a8c209871101661cbc395867b0cfe172c14d859300ae08dc0578139035613c405781390b960264006804f02ae05540a980d106ae0afc35183e703aa150406d404f8132065c2a083750cae09ec0b38121057e013c036810882cf032c06880d882734cac15640af825e04cc0c84057801e104c15180b30e56172c397871109e219ec14d85930cfe0a54139850700ae099c29580af02a60afc0ba813882a70d3417141398d4613c4006826701320344091811101b502be0a681b50245015e151841301661cbc007872b0b961c44278867b0536164c28283890a0e19fc139829501320f9c14b80af056a12ec0a9913b0f1e03e412e815f00ae003407480150ac2327202bc6a3072204140c683d5079e08cc09c81a31d9a3afc7568ea700ae37420a9c29709e2172c04c852b0afa1a8c0a6800d01b7036c09cc1dd0a51036e0d681d9026102ce00785c302ce003c05987230f1502ce06d82a302ce003c27884130e2205c413385270daa026420a82c5058209ec06580d106ea04e424385df016504e609c85df090a165400f4139a0ce004c3ab81530272450216dc00f09e20a8c20987110cfe185c82482c10b9605c20b3c00f0b86059a156c0990c9e121c1ba41678546003c27880db0e2205c42c985cf001e13c42098723058a0b04065834f02ce12c206dc00f09e21c442c3858d01b6147c1ed40db81b60b6c1518413055a1adc2c3809906ea195c42f827b0dbe0b04161850701a215f206dc2db001e0a8c20982ad0d6e0a54278871122020b8436f816705be036a170c5030a3a04440c8c1bd03210b7e151885f0e91036e88086b70b0e0f341ea8349257a0f9c16f80db022214740de42df8b1a150c2a0838e85b7003c20982ad069e0b0416183e7059b046c86d42ad8b0e003c15182ab8e46173a152c1dd17a90a6e16684b1016a048214ac4b9001d0a3e0058013013d09f6181852884e3191c04c426d80c21f1a12fc157269605c480740b78546104c38880190a0e02da12ac20709ed0546007873b014503e60a880f88493077464b4185a27606142384247801e0402121c2a30b5a0402029c58d0a161e5c00f4001807e01ac159919722a61704000840f040e027404f84f102d6007c07e81090172163416282a50e461122000c48b0baa00fc10d82790bc2465c2e0806b22a60acc0008053048617542f086e10891014e2d485030d1e014c2934001800241b441884c520e1090e209803f0436090c39186df058a1a3c172812d0211090e13c8448847309f432b408d8126023408e811f101508c623c809884530c4418b85fe83d31b9c10a41e783ce39041578e6083cf0ab41588f0083a3078436441c983920ed41d883a3151907260e48a3e834307744e6418986a61ad4123417587020074053416f86ea02620a0c45b0131049605a829481d715d404cc14101321c84075816e8233062494383671a524bfa075c1050282068404cc125023212e404c81db02ea073c07591ee8133170c0758099001905d60e880eb0d7e076c20d800f09b2169c18d83f5230a130421485c503aa057c0ba822903d21f3c1fb884f1fa61f041d085ae83a3171404c811909e906ee99280de8233046403f40eba41e03ac98081bb02ea0c941cc812509724dc433282388377049407584290972475c22082390ab23082092d30b03ce0492075c0eb0e76003c0e88159814e0c4400b40eb81d6136465f8119225903ae9078239037605d420385a70462108473392c5040603ac426883d139e05641218c25148e1d7c60f415996fe1d7c0ac4243878e10a4093861f0cae10e211cc1cf023232e2075ce6701d6213441e90050ebe329a118d20f037605d405381d126061de20e8c0ed075506ee1db83ed0e79056612486710ce62dda0a0c1bb03a20edc0ba81e102b2050420e805d20363ffc42489bb052e104c24182cf14220394970888b141d05660dd81d10b8610c41388119035605645f18015029e0bec80b8b26837708e40dd8431046205d41a082e08463003c0a0c141046208e60f0841a8463050421883f903c2286c1188685142508c63fb883b1fb208c20a0c239028206ee0ee86be828313641cf81bb07ee03543cd814104bd035621880d4837710c43a086e9073e0d8c121836b03761bcc1d685ae84870ff414d423983ba10c405e868502b108c63e78a1081bf037c7dd87011f9d037e38386fd1f79030618c80c101bd06ee0dd87790862039c1c082fb17bd06ee18381bb07560bec1fa83150626106c240823883a33fec08c8238837710c40e88685037507460e883130cbe10c4118423983ba2ad2118c6850376284a0e8c1e1143506ee2e1827105f62f742ac8bde82b3046421881ab02b1068663f81191405036e24480110026036a0c8c197001905061fb81410f3505de2c485ce82eb05d408c8c5682eb)) (q (ReplayFast.packedGroup 6 0x2dc0a283c9040e0304297806f076e1be42e180dd060a041c652822d0b5a148c0a580d7192d041e38b810681bb0134037804301da02dc1e481050faa081c06083b70df2037408a81ee81bb0134037804301da04143ea81450792081c29785c3045a16b4291814b179e035e2be85a102c2037466b40b7818201bc1db8043009a1be408287d503c202dc1c8873f022a16b406b830517522edc0f283ff0ab20c9442682350f0e1fc419f866b0e461a045e585a5103612f205bc0c10a5e01bc1db8043009a1be407681050faa1bcc39f8117021e04542d681e10dce035c1828ba9176e079438c83ff064a21346ff8e551d160cfc04a84d7016d035e5ea8c4f008a1e242de884f0f8205c2060c52f009a010c08287d5018207d406b40c1820a013403780430faa03b429791d7076e170c10383c9028a03048ce92d5251e260c105857d003e17840029325201e14342d691648183013402180ed079204143ea8213206a041402680430faa03b41e48213018207d622384f48183013402180ed079204143ea820700de475c1db86d901824944117835d269a033c0fa40c18182041e08a80ed020a1f5410381ef060a313c0838ca483df2edc5eb8107880e0cc2060c0ed020a1f541038319060230245e283f901820cc2076c1050bea014a06bc04300de0edc379873f23ae041c34681d11f9d010e03783b7009a0414907866709724dc40e7815f01ae010c17b83050f860d145d3404381da0c445a88b4300862d02076c04505962f1206bc06f26e2057c08284b9241e073c2148667076e013430f840b087a0e4406b80ed062e01146048043178903b65768afd00862bba06bc2fd060a01142fd8b0c80df013403780ed0642029c182857080df0134053860306221f2a026c06f014e0c4418c804d01da483c333822904d61c6c87883df081a4bb434f80430d5101be217916b020a091c14e861f01ce0a5c16c82cf0b86075424183b70de6045c08a8209012a07bc27a81b501ae01bc9684107820e0c6438442a385460c4c18b830916e90a8e151831106322b72151c803163509b658d86931625091e123842f22d60b3c1db810521de073c08b8115053a0a5c8c782d900621bcc27a80d704d90a7629a826904d507be0f7826d9b6214cc6da426b820a039c1c587770e49091e0f0810500a614d40524205899212c20fdc0ad09be040a0ecc04108e21754245406d820601b49b840c5818a07844e840c581a610c418180c4839707745ba41b7809e1cfa0bbc7a70253160409482b3004104362d4810c82b33bfc11d8ef682a708cc1388b1a811f160c0bb4031836e00c42ae919b011e4912066c9dd13c6279415489ec80a7033402989b903b2277a029c053060a2bc2066cb1b00a60172047c1b7006215742e181d5085e4a548cd407b87ce0f7404740318062461401883c100f6029613480e680f700c48c2803107820ef40524031a616005c01881b70b0900c61e6930b002e054c007808b012206dc0dc840f006209b48d6816b2436465c7f6807a806306dc9858017001e00c48d6816b1062465c03dc7410de6072c7d6823b1f2500c698580170122003c0a9840f065601ec1a1803080f720a406680b880634c2c00b808b02a602440ac81b7079a0014123834724b207ec11980310f420e4403d820504d61f9c3d64247881e09b48d6837682a74c2c00b817502b2054c34d82f30ae105660ac83cd0be20a74045824707fa1d041f586530de6167c24482311f59056607685ff02b2003c2e385a7078e190436180ed0bfe17e49ac883b1fb2483c3c48652853b10c419780168133127404c429589360262148c56b013109ee22e809884e7158c04c42698ac20262133c4970131097e24a809884ab124c04c423f8922026211dc48f013108e623d8098846f128404c42338c960262117c40f0e050836335853a83bf45a411f41d985fa077a0ccc20d0539065e02d8268818b031400e4145802605120aec24302b90096012801c8107020c00e418584864d3a0b8c42110d1059e068862082c316f41c34157802616d20aac4ed0af213a20a9c3730f960bec2ff4131963619c4588412f8ada0262084cab70812053c1e383e502c1036e0328198816f041485e40b3861a2a9a029c313062e0bf45ea404f8826003c151804f023e047402991970b82173c00082bf07ce436a029c04f023a047c00780db00a6170c86d842d107d014e02780db007a047408f800f09e20a8c38885c10166014c95a825f013d014e01e808b0366014c2a540b3801e013c15185c10b9e104c27880b3023e1e0c1f980b70e95036e00784f10212003402780db0826047408f80990192436c1f382bf0cb208e41174109801e036c14a81aa81b7003c151920d001e013c20984f10166047c08e80990b96042486d83e7038e10b415f82390476036c0748057244604cc1484109801e157402740db8de602642d981c51cba126c73640b38082061202bd0fb24c9013e00780b3009e0d94088919a809f0a8c209800f09e2013c02c878f00ae02cc14a809906ea217c32b864f04aa13dc319862d0412036c08486cd001904260a380150a5220a417640db826212740ec4057801e170c151800f082613c411b80b30e22015c397867b0cfe0a6c2c980af0271015e027800f09e2015c02cc1c30dee003202bc0db0e46003c151841309e2) (ReplayFast.packedGroup 6 0x1ebc05e406d8b5601b405a80ad09b900e601c826280c7018c13380991ef5018e70c823b1c19016e02d8e090476385202dc26701323dda02ac21f006a0414028c4f9024a13d201ac10509f2181c3048035008b484486e83370e7d00d600a860d0502041402187b7020a005430384f90c12009c015d1110e7e0cdc1ee901c804f109c21e91112039006e0d2873e802b00540158027006a09d413f860d0c0e1824120905d01a217642f980991bbe37ac6e98e250072144423387d70d4a065c112801b1c460d8c8168002802b005401a8a5920ba466a00ac0510056043c013803504fe183430586090be6090400b800f002a1d1c1e5805501323784022906880ab00e42fb879d0fbe119c287836e80a30144013827f0c1a18242f982411bc6060471840518132009a016c4f101a500ae0138099004e00d452c827f0c1a181c30485f3048236dc6de81811b7d009e0168117005a00d452c82750c1a182c3038241004e39fc7498e8500aa016c0ca905d1cf9009e016803504ea183430586070bae009c77c8f29005606b489490ab1f09009e01a85d520ce18343058241005a01440d6805b0c123bec01a8075004e296430586090175016e01580810c0100b601a8a5904ea09fc306860b0c0e175c1208dd91bce38146dc82af00b6043c0a190ab1c0d009e13f860b1c1a045c031803504ea18343058f2b1dfa0abc0168f8f004e435a031c60b0c0e3e2a01ac0350c16062c13f8e010c0e18340e58f7304823bd401586010f2a1a941b691111ee900d630486070c1618340c581cb04fe17cc12082671bb2382470282af03d607bc03187a320d600d410091051b95018e031829301e60b2486b8e0683df182c13f818b04ce182470483c30f3e1bf470541eb8c12182c0f583f304ce062c13f8e090bb2175437e86ef1c1507ae303860b04fe062c1338e05014e1aac8888e06839709d4792827f04ce379a0c5c09904fe183430386090be6090411d8ddb1c2a38440c0c0390bee1e743ef851108ce0346259801509e902ee8cd804589f2003c3a383cb078a1ff40ab852a804f296413a911105d900562e48027078a18243038185002a0504022873f0c0e183430481850776182c3219031017600bc16687a8817719d433884b3173620340f783f30d261ba41144045804e0f143048607030a09fc39f8607013238a2013c0270966011405d80d08277173431340d184fe13cc303860b0c1217541f9906720ba4c740c581bd001902ee13f84b3008a02ec52c8027002a050430586070c1219c433a84f307e6117c5cd40bb94b21754027880f20cd01160138015028209d430586070c12011433a80bb001e013c849833707e62dbc1ee83e120620c0c1758b48817700542598027008a19d433881410c1a182c303860909e60fcc5cd802f0f52034406580ba808b09fc3038044804f005413a827f0c0e17541208027090e0112013c5d50bb21bbc0a086750cda009c2ea848720621aac11d8fa8804f182430685d50d56009c09d8487206208ec781413b8c5217542f981eb22861e5426a86b3090e40c418e8fa6804f17542439031004d011604c823b1c21009e6f682551e5d0056053807f045a050400a83c3017a0eec02280a70baa17640ba82050dde0a9421d842d04ba06042d283ff0276009c0e580c7039a1e147ec851705ea1b9c0cf4205814e182c30483f3049105a61e48220802b05d4116814104f612cc13f816921ae029c30586070c121cfc0278185079e08141f9801503f5081664b8bfb05ea2e620b4c0a721ae041413a827f0c1a182c30386090c86090439482050f3e08bc1f98bfb06fa05a4126422f8b6608a478c8f4505a617aa064c0c9090d08b6053906920ba004c0038122818b03145b641ef83de330c33a8b94835306a41ea42299f6e3f341689038842705bc89d820683fb07f41348b7083fb084c114823303fa3bfc1338ddc84532c6c33a8b108427011433a8c1284173dd41338e0684130a7c3918514840f081c12f82371c21081e70d82671f2908167148fa504aa3e2a0fdc6f30a521b2471582671f5107d60fa8e05052a386a0fac099046e3df20f7c6730ce22e0a0f2c1e51c2208ec70241e58132099c7b941e182c23df20edc355089106ee1188b12833f1a8c2948c9104623ea20c7c3cf067609120bfc5d708d212c202fc26100be05fc5ba418b8316067c0c78dd283170b5474f417f8ce605fc0694189829e1b5a0b8d0690376419a0b4c11b0f51058614a823b1f29052e1c18448828b149405e8269004a12e40e741258b56483205ec0bd00ba42340928a99230a12a2092c0a709722b6c0068363024a00140948acf105e20ec7ec87cf159104a690884b90b8641c425684c502d237ec22a844506c20622092c42106c6029c25c8adb0b4e101c21485c324e24dc40068ad30316156410192c5159e1aec3458044817b02f4053410787ba44da059c0b3061a269c1888a5681bb010c0ed80dd06260c5c55340dd90ba293a06bce21052a383205bd325089101be0588204809b097c11d8f80808701bc026810500861f5407680c1016e039a060c5c322d605e48b6929525d20f741f383e901820f2406b815b037a177485040d78b52140c63981250b2503068b583e907ce45b40bc85c31666494c0e0801f03f602d4807812906d604d205bc1e1009a010c07681050faa))) (q (q (ReplayFast.packedGroup 6 0x3dc472f8f99056214440f140fd838e0692016c16b023e03e421b80210122025c1008189058608b40b2802d1bf6141c07e422d832a053c99c83350b1a03f20c4c031041e07dc0c480f0841f00540f3815915ba060414c415984ae09940ac4021812e116401b906d04020b0c0f3802104ae44aa010cae915c22b8c56e84a50302083c575401d80420072000c001003904ee09d801c806b00d400e42298e520072019c033003905de0bb801c821b043400e4225a3620072060c0c10039015e02b801c843f12e400e41238246007210dc2cf00390836365801c840b179400e4203866e0072100c78b003907e6906801c83df0d4c00e41eb890600720f0c3f30039049e093801c839b4dc400e4085810a00720e5d211003906f68eb801c8357424c00e41a5a1b600720d0d0830039067e1db801c80ff01fc00e419da33600720ccd0dd0039065e2e0801c832b16a400e418b8b8600720c0c73b003905ae278801c82c3173c00e41518b9a00720a1c5cb003904f62d5801c826f0a446454129803a13c404b8031025202a608f81371e8e46ac8d1906d1eaa3d4c77680a90586096a09bc2950cae3d4a094c01d09e2025c018809104be08ec034811f0252195c7a44129803a097c8d18e510366466a092c1bf037a025c0184113833a013c150410f8cc20a6a063c1750d4500b600e85a90d4100a6014802d06d603ac05e402d84d23272014c01d0b8600a405e86d1189e07e40ba802d193a122437686f3033d00b600e8029035602f2014c01d021e32748c28c4f192216fc0ba8529031a325c5ea8423005232940278b7508061ba42d0813d0e7221343c381cd018e00b2087c55b192d00a605e8029025e325a014c01d02ea2f5421187170b8616a4841850309e204ec648852901a6456c2518407099a00a4072845f16e9041631b8101a0ce01ae03583ee81f3025c32b40f7884a3f5c15b40f38b8a03d429b80d924fd038e07181c51c96093c73640e39d8a093c75740c585020a2402491248043142c01040ad87821cfa055c2a3000603dc02e40a7846e02647c1409fa10211c40bf8520801f195c007903881370104089408fa0ce0484036c73f009e4d5a00bc4072112210c41687f310761fe433885a5094a1a4c2df8f630d6208fc2724003802e2734047899f0006085429a806c811f005c0d0406d80ba0c0c4e340178006085400b89d3241e15bc4cf4017802e000c10a9185000a04a427a4003800615644e94067801e195a001c6e700ce273400b8429097201b409391d7094e000a036c565133d019e03389db0862005c32f868513a5019e0368067139501b603689c908221c4400b8419073e1bac2e19007109e1f0404781dd085e267c16781d502be0dc42ac832313a60fc4904819901f1023e21887d480db01b44e6801700ce272c2e1805d0606038c4e3815f03d901b600b806d0aca267c1ff808f13b6169c10183b71395023e25c801680db005c35d86c3010a276a033c06703ba267a033c3b7002d00ce033803280b7185c86f401d814e00740804003841a1a24001404582ea020c57d4039826e014a01ac095059d00ce2d4809b0f1a10aa015c0330cad006e00d802b0c5a00ce007864e8057195c00d4027801a13c400e80bc8037460400a4001891617548cb811f00d600fc078821b013e00040b5808f01f900560b081e104be3dca007c015003600d4013805d001e182435590311ed21c2c7e5401b806a009c27a805b04ee005430586070c1200cc01586090c0e182c00a803500b609dc01384f5002e006c019c06d002d00ae00b802b0fa9009e013805b023a0054303860900660544022873c8067009c02d811d0c0e182402283be804f016c04b811d001e17542458277002a183430580a3004e0f447a880ad1eb1009e02d80150146047c3d4811d001e175424582770c1a182c30386090be609042788729004e00e405580ad018a3ba47238e830c5612dc15880330f49031619c82af040203144158795096e08e43528e4d234e38da056cf231de6154474640ab83ce031425b8e64807313c439480a3023e3dec01c82af056238fa01cc0c5105608c42cc83f303c602b4338839504c1009e12880c51f2212dc7248e351cc61544722400f8baa016c24586070c12003c7d0823b0155003e303860b002a00d402d82770baa122c007803901e6009c88882a71f3e08ec7c240f389e2025c068c0eb001900e63048607002a00d402d8277001e00e439481a500561f5408e80448073181c305801500b6175424580391eaa02ee11d8f4a8073181c02d82770e7e00e479e82c905a6435c7e040398c0e182c306805b04ee175424582411e7a3e2c7d28f1300720a4a007c017001e025c16e874707a23d92056c6c1174d016e05691010c12182c02d801501e6005430580bb1bea08ec6fb40bb8c12182c385805a80ab03ac14889ae806b00d405d8055021e25fa02ac0bb006a015413b810f1d0d02ee01a810509f2181c3048044806b17541b081050c1602ec028803501a2045c70040d18c12182c2ea8361017600540828051006a016c13380d0806b09dc01a40bb8baa0d8402a810509ea12cc00a860d0c1618242f98241047602ec13b8f1d0e163cc205dc0990176016a079c09904ce1c2c7a340d18e1637d205dc23b0a22376c7f08df6815b00542ea877e80db009c03680448103) (ReplayFast.packedGroup 6 0x13d4000801903020a840158689091600fc01e400180320604150802b001605bc0a184f50002034200cc4f50016044c022802d028606dc08e848b00b604ec01e8661012612c434380190bb2048c0d28057085a49da022c0950226002c0b78361011d002e836933109c244ec3a9806b0322002c00384f5007a0254089881920ce0dec022802f253101ae270875300b1016e02d809509e9016e2c6803d02de13d408e819d034a025c1f3808c808b05440a1829f0412456a01fc36122020af4090403d8286195c01e803f09ea044c017810f20ce121c09d807500d6140c02d81c1078e01b201fc03d007e003401e865723e2138402c819109ea044c0ba907703364384022809d013500fe32b816f09ea044c1b0848720ce061c0ce403d89ea00b4147803f007a14b4091403f8cae13d43a9811309160474016828f0286074c1c68057007e01842f781cb033246140d481c900e602a204fc303136d027634a85d08137068c76182371ba1025e0a1801902660bc409d4095822600aa048c197032a1e32045c1d103d101e610580991c2500c61e5803080e701cc11d8f4880e711dc11f807280ef068428184f5098a083202fc10b0d5a1aac7ca4035802e483c0bc916b0c8a05dc1ee850301361cfa00ec2950d5a3e1200bc05f00ee00740cb8017006a022c04a8078811702540cb8017079606fc0b98541000a01f603484f4806b02540cb807d0b1e163401a8581026a14fc0dc910103b60a0a03ec1b3032e088a01ac1970a0608940d983d8803b0074281822503660d9a00ec04302f201dc01a826f04f2017c8c28095032e005c0df854f003a01f4102879f012208740c9808a8123490c0ad408b80ba000c17c80cc80fb01dc04a8197002e01e201ac077012a065c00b8035079601e626f80c10fa900d601a81790a9d00d603b805f230a00d492d405f82f2017a03bc07700622ccc8b64077806201dc01e925280ef065c00b809c80e7097c7a34069827a407a007c1970056003c3e640618a06089202fc02b001e16da02dc17d263a049201dd18502f2004401681c1039a0f32009c013005a00bc09281c102c600ec1e38351030a1cfc06f403ba63a1222009c02d005e004409281c1002644fc0a7803b0912121c42c919102c612ec9ab85d5063e013c0fa83cd00f201fa01dd2ff0f320782009d081036218143cf92fe8023004c0088124802700bc0bc8110802300bc01681c10792004431d863f050a012400981470245004e03e815b032e02bc2a64011805e419c01681c1079200bc0088013000e01ac03b828520da121c0ad8197032a140c07081e121fe013c02d402f805a05bc836802f05160a141e483c3079601a41038073210206c40da803b028e0d9c110805f0586018407d90d703f501ce016816f20da00bc142828b07860f2c1e4812500e605d407490590052175406a846c80f7081c35786ab1f2e099c70e4069a276044c003817520b100be017821f005e00b40b7804f20da01a410982070e9a011c0258113053e18440e186870bce01ec0cf83cc80f70e4483b815f077a104436a82c70de20d7c07483230b66038c59b813f161901a6016816f005e013c335803b038601a495883db030901a60b7906d079a461411081fc8077090c388908122ea012c28d82290286027c2c980b501620482017c02d02de41b401d8059038242040d8917509c23fcc2ea8207005e0a64129814b089500be01681c100b204b4161802f02ce030c8138221089609841968130807700b40b7807b03be065401d814300d2022c1098207029a011c8ad82110a06088407480288117077c0b6906d0cd60b0c41180cb0c2a05fc04585210249022e33582c3036a030c44383cc80f301e433886a304d209c459c82270bfa3c1a03cc18304d209c42e98fb4807701ec01d802d02de077c1008587032a084c103814d008e145410881a6807700b40b7807b03be08042c3906d0cd60b0c017811b1046011c06586152062043401d9055036a01e48b980de80f700b40b7906d0d12081c14c8259005a05bc03d916d01e605e43a6407b80f60f1c39f407b805a1a24103822100be01a6074807e807702fc086402d8316005a010cf9d04763e0a00bc0970122022c00b806922da1222000c0970062195c102801702d602440458069023e0764244848b056600042f085d502260b0c05b820503c2042436d4017804204a404b8031002e00b40518097086e01ea016c16b002e00dc04b80210476097c09484370cae01ec03f818100763dfc3558015005a1a2201dc091012e01a4018808b0d4642cc01d8639020d01ee09b823105222c5464983a3230a312200bc091004204a40b582010172025c018843700f603c403f817503020bfc1348bf31806005c5f540f184d203a464e407b80f606ec58b40b986ce140c0d9810c80f7047c12f807f02ea060432b86a300f646ac8f5829903e23eba03dc6a30476097c0f88f7e804304a40b58091012e022c07c84370042044c8d5807b017201fc0ba90e103e23e5c14a8f74817305ac089809720c209b40a98f9680f7099412581591e5a184c22b402d809e047c048809700d200c404580a3204e102c2f7807b07ca02e43c84021825205ac07c8437023e024404b80690062008400a802d01fa03c40f38159041e028c56e40f1806207dc07885d50bae185c0ae829904ca)) (q (ReplayFast.packedGroup 6 0x1c00b800103ba26b409580308003001c0c58037002e10c40178535006a05e4000828d002a1d3c0ad83c9002100060bc8000806f001c018c269042900ae11892b70d2621443ad8154802f001c0158031006e085437385bd00ba28143499025109e21447f1875b002e057c0144037a30a00aa018c007230a08541398020805700ac0038009006203ac4d2400f8316001c0198077001d00c60038009006203ac4d640318316001c0028421039603942148009027a017426784a30752015c017c00700a900ae0c58007027a01744fc802f03f2281440985bf109e21447f1875b005607b400089df07220be439f89cd04e20fec80c402b800e017434985bf02be05e40158214805f001c4d3802f025e281a017c007134e09cc0738077005b0244007402b8dda00a611883d70a79009e0c6818e804b0024040400180020702011c19701fe03bc06c874e802303b4003805d0022027c02940218012051200fc0070149006600380a08023090407680388003001c0c581ed00121f54000818b033a01940ea81ed0012004408180cf038e1a0439f4001831607b40ce81d5002200041158009038e1f52008c00700a100260cf8009241e1bcc016804303d2004415386a303160734214923f036639dc0e28ece8023010c0048031005a483c213843d07c2072c093821b03d2201c020801900564444319910e8013062c90781cd000e004400f80210222002200fc3c10146050c01183c103860ee402581c1025a056c28d817b003e0adc1f1800700f9008e010816f241e45bc01183c1226a123407b4023804205bc9078859241e1bcc010816f22de1ec400386a30046010c1538e2b01323e32011c47f0b660c5c0f440218cae0f2c0e1802b0c66199c30f80c4803b1cfc0b0401181ce08140e7400f8a06003c0084019809a3de414a8f9a80131bcc3738008802f062c30d401583a607542179294802301840088503032a065c31384c70992055c03081e102de440400390670c76111497f81ab0dba012408c83cf050e0b0c055401183c21b3c28181950292053c2cb8455032e001c3c6800f02de189c25584ad0046121400f400b800e13d2004c0091c2e097c70f400984ce08dc7cd400780520044005816b0242031c003800900c6000400d4009802a002c0b5802f0976177c3898056800f031c00880070baa182c308802f00f5001e063800b02420054008816b036211c40048007002e1c4c04382f10bbe4d447f7807a802f0044074816b002a11c402b81950022009c0c580250106189c0b085190002188c18182f90aca2dc200ac0152222005c0b581130056005200bc015002e00540b5801908da004400d802d004e46a400e80210d5606bc7aa4021835e3d5a00ec1af003a1aac05d401d84763d3200dc1e50d56004a00bc00b22a629640904015802a007400d816b003211b4008800b007600f40a18151000a00bc25d85df0b2a008400b8027251a00dc35581a31d8100de0d18ec2804307d43558f7f0132387200ac01d02d600642368011018e005200ec16b022600bc0b5801908da0004010801b82d60064236801100360004089801d005e1ab401f401d82d6428c02780888037007401b801b03e900de3578010803b0044357801d00210066008800b02d640c401b80670032011c022803d807a3eca023c6130c1e02143d9868880330044818803700ce011400c8fb6808b00443568011206200dc033803d0baa3f0414f802f007f3e3c11f8faa807b1abc3558fb6806f40c42ea801102d6000401780370056005600a86ab0d5e017c11d8f7e806f41fc01b807a8077002c082402f80160402008c011007a05ac005802f09760ff401d4011802200a6016803c802300ac0b586310baa004403181bd08d900460a8814300fe00ac005812102d618bc31885df0baa00a407a84b10c4e004423681b103de016432b816903ba009a008c00b024205ac057853700fe00a401586310baa17840ee800d002205e410b401182d602bc005850d04423fcc99391c080170044005811f032e00fc9ae814300c500fe0088143007d004600881510016047c02280630c6200aa022c151007f002c08f80a701ad0046008806f0bbe047c005803f005605ba01fc06f0bbe05ac05880c9010d00f607580268023189c08d8011005618cc3168657048218c4005811f007a00fc009865b008e004c176804504ce36e46f384e30431011674782910089011e005811f002605ac069811b05da050411d80991b76011613482d71802140c5fd403f823e002c01f801380f208ec10540118022189c005811f023605bc00981110339004e005811f02de05ac05785030a8248c40c84011808a189c005811f02d60584057816f2202011c02d80110a1a04440b181910026070428e823d040602b2008c00b023e05bc0b58541230a070400883fd0799016e005811f02de05ac057805b0a0615040c883fd0571016e005811f02de05ac244811100264d7c9ab40478bb214142848138808b05ac0008160801705ac0ff805b008a009c08f8047042601ac357807f001501ae08f816b03fe016c8b488230bae01bc0228027035a33dc0d18dcd0316148202dc8230bae01bc8b4860500af065c0d08503027501160b5802e807f047c0b586ab007a07fc0238212807b05ac031800103c900660ba827d0105002e0ee80288003) (ReplayFast.packedGroup 4 0x580110006007c00180eb017a0014000802b000e139c26f4005800604f439f81f88007072c0758021001200348c281cd001e001405e80030d4600a4012802d0062004c268847300f5000e07f801501d610a400480bd04e2000c7e980270032007400b8db2802b03ac00180210012008c00d821f017a461400a80eb14ce295452e929b14a5006e0758009001a0084205834b052e1f42001c0eb0396002400680bd01b6134c26b800302de444400d400381d6072c004800d09ae06ac01084d3000613240388d2902e207342a0802e804f10a432b8193004d00c62a080d9031601a2017c18b0275000606e8000800f001c059402d800e1eda015c00710ad00a60039294804f001c0c59224803b045c0004017822a000200ac3110001004602180018002002a001c007005900060c58017086204f400e818b000e017400886930e22000400b8431002a00a401580e503d6075c351842d061e000c0e980330cfa009a015c007083a10c401584cf1002039a014c18b000e017495b8851105a1a4c218827106061ac44d08315016619ac32a829703da07ac3fa899d082607ca00ac0070002017400b92b710a21d6c4278fe30b7e1a4c218819f0256022c10a80290056057c072819c8023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30320 : (runProg 6 (evenMask 217) (s30320,get4 s30320 0) p30320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h44 h60 h63 h64 h78 h79 h80 h88 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s30320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z905,(R Z4845 u120 120),Z905,Z905⟩,⟨(R u29 Z1507 29),(R Z5573 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),Z6839,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z162,(R Z4035 u120 120),Z162,Z162⟩,⟨(R Z1036 u88 88),(R Z4981 u100 100),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1789,(R Z5715 u100 100),Z1789,Z1789⟩,⟨Z2780,Z7093,Z2780,Z2780⟩⟩,⟨⟨(R u79 Z343 79),Z4379,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1209 24),Z5346,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u45 Z2090 45),(R Z6028 u64 64),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7534,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4635 u103 103) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1400,(R Z5471 u100 100),Z1400,Z1400⟩,⟨(R u109 Z2314 109),Z6564,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3422,Z7757,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R Z4872 u120 120),Z941,Z941⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5610 u100 100),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2579 49),(R Z6873 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4084 u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1091,Z5005,Z1091,Z1091⟩,⟨(R u44 Z1838 44),(R Z5743 u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7202,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4451,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1227 24),(R Z5375 u100 100),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2180,Z6148,Z2180,Z2180⟩,⟨(R Z3183 u61 61),Z7583,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u16 Z577 16),Z4737,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1421,Z5497,Z1421,Z1421⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6688 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3498,Z7788,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z4941,Z989,Z989⟩,⟨(R Z1655 u80 80),(R Z5643 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2626,Z6950,Z2626,Z2626⟩⟩,⟨⟨(R u14 Z262 14),Z4262,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1143 u88 88),(R Z5025 u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1949,(R (R Z5792 u103 103) u120 120),Z1949,Z1949⟩,⟨(R u60 Z2958 60),Z7278,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4515 u100 100),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1330,Z5418,Z1330,Z1330⟩,⟨Z2230,Z6284,Z2230,Z2230⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7629 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4794,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1445,Z5526,Z1445,Z1445⟩,⟨(R u109 Z2409 109),(R Z6747 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3575,(R Z7845 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3998,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1005,Z4960,Z1005,Z1005⟩,⟨Z1734,Z5687,Z1734,Z1734⟩,⟨(R u113 Z2713 113),Z7004,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4318,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1174,Z5318,Z1174,Z1174⟩,⟨Z1994,(R Z5848 u120 120),Z1994,Z1994⟩,⟨Z2997,Z7496,Z2997,Z2997⟩⟩,⟨⟨Z522,(R (R Z4560 u100 100) u103 103),Z522,Z522⟩,⟨Z1359,Z5447,Z1359,Z1359⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6440,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3351,Z7724,Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4816 u100 100),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u93 Z1486 93),(R Z5546 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),Z6803,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,Z4853,Z921,Z921⟩,⟨(R u93 Z1527 93),(R Z5582 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2550 113),Z6845,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z167,Z4058,Z167,Z167⟩,⟨(R Z1040 u88 88),Z4986,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5721 u120 120),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2784 u120 120),Z7118,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u24 Z356 24),Z4402,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1213 24),Z5357,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2121 109),Z6060,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3067 60),Z7554,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u79 Z557 79),Z4656,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1409,Z5476,Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z6588,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3454,Z7761,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z959,(R (R Z4879 u103 103) u120 120),Z959,Z959⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5618,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2590 49),(R Z6877 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4098,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1102,Z5010,Z1102,Z1102⟩,⟨(R u45 Z1886 45),(R Z5759 u100 100),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2841,Z7212,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z421 1),Z4471,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1281 93),(R Z5380 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2185 u108 108),Z6184,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3205,Z7592,Z3205,Z3205⟩⟩,⟨⟨(R u44 Z581 44),(R Z4741 u100 100),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1425,Z5510,Z1425,Z1425⟩,⟨(R u109 Z2356 109),Z6704,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3505,Z7792,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z993,Z4945,Z993,Z993⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5656,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 Z2646 60),Z6968,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z270,(R Z4274 u100 100),Z270,Z270⟩,⟨Z1148,(R (R Z5032 u103 103) u120 120),Z1148,Z1148⟩,⟨(R u104 Z1954 104),(R Z5807 u120 120),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2965,Z7285,Z2965,Z2965⟩⟩,⟨⟨Z495,(R Z4523 u103 103),Z495,Z495⟩,⟨Z1342,Z5424,Z1342,Z1342⟩,⟨(R Z2236 u108 108),Z6368,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3317,Z7691,Z3317,Z3317⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4800,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1453,(R Z5532 u100 100),Z1453,Z1453⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6753,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3591,Z7849,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1009,Z4966,Z1009,Z1009⟩,⟨Z1755,Z5693,Z1755,Z1755⟩,⟨Z2731,Z7023,Z2731,Z2731⟩⟩,⟨⟨Z316,(R Z4330 u100 100),Z316,Z316⟩,⟨(R Z1195 u88 88),(R Z5323 u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2000 u40 40),(R Z5864 u120 120),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7500 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z536,(R (R Z4574 u100 100) u120 120),Z536,Z536⟩,⟨Z1374,Z5452,Z1374,Z1374⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6500,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3357,(R Z7729 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),Z4821,(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u93 Z1492 93),Z5552,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2516 113),Z6812,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R (R Z4860 u100 100) u103 103),Z926,Z926⟩,⟨(R u93 Z1533 93),(R Z5598 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2554 113),Z6851,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z178,Z4066,Z178,Z178⟩,⟨(R u29 Z1050 29),Z4993,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1821,(R (R Z5728 u103 103) u120 120),Z1821,Z1821⟩,⟨(R u63 Z2792 63),Z7131,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u16 Z364 16),Z4414,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u24 Z1217 24),Z5364,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u44 Z2150 44),Z6088,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7559,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z567,(R Z4679 u120 120),Z567,Z567⟩,⟨Z1413,(R Z5483 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z6656,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3469,(R Z7767 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z968,(R Z4890 u120 120),Z968,Z968⟩,⟨Z1606,(R (R Z5628 u103 103) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2604 113),(R Z6882 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4104,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1111 24),(R Z5015 u100 100),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1920 u103 103),(R Z5769 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2861 u40 40) u64 64),Z7239,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4490,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1293 93),(R Z5392 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2191 44),Z6212,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7602,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u44 Z585 44),Z4745,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u60 Z1431 60),Z5515,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2361 109),Z6722,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3545,Z7835,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z997,Z4952,Z997,Z997⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5665 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6986,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z285,Z4286,Z285,Z285⟩,⟨(R u24 Z1154 24),Z5042,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 Z1962 104),(R Z5823 u103 103),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2989,(R Z7289 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z505,Z4531,Z505,Z505⟩,⟨Z1349,Z5429,Z1349,Z1349⟩,⟨(R Z2240 u108 108),Z6396,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3323,(R Z7696 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4804,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R Z1463 u124 124),Z5536,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2490 49),Z6760,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4012 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1019,Z4970,Z1019,Z1019⟩,⟨(R Z1761 u100 100),Z5700,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2748,Z7028,Z2748,Z2748⟩⟩,⟨⟨Z323,Z4350,Z323,Z323⟩,⟨(R Z1199 u88 88),Z5329,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z2071 104),Z5988,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7517,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z541,Z4603,Z541,Z541⟩,⟨Z1383,Z5458,Z1383,Z1383⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6524,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3372,Z7735,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4828 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5559 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2521 113),Z6816,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,(R (R Z4864 u100 100) u120 120),Z932,Z932⟩,⟨(R u29 Z1554 29),Z5603,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2558 113),(R Z6855 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z188,Z4075,Z188,Z188⟩,⟨(R u93 Z1076 93),(R Z4998 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z5736,Z1828,Z1828⟩,⟨(R u63 Z2807 63),Z7165,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z380,Z4434,Z380,Z380⟩,⟨(R u24 Z1221 24),Z5368,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2170,Z6120,Z2170,Z2170⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7566 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z573,Z4702,Z573,Z573⟩,⟨(R u60 Z1417 60),(R Z5490 u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2332 45),(R Z6672 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3491,Z7784,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z984,(R Z4899 u120 120),Z984,Z984⟩,⟨Z1639,(R Z5634 u120 120),Z1639,Z1639⟩,⟨(R u113 Z2614 113),Z6912,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4254,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1138,(R Z5021 u103 103),Z1138,Z1138⟩,⟨(R Z1945 u40 40),(R (R Z5775 u100 100) u120 120),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2933 113),Z7248,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4498 u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1322,Z5406,Z1322,Z1322⟩,⟨Z2207,(R Z6232 u64 64),Z2207,Z2207⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7622 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z605,Z4788,Z605,Z605⟩,⟨Z1440,(R Z5522 u100 100),Z1440,Z1440⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6738,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3564,Z7840,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3986,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1001 24),(R Z4956 u100 100),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1712,Z5674,Z1712,Z1712⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6995,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4298 u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1160,Z5049,Z1160,Z1160⟩,⟨Z1967,(R Z5839 u120 120),Z1967,Z1967⟩,⟨(R Z2993 u124 124),Z7364,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z509,Z4536,Z509,Z509⟩,⟨Z1355,Z5437,Z1355,Z1355⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6416,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3333,(R Z7704 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4809 u120 120),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1477 29),(R Z5542 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),Z6796,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩⟩,⟨⟨⟨Z139,Z4027,Z139,Z139⟩,⟨Z1029,(R Z4975 u120 120),Z1029,Z1029⟩,⟨Z1770,(R Z5710 u100 100),Z1770,Z1770⟩,⟨Z2757,(R Z7033 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u79 Z331 79),Z4362,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1205 24),Z5335,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),Z6012,(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨(R Z3051 u127 127),Z7526,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4627 u103 103),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1389,(R (R Z5465 u100 100) u103 103),Z1389,Z1389⟩,⟨(R u45 Z2303 45),Z6548,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3382,Z7739,Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4838,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5566,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2525 49),Z6833,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z906,(R Z4849 u100 100),Z906,Z906⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5575,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2531 49),Z6842,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z164,Z4042,Z164,Z164⟩,⟨(R Z1037 u88 88),Z4982,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1791,Z5718,Z1791,Z1791⟩,⟨(R Z2781 u120 120),(R Z7094 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4384 u100 100),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 Z1210 24),Z5347,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z2110 109),Z6036,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3061 60),Z7535,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4636 u103 103) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1406,(R Z5473 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2315 109),(R Z6568 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3427,(R Z7758 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z954,Z4874,Z954,Z954⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5612 u100 100),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2587 49),Z6874,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z193 u100 100),Z4087,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1095,Z5006,Z1095,Z1095⟩,⟨Z1871,Z5745,Z1871,Z1871⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7209,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z406,(R Z4454 u120 120),Z406,Z406⟩,⟨Z1254,(R Z5376 u100 100),Z1254,Z1254⟩,⟨Z2182,Z6156,Z2182,Z2182⟩,⟨Z3195,(R Z7587 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4738,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u60 Z1422 60),(R Z5499 u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2337 45),Z6692,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3500,Z7789,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z990 24),(R Z4942 u100 100),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5645,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2628,Z6954,Z2628,Z2628⟩⟩,⟨⟨Z263,Z4266,Z263,Z263⟩,⟨(R Z1144 u88 88),Z5027,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1950 u40 40),(R Z5794 u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u60 Z2959 60),Z7279,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z483,(R Z4516 u100 100),Z483,Z483⟩,⟨Z1332,Z5419,Z1332,Z1332⟩,⟨Z2232,(R Z6292 u64 64),Z2232,Z2232⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7631 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4795 u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1447,Z5527,Z1447,Z1447⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6748,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3579,Z7846,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4002,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1006 24),Z4961,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1735,Z5688,Z1735,Z1735⟩,⟨(R u113 Z2714 113),Z7006,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4322,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1187,(R Z5319 u103 103),Z1187,Z1187⟩,⟨Z1996,(R Z5853 u120 120),Z1996,Z1996⟩,⟨(R Z2998 u124 124),Z7497,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z528,(R Z4564 u100 100),Z528,Z528⟩,⟨Z1360,Z5448,Z1360,Z1360⟩,⟨(R u44 Z2251 44),Z6444,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3352,Z7725,Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4818 u103 103),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u93 Z1488 93),(R (R Z5547 u100 100) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2513 113),(R Z6805 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,Z4854,Z922,Z922⟩,⟨(R u93 Z1528 93),Z5587,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2551 113),Z6846,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z172,Z4059,Z172,Z172⟩,⟨(R Z1041 u88 88),(R Z4987 u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5725 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2785,Z7126,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z358 16),Z4403,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u24 Z1214 24),Z5358,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2122 109),Z6064,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7555,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z562,Z4666,Z562,Z562⟩,⟨Z1410,(R Z5477 u120 120),Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z6592,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3455,(R Z7762 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z960,Z4884,Z960,Z960⟩,⟨(R u93 Z1590 93),Z5620,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),Z6879,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z218 u13 13),Z4099,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u24 Z1106 24),(R Z5012 u100 100),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u109 Z1905 109),(R (R Z5763 u100 100) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u24 Z2844 24),(R Z7214 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z429 u13 13),Z4472,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u93 Z1286 93),Z5384,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2186 u108 108),Z6192,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3207,(R Z7596 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z582 16),Z4742,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u60 Z1426 60),(R Z5511 u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2357 109),(R Z6708 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3506,(R Z7793 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z994 24),Z4946,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5657,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2648 60),Z6969,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z276,(R Z4276 u100 100),Z276,Z276⟩,⟨(R u24 Z1149 24),(R Z5034 u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1956,Z5809,Z1956,Z1956⟩,⟨Z2978,(R Z7286 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z499,(R Z4524 u103 103),Z499,Z499⟩,⟨Z1344,Z5425,Z1344,Z1344⟩,⟨(R Z2237 u108 108),Z6380,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3318,Z7692,Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4801,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨Z1456,Z5533,Z1456,Z1456⟩,⟨(R u104 Z2469 104),Z6754,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3593,(R Z7850 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4007,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1013,Z4967,Z1013,Z1013⟩,⟨Z1756,(R Z5694 u120 120),Z1756,Z1756⟩,⟨Z2734,Z7024,Z2734,Z2734⟩⟩,⟨⟨Z319,(R Z4332 u100 100),Z319,Z319⟩,⟨(R Z1196 u88 88),Z5325,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2001 u40 40),Z5956,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u60 Z3009 60),Z7512,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z4576 u100 100) u120 120),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1377,(R Z5454 u100 100),Z1377,Z1377⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6512,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3359,Z7730,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4822 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),Z5553,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),Z6813,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,(R Z4861 u100 100),Z927,Z927⟩,⟨(R u93 Z1535 93),Z5599,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2555 113),Z6852,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z179,Z4068,Z179,Z179⟩,⟨(R u29 Z1056 29),(R Z4994 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1822,Z5732,Z1822,Z1822⟩,⟨(R u63 Z2795 63),Z7132,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u24 Z365 24),Z4422,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1218 24),(R Z5365 u103 103),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u44 Z2151 44),Z6092,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7560 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u44 Z569 44),Z4687,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1414,(R (R Z5484 u103 103) u120 120),Z1414,Z1414⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6660,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3471,(R Z7768 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,Z4892,Z971,Z971⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z5630 u103 103),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R u113 Z2605 113),(R Z6883 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4106 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,(R Z5016 u100 100),Z1114,Z1114⟩,⟨Z1924,(R (R Z5770 u100 100) u120 120),Z1924,Z1924⟩,⟨(R u49 Z2895 49),Z7242,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4491,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,(R (R Z5393 u103 103) u120 120),Z1307,Z1307⟩,⟨(R u44 Z2197 44),Z6220,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7618,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z593,Z4746,Z593,Z593⟩,⟨(R u60 Z1432 60),Z5516,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2363 109),Z6725,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3546,(R Z7836 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z998,Z4953,Z998,Z998⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5666 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2677 u100 100) u120 120),Z6987,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z286,Z4290,Z286,Z286⟩,⟨(R u24 Z1155 24),(R Z5043 u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 Z1963 104),(R (R Z5824 u103 103) u120 120),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2990,(R Z7291 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z506 u78 78),Z4532,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1350,(R Z5433 u100 100),Z1350,Z1350⟩,⟨Z2241,(R Z6400 u64 64),Z2241,Z2241⟩,⟨Z3325,Z7699,Z3325,Z3325⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4806,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R Z1464 u124 124),Z5537,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2505 49),Z6774,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4018 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,(R Z4971 u103 103),Z1023,Z1023⟩,⟨(R Z1762 u100 100),(R Z5703 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2749,Z7029,Z2749,Z2749⟩⟩,⟨⟨(R Z325 u15 15),Z4351,(R Z325 u15 15),(R Z325 u15 15)⟩,⟨(R u24 Z1202 24),(R Z5330 u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),Z5992,(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7521 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z542,(R Z4607 u120 120),Z542,Z542⟩,⟨Z1384,Z5459,Z1384,Z1384⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6528,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3373,Z7736,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4832,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,(R Z5560 u103 103),Z1500,Z1500⟩,⟨Z2522,(R Z6817 u64 64),Z2522,Z2522⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z933,(R Z4866 u100 100),Z933,Z933⟩,⟨(R u29 Z1555 29),(R Z5604 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,Z6869,Z2575,Z2575⟩⟩,⟨⟨(R Z189 u100 100),Z4078,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u93 Z1077 93),(R Z5002 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1832 44),Z5738,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2810,(R Z7169 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u104 Z383 104),(R Z4438 u103 103),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u24 Z1222 24),(R Z5369 u120 120),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2171,Z6128,Z2171,Z2171⟩,⟨(R (R Z3180 u61 61) u64 64),Z7578,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4714 u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1418,Z5492,Z1418,Z1418⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6676,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3493,Z7785,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z985,Z4937,Z985,Z985⟩,⟨Z1645,Z5636,Z1645,Z1645⟩,⟨(R u113 Z2615 113),Z6914,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z247,Z4256,Z247,Z247⟩,⟨Z1139,Z5022,Z1139,Z1139⟩,⟨(R Z1946 u40 40),(R (R Z5779 u100 100) u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2946,Z7251,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z471 14),(R Z4500 u120 120),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1327,(R Z5408 u120 120),Z1327,Z1327⟩,⟨Z2209,Z6256,Z2209,Z2209⟩,⟨Z3306,Z7625,Z3306,Z3306⟩⟩,⟨⟨(R Z612 u80 80),(R Z4789 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1441,Z5523,Z1441,Z1441⟩,⟨(R u45 Z2393 45),Z6739,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3566,(R Z7841 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3990,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1002 24),Z4957,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1723,(R Z5676 u120 120),Z1723,Z1723⟩,⟨(R u49 Z2682 49),Z6997,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4300 u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1161,(R Z5052 u120 120),Z1161,Z1161⟩,⟨Z1969,Z5841,Z1969,Z1969⟩,⟨(R Z2994 u124 124),Z7390,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4538 u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1356,Z5438,Z1356,Z1356⟩,⟨(R u44 Z2246 44),Z6428,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3335,Z7719,Z3335,Z3335⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4811,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5543 u100 100) u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2509 113),Z6797,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3635⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,⟨Z1030,Z4977,Z1030,Z1030⟩,⟨Z1771,(R Z5711 u100 100),Z1771,Z1771⟩,⟨Z2769,(R Z7035 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z332,Z4370,Z332,Z332⟩,⟨(R u24 Z1206 24),(R Z5336 u120 120),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2083,Z6016,Z2083,Z2083⟩,⟨(R u60 Z3054 60),Z7528,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z546,(R Z4631 u103 103),Z546,Z546⟩,⟨Z1394,(R Z5467 u100 100),Z1394,Z1394⟩,⟨(R u45 Z2306 45),Z6552,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3385,(R Z7740 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z883,(R Z4839 u100 100),Z883,Z883⟩,⟨(R u29 Z1504 29),(R Z5568 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2526 49),Z6834,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,(R Z4851 u103 103),Z907,Z907⟩,⟨(R u29 Z1509 29),(R Z5577 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2532 49),Z6843,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z165,Z4043,Z165,Z165⟩,⟨(R Z1038 u88 88),(R Z4983 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1811,Z5719,Z1811,Z1811⟩,⟨(R Z2782 u120 120),Z7097,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z353,(R Z4391 u103 103),Z353,Z353⟩,⟨(R u24 Z1211 24),Z5352,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u109 Z2115 109),Z6040,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7552,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4643 u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1407,Z5474,Z1407,Z1407⟩,⟨(R u109 Z2316 109),Z6580,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3451,Z7759,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨Z957,(R Z4877 u103 103),Z957,Z957⟩,⟨(R u93 Z1580 93),(R (R Z5613 u100 100) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2588 49),Z6875,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,(R Z4091 u103 103),Z194,Z194⟩,⟨(R u24 Z1096 24),Z5007,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 Z1873 45),(R Z5748 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7210,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4462,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),(R Z5377 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2183 u108 108),Z6164,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3197,Z7588,Z3197,Z3197⟩⟩,⟨⟨Z579,Z4739,Z579,Z579⟩,⟨(R u60 Z1423 60),Z5501,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6696,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3501,(R Z7790 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z991,Z4943,Z991,Z991⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5648 u120 120),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u60 Z2633 60),Z6956,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u14 Z265 14),Z4270,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1145 u88 88),(R Z5030 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1951 104),(R Z5798 u120 120),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u60 Z2961 60),Z7281,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z488,Z4518,Z488,Z488⟩,⟨Z1333,Z5420,Z1333,Z1333⟩,⟨Z2233,Z6352,Z2233,Z2233⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7632 u64 64),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4797,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1450,(R Z5528 u120 120),Z1450,Z1450⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6750,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3585,(R Z7847 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4003,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1007 24),(R Z4962 u120 120),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1736,(R Z5689 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2719 113),(R Z7008 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z4326,Z300,Z300⟩,⟨Z1192,Z5321,Z1192,Z1192⟩,⟨(R Z1998 u40 40),Z5855,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2999,Z7498,Z2999,Z2999⟩⟩,⟨⟨(R Z533 u15 15),(R Z4568 u100 100),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1368,Z5449,Z1368,Z1368⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z6448 u64 64),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3353,(R Z7726 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4819,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u93 Z1489 93),(R Z5549 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),Z6807,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z923,(R Z4855 u120 120),Z923,Z923⟩,⟨(R u93 Z1530 93),Z5593,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2552 113),(R Z6847 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z173,Z4062,Z173,Z173⟩,⟨Z1042,Z4991,Z1042,Z1042⟩,⟨(R Z1817 u103 103),(R Z5726 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2786 u120 120),(R Z7127 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4406 u120 120),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1215 24),(R Z5359 u120 120),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2133,Z6068,Z2133,Z2133⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z7556 u64 64),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z565,Z4675,Z565,Z565⟩,⟨Z1411,Z5479,Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z6596,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3456,Z7764,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z962,(R Z4885 u120 120),Z962,Z962⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5621 u120 120),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2602 113),(R Z6880 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4102,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1107 24),(R (R Z5013 u100 100) u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1906 109),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u24 Z2847 24),Z7223,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4476 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),(R Z5386 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2188 u108 108),Z6196,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3208,Z7599,Z3208,Z3208⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z4743 u103 103),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u60 Z1428 60),Z5512,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2358 109),(R Z6712 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3508,(R Z7796 u64 64),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z995 24),Z4947,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5658,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2651,(R Z6970 u64 64),Z2651,Z2651⟩⟩,⟨⟨Z277,Z4278,Z277,Z277⟩,⟨(R u24 Z1151 24),Z5037,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1957,(R Z5812 u120 120),Z1957,Z1957⟩,⟨Z2979,Z7287,Z2979,Z2979⟩⟩,⟨⟨Z500,Z4526,Z500,Z500⟩,⟨Z1347,Z5426,Z1347,Z1347⟩,⟨(R Z2238 u108 108),Z6384,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3319,Z7693,Z3319,Z3319⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4802,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1461 u124 124),(R Z5534 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u104 Z2475 104),Z6758,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3594,(R Z7851 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4008,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1017,Z4968,Z1017,Z1017⟩,⟨(R Z1759 u100 100),Z5696,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2737,Z7025,Z2737,Z2737⟩⟩,⟨⟨(R Z321 u15 15),(R Z4338 u103 103),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R Z1197 u88 88),Z5327,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2002 u40 40),Z5976,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3018 63),Z7513,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z538 u15 15),(R Z4583 u100 100),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1380,Z5455,Z1380,Z1380⟩,⟨(R u44 Z2257 44),Z6516,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3363,(R Z7731 u64 64),Z3363,Z3363⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4824,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),Z5554,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2518 113),Z6814,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z930,(R Z4862 u100 100),Z930,Z930⟩,⟨(R Z1552 u78 78),Z5601,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2556 113),Z6853,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z181,Z4070,Z181,Z181⟩,⟨(R u29 Z1057 29),Z4996,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1826 44),Z5733,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u63 Z2796 63),Z7139,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4426,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u24 Z1219 24),Z5366,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2156,Z6096,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7563 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4694 u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1415,(R Z5486 u103 103),Z1415,Z1415⟩,⟨Z2329,Z6664,Z2329,Z2329⟩,⟨Z3488,Z7782,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z979,(R Z4894 u120 120),Z979,Z979⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5632,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨(R u113 Z2612 113),Z6898,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4107 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,(R (R Z5017 u100 100) u120 120),Z1128,Z1128⟩,⟨Z1934,(R Z5772 u100 100),Z1934,Z1934⟩,⟨(R u113 Z2921 113),Z7243,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4494,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1315,Z5403,Z1315,Z1315⟩,⟨(R u44 Z2198 44),Z6224,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7619,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z594,(R Z4747 u120 120),Z594,Z594⟩,⟨(R u60 Z1433 60),(R Z5517 u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2382,Z6729,Z2382,Z2382⟩,⟨Z3547,Z7838,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z999,Z4954,Z999,Z999⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5667 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6990,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z289,Z4294,Z289,Z289⟩,⟨(R u24 Z1156 24),Z5045,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u104 Z1965 104),(R (R Z5828 u103 103) u120 120),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2991,(R Z7292 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R Z507 u78 78),Z4534,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1353,(R Z5435 u103 103),Z1353,Z1353⟩,⟨(R u44 Z2243 44),Z6408,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3327,Z7700,Z3327,Z3327⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4807,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R Z1465 u124 124),(R Z5538 u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2506 113),Z6793,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4019 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1024,Z4973,Z1024,Z1024⟩,⟨Z1763,(R Z5708 u100 100),Z1763,Z1763⟩,⟨Z2750,Z7031,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z328 79),Z4352,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1203 24),(R Z5332 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),Z5996,(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨(R Z3049 u124 124),Z7522,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u79 Z543 79),Z4615,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1385,(R Z5460 u120 120),Z1385,Z1385⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z6532 u64 64),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3375,Z7737,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4833,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5561 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),Z6829,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3795,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,Z4870,Z934,Z934⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5606,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2576 49),Z6870,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z190 u100 100),Z4079,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u93 Z1082 93),Z5003,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1833 44),(R Z5739 u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7172 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4442,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u24 Z1224 24),(R Z5373 u100 100),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2172,Z6132,Z2172,Z2172⟩,⟨(R (R Z3181 u61 61) u64 64),Z7579,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u44 Z575 44),Z4735,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1419,Z5494,Z1419,Z1419⟩,⟨(R u45 Z2334 45),Z6680,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3495,(R Z7786 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,Z4938,Z986,Z986⟩,⟨(R (R Z1653 u80 80) u88 88),Z5638,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),Z6948,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z256 14),Z4258,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1140,Z5023,Z1140,Z1140⟩,⟨(R Z1947 u40 40),(R Z5781 u100 100),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u60 Z2949 60),Z7259,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u14 Z472 14),Z4506,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1328,Z5410,Z1328,Z1328⟩,⟨Z2215,Z6260,Z2215,Z2215⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7626 u64 64),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4791 u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1442,(R Z5524 u103 103),Z1442,Z1442⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6743,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3572,(R Z7842 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3992,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1003,(R Z4958 u103 103),Z1003,Z1003⟩,⟨Z1725,(R Z5681 u103 103),Z1725,Z1725⟩,⟨(R Z2705 u61 61),Z6999,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z296,Z4306,Z296,Z296⟩,⟨Z1165,Z5316,Z1165,Z1165⟩,⟨Z1975,(R Z5843 u120 120),Z1975,Z1975⟩,⟨(R Z2995 u124 124),Z7490,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4539 u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1357,(R Z5439 u120 120),Z1357,Z1357⟩,⟨(R u44 Z2247 44),Z6432,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3337,Z7720,Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4814,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u93 Z1484 93),(R Z5544 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),Z6800,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3637⟩⟩,⟨⟨⟨Z158,Z4031,Z158,Z158⟩,⟨Z1031,Z4979,Z1031,Z1031⟩,⟨Z1772,(R Z5712 u100 100),Z1772,Z1772⟩,⟨Z2770,Z7058,Z2770,Z2770⟩⟩,⟨⟨(R u79 Z334 79),Z4376,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1207 24),Z5338,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u45 Z2084 45),Z6020,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z7530 u64 64),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z547,(R Z4632 u103 103),Z547,Z547⟩,⟨Z1395,(R Z5468 u100 100),Z1395,Z1395⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6556,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3405,Z7754,Z3405,Z3405⟩⟩,⟨⟨Z894,Z4843,Z894,Z894⟩,⟨(R u29 Z1505 29),Z5570,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),Z6835,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,Z4852,Z920,Z920⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5579,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2549 113),Z6844,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z166,Z4057,Z166,Z166⟩,⟨Z1039,Z4985,Z1039,Z1039⟩,⟨(R (R Z1812 u100 100) u103 103),Z5720,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2783 u120 120),(R Z7106 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z354,Z4399,Z354,Z354⟩,⟨(R u24 Z1212 24),(R Z5353 u100 100),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2116 109),Z6052,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7553,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u79 Z556 79),Z4655,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1408,Z5475,Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z6584,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3452,Z7760,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z4878 u103 103),Z958,Z958⟩,⟨(R u93 Z1581 93),(R Z5615 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),Z6876,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4094,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1098 24),(R Z5008 u120 120),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u45 Z1879 45),(R (R Z5757 u100 100) u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7211,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4470,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1266 29),(R (R Z5378 u100 100) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2184 u108 108),(R Z6168 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3198,Z7591,Z3198,Z3198⟩⟩,⟨⟨(R u44 Z580 44),Z4740,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1424,(R Z5504 u120 120),Z1424,Z1424⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6700 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3503,Z7791,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z992,(R Z4944 u103 103),Z992,Z992⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5653 u100 100),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u60 Z2645 60),(R Z6958 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u14 Z267 14),Z4272,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1147 u88 88),(R Z5031 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1953 104),(R Z5803 u120 120),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u60 Z2962 60),Z7284,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z489,Z4519,Z489,Z489⟩,⟨Z1335,(R Z5421 u100 100),Z1335,Z1335⟩,⟨Z2235,Z6364,Z2235,Z2235⟩,⟨(R (R Z3316 u120 120) u124 124),Z7688,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4799,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨Z1451,Z5530,Z1451,Z1451⟩,⟨Z2435,Z6751,Z2435,Z2435⟩,⟨Z3589,(R Z7848 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4005,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1008 24),Z4964,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1737,Z5691,Z1737,Z1737⟩,⟨(R u113 Z2726 113),Z7022,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z310,Z4328,Z310,Z310⟩,⟨Z1193,Z5322,Z1193,Z1193⟩,⟨(R Z1999 u40 40),(R Z5858 u120 120),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7499,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z534 u15 15),(R Z4572 u100 100),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1369,(R Z5450 u120 120),Z1369,Z1369⟩,⟨(R u44 Z2253 44),Z6496,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3355,Z7728,Z3355,Z3355⟩⟩,⟨⟨(R u16 Z797 16),Z4820,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1490 93),(R Z5551 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),Z6808,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,(R Z4859 u100 100),Z924,Z924⟩,⟨(R u93 Z1531 93),(R Z5594 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),Z6850,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z175,Z4064,Z175,Z175⟩,⟨(R u29 Z1044 29),(R Z4992 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1820 44),(R Z5727 u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2787,Z7128,Z2787,Z2787⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R Z4407 u120 120),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u24 Z1216 24),(R Z5363 u100 100),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2136,Z6080,Z2136,Z2136⟩,⟨(R (R u60 Z3074 60) u64 64),Z7558,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z566 16),Z4676,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1412,(R Z5482 u103 103),Z1412,Z1412⟩,⟨(R u109 Z2323 109),(R Z6600 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3458,(R Z7765 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z967,Z4889,Z967,Z967⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5623,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2603 113),Z6881,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4103,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1108 24),(R Z5014 u100 100),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1917 109),(R Z5768 u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u24 Z2853 24),Z7225,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4483 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),Z5388,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z6200,Z2189,Z2189⟩,⟨Z3209,Z7601,Z3209,Z3209⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4744,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u60 Z1429 60),(R Z5513 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2360 109),Z6720,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3540,Z7833,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,⟨(R u24 Z996 24),(R Z4948 u120 120),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5659 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6982,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z283,(R Z4282 u103 103),Z283,Z283⟩,⟨(R u24 Z1153 24),(R Z5038 u120 120),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1960,(R (R Z5819 u103 103) u120 120),Z1960,Z1960⟩,⟨Z2982,Z7288,Z2982,Z2982⟩⟩,⟨⟨Z501,Z4528,Z501,Z501⟩,⟨Z1348,(R Z5427 u120 120),Z1348,Z1348⟩,⟨(R Z2239 u108 108),Z6388,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3320,Z7694,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z768 79),(R Z4803 u100 100),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R Z1462 u124 124),Z5535,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6759,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3595,(R Z7852 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4010 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1018,(R Z4969 u100 100),Z1018,Z1018⟩,⟨(R Z1760 u100 100),(R Z5698 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2746,(R Z7026 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R Z322 u15 15),Z4346,(R Z322 u15 15),(R Z322 u15 15)⟩,⟨(R Z1198 u88 88),Z5328,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2003,Z5980,Z2003,Z2003⟩,⟨(R (R Z3046 u124 124) u127 127),Z7516,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4591 u103 103),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1382,Z5457,Z1382,Z1382⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6520,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3366,(R Z7732 u64 64),Z3366,Z3366⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4827,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1497 93),Z5557,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),Z6815,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,(R Z4863 u100 100),Z931,Z931⟩,⟨Z1553,Z5602,Z1553,Z1553⟩,⟨(R u113 Z2557 113),Z6854,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z184,Z4074,Z184,Z184⟩,⟨(R u93 Z1070 93),Z4997,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1827 44),(R Z5734 u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2797,(R Z7162 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R Z4430 u100 100),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u24 Z1220 24),Z5367,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2161,(R Z6100 u64 64),Z2161,Z2161⟩,⟨Z3158,(R Z7565 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R Z4695 u120 120),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1416,Z5488,Z1416,Z1416⟩,⟨(R u45 Z2331 45),Z6668,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3489,Z7783,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z983,Z4896,Z983,Z983⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5633,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u113 Z2613 113),(R Z6900 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4114,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1131,(R Z5019 u100 100),Z1131,Z1131⟩,⟨Z1943,(R Z5774 u100 100),Z1943,Z1943⟩,⟨(R u113 Z2927 113),Z7245,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z459,Z4495,Z459,Z459⟩,⟨Z1321,(R Z5404 u120 120),Z1321,Z1321⟩,⟨(R u44 Z2199 44),Z6228,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7621,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,Z4785,Z599,Z599⟩,⟨Z1434,Z5521,Z1434,Z1434⟩,⟨(R u45 Z2384 45),Z6734,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3563,(R Z7839 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3974,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1000 24),Z4955,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5668 u100 100) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6992,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z292,Z4295,Z292,Z292⟩,⟨(R u24 Z1158 24),(R Z5047 u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 Z1966 104),(R (R Z5833 u103 103) u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2992,Z7326,Z2992,Z2992⟩⟩,⟨⟨(R Z508 u78 78),Z4535,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1354,Z5436,Z1354,Z1354⟩,⟨(R u44 Z2244 44),Z6412,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3328,Z7701,Z3328,Z3328⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4808,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1473 29),Z5540,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2507 113),Z6795,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4022,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,Z4974,Z1025,Z1025⟩,⟨Z1765,(R (R Z5709 u100 100) u103 103),Z1765,Z1765⟩,⟨Z2754,Z7032,Z2754,Z2754⟩⟩,⟨⟨Z329,(R Z4354 u120 120),Z329,Z329⟩,⟨(R u24 Z1204 24),Z5334,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z6008,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7525,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4626 u103 103),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1388,(R Z5464 u100 100),Z1388,Z1388⟩,⟨(R u45 Z2299 45),Z6536,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3378,Z7738,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4834 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5564 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),Z6830,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z4871,Z936,Z936⟩,⟨(R u29 Z1564 29),(R Z5608 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2578 49),Z6872,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z191 u100 100),Z4080,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u93 Z1083 93),(R Z5004 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z5741,Z1834,Z1834⟩,⟨(R (R Z2835 u120 120) u127 127),Z7183,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4450,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u24 Z1226 24),(R (R Z5374 u100 100) u103 103),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2179,Z6136,Z2179,Z2179⟩,⟨(R (R Z3182 u61 61) u64 64),Z7582,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),Z4736,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u60 Z1420 60),(R Z5495 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2335 45),Z6684,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3496,Z7787,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z988,Z4940,Z988,Z988⟩,⟨(R Z1654 u88 88),(R Z5639 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2617 113),Z6949,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4260,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1142 u88 88),Z5024,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1948 u40 40),(R (R Z5784 u100 100) u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u60 Z2950 60),Z7261,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4514 u100 100),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1329,(R Z5413 u120 120),Z1329,Z1329⟩,⟨Z2229,Z6272,Z2229,Z2229⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7628,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4793,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1444,Z5525,Z1444,Z1444⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6745,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3574,Z7844,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3994,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1004,Z4959,Z1004,Z1004⟩,⟨Z1733,(R (R Z5683 u103 103) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2708 113),Z7003,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4314,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1167,(R Z5317 u100 100),Z1167,Z1167⟩,⟨Z1989,Z5845,Z1989,Z1989⟩,⟨(R Z2996 u124 124),Z7495,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z512,Z4546,Z512,Z512⟩,⟨Z1358,(R Z5444 u100 100),Z1358,Z1358⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6436,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3341,Z7721,Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4815,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u93 Z1485 93),(R Z5545 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),Z6801,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩⟩,⟨⟨⟨Z161,(R Z4034 u120 120),Z161,Z161⟩,⟨Z1035,Z4980,Z1035,Z1035⟩,⟨Z1788,(R (R Z5713 u100 100) u120 120),Z1788,Z1788⟩,⟨Z2778,Z7085,Z2778,Z2778⟩⟩,⟨⟨(R u79 Z340 79),Z4378,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1208 24),(R Z5342 u100 100),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u45 Z2089 45),Z6024,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z3056 60),Z7533,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z548,(R (R Z4634 u103 103) u120 120),Z548,Z548⟩,⟨Z1396,(R (R Z5469 u100 100) u120 120),Z1396,Z1396⟩,⟨(R u109 Z2313 109),Z6560,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3417,Z7755,Z3417,Z3417⟩⟩,⟨⟨Z904,Z4844,Z904,Z904⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5572,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2529 49),Z6837,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30320 ok30320)
