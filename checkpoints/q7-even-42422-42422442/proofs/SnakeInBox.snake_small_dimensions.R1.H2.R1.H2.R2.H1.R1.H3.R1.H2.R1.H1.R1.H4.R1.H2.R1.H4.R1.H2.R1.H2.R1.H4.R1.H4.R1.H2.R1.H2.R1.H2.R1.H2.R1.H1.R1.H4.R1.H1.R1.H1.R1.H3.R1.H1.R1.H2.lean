import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s25670 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107724912) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 1044920335634071572) (lf 59926403915789) (lf 59926403915789)) (node (lf 130856783528134) (lf 891802890870849572) (lf 130856783528134) (lf 130856783528134)) (lf 141303419347177)) (node (node (lf 7453250302387237781643) (lf 112160387203096) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 130852286480452) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972287513) (lf 1062958370958917700) (lf 48933972287513) (lf 48933972287513)) (lf 14093884496544902529118)) (node (node (lf 7748434236364146507923) (lf 12885590080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 1044926379994693640) (lf 1564861) (lf 1564861)) (lf 1892581) (lf 3359023)) (node (node (lf 204817) (lf 9372026971011221946454) (lf 204817) (lf 204817)) (node (lf 12027736550504384708614) (lf 78070694674446) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1925227) (lf 3228003))) (node (node (node (lf 1204363) (lf 900819991971561526) (lf 1204363) (lf 1204363)) (node (lf 61026184060943) (lf 90170355744804) (lf 61026184060943) (lf 61026184060943)) (node (lf 12396716465226405969936) (lf 9076861023945032040484) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 7852433461)) (node (node (lf 918828891648401546) (lf 7379562404179991855128) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424767508503) (lf 135250333057104) (lf 65424767508503) (lf 65424767508503)) (node (lf 680011) (lf 1071984262045827140) (lf 680011) (lf 680011)) (lf 141304358904001)) (node (node (lf 98966248267908) (lf 14362001492) (lf 98966248267908) (lf 98966248267908)) (node (lf 499757) (lf 5369266184) (lf 499757) (lf 499757)) (lf 7315726437) (lf 3506491)) (node (node (lf 12148121765) (lf 127553751547912) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964745) (lf 81368424251412) (lf 48933166964745) (lf 48933166964745)) (lf 15906726061) (lf 3424633))) (node (node (node (lf 90169886736517) (lf 105562780467216) (lf 90169886736517) (lf 90169886736517)) (node (lf 1071961176664227982) (lf 972868789379727398) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 140749836845104) (lf 1761367) (lf 1761367)) (lf 135805189939383)) (node (node (lf 26939175854093) (lf 123156845821996) (lf 26939175854093) (lf 26939175854093)) (node (lf 135801968320663) (lf 140753998405750) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 1108004263508508752) (lf 6241820749) (lf 6241820749)) (lf 3211529)) (node (node (lf 963853893275631750) (lf 8265060173910305767468) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17114341567) (lf 118753162035208) (lf 17114341567) (lf 17114341567)) (lf 7449944167) (lf 3162439)) (node (node (lf 88859811120685952352403462) (lf 972862741059141644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15571026121) (lf 9076861015148939018260) (lf 15571026121) (lf 15571026121)) (lf 13503584177088541540398) (lf 1080943082922598416))) (node (node (node (lf 13355901063) (lf 7527136352371890192400) (lf 13355901063) (lf 13355901063)) (node (lf 16308936883) (lf 135250333057072) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571270) (lf 1071984262045827120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1693418338862825528)) (node (node (lf 44533509398537) (lf 112162266251316) (lf 44533509398537) (lf 44533509398537)) (node (lf 11511056563710617616408) (lf 747680004065902600) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1843297) (lf 1153056760375722092) (lf 1843297) (lf 1843297)) (lf 3522845)) (node (node (lf 31337759285257) (lf 9371954895824997842998) (lf 31337759285257) (lf 31337759285257)) (node (lf 581699) (lf 140753998102536) (lf 581699) (lf 581699)) (lf 16040911015) (lf 3490133)) (node (node (lf 15570763942) (lf 972862741193359374) (lf 15570763942) (lf 15570763942)) (node (lf 100344237589254090412032012) (lf 140747555242006) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129856946257) (lf 12885426211)))) (node (node (node (node (lf 286739) (lf 783720904101576748) (lf 286739) (lf 286739)) (node (lf 130303739125901) (lf 738675561106538518) (lf 130303739125901) (lf 130303739125901)) (node (lf 130856783495310) (lf 828752496758816804) (lf 130856783495310) (lf 130856783495310)) (lf 140753663541480)) (node (node (lf 5167521805) (lf 131951596797976) (lf 5167521805) (lf 5167521805)) (node (lf 134702591025301) (lf 108862053679174) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509769) (lf 140750776483908) (lf 123709622509769) (lf 123709622509769)) (lf 115457101795695841518534718)) (node (node (lf 3556974613) (lf 139650862661696) (lf 3556974613) (lf 3556974613)) (node (lf 1564851) (lf 108856349163528) (lf 1564851) (lf 1564851)) (lf 1876131) (lf 3309873)) (node (node (lf 794641) (lf 85221680726024) (lf 794641) (lf 794641)) (node (lf 15503909063) (lf 1044913185855504398) (lf 15503909063) (lf 15503909063)) (lf 16040943819) (lf 3309929))) (node (node (node (lf 872488965) (lf 1144024269602144328) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 90170356006948) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 1107976775717486630) (lf 5839167571) (lf 5839167571)) (lf 2023543)) (node (node (lf 9961448974183116652550) (lf 8855337958876459368472) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424633159703) (lf 1071975468972752984) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 972886377069412422) (lf 1810635) (lf 1810635)) (lf 141303419248833)) (node (node (lf 10256632912558071889926) (lf 123159664394326) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685058221) (lf 130849266237448) (lf 12685058221) (lf 12685058221)) (lf 7315693637) (lf 3408193)) (node (node (lf 15369412773) (lf 135250333057032) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 1071938082557001748) (lf 44535120437257) (lf 44535120437257)) (lf 16175177933) (lf 3219847))) (node (node (node (lf 2617319431) (lf 117657408552976) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446959) (lf 1098969578946330662) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151126) (lf 127550328700976) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1112522164304265398)) (node (node (lf 44531361898505) (lf 100067235512366) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076626847213796245654) (lf 1044913185854963720) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843421) (lf 1108013059601662032) (lf 1843421) (lf 1843421)) (lf 3326217)) (node (node (lf 963870385950048390) (lf 1080959575597416494) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1144019871287656622) (lf 134148203872264) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 7986864231) (lf 3391821)) (node (node (lf 15503646887) (lf 1098963530625744908) (lf 15503646887) (lf 15503646887)) (node (lf 15772262603) (lf 7305658333195195957270) (lf 15772262603) (lf 15772262603)) (lf 16175194343) (lf 783715955561054232))) (node (node (node (lf 40133852209159) (lf 9371846788543219826704) (lf 40133852209159) (lf 40133852209159)) (node (lf 1482805) (lf 891813891691561016) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 140753998102576) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1040507)) (node (node (lf 9731948684) (lf 131953475846196) (lf 9731948684) (lf 9731948684)) (node (lf 12953526455) (lf 1044917583901540360) (lf 12953526455) (lf 12953526455)) (lf 141302345474265) (lf 3260709)) (node (node (lf 48932092846089) (lf 1080969471202066496) (lf 48932092846089) (lf 48932092846089)) (node (lf 1663171) (lf 828739301813977100) (lf 1663171) (lf 1663171)) (lf 1908841) (lf 3490135)) (node (node (lf 3154468875) (lf 1098963530759962638) (lf 3154468875) (lf 3154468875)) (node (lf 120960038027404) (lf 1062931982679932950) (lf 120960038027404) (lf 120960038027404)) (lf 62129856716849) (lf 13422362659)))) (node (node (node (node (lf 1138821) (lf 918841537910636588) (lf 1138821) (lf 1138821)) (node (lf 1062944631225090188) (lf 891797948437413910) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 972867685371740196) (lf 62128917192781) (lf 62128917192781)) (lf 16577896691)) (node (node (lf 112711552835723) (lf 8855211858086892765208) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424759956) (lf 1098987171132375110) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866687688) (lf 130849266335812) (lf 123159866687688) (lf 123159866687688)) (lf 1153061708850118846)) (node (node (lf 83418980840614172431630340) (lf 123158724870216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466523) (lf 129749620228104) (lf 1466523) (lf 1466523)) (lf 1892515) (lf 3506485)) (node (node (lf 1351843) (lf 91269867290632) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 9076861011850404134926) (lf 1646665) (lf 1646665)) (lf 1941613) (lf 3285391))) (node (node (node (lf 2483134469) (lf 123156241842260) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122137102) (lf 1071946881670430756) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1089988771729391762) (lf 972868784883367974) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7986667575)) (node (node (lf 9731956875) (lf 95669054717996) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669491) (lf 1099005862830047336) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826971) (lf 1098987168514834502) (lf 1826971) (lf 1826971)) (lf 3195139)) (node (node (lf 10256777044238889312262) (lf 139653010145376) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4362592311) (lf 108857020432392) (lf 4362592311) (lf 4362592311)) (lf 6778560549) (lf 3522881)) (node (node (lf 8412526040113556504708) (lf 698140415009931276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333810761) (lf 81369229721620) (lf 57730333810761) (lf 57730333810761)) (lf 15906676909) (lf 3408255))) (node (node (node (lf 4764852231) (lf 7084324422609508073488) (lf 4764852231) (lf 4764852231)) (node (lf 11215908654132681342992) (lf 10402431024) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610110881991) (lf 118753162035248) (lf 122610110881991) (lf 122610110881991)) (lf 7986815065)) (node (node (lf 1140957193) (lf 11677630510) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558581) (lf 81367081844744) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523620447) (lf 1108015258624950352) (lf 8523620447) (lf 8523620447)) (lf 3162391)) (node (node (lf 31337759301653) (lf 8265006135112823734324) (lf 31337759301653) (lf 31337759301653)) (node (lf 141300197744825) (lf 1062968266563715080) (lf 141300197744825) (lf 141300197744825)) (lf 7986798631) (lf 3211601)) (node (node (lf 12416508069) (lf 698140415144149006) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 82468741185558) (lf 1679437) (lf 1679437)) (lf 16040943791) (lf 11544059948))) (node (node (node (lf 9740205138888510980100) (lf 1080943082922999824) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339638464533) (lf 1062950677531951160) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401685) (lf 891813886658396216) (lf 5973401685) (lf 5973401685)) (lf 17248919741)) (node (node (lf 1204243) (lf 112162400469046) (lf 1204243) (lf 1204243)) (node (lf 106115288703129) (lf 90164517175304) (lf 106115288703129) (lf 106115288703129)) (lf 140752589668572) (lf 3227943)) (node (node (lf 119309428007061) (lf 9371954901322555981888) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926090784102505085681668) (lf 1098955282677628940) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13282160193960349040712) (lf 3318163)) (node (node (lf 15772000427) (lf 738675560972320788) (lf 15772000427) (lf 15772000427)) (node (lf 129757137707148) (lf 9076861016248450646038) (lf 129757137707148) (lf 129757137707148)) (lf 62129454063665) (lf 13691805772)))) (node (node (node (node (lf 1138823) (lf 918841538044854318) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 1071941933532561430) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 1098968476817162276) (lf 53331750363153) (lf 53331750363153)) (lf 1108019665060905138)) (node (node (lf 112711552835717) (lf 7084360455804573614104) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 127553751547984) (lf 1499191) (lf 1499191)) (node (lf 123159866572952) (lf 1044953867785797700) (lf 123159866572952) (lf 123159866572952)) (lf 17249067249)) (node (node (lf 83572884127876) (lf 117661435084876) (lf 83572884127876) (lf 83572884127876)) (node (lf 4362575917) (lf 891813885987192840) (lf 4362575917) (lf 4362575917)) (lf 1990851) (lf 3309881)) (node (node (lf 1351717) (lf 10402430984) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 738671705970737172) (lf 40136939708425) (lf 40136939708425)) (lf 16175177963) (lf 3457393))) (node (node (node (lf 4630814725) (lf 94567664025616) (lf 4630814725) (lf 4630814725)) (node (lf 855780147877691534) (lf 91269867372582) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632900) (lf 9076861025044543668262) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 135805995245751)) (node (node (lf 11745222791) (lf 109962706092076) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 1108015258960576620) (lf 135802102669479) (lf 135802102669479)) (node (lf 999920077649821850) (lf 1044953867785797712) (lf 999920077649821850) (lf 999920077649821850)) (lf 3482023)) (node (node (lf 118207768879239) (lf 8265006130714777223212) (lf 118207768879239) (lf 118207768879239)) (node (lf 8523341879) (lf 1071965570347876360) (lf 8523341879) (lf 8523341879)) (lf 16443613413) (lf 3227973)) (node (node (lf 10846928735012479320070) (lf 828747552983023628) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128107668906183) (lf 1062930883168305172) (lf 128107668906183) (lf 128107668906183)) (lf 69826572574767) (lf 3539327))) (node (node (node (lf 10134610055) (lf 6715425569931664982032) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 127553751547952) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 134148203872304) (lf 135804250415255) (lf 135804250415255)) (lf 7852597305)) (node (node (lf 5435957261) (lf 139649654702126) (lf 5435957261) (lf 5435957261)) (node (lf 3825655833) (lf 1044916484389896200) (lf 3825655833) (lf 3825655833)) (node (lf 17114603743) (lf 8781713156148537688168) (lf 17114603743) (lf 17114603743)) (lf 3391773)) (node (node (lf 31337759301641) (lf 8265006136212335362102) (lf 31337759301641) (lf 31337759301641)) (node (lf 140750441922748) (lf 1108013059601661960) (lf 140750441922748) (lf 140750441922748)) (lf 15638257863) (lf 3375445)) (node (node (lf 12349391012) (lf 828747553117241358) (lf 12349391012) (lf 12349391012)) (node (lf 59928820162629) (lf 828744799372115990) (lf 59928820162629) (lf 59928820162629)) (lf 17114718383) (lf 13087653934))) (node (node (node (lf 1006739467) (lf 98966247473176) (lf 1006739467) (lf 1006739467)) (node (lf 93089501971846011145191444) (lf 10402529348) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973401625) (lf 9076861034940148318264) (lf 5973401625) (lf 5973401625)) (lf 140753864720572)) (node (node (lf 12013707411) (lf 131953610063926) (lf 12013707411) (lf 12013707411)) (node (lf 499763) (lf 91262686642184) (lf 499763) (lf 499763)) (lf 876645) (lf 3375405)) (node (node (lf 118759605084308) (lf 1080981565829988436) (lf 118759605084308) (lf 118759605084308)) (node (lf 1630279) (lf 1153003977508569102) (lf 1630279) (lf 1630279)) (lf 16175145189) (lf 3473761)) (node (node (lf 26941055131685) (lf 85222083821588) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845511) (lf 747687701318516772) (lf 16040845511) (lf 16040845511)) (lf 13577312604388730732592) (lf 15033172035))))) (node (node (node (node (node (lf 90119) (lf 17046986878) (lf 90119) (lf 90119)) (node (lf 90671650296583557193433100) (lf 1062934734143586324) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122059348295822) (lf 90165322580004) (lf 122059348295822) (lf 122059348295822)) (lf 1153054011731837160)) (node (node (lf 1155085) (lf 10201235480) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 134150821412932) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288969) (lf 1071965570347876420) (lf 6510288969) (lf 6510288969)) (lf 14093884496544902529086)) (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 140748628738056) (lf 1548467) (lf 1548467)) (lf 1925349) (lf 3457327)) (node (node (lf 532505) (lf 85221547401228) (lf 532505) (lf 532505)) (node (lf 14430052551) (lf 78070694838286) (lf 14430052551) (lf 14430052551)) (lf 7449976939) (lf 3342691))) (node (node (node (lf 1597579) (lf 100066497560630) (lf 1597579) (lf 1597579)) (node (lf 25841409253391) (lf 828752501791981604) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716473473078755344) (lf 1153056755543883812) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 16443662517)) (node (node (lf 918828891447050372) (lf 8265006119719660945432) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 30239992635415) (lf 17181139024) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844770111562) (lf 1108013059601662020) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 17248952545)) (node (node (lf 1237015) (lf 15033172052) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 118753161936904) (lf 12953559221) (lf 12953559221)) (lf 7852597349) (lf 3522875)) (node (node (lf 11611185285) (lf 129752774836232) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 891794094777827348) (lf 57729259986953) (lf 57729259986953)) (lf 16175177957) (lf 3449251))) (node (node (node (lf 1105927) (lf 109960827043856) (lf 1105927) (lf 1105927)) (node (lf 35737416622125) (lf 1044926383417786406) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106488855) (lf 108856349327408) (lf 48934106488855) (lf 48934106488855)) (lf 1144050111280365782)) (node (node (lf 44531361898509) (lf 131952938975276) (lf 44531361898509) (lf 44531361898509)) (node (lf 7010591510958326464662) (lf 76969035268104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761941) (lf 140751984590928) (lf 761941) (lf 761941)) (lf 3227913)) (node (node (lf 963870386017198226) (lf 8855355984270085161004) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819292335) (lf 127550328799240) (lf 12819292335) (lf 12819292335)) (lf 7986815079) (lf 3227975)) (node (node (lf 12282355879) (lf 1044920335097200652) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 738672805482364950) (lf 1663051) (lf 1663051)) (lf 140203907735787) (lf 10939990040))) (node (node (node (lf 13356032135) (lf 8265006115321614434320) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 17181138992) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 1071986461069115440) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1693418338862694456)) (node (node (lf 5436219409) (lf 12080283700) (lf 5436219409) (lf 5436219409)) (node (lf 106115288719541) (lf 82467935666184) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288977) (lf 1153056760509939822) (lf 6510288977) (lf 6510288977)) (lf 3178789)) (node (node (lf 48929945329673) (lf 7896125303430559924288) (lf 48929945329673) (lf 48929945329673)) (node (lf 614467) (lf 1153003977374351372) (lf 614467) (lf 614467)) (lf 16577781959) (lf 3539285)) (node (node (lf 15570763940) (lf 1044920335231418382) (lf 15570763940) (lf 15570763940)) (node (lf 100344827939109294114947084) (lf 891795194960723990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856946225) (lf 12886237248)))) (node (node (node (node (lf 548883) (lf 878297596391964716) (lf 548883) (lf 548883)) (node (lf 130303739076749) (lf 747682760361295894) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 891802890871013412) (lf 53331750395977) (lf 53331750395977)) (lf 140753663525096)) (node (node (lf 5167751181) (lf 139648178307096) (lf 5167751181) (lf 5167751181)) (node (lf 134702322458773) (lf 1044943975603830854) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509721) (lf 118753162035268) (lf 123709622509721) (lf 123709622509721)) (lf 141304358953199)) (node (node (lf 5704458261) (lf 112163608428616) (lf 5704458261) (lf 5704458261)) (node (lf 1564843) (lf 5369102344) (lf 1564843) (lf 1564843)) (lf 1925351) (lf 3375413)) (node (node (lf 794689) (lf 85222083428360) (lf 794689) (lf 794689)) (node (lf 14430036103) (lf 1062927584633421838) (lf 14430036103) (lf 14430036103)) (lf 16040943787) (lf 3342697))) (node (node (node (lf 1409359877) (lf 112163272949836) (lf 1409359877) (lf 1409359877)) (node (lf 91276186993368266130636814) (lf 972867689868099620) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309215443) (lf 891803990382641190) (lf 16309215443) (lf 16309215443)) (lf 8523800691)) (node (node (lf 9961448974183116652550) (lf 9371846792941266337816) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407855654) (lf 140751985139800) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810587) (lf 1044943972181082182) (lf 1810587) (lf 1810587)) (lf 1157564758318907584)) (node (node (lf 10256777027746147745798) (lf 131955757547606) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548469) (lf 134148203773960) (lf 1548469) (lf 1548469)) (lf 7315693605) (lf 3440961)) (node (node (lf 99517413499013) (lf 17181138952) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745221) (lf 828743700665794580) (lf 57730333745221) (lf 57730333745221)) (lf 16175177901) (lf 3416479))) (node (node (node (lf 4764803079) (lf 123154966773776) (lf 4764803079) (lf 4764803079)) (node (lf 62125695688721) (lf 1107976778201088038) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441748167) (lf 130849266237488) (lf 119311441748167) (lf 119311441748167)) (lf 1144050110474928310)) (node (node (lf 3288473615) (lf 105564793733166) (lf 3288473615) (lf 3288473615)) (node (lf 9076653869361651826838) (lf 1062927584632881160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810637) (lf 140753058463824) (lf 1810637) (lf 1810637)) (lf 3162383)) (node (node (lf 1253401) (lf 7084369478396991160372) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 135247849717768) (lf 1581121) (lf 1581121)) (lf 7449927751) (lf 3440973)) (node (node (lf 100617059360903) (lf 1107970729880502284) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758980235) (lf 747680006884605974) (lf 13758980235) (lf 13758980235)) (lf 17114734831) (lf 819744752580083736))) (node (node (node (lf 40133852274697) (lf 8265060158517142978576) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339638579237) (lf 101165472284728) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 891813885987291192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17248985325)) (node (node (lf 9731948684) (lf 139650057355316) (lf 9731948684) (lf 9731948684)) (node (lf 106115288719513) (lf 1062931982679457800) (lf 106115288719513) (lf 106115288719513)) (lf 1153045214564942040) (lf 3309861)) (node (node (lf 101715094462613) (lf 8265105220901695832128) (lf 101715094462613) (lf 101715094462613)) (node (lf 1728707) (lf 828739302619283468) (lf 1728707) (lf 1728707)) (lf 7584161895) (lf 3359067)) (node (node (lf 7181033515) (lf 1107970730014720014) (lf 7181033515) (lf 7181033515)) (node (lf 129756131049612) (lf 1098960780235767830) (lf 129756131049612) (lf 129756131049612)) (lf 62129722695761) (lf 13423108168)))) (node (node (node (node (lf 1204357) (lf 94568939421740) (lf 1204357) (lf 1204357)) (node (lf 1062952877763674252) (lf 85222218137622) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395921) (lf 1044925280483409956) (lf 53331750395921) (lf 53331750395921)) (lf 16443662547)) (node (node (lf 95117487743109) (lf 7084333434206809341976) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002839869819446395028) (lf 1107994370387132486) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866687640) (lf 134148203872324) (lf 123159866687640) (lf 123159866687640)) (lf 1153061708849987774)) (node (node (lf 99516071190675) (lf 131954818023496) (lf 99516071190675) (lf 99516071190675)) (node (lf 1400987) (lf 130849266073608) (lf 1400987) (lf 1400987)) (lf 1990891) (lf 3522869)) (node (node (lf 1368227) (lf 10402267144) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 675621313334919188) (lf 44535120453701) (lf 44535120453701)) (lf 62129722712109) (lf 3342703))) (node (node (node (lf 4630618117) (lf 139648916504660) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 1098968479434702884) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 1044926379995037734) (lf 64327403610181) (lf 64327403610181)) (lf 69826975031351)) (node (node (lf 96216999387271) (lf 98967589650476) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015777091751) (lf 140753058881640) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 1107994367903793222) (lf 1728715) (lf 1728715)) (lf 3219847)) (node (node (lf 100615582834835) (lf 139654083887216) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362592303) (lf 972886377069330440) (lf 4362592303) (lf 4362592303)) (lf 15906709733) (lf 3547567)) (node (node (lf 1368103) (lf 738675560435449868) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 972858889278619668) (lf 48933703852041) (lf 48933703852041)) (lf 15906480301) (lf 3441023))) (node (node (node (lf 2617434119) (lf 7527046280379342618640) (lf 2617434119) (lf 2617434119)) (node (lf 11216124826914795126800) (lf 108862053597232) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110881943) (lf 127550328799280) (lf 122610110881943) (lf 122610110881943)) (lf 7986815033)) (node (node (lf 26939175837705) (lf 117659421818926) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772813337) (lf 81368424022024) (lf 31339772813337) (lf 31339772813337)) (node (lf 8523604055) (lf 140753326932048) (lf 8523604055) (lf 8523604055)) (lf 3211543)) (node (node (lf 48929945346069) (lf 7527172400960118521908) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115624304824) (lf 140751984590856) (lf 106115624304824) (lf 106115624304824)) (lf 6912794663) (lf 3244369)) (node (node (lf 15637733541) (lf 738675560569667598) (lf 15637733541) (lf 15637733541)) (node (lf 44535388921925) (lf 972859988790083606) (lf 44535388921925) (lf 44535388921925)) (lf 17114718439) (lf 13087637548))) (node (node (node (lf 9740205143286557491204) (lf 8855401004873196158992) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64325255864357) (lf 1071957876786708536) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106603545) (lf 972878680488017976) (lf 48934106603545) (lf 48934106603545)) (lf 16443613373)) (node (node (lf 1543675923) (lf 12214501430) (lf 1543675923) (lf 1543675923)) (node (lf 12416622745) (lf 891802890870751240) (lf 12416622745) (lf 12416622745)) (lf 140752589668568) (lf 3260711)) (node (node (lf 101165338640532) (lf 918844280784126024) (lf 101165338640532) (lf 101165338640532)) (node (lf 97926681079912863791333380) (lf 140746884251660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132506789404873) (lf 3375457)) (node (node (lf 15772016811) (lf 747682760227078164) (lf 15772016811) (lf 15772016811)) (node (lf 16040681671) (lf 1153051257046138902) (lf 16040681671) (lf 16040681671)) (lf 13577312605488510992432) (lf 14362632278)))) (node (node (node (node (lf 1204359) (lf 95668451049518) (lf 1204359) (lf 1204359)) (node (lf 26941189349415) (lf 1098963531296833558) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843385361) (lf 1107975676206120996) (lf 62127843385361) (lf 62127843385361)) (lf 2007157)) (node (node (lf 774698310208405636) (lf 7084369463003828371480) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772796967) (lf 129752774836304) (lf 31339772796967) (lf 31339772796967)) (node (lf 761931) (lf 1108004263508508740) (lf 761931) (lf 761931)) (lf 17249067233)) (node (node (lf 98966248267922) (lf 123158993305676) (lf 98966248267922) (lf 98966248267922)) (node (lf 532541) (lf 101160438923272) (lf 532541) (lf 532541)) (lf 1990819) (lf 3359035)) (node (node (lf 10773348923200854310916) (lf 108862053597192) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852103) (lf 738671708118220820) (lf 48933703852103) (lf 48933703852103)) (lf 132507057873101) (lf 3482023))) (node (node (node (lf 10000375941) (lf 95667175669776) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260774) (lf 91269867536422) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762089264516544363790356) (lf 101159633616944) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140204310323415)) (node (node (lf 783705509597364358) (lf 112161729380396) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135801968418983) (lf 1099009161364930670) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321749) (lf 1062968266563715152) (lf 6510321749) (lf 6510321749)) (lf 3514795)) (node (node (lf 118209782161559) (lf 8855301941074556616748) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341871) (lf 1098987168514752520) (lf 8523341871) (lf 8523341871)) (lf 15906676901) (lf 3260741)) (node (node (lf 10847144912193109418018) (lf 85221546950668) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14497161414) (lf 1071938082557263892) (lf 14497161414) (lf 14497161414)) (lf 13503584177088541573222) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 7527082309176361648144) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 129752774836272) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164807) (lf 135247849717808) (lf 135804116164807) (lf 135804116164807)) (lf 7852466233)) (node (node (lf 44533509398541) (lf 100067638165556) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362543157) (lf 1062930883167813640) (lf 4362543157) (lf 4362543157)) (node (lf 1827031) (lf 9076861061328427384936) (lf 1827031) (lf 1827031)) (lf 3440925)) (node (node (lf 48929945346057) (lf 9371810780636921724982) (lf 48929945346057) (lf 48929945346057)) (node (lf 140750441922744) (lf 140753058463752) (lf 140750441922744) (lf 140750441922744)) (lf 15638257831) (lf 3391829)) (node (node (lf 127555698213028) (lf 85221681168398) (lf 127555698213028) (lf 127555698213028)) (node (lf 44535388872717) (lf 1153022669743390742) (lf 44535388872717) (lf 44535388872717)) (lf 9372026984762366017710) (lf 12080930868))) (node (node (node (lf 9597722763) (lf 100065759117336) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 118757658394692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332425) (lf 108857020432452) (lf 53332287332425) (lf 53332287332425)) (lf 140753327849660)) (node (node (lf 14161191059) (lf 139650191573046) (lf 14161191059) (lf 14161191059)) (node (lf 516147) (lf 91264028819464) (lf 516147) (lf 516147)) (lf 827427) (lf 3391789)) (node (node (lf 1269907) (lf 1080987063388209236) (lf 1269907) (lf 1269907)) (node (lf 12027664485213765386246) (lf 738668407435853838) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 15638241481) (lf 3490145)) (node (node (lf 26941055082509) (lf 891797948303196180) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966907023) (lf 747687703466000420) (lf 14966907023) (lf 14966907023)) (lf 132507192107241) (lf 15033983072))))) (node (node (node (node (node (lf 155655) (lf 17046683715) (lf 155655) (lf 155655)) (node (lf 90673421238059478307651620) (lf 1071941933398343700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130855441318030) (lf 1044925280483147812) (lf 130855441318030) (lf 130855441318030)) (lf 132507124990184)) (node (node (lf 3020005387) (lf 117657945423896) (lf 3020005387) (lf 3020005387)) (node (lf 101716973625493) (lf 135250333057092) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288921) (lf 1098987168514752580) (lf 6510288921) (lf 6510288921)) (lf 14093884496544902398014)) (node (node (lf 3556941843) (lf 123158187999296) (lf 3556941843) (lf 3556941843)) (node (lf 1548459) (lf 101158828245000) (lf 1548459) (lf 1548459)) (lf 1990885) (lf 3178801)) (node (node (lf 794649) (lf 10402881584) (lf 794649) (lf 794649)) (node (lf 15503794375) (lf 891790796914212878) (lf 15503794375) (lf 15503794375)) (lf 16040960235) (lf 3178857))) (node (node (node (lf 7158066364012550996100) (lf 918844280247222307) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 90170355908644) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716473473078722576) (lf 828753594659766310) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16443547829)) (node (node (lf 918828891648401540) (lf 8855301930079440338968) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 65424633258023) (lf 1044953871208480856) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827037) (lf 140753058463812) (lf 1827037) (lf 1827037)) (lf 17248952513)) (node (node (lf 47832446984211) (lf 16107044948) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953559213) (lf 127550328700936) (lf 12953559213) (lf 12953559213)) (lf 7047258181) (lf 3350935)) (node (node (lf 15369347237) (lf 130852286480392) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 81369229557780) (lf 48933703852101) (lf 48933703852101)) (lf 132507057823949) (lf 3539321))) (node (node (node (lf 1006706695) (lf 112159850332176) (lf 1006706695) (lf 1006706695)) (node (lf 26941189365777) (lf 1062940781927301158) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426780905495) (lf 5369266224) (lf 65426780905495) (lf 65426780905495)) (lf 1144050111280365750)) (node (node (lf 1140973577) (lf 139649520484396) (lf 1140973577) (lf 1140973577)) (node (lf 9076653869361651925158) (lf 76971182751752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761933) (lf 1062977062656868432) (lf 761933) (lf 761933)) (lf 3260681)) (node (node (lf 7896026202252887867526) (lf 8264961095818015064110) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17114325175) (lf 129749620490248) (lf 17114325175) (lf 17114325175)) (lf 7047274567) (lf 3293511)) (node (node (lf 11745419399) (lf 1062934733606715404) (lf 11745419399) (lf 11745419399)) (node (lf 5167996939) (lf 738672807629848598) (lf 5167996939) (lf 5167996939)) (lf 16175194347) (lf 10201096216))) (node (node (node (lf 891803995751956615) (lf 7527172381168909221904) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 16308953267) (lf 17180876848) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571222) (lf 1108015258624950320) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1693418338057388088)) (node (node (lf 9731948684) (lf 117659824472116) (lf 9731948684) (lf 9731948684)) (node (lf 12416639157) (lf 891795194289242120) (lf 12416639157) (lf 12416639157)) (lf 12986944728738600517712) (lf 3195173)) (node (node (lf 3825410057) (lf 8265060184905422045248) (lf 3825410057) (lf 3825410057)) (node (lf 680003) (lf 738667310071709708) (lf 680003) (lf 680003)) (lf 16577781927) (lf 3359063)) (node (node (lf 1400875) (lf 1062934733740933134) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 1153030366324899862) (lf 130306960629901) (lf 130306960629901)) (lf 62129856913489) (lf 12885450816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810742501865848876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846771849111306380) (lf 85222217875478) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843418185) (lf 90165322743844) (lf 62127843418185) (lf 62127843418185)) (lf 1990771)) (node (node (lf 95117487743115) (lf 6420241640352802766872) (lf 95117487743115) (lf 95117487743115)) (node (lf 6936804533563976614036) (lf 1062958374113345606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441666201) (lf 127550328799300) (lf 119311441666201) (lf 119311441666201)) (lf 141304358953183)) (node (node (lf 46732801155093) (lf 13422461000) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564827) (lf 118753161773064) (lf 1564827) (lf 1564827)) (lf 1990887) (lf 3391797)) (node (node (lf 303139) (lf 85222217662472) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 1071934784022380558) (lf 15503777927) (lf 15503777927)) (lf 15772246187) (lf 3244397))) (node (node (node (lf 2483101701) (lf 1080976073842098252) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943850287122169894) (lf 1044925283906158628) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 91264834371622) (lf 14430134419) (lf 14430134419)) (lf 8523800663)) (node (node (lf 1215997189231337482) (lf 918817892505059352) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 93696104730989123407855638) (lf 1062977065811017832) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 1062958370958999622) (lf 1827027) (lf 1827027)) (lf 3162371)) (node (node (lf 10256777044238889312274) (lf 139652339056726) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1548461) (lf 135247849619464) (lf 1548461) (lf 1548461)) (lf 7852564549) (lf 3473729)) (node (node (lf 125906229502117) (lf 698136016963354636) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 9076626827968315326484) (lf 48933166948361) (lf 48933166948361)) (lf 132507057627309) (lf 3359103))) (node (node (node (lf 1543626759) (lf 131951059927056) (lf 1543626759) (lf 1543626759)) (node (lf 62126769446957) (lf 140748629696550) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804250415315) (lf 108857020432432) (lf 135804250415315) (lf 135804250415315)) (lf 7986913385)) (node (node (lf 5435957263) (lf 109962840309806) (lf 5435957263) (lf 5435957263)) (node (lf 9076653868811560468630) (lf 1107963581577674760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1071986461069115472) (lf 1826911) (lf 1826911)) (lf 3244303)) (node (node (lf 1677910037) (lf 8264961099116549947444) (lf 1677910037) (lf 1677910037)) (node (lf 4362543153) (lf 17180524552) (lf 4362543153) (lf 4362543153)) (lf 7449927719) (lf 3490125)) (node (node (lf 127005875364007) (lf 140747891376140) (lf 127005875364007) (lf 127005875364007)) (node (lf 1925323) (lf 1153012774138593302) (lf 1925323) (lf 1925323)) (lf 16175194287) (lf 878307490654584856))) (node (node (node (lf 9739988966106397196292) (lf 8855355968876922372112) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31339638579221) (lf 972878684984377400) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 101160439021624) (lf 1777753) (lf 1777753)) (lf 17248985309)) (node (node (lf 1187982) (lf 105565330604086) (lf 1187982) (lf 1187982)) (node (lf 12416639129) (lf 140747554865160) (lf 12416639129) (lf 12416639129)) (lf 123709958095064) (lf 3326245)) (node (node (lf 119307280507029) (lf 8855401031261475225664) (lf 119307280507029) (lf 119307280507029)) (node (lf 46734412161093) (lf 8707691942095406694412) (lf 46734412161093) (lf 46734412161093)) (lf 7584161893) (lf 3391835)) (node (node (lf 11745468587) (lf 140747891392526) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097464460) (lf 140747555340310) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 62129722695729) (lf 13422362691)))) (node (node (node (node (lf 1335429) (lf 900815593925050414) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 1044920335768289302) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418129) (lf 1062939679261327396) (lf 62127843418129) (lf 62127843418129)) (lf 16577880275)) (node (node (lf 112709673787525) (lf 7379481339386699038744) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857884217955877012) (lf 140750777180230) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311374549144) (lf 135247849717828) (lf 119311374549144) (lf 119311374549144)) (lf 1153061708313116862)) (node (node (lf 99516071190661) (lf 139651399532616) (lf 99516071190661) (lf 99516071190661)) (node (lf 855787295240175770) (lf 135247849455624) (lf 855787295240175770) (lf 855787295240175770)) (lf 1925315) (lf 3359031)) (node (node (lf 1400995) (lf 8254783496) (lf 1400995) (lf 1400995)) (node (lf 48933166964805) (lf 8707538824106122330132) (lf 48933166964805) (lf 48933166964805)) (lf 62129722466349) (lf 3375473))) (node (node (node (lf 2483200005) (lf 83572547584016) (lf 2483200005) (lf 2483200005)) (node (lf 131404458746023) (lf 1107975678689460260) (lf 131404458746023) (lf 131404458746023)) (node (lf 48933972254741) (lf 1071947978161913894) (lf 48933972254741) (lf 48933972254741)) (lf 140204310421719)) (node (node (lf 9731956871) (lf 100067101294636) (lf 9731956871) (lf 9731956871)) (node (lf 135802505339063) (lf 1071986464089030764) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728667) (lf 140750776565830) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 118207768879251) (lf 7084360466799689891884) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523358271) (lf 1044943972181000200) (lf 8523358271) (lf 8523358271)) (lf 16443580645) (lf 3178821)) (node (node (lf 30239724199943) (lf 747682759690207244) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874249) (lf 891794095449096212) (lf 57729796874249) (lf 57729796874249)) (lf 8855504637150434525356) (lf 3473791))) (node (node (node (lf 4764917767) (lf 6715398548333900709904) (lf 4764917767) (lf 4764917767)) (node (lf 11216124835161333678096) (lf 10402529328) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135804250415303) (lf 129749620490288) (lf 135804250415303) (lf 135804250415303)) (lf 7986683961)) (node (node (lf 44531361882121) (lf 123156980039726) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655861) (lf 891794094777597960) (lf 3825655861) (lf 3825655861)) (node (lf 15101321431) (lf 9076861052532334362712) (lf 15101321431) (lf 15101321431)) (lf 3277079)) (node (node (lf 1677910025) (lf 9371954894725486215220) (lf 1677910025) (lf 1677910025)) (node (lf 1153027620231151800) (lf 1062977062656868360) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040927463) (lf 3293521)) (node (node (lf 15637880999) (lf 747682759824424974) (lf 15637880999) (lf 15637880999)) (node (lf 59928820162635) (lf 1107967979624464406) (lf 59928820162635) (lf 59928820162635)) (lf 140203773452463) (lf 11678277678))) (node (node (node (lf 9740205143287027277830) (lf 94568200896536) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 64325255864341) (lf 140749837656120) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288983) (lf 1062950674377605176) (lf 6510288983) (lf 6510288983)) (lf 140753864851676)) (node (node (lf 3422740499) (lf 117659958689846) (lf 3422740499) (lf 3422740499)) (node (lf 12953526425) (lf 90165322481672) (lf 12953526425) (lf 12953526425)) (lf 140752589652184) (lf 3309863)) (node (node (lf 972878684850667668) (lf 8855355999663247949896) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 97926681115941660810297348) (lf 9076861010750892507148) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175145191) (lf 3408225)) (node (node (lf 8633859947400709554314) (lf 85222083657748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13624729743) (lf 1153052356557783062) (lf 13624729743) (lf 13624729743)) (lf 13577312605488510795824) (lf 14362001475)))) (node (node (node (node (lf 1335431) (lf 1080971124630487086) (lf 1335431) (lf 1335431)) (node (lf 26941189316623) (lf 140747891458070) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192721) (lf 140748494864420) (lf 62128917192721) (lf 62128917192721)) (lf 7852679221)) (node (node (lf 918813498284261508) (lf 7379517368183718068248) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339772698647) (lf 130852286480464) (lf 31339772698647) (lf 31339772698647)) (node (lf 778323) (lf 140751984590916) (lf 778323) (lf 778323)) (lf 17249067201)) (node (node (lf 810731505810817156) (lf 131955086458956) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094074925) (lf 140749836845064) (lf 4094074925) (lf 4094074925)) (lf 8929278100447367282850) (lf 3391803)) (node (node (lf 10773348927598900822020) (lf 10402529288) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874311) (lf 747678907372978196) (lf 57729796874311) (lf 57729796874311)) (lf 132507057873069) (lf 3252619))) (node (node (node (lf 11074117765) (lf 98965710602256) (lf 11074117765) (lf 11074117765)) (node (lf 1071952929991475342) (lf 891803996086911014) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632852) (lf 1071957873766367280) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204310323383)) (node (node (lf 1187857) (lf 11543412780) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 1108016360619688046) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321741) (lf 1071975465952673872) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 118209782145171) (lf 7527172396562072010796) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575607) (lf 1107994367903711240) (lf 12953575607) (lf 12953575607)) (lf 16443547813) (lf 3293509)) (node (node (lf 10847144907794593103878) (lf 891797947766325260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15570903238) (lf 1098959680724140052) (lf 15570903238) (lf 15570903238)) (lf 110621361578709332567834670) (lf 783715955024183312))) (node (node (node (lf 13355835527) (lf 7527091316375616405520) (lf 13355835527) (lf 13355835527)) (node (lf 12282405043) (lf 130852286480432) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 1108004263508508720) (lf 135804653068487) (lf 135804653068487)) (lf 7047159865)) (node (node (lf 3288473609) (lf 105565196386356) (lf 3288473609) (lf 3288473609)) (node (lf 3825639449) (lf 1071938082556772360) (lf 3825639449) (lf 3825639449)) (node (lf 17114587351) (lf 9076870070726705397868) (lf 17114587351) (lf 17114587351)) (lf 3473693)) (node (node (lf 1677893641) (lf 8265105215404137693238) (lf 1677893641) (lf 1677893641)) (node (lf 140750441906360) (lf 1108015258624950280) (lf 140750441906360) (lf 140750441906360)) (lf 16577847527) (lf 3424597)) (node (node (lf 15570616484) (lf 891797947900542990) (lf 15570616484) (lf 15570616484)) (node (lf 59928820162573) (lf 891795194289618966) (lf 59928820162573) (lf 59928820162573)) (lf 1974385) (lf 12215148598))) (node (node (node (lf 11476770955) (lf 105563317338136) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 127553751547972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288981) (lf 972886377069330500) (lf 6510288981) (lf 6510288981)) (lf 134156258083004)) (node (node (lf 14161207443) (lf 109964048269376) (lf 14161207443) (lf 14161207443)) (node (lf 417835) (lf 891803990382395400) (lf 417835) (lf 417835)) (lf 843843) (lf 3457325)) (node (node (lf 1269899) (lf 1144037459110920276) (lf 1269899) (lf 1269899)) (node (lf 12027736542807803314182) (lf 738668409583337486) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16175145161) (lf 3514795)) (node (node (lf 59926672416805) (lf 85222083919892) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040648847) (lf 828752495148138532) (lf 16040648847) (lf 16040648847)) (lf 141303419363565) (lf 16107462768))))) (node (node (node (node (node (lf 155659) (lf 17047249022) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651596) (lf 140747891441684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130856783528078) (lf 1071946878650023972) (lf 130856783528078) (lf 130856783528078)) (lf 140753663541484)) (node (node (lf 3020038157) (lf 123155503644696) (lf 3020038157) (lf 3020038157)) (node (lf 134702591025317) (lf 17181139012) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973286937) (lf 1107994367903711300) (lf 5973286937) (lf 5973286937)) (lf 14093884496544365527102)) (node (node (lf 5704425491) (lf 131954281152576) (lf 5704425491) (lf 5704425491)) (node (lf 1548443) (lf 4563795976) (lf 1548443) (lf 1548443)) (lf 1876163) (lf 3244337)) (node (node (lf 532497) (lf 85221546491912) (lf 532497) (lf 532497)) (node (lf 13490512007) (lf 972855590743834638) (lf 13490512007) (lf 13490512007)) (lf 15906726059) (lf 3211625))) (node (node (node (lf 1089541) (lf 918844288233209928) (lf 1089541) (lf 1089541)) (node (lf 34637770711055) (lf 891802896575283236) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461164236816) (lf 91264834207782) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 134706416615604)) (node (node (lf 1171471) (lf 7896107267041817853976) (lf 1171471) (lf 1171471)) (node (lf 34638307581975) (lf 1062968269717995608) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810643) (lf 1108015258624950340) (lf 1810643) (lf 1810643)) (lf 17248821441)) (node (node (lf 47832446984199) (lf 17046683732) (lf 47832446984199) (lf 47832446984199)) (node (lf 1581245) (lf 129749620391944) (lf 1581245) (lf 1581245)) (lf 7047258149) (lf 3375425)) (node (node (lf 12148056197) (lf 134150821412872) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874309) (lf 1062930883168043028) (lf 57729796874309) (lf 57729796874309)) (lf 132507057823917) (lf 3187075))) (node (node (node (lf 1543577607) (lf 9664364560) (lf 1543577607) (lf 1543577607)) (node (lf 62125695688749) (lf 1071947981182058534) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 118753161936944) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1144050111280234678)) (node (node (lf 26939175854089) (lf 98967723868206) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651925142) (lf 78070694395912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 1071984262045827152) (lf 15101305037) (lf 15101305037)) (lf 3293449)) (node (node (lf 963870386017198214) (lf 8855256906177794457646) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 17114325167) (lf 130849266335752) (lf 17114325167) (lf 17114325167)) (lf 7047274535) (lf 3342663)) (node (node (lf 12282290311) (lf 1071941932861472780) (lf 12282290311) (lf 12282290311)) (node (lf 1679563) (lf 747680004737122326) (lf 1679563) (lf 1679563)) (lf 140203907735783) (lf 13087473688))) (node (node (node (lf 40133315338247) (lf 8855337954478412857360) (lf 40133315338247) (lf 40133315338247)) (node (lf 16308920467) (lf 101165472186424) (lf 16308920467) (lf 16308920467)) (node (lf 9076770979996205891734) (lf 140753461166128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1693417238545760312)) (node (node (lf 9731948684) (lf 123157382692916) (lf 9731948684) (lf 9731948684)) (node (lf 101717107974297) (lf 82468740972552) (lf 101717107974297) (lf 101717107974297)) (lf 141302345490649) (lf 3227941)) (node (node (lf 5972893705) (lf 1008911876090396736) (lf 5972893705) (lf 5972893705)) (node (lf 1630403) (lf 76971183046668) (lf 1630403) (lf 1630403)) (lf 15503777959) (lf 3424599)) (node (node (lf 3154485291) (lf 1071941932995690510) (lf 3154485291) (lf 3154485291)) (node (lf 129757137707210) (lf 1044917583902015510) (lf 129757137707210) (lf 129757137707210)) (lf 62129856913457) (lf 13087801408)))) (node (node (node (node (lf 1106053) (lf 918828892922937388) (lf 1106053) (lf 1106053)) (node (lf 1062952877763674276) (lf 85222218039318) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388905489) (lf 891802891542118436) (lf 44535388905489) (lf 44535388905489)) (lf 7986913395)) (node (node (lf 112709673787531) (lf 7084324427007554584600) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424759972) (lf 1071965573368102982) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622395033) (lf 129749620490308) (lf 123709622395033) (lf 123709622395033)) (lf 1153061708850118878)) (node (node (lf 5704687637) (lf 117661166649416) (lf 5704687637) (lf 5704687637)) (node (lf 1466539) (lf 127550328537096) (lf 1466539) (lf 1466539)) (lf 1892547) (lf 3424565)) (node (node (lf 319523) (lf 90170355646472) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 1107963581578215438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1071986469458493610) (lf 3162479))) (node (node (node (lf 4630585349) (lf 1144026468625399884) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122169870) (lf 1062939682415673380) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309182611) (lf 891803991053746214) (lf 16309182611) (lf 16309182611)) (lf 8523800631)) (node (node (lf 1215997189231337478) (lf 963853888913047576) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 101717107957927) (lf 1071984265065775208) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827019) (lf 1071965570347958342) (lf 1827019) (lf 1827019)) (lf 3187075)) (node (node (lf 84023517546404981246148614) (lf 131956428636256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 17180426248) (lf 1564735) (lf 1564735)) (lf 7852564517) (lf 3506497)) (node (node (lf 125905692565637) (lf 698139315498287116) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 891794094777991188) (lf 57729259970569) (lf 57729259970569)) (lf 15906676941) (lf 3383707))) (node (node (node (lf 2617368583) (lf 139647641436176) (lf 2617368583) (lf 2617368583)) (node (lf 62125695672337) (lf 101165472088112) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748119) (lf 1107994367903711280) (lf 119311441748119) (lf 119311441748119)) (lf 7986913337)) (node (node (lf 44533509398543) (lf 112161863598126) (lf 44533509398543) (lf 44533509398543)) (node (lf 1515577) (lf 738671705165299720) (lf 1515577) (lf 1515577)) (node (lf 6510338135) (lf 1099008059235991632) (lf 6510338135) (lf 6510338135)) (lf 3277077)) (node (node (lf 13745439023113) (lf 7527136372163099492404) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806208975238779568176) (lf 1044953867785797640) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7986798663) (lf 3178833)) (node (node (lf 8486322024707295297670) (lf 698139315632504846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663115) (lf 828744798566744086) (lf 1663115) (lf 1663115)) (lf 17114718443) (lf 89620398899224))) (node (node (node (lf 79791760533807327459983364) (lf 9371864802941729341456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 29140480991253) (lf 1044936279022436408) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348821) (lf 1062950674377506872) (lf 53332287348821) (lf 53332287348821)) (lf 17248985277)) (node (node (lf 1187980) (lf 109963377180726) (lf 1187980) (lf 1187980)) (node (lf 12953526453) (lf 90163174998024) (lf 12953526453) (lf 12953526453)) (lf 1153045214564942040) (lf 3162407)) (node (node (lf 119309428007063) (lf 9371909865326282195008) (lf 119309428007063) (lf 119309428007063)) (node (lf 46734412128261) (lf 1062926485121794060) (lf 46734412128261) (lf 46734412128261)) (lf 7584161865) (lf 3440987)) (node (node (lf 11611234443) (lf 698140415546802196) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097464460) (lf 1153049058022850582) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 62129722499121) (lf 13423370312)))) (node (node (node (node (lf 1597573) (lf 900827139535339566) (lf 1597573) (lf 1597573)) (node (lf 1062952877763625100) (lf 1062934734277804054) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192777) (lf 1071946878650286116) (lf 62128917192777) (lf 62128917192777)) (lf 16577880243)) (node (node (lf 112711552868493) (lf 6715425574329711493144) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424645268) (lf 118757658394704) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008925627905540248) (lf 17180524612) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1148553160883421374)) (node (node (lf 810731505810817156) (lf 13690896460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362575925) (lf 101159633616904) (lf 4362575925) (lf 4362575925)) (lf 1925283) (lf 3424567)) (node (node (lf 1466531) (lf 101165472088072) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 1153003977911222292) (lf 57729259987013) (lf 57729259987013)) (lf 110016382146554406048989228) (lf 3408241))) (node (node (node (lf 4630683653) (lf 6346364587667236257808) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 140748495478820) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 8707908129171172032550) (lf 64327135043605) (lf 64327135043605)) (lf 140204310421687)) (node (node (lf 11745239183) (lf 105564659515436) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 1108015261108060268) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 9076861042636729712710) (lf 1663131) (lf 1663131)) (lf 3449251)) (node (node (lf 100615582834823) (lf 7527082324569524437036) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228309039) (lf 1062958370958917640) (lf 4228309039) (lf 4228309039)) (lf 15638241445) (lf 3195205)) (node (node (lf 56628540203047) (lf 85221546786828) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745161) (lf 972858889278717972) (lf 57730333745161) (lf 57730333745161)) (lf 1957999) (lf 3506559))) (node (node (node (lf 4765048839) (lf 7527055287578597376016) (lf 4765048839) (lf 4765048839)) (node (lf 11216124835161333661712) (lf 118757658394672) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 119311441649815) (lf 130849266335792) (lf 119311441649815) (lf 119311441649815)) (lf 7852597337)) (node (node (lf 3288473613) (lf 131953073193006) (lf 3288473613) (lf 3288473613)) (node (lf 4362543159) (lf 81369229328392) (lf 4362543159) (lf 4362543159)) (node (lf 1843423) (lf 1153056759033544792) (lf 1843423) (lf 1843423)) (lf 3375389)) (node (node (lf 3825410071) (lf 7896071254737473241142) (lf 3825410071) (lf 3825410071)) (node (lf 1153027620231151800) (lf 1071984262045827080) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577798375) (lf 3342673)) (node (node (lf 15637880997) (lf 85221681004558) (lf 15637880997) (lf 15637880997)) (node (lf 44535388921869) (lf 140747555078166) (lf 44535388921869) (lf 44535388921869)) (lf 16040911023) (lf 11677491246))) (node (node (node (lf 9740205143287027277828) (lf 95667712540696) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 64324987297813) (lf 108862053597252) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 1098979471933440056) (lf 5973401673) (lf 5973401673)) (lf 140753864851644)) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (node (lf 864792845495992472) (lf 140748494503944) (lf 864792845495992472) (lf 864792845495992472)) (lf 843877) (lf 3326247)) (node (node (lf 118759605084310) (lf 1080973869248577608) (lf 118759605084310) (lf 118759605084310)) (node (lf 97926681115943859833552900) (lf 1153056753933271052) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15638257865) (lf 3440993)) (node (node (lf 1417261) (lf 828747553519894548) (lf 1417261) (lf 1417261)) (node (lf 16040681615) (lf 1153056754604359702) (lf 16040681615) (lf 16040681615)) (lf 13577312605488242360368) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 1144013272338382900) (lf 1597575) (lf 1597575)) (node (lf 61026184060967) (lf 747687708499165220) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396644407632368042000) (lf 8781695104366632828964) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7852564533)) (node (node (lf 7527046280383705464964) (lf 9371765728147973521432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424767508519) (lf 134150821412944) (lf 65424767508519) (lf 65424767508519)) (node (lf 778315) (lf 1062977062656868420) (lf 778315) (lf 778315)) (lf 141304358904033)) (node (node (lf 98966046916740) (lf 139651667968076) (lf 98966046916740) (lf 98966046916740)) (node (lf 499765) (lf 108856349327368) (lf 499765) (lf 499765)) (lf 1876069) (lf 3473723)) (node (node (lf 88255274414894044026257412) (lf 118757658394632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453641) (lf 828743699055116308) (lf 44535120453641) (lf 44535120453641)) (lf 15906726093) (lf 3408249))) (node (node (node (lf 11074183301) (lf 100065222246416) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260750) (lf 91269867634726) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400518164) (lf 1107986671322202160) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140204310192311)) (node (node (lf 9346855575561) (lf 117659287601196) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322647) (lf 140753461534830) (lf 135802505322647) (lf 135802505322647)) (node (lf 794717) (lf 1098997064119550032) (lf 794717) (lf 794717)) (lf 3178761)) (node (node (lf 819738705199775878) (lf 918828887621337132) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953575599) (lf 140750776483848) (lf 12953575599) (lf 12953575599)) (lf 1892455) (lf 3342661)) (node (node (lf 10847144912192639614982) (lf 85221547048972) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127557845983430) (lf 1107966880113098772) (lf 127557845983430) (lf 127557845983430)) (lf 13503521126143666995246) (lf 918841536031588368))) (node (node (node (lf 11208417415) (lf 9371765723749927010320) (lf 11208417415) (lf 11208417415)) (node (lf 12148170899) (lf 134150821412912) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 1062977062656868400) (lf 135804116066455) (lf 135804116066455)) (lf 1693418338862825560)) (node (node (lf 5435957257) (lf 109963242962996) (lf 5435957257) (lf 5435957257)) (node (lf 4362543129) (lf 140747420631048) (lf 4362543129) (lf 4362543129)) (node (lf 2089183) (lf 9076897092324469669996) (lf 2089183) (lf 2089183)) (lf 3490077)) (node (node (lf 3825410069) (lf 8855401025763917086774) (lf 3825410069) (lf 3825410069)) (node (lf 565315) (lf 140753326931976) (lf 565315) (lf 565315)) (lf 16040911047) (lf 3473749)) (node (node (lf 127555698213028) (lf 85221681266702) (lf 127555698213028) (lf 127555698213028)) (node (lf 59928551661581) (lf 82468741349398) (lf 59928551661581) (lf 59928551661581)) (lf 62129856946281) (lf 12214362166))) (node (node (node (lf 11476787339) (lf 109961363914776) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593222676) (lf 129752774836292) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385289) (lf 1044943972181000260) (lf 5973385289) (lf 5973385289)) (lf 2089087)) (node (node (lf 14161436819) (lf 112163071557696) (lf 14161436819) (lf 14161436819)) (node (lf 11585104751533025017898) (lf 91264834125832) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 106994141370981130044981282) (lf 3506477)) (node (node (lf 1279072875734794252) (lf 9371954913417183887446) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 98531217821732469624815622) (lf 747675608838094862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1080992019110461640) (lf 3195235)) (node (node (lf 59926672416781) (lf 972862741596012564) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845455) (lf 90164517273636) (lf 16040845455) (lf 16040845455)) (lf 141303419363561) (lf 16107044931))))))
set_option maxRecDepth 524288 in
private def p25670 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c3bf87930dea1b440048bfb0a93063c2a882a9037d00262ac836707720e3c22a8c1b08ae2f1400482a1001500262ac836707720e3c22a8c1b08ae2f142208009001707546044009808e0564327812f1832307400580090a6a15fc2ee85ff182e160c2a485bb0c5613fa306cc151826303c6f48c13009637dc03886c70ee21bd430682991bea2fec2ad86c90e4a1d1c1b08dfb178a374c60d8dff0a96305c60e868b0bfe070c1b085db0a260dec22086429bff37dc6ba42e1869a0b826fdc04b1bee01c436387710dea183414c8df517f61b2439287931bf6306c6fec54f1ae937d60c78553037d18360258df700e21b2439287930e8e0d843068bc51ba6306c6fe8d708c1b1b1c3b887090d921c943c986c10f521cdc3bf86bf0f4e18346048de51be935c66c88bfa8c1b0d843068c1b0a9e35c45fd8c03069a156c0c98c03039e086412a82510b2a0dcc606460d86c2155c6fd845917f6191c324818f0aa6183427f8583182e1a2c60e4dfd8ab6064c1b081cf0432300c60e8dfd0a96305c345864708820dea6fec36106fe1104323867f0d16305c2c185e30b7937ee2ad8193058211640e78647043219fc6018c1d0d16305c2c185e30a9616f26fcc0711bef00bc6064d85831e056414e8d8500e937a66078c111bde30246f48df583aa2fea6f4cc111bd2303a6f9c5ff183937c610e81bc9bdf012c1b081690caa196c03a8c1d1836306436486c70aae184439287710e8e1bd46f58bfb1bda0b046f08bc49bdb0d843248da70882305c2a5837e9bd70d840c78553037e0dfc14c84410c9137a602581671bcf01d46f2c6c91bc71c943a38d909bc3110c1bd4297831e055c14e8129052e06fa6efc7710de9114e28985da889f114c22784b89bbb35b43c24ddb81ba300a256c21f037911a61af852d08660dd2233c467095a11a26ecc43506e9375e24c8383092537560aa80728de70aa437948a782b6110c4534dd38a9e11141bf42cb80e60b263b886c682570b2418482ca809b013409540a5831a0292379c18f0de537461a08cec9b9f1e743664dcd88ae0e3a6e5c013001e04fa6e4c00f02811bce2a38053037d0a5e37987910da90a4e14b83030525371e26b84f0828f12941a286928287051c00d81429b8b0f1c201479b89921a8c27846fd8f361bf26e1c1e7045d370603d809a9b7f16dc2004dbd86860b0a6ddc51b004936e607b81409b6f140428185da99eb08bc3348cf49b6b1c943c5419b831a00c4100819a9b6701ec05d464b8c22189a323c6470a1a192a2efcc5518ae177c6294db1832636be2b281ce9b5b131c6ac4dab867e34c26d2c4a50952100227ac1891b4913ce27a84a509e51c8e3dc82ff0e661c8a6d4c2ad0f661c5e3d18716913f18c4316889e9b4f157434586449b4b06044434da38c8a190c16084628d6706243594da1830e060443e4d9f82fa02726cec19503de00926bac04b1ae9366e14f81be9b330cfc1a94d97816a03b26cac04b005a35d26c9c6bf0d5f1abc3a08d8e9b23154c6c7c36106f936362588402959303345644d8b860e0c4c1064d898326158428e4d87831e0554154806d1b0b06fc6c1ccfb0d7d360607e844f086135fe03886e58dca35f63d486c08e0f1e743834d7b8ae206f46bcccfb0f091d563b887548e0b1e9c3824d779ada1d3a6bac36106fa1eb603887410f4e1afa3acc7ad0f5e1d626b9c1ed04711d763d1875c9ae30d840c786ef0e8206fc318837e833f0634690819e8f430ccc1a746b78d6e1e826b7c35f06e535b63d387409ad712ac25b83e89ad306340cd4d6781a2037c06e8b669acb016c6ae4d639ac226340a6898a9ac305740aa89ee9abf15542bf4d5d80c6100a6adc35f0a4a0e9c1b94d5989ae13b26abc613097102961388527006a0672050c0f70231004605080110149355626e863f0d25354e334862d0d01354625d847b09c9228e1a086948d6706040c388a286bb132c33d41218cf219ec30885390a39046e08d801302410d6e1ae830106b51ac600686b30d61353e67887729a9b0d1c34b4d4b8a4e066a348c3450d21352622a838e9a8f099418a4d4584ba0b126a1c0f702891e3e3d3878e93cf279c25c473d8ee21cf26a0c7a90dc934fe30886489a7b09a417b46ed81f20c5235ac6b50dd902060be80809a77131c69cc3c707d134de0d180249a6b064c0e74d3381ee04fa698c1ed047d34be17a8d169a5b064c2b381ce9a570c9c1ac478d8e761b3e3c886ce8e271e743c646bd8d7a1c4a694c4c9065619ea693c7a90e6d1d963d787649a4b1b643ba46fb8f561bea3b4c77d0ed1348e35b87669a431cf43b886ea9a3f1c3c3d186da9a3b1cdc3d487868f331e642fa4d1b83da08ea68cc5570afd1e663d687af0f291ae635c87989a2f0c941a94ced85e233b268ac2db069d344e0ca8197062934460f6821287970f2c25c4d0f865a16cc33e46d98f561b62686c1a106520832386c7ab0e19342e1b4836b0971342623884290879341e21484489a0b09740f683290629340e21884b89a03061c4214cff85da05da67ec6e319f71e9c3774cf98f720d3c398c6bd0e6133d667a868699ef08bc67ac7b50e071e6c38147018f5e1c02679c0f7004933c63d787ac99df0bbc676c32306a533ae194820e99d31eb43d787268d771aec36f43c987920f9a673c58f062612e2672c3cd0801) (q (ReplayFast.packedGroup 6 0xe4460982510ab215fc60480630caa2f1402382bb18360a846fb874506ce0e3c2208a2916fa031c03686bf0f4e1b2c368812f000e02ac1108dde945300241c88c1304a2156460480630576306c1b3838f0896136c51483f5097237943368c1c881303740364405880a12bc20447a98f4e1b2a3b8c70504a509461288c0e8e6f16fc37b87250f251c6e29a8de48d8f1ebc38d82fe8b031b543c886c484a3002457a839918190026609800904a2366c02e8b7d15ea01845e2806317f6010c6018de11822056c063837b00ea0aa436086c718361ea43b887370dea35c427b85809bc3300c1dc818f0ab2031c10e8df90d8e1dc437a8d71037215442a682991836305c22a86470c92172c282857e9b3701840318af5008601745be8bfb18122f140ac829d18060dee0c780c7043a01d46c181b886e70d04350835884a3304c0048af506e62fec607855306f6300c02c8b7d0086031c1288d71831e37c21bdcaf5178a05541bd4b6581ba01d21bdcaf51bee010c03986c90e4a1d1c0218c0f1ae20dce0ea8c0f15ea0dcc604804306f6017c5fd8df702ca366a1bdcdf71812010c5e28b6506f62fea5b2c1591bfd0dee6048bc502b237dc021800f0036016c5be80c500de04641bd48518a6616142fd85b484eb09d421b811086f7156c1b080430d821b243d487250e6e1d1c6e98c1b181a0dec2208850908713dc6c7437b8d921c943a3836106f50dce607804306e6017c02c8bfb15ea2df40a580c51bcd0dce6078373108521465cd8851183214b421b837490a314d430886270c920974195828c86e72f140a58af51812010c1b98df317f637b437787a70d7e37dc0394373978a052c57a8c0906c2010c007801b003237ec03a8bfb0d92016c0e387250e8e374c60d83731bc230421b9caf5029601d436087a90e6e300c2bb8c091bee123460686490c22185c60c852d06ea0dcc21b83d1173603b41a6809d023e2d94147808b06460ca442848439086303a6ffc0731b0637b26fdc5531b0937ce02d8b7d018e300a421cbc502962bd460480431bee01cc36387710dea37b45fd805b16fa300c063804318122f140a58af51bee01cc36387710dea37b44218bfa9bdb0a746fa484380b603b4421400980122bd26f4c34119dd378e02b8df51bc61bda6e7c37f088212523a1c0ab1b9e1d0a6f2c64f18311c1638286ee9bbf37cc60b4ddb8f4e1b42004cddb0011373614e81be9b3737940394d7d878e101a6a4c18f1b351d160ac8169178a195460845978b06165a346c289023519ce01d8cf28cab15641b383b91b9913ee2878511004911761b082a91ba637d46ef874485770d9c2ab83b91a91002e2a58d8e8013304c005800883e713246ac400b89f613dc6f682bb0016306c28f8de91bda07cc32a8c10801713dc6f684fb00160aee5fd80491af9002e005851f1bd237b40f98c1102d201d436087a90e6e064c28f8de91bda07cc608855906ce28a4606852d1832184428e85850b0e19cc15d8d2d0d1a191422e8347057b19ac34a42bb85760af418a41f38ab20ee40f94def89ee35d26f6cc0f09ee37fa6f4cc150a52303232ac1d50caa30223bfc7a90efe13fa27ec15d1735073e01080a28013304c00481cf09fa306c6f48c0903aa2fec0c780490aa235f66fc86c70ee21bd46be4d9b8aa2366a6f4cde9182213f432a8c1a80eb01d4000807689fb37a46088ded17f601246fc86c10f521cdc27e8581181137b60058de9182213f632d84fc9bd315641dc853303e51c660b58d42839f304c0e7800883e707cc2bf470983ee16d2306c08301dd073e60781cf181207545fd8df705c3154c6ba42518dde1e9c35f8df8839f012c6fb80710d921c943a38d71009637bc6088df700e21b1c3b887090e321b2439287470d821ea439b83610a66064c2ad82e105320b5c0e782191806094412a81f70bba30341b983d10b6a144c2c28c170a960dfc60e86311bda306a170c2e11836193c27ecc190cd63072170cc031bee0d8427e82e1029605640b08bc5173611646a142e186c23034170837489fb37dc606837518060b045e2815905c330743358c190c420b820f9c601183900266098c150c1a002460881f317f6012427e8c091bf21b1c3b886f50d821ea439b8049031e160460d85511afb06f46be8c17043e300a2c0cc0d06be00bc1ba8469086a160460c8289173535f61fe8b7d043a300a27ec009182201240b480750d821ea439b86c70ee21bd402486550cb6307460d8c190c2214d427e8299053a1a3422f8bc489fb063c2ac81bf0a9a305c2ff868b0afe0e0c32141f38016064c60a84fd03e634b2681c0b701d91a362ac86490c2230342c68c1883e730540048c110ab20d9c32a865b183a306c60c85350c22369c28e81f30cdf0f342c7462b87fa03b22ddcd7d0e6d163601784688b0300bc2348c190a6a192a27ec299001230440b481930ab20d9c32a865b183a306c60c82c105760af429a8611178a14740238c0300ea1b0436486bf0f521c943d387370f261b442c084fd0b1a04bc6fb862a8b1b28a4078866d0b76116c22e84b90b1a19bc18a45bb8c220d9c321868d079a340a2c0c581183630643088c1d0ab216ec22081308b77190c33f868b182e178c2dd462b88e20dd460640098ab20d9c1dc838f08ae11545e28c1b008e37e436086c90d8e1afc3d487250ee2) (ReplayFast.packedGroup 6 0x353625884b7080516fe11085be80fb01f40fa4d4b91560f6c6964d4386820d6269fc4e3084934b660784209a1f10d41af4675899219d2682c61500ed307e3c28b7c97f713f42f88bfa8e33363c2f28718983b35b444e4c1b898e0f9a455c033115530663088076982f14b41284c158bfe15fa609c1930049304627b8d6e981f1d4c39c4c0d944e12e2604c3db1add210e4218d6e980734745be4bfb9af22df25e2cb7d0a4a00dc3c38d2704a1125e26b849689fb013c27e4b9b8a8e06f23aac7550f112df6292857095eb157c1c74a298be217a460f48ab87b6356a454c0510f5d1eae3d5889c914f131c27847af913a154c10e87ab8e8e1bdc0de478b9ab2135c3c547a789ae37123d1c29902911e762b3838e8f0715641c7478180ae37aa1becd0b06f915962b28da28efb011c6c342978a8e0a5a3adc5470eb50dd62ae83748ef7011427e476d809235c222ec05708b91dae02b8dec8e6706346a5437189a6354a0cec18d03390d7e1af837086ef0d7c1bb41c1831e07020dcc18f03710dfe1b0837e837b063c0de41bb831e06ea341c6690d051a2633486888d0b19a434246818cd21a021c0c36107011a1e334868688bf0eac22f46e18e661b823b0c77d0ef51d363be87608e4b1df43a646c98e4a1b22387c7a30e1d1c763d5871c8d5b1eac35647498f561d22251c7af09451c563d787148ea71e743a9400d8f4e003227fc78309fd1c7e3c084fe89471dac251471d8eda128a17fc71f05fd1ab638e82fe801b1ab4006400b80a2002a450c0571be9066e295819a86d70dac6c0489d80ae364244ac33f1a2d04060bd810083eb06540fa41b1832206c21c7c367071d10c61b584308cab137c32a46cd8ac61b32434c3451aa91e4e0318d2c8f23132c6874217861e0c2c162421184220c1410b478b8952101a3b7c5cd0c09117e01b845e81d702dc07547218686341236fc6df05fe1df4390411d84d2047237bc7250ded0abe15783148ecf0f1c1f640778aba01da3adc18f043e179c6bd47458b0a339238ccddd0ae11bbe6ed87848dab12cc23546c5878e1002321c457092916f63d5875a88bf0d7c2928dd88813159415c8d3e86fb355c25c80fd08610dd6229864284a30d7c1ba41bf831e06fa05fc18f0a8e373203bc68b0c85002605f8070800f300c3628af5001201dc2208251181e001c2b481dd06fa2f1422f86d5000d0df600383b702b62d9400386d5088209446078063000e0edc364872506fa34b410c87930f16159c0038657183230743088da70c8a305c33f85410bce16f427c857086fb0df40034251800e0edc1b0854500960dfc0b3825086fb0ae436a40778d8a0df40038af500120edc2b481dd00c61bbc5e282b708121c943648719173600ac0b180dd00ed1d06015816300e5102620480068ddf018c00383b702b62d9436487250813102436ac651183510263c9840886fb001c57a800908da15a460783bf0d8a077402580070a8a0d841db86d51736058c1be46d5800e0edc36a88a7178a017c15b8d428dab012c003854506c20edc0a5816b04a22f14221837e8d8b001c004865d181112b60c784ac8b83111c25187670f461dba27ec5471ae102ae29285410bce15c2004cc11000e15a40f181dd00122f140b782b70156115c0a140ab800e15a40f18009178a077457a8c0f077a02aa1bec25106f902ae0258007074615141b082b702de017c05584fd08820dfc3a087a70d7e05745cd80dd00e2009c05044fd82de051407b84fc8157012c00383a30a8a0d840b782511b9d002657a815515ea011c003856903c6077400483910156018c606802f00e61b24392878b0f26170460d8455081117060038c0d0a4a0e442a185710c9a17b460e8c190cd63052204c193000e0ae46d786470432176433f8c170a82179c2e040ab8012001c2b483bc809b1b246da857080132bd4003856903c6077400482990812303c1b380630ace34b41c784db0882115460d86550d8a2e6c01580f301560132368cdb50d91013602380730d7e1e9c06e86d1009a2df405b862f10d11b160038171015618bc45546558bb23532204c047000e0d842a283a304a2374c1bf8c1b0882159469f86471832148c2048b9b005601cc3648725183a1e2c34585710bce305a204c1710929094600383a30e821e9c35f8b648013011c0048b9b005603cc1288c0f06ce018c2b3838f088204bc36a87910d8a1022128c009173603cc0158047000e0e8c03986bf0f4e1b440944009800e0024055c3af181900260b8889d05d2070c4508895183a092445486a30931001e57a8c1304a200240038bc500c2195405546cb9b0601b2003c6ef000e00241548c1b01561bbc14c80070092063c60982510ab200241c882bb08aa0174324864716fa14142bf85cb18061b2c60b821d0a9a06f2377c2510012304c60683ad18221bbc5e2871b80c21952377cc03181a00bc0038049031e094438d805d16fa031c10e81b90dde1e9c35f815500d91c6e0048c13181a0eb460880070092063c12882bb1836154438d81be87f70fec25c471b82aa37dc37787a70d7e001c0248408815702ac60846cd86ce018422f838e8d971bc43ce86cd000e01246098251057601745be80c7043a02ba003cc1317f607540ec8af5000e2bd4608800901570eb460640079806304c128806318120aec60d871b0012))) (q (ReplayFast.packedGroup 6 0x33547058d569b2b00041dc8ddc9aaf2d7401583f89aa703145ae43f99b46329a001c00319b60fe470848378a5e09dc03686e503390fe61fc8b5d172231946a98c21106e2fc40ac8d5704d209c408d8bc0906f2d740b28b5d18ca354c6108b91018e0fe46ab826904e22f0407b8ce116ea08440fd80e9106d0476298811c9aa7000c0e98cda87f3329c0018cdb16ba2e4463280c7008a0fe466f8e1116ba00bc70286c11a8237fc70a43f996ba00bc5c8804518ca031c0a580010ac20fe40018cdb1b2a01bc3608d4103a63084298803116ea000c66d8d5316ba00bc5c8804518ca031c0a580010ac20fe40018cdb1b2a01bc3608d411a4e35bc1e8800319b6074c6108d691b9b07dc07680109b2b14d41c8857e9aaf2d7401680c7008a01b43608d41033a14c46534d538a623852670c03b023d000e0018cb71aa62d745c8804518ca031c653802f00e233442f885250d82349c6b783d304a21304361875307f22ae4212847d0b8203b4433838310e5170626784290b81000e653854516ba0e8c6328b91018e000a1fccb5d17223194063804507f2365255bc52700610fe62ee8b5d194e0ebc017852500e21b0436182c91a4e35043a9878904a22df42a28cb700023384653852516ba0ebc2b48ab71b9a30840e88c790cb2337c29e836707f217141f98d890cda355a6e6c00119a22d74653802f0bba06640ce81e30c42337c33686a31b9a0f042e68dd705da1e4a6e6c06300022adc3ce83f3084a112c23e8cd49b2b000466d85ff19c10136293804c8b17162c0fa4cdd805e01ca5b2c5130a06189a27cc5270a82179c6e68030801300a4022800880032d9427c8b7519ba000466d854119a217946018ca69b0f03440384d7b808e00a46ea404d809a01c26a9c71916b92d965ae80010e32336a225c451089612e227cc00119b62d7427c8719876a3342374c6e9033913e666e800119b615045ae84f91842149c38c8c650bce15c43c482c916c91c660008cdb09f230842938cdd0a821c646a982c90f1236542b8471982961c6465b8b5d008e01245f88c3902ce059466a8c7908ae0fc26a9cdeb0f1f2d746f3807089f337ac5ae8d531722011427c80710b7f031c63244f99aa62e4466e800119b6150435f82c90f1e1e2463285e70ae213e42df4d539aa61c6465b807b1bd6319466e800119b633442f2805d0a822d74070860510ce0e0c6c38789059201c403a80470092052c5f88d7b1871354e6a98bc119ba000466d854116ba02f466885e502ba37b403a4d53807a06446f58719196e0d9c66e800119b615045ae8e13172201ec02e802501ee2fc40238de700e20b243c48d529bcf379c6684e139bd631945ae804519ba000466d85410bce031c0388ded85921e245be8ca69bd738345ae4de781be2d726cac5e718c91c666688b5d009633740008cdb0e32149465347198a821c62000cb5d18ca037400046738a62368a000c001196e379c66e8001196e31943398d81187119ce66e8001196e152c5ae81d31b2a3082001c02f1ae900060018b5d19a237ac000804700922fc461c871b1bda33541d980750d82349c6a08ca71c2a33445ae871b19aa0ecc0c9805d06ce30247098b75178201ec3394deb99ba31945ae8deb178200ac6f8806d0d7e33ec2568c390d8235046538e131c2b074c6104e138a623764708c1d518f137ae6688b5d1c2238346f54e1196ba0ea46534deb98ca33740018cd10bd201741b38b5d00e21afc3618cfb0e0e1d4c2568c39032638445ba807b007637ac01280f717e1384621083db194d37ae0918cdd18ca12b461c8193000633442f4805d0ab20d9c03d803b1bd634d401281d304c6075416383010616083c2108e0987a2028a1fdc3f507f512b62a684ac9bd700ec6328cdd000633442f4821904a607dc05b8dc08007319466e8b5d1722000c63c8deb19f638240ea8c389c1f10843a986c29bd7000c63c8e0f16ba319406380450d7e01c40368ca71bce32dc5ae83ad19aa1c6c6f54e0f96ba00b40eb8c2080072d740018e0d805e329a705c3b319a138262a6876c9bff09cc6ff4e078a6a15fa001cc6519ba08845ae80c7008a381435f87a9000538165ae807100da05a40ac8cd517e21c6c6f28cb69c070f44700c5311add37fe297819c981314c46044dfb8a9600a406a8d749bf3097416346e98dd204426fbc0df00e137d62a68049019208a46f9c0711b0606f26f8cb5d029e058c5f8871b19a937b65ae81d50e3631e40b48cd49bd705545f84de796ba37961cf8cd09bc31d4c2104ddf867a33ba68ecd6f1a3a15c2018c03103f635a26eecc1519c1376601b82710339374e04b83ea9b9f04d40804dcd9a821e1c2b84db5807214c46d182711b5f1cfc35a819c9b4710d4128444388860e6c1bf4c158aaa30526cdc5311ad234841284d9189b635f2374c6cf0dd1047601c811d03392fee2a38bfa9b0f0e446a9cca719a217945be43f1856e354c3c943eb87d612a41f84d818aa6015c10f87aa9a1f00dc6874d7b9aa602ea6bccd39078e12942004d55846e158469a4d538386050a601cc031155185e2178617020104a607981510251161e175835280fb08242c3807c90870cf41aa474380660f6c3a147518dfa0bfa3a1c4210ea21d3c6938d6d108502be028800b04421d0a056c5f10bca301a001c0af000602b260fcd6d183d) (q (ReplayFast.packedGroup 6 0x92446681a11c5d198616b8e1711dd187e1a787a1066223344778a4f0e411876082832d1c3a169e0c589108b3b169c2ce851c8b0f0cd4233c4d31c31119619a868483d31fbc3f584d71ab2129c0f486870d06134c314890f08ce119409a8e3101dd07a62db85b90f1602dc466410591fa07a4488818510fe041448981eb85ea06de352835a820b07a44888e4b122a23f4192818510fe062413d88ef09a207dc2c3830906160cfc46682f506b6041470988de820b0ce431786850f661adc38b87b10cd21fb43f4831f04b60b5408286ad0556187c30e81eb036e086c3bf8b050d8201d22c3c8fd03d224440c28d2f10fd15b60d98e4c84f70cf42c341e99c96245447e83250d4e387426489130cf2186c0f488ef067a0d620f4ce0b119a16e467986690fda1fa40fb862f0d061ec43d987170d6e041446f81b585de0d6a082c70d063e096c16a86ad04f609f4155866103d200d408281b50ada00343718d689c9b02dc11c4e4b91fa39261a083250d3a0d62723c10f1219391617483529c87068412f828c9873134461c4e41885211c4316843d0eb21a1271fc4d90d3613c271ec10302e5388e264832d09b21a6c1a2867b0d261a542d08e229c770cb470e4e39898e13b2718c0931c6108fe0f680b70bb20d1c11f4e2f83c638bc0ec4e3783420a3270bc25d1c2d38d62ad857e9c6716e43434e31811a0092717c55b03da15fc299820e810302c40404e2d83420762715c1ed0686070c0ec81e1047606946af4e298d7a1d8a713c09701dd13be26c869b09dd3896306817e9c3b132470e4e238aba0482710c6e10ec5387e39887a49c3b1a8c6ee4e1b8d4613ca70cc62d0d09385e70681a103c607642ad8e069c2b0bd41ab4e1383423834708c66b041d38360d0828e9c170c9463c4e098c42198a702c1a1041d37de2538d589be3029c0764ded891635626f5c2f51129379e2dc879888cf122c1c5813908cd37762d5867a9bab025c10947998f321a1a6cac8fd1b27060c43f4d538e0608b2653c6690c66096c6534cf38676233266fc32718f1336e187820e99ab020c1084cd18cc632de35b87b2994f1c8c3444c79867e0d62632c6330d0930e619c8c218c5e1a1260bc31d0982022c5f8c10f02fd2f2617a835a8ed31da43db4bc19a3e09fa5bac08b11852d7619e82eb06ad2b865ae8b7500ae01545704b7596ba2bf40298ae496bb011c024804b179100c6298803087f30114063806c81ef05846ec86e500e9000e02c8cf280032d7470683f90002000c1fe8cb716ba33441cf80f71bed0fe6000800307fa32dc5ae8cd1073e03dc1fc86c10d7e349c6a08d6d113a363c61c84f703a607546328c2118f200c40168d69033a2dd40fb827100f62f0401d8ca7172338246b74ab98aa606f23c7c03b01451dae01880d31afd1c6627b81bc81ef000400180f716b90fe6001800116ba0fe407bc04b01ed0fe6001800101ee2d747068b5d19b60e8c2a28d930f1d0dee2c5831485ff016c6aa42a7805a034c6bf8ab68517034403a42278a8e01245cd81bf04b6050e19b822f0e060bfa08ec5470a4e17c42b840f787fa32da05fc03d01dd027e21b8c16800702fc1138b5d17220114653802f1aa601c435f8cfb000630e404f8c2103ae365204fcb5d194e00bc1138b91008a354c03886c11a4e02fc1fc809f02e233542348dd502d62fc40a582cf1a82040c0018c39157235a40ce831d18ca07e41bd82a3054e1b1c385827c813f089c5ae8b91008a329c0178d5300e21afc67d800318721c6405f822716ba2e440228ca7005e354c03886c11a82349c1fc8003187213dc2a38d6f19b60f440eb8c211ad207dc632803116ea00ec08e802101da027a05fcc7916ba000c61c80bf02ca03dc0a18bf1053a21ea0a1c0bf028603de5ae8c7902ca089c5c88045000630e414c837b18c902fe63c822716ba2e440228ca7005e354c03886bf19f6000c61c80f717e204ac3b5829d017e32dc66d8177077223ba07bc22716ba2e440228ca7005e354c03886c11a4e0fe407b816d19aa11a466f8dd5051637726f2c5130c4d37761fc8ddd023d050e1fc80f7044e2d745c88045194e00bc6a980710d7e35b40018c39027e050c0308441196e154c1bf428b9baa089c5ae8b91008a329c0178d5300e21b046a083f904d20a2a6eecb5d194e00bc1138b91008a354c03886c11a4e35bc6a083f9007e00ec6108b75011635a26eac22716ba2e440228ca7005e354c03886bf19f6000c61c84f70e310a2e0ce828b1841089e5ae8ca707523342111c527005a151c02286c10d7e350467d8733033a1dec5cd81bf04b60c7411182270d8e1be41034d9599b61dec6324d5784d205c408d45bf80560eb46d143f997822d742df8c7902c2000c61c802b1722011466880c900da1afc67d871917222d74022800318722f0401585bf18f2058466880c900da355c5f886c11a4e13dc2a98547196e336c38d8cd507660fe26abc6bf1bb60a7409447199ae231922dfcbc10b7e336c38c8c649aa7354c5c84719800630e45ae802b1722011406384fd0dea0b2438c80708b7f2d74015800318722e4402285bf1be232dc2a98c65018e35c437a82c91bca01c22dfcb5d00562e440228d570b7e01b26abc00318722d740eb8c2100562e4402286c10d7e349c67d8c65018e35c441b84f70aa6337c65b85351b2a) (ReplayFast.packedGroup 6 0x1b2472e482d8732264a3d7c3070626084c25b817b061a12ac0be8e5b1cca20b411c8e6f032200941f783671ce226d44d689bb137a013c3d78399130d39c60ff8e71101139be18683070626084c72d882d0472399425b84ab1cde07fc40483ef1ce3203c1ef8a3b043a276a737c9b5135a26cc10e81fd101120b673283070626084c25b84ab07da20b40ff8e6e8d5f0e44357482d937e17bc41689b303fa39be72b880e905b0ff44de89bf02f605f40c880251376395c1c9882d104e39b62be83bc9cd3360c038480f82f605f44078811004939960bd817d1cca00947348a7e9cd712dc25583ec9cd30c1c1898213032228bc4e281fb096e12ac1f78e67101d399618383130426396c73289c49ccf0f6c54d4e65948a0d9c546855314fe00cc4d180d3073235d2731cd27013d396e0bd817d032600941b38e5b138a29fc54680331cb228bc0e989a3155a034c730c3af1cbf15146ba4e5994fe14c40198367151a268c1cc8e589cbb012c0384e5b895612dc1f78e55095612dc1f781fd1022395e72b89bb07b226fa72cc04b0ed539561b38e5503fe204472bc3df07ba29e272ac17b137626f44d9852903a2074c4dc8987138600bc1d7804b0bda15142b88789059201cc0a58161023226ba405c9c7138a14841838313042626dc0bd830d02fa26d411d821f101207f44d98191004a26ec1b389bd00ae0e5c3ad480982f605f440588090049394e0fe89b290e3070c17681e08b4b11f4438459b8b36169428e4e518b1212e2727c4d10cd212fc38e4e4d86d20f9a725c5a30b321472723c6230c4a1472722c50d0a02189a71fc4d1121138de0c488409c5f32345a18399195538ae1c983a91631389605a838b080911ce21484730879388e18c82431c45071e17681c703b1090625083d3087508f6120830b0479388e0f382069c3b02dc2014e198b520f9a70bc17f1c2b020c1f44d338c7e34ca705c537036138263428cb705b638226f3c62d089137962648e3e8c3f132430f487f899221fa6dec5b703660cfc11d4101885a04026cac4db071637126c9c3270cf5350e12381e70b2a022c1034d3382760b1a68ac17302063892680c4cb0b4d308604180a701cd24561a0869d06ad244e17a8d988f3310443cc48ef867e33b245ccde50b6921fe353867a88a7143422947238cd218bc12d87230d09185630a843080bf0adc02f8d328fdb091c6f3477f8cc632dc3424721867a391214dc3e3093e1392118c5b90d0506a60e1823a820b041445c8321046223f4193810511721c8435386a50d3a24444898915030a21fc61088df05e21fb433483531bbe0cbc19f88ef119a1dfc0f385b90f621ed43568703045a06cc14d81d903c230f40d48c14984308c447e87210d4e24440c2887f0d3a2454193810511720bd46104cf3897611f42724c218cd20d4c13d832f067e23bc466877f04b6079c39147ed848e0d4c19f88cc8e4308c447e83270fda24440c2887f0e4224541a08e148e4308c447e83270fda24440c2887f16ba23bc39088df121b0bc41ad4721846223f4193833904b61c8463c88cc8e43041445c81e70fda2444390823111fa0c9c1ae85a9122619a426887ef8b721c8c34347ed8e421fae2658dc68e4308c44858721122223f43f4c6a70f4b13246e347218e421dd43d8823111fa0c9c25e890d0f4a2454268847d09ca104448986a518f20d64679833d0efe23ba3d2c23111fa1e2e193869d1a851dfe2688c208e43041445c808b0e4208c447e86a712221a9448985950df61cbc46686d9121a08c447e833f020a22e40c28c1710fe33b446f476588fa10f2397c1e7048e081a390c105117208c447e8721122208c447e835b05ea061443f47218db21a9c04584c502fe0d6c17a887f02162432118c2311a01169e1e383e6846308c42d3470f85da0762330c5cd016e101a118c4c91b8e364c08288b904621a6c48a4231863219a419a84d71ab211b4245890d121e10a4269862d0d0a1ec43d987b50f72348c3818731088e0de43518913049a0d3c16b8de309861c741e184030802029c05b85b704622332224c42908e2112230fc6a31b8d07a60cc81dc820b04141a58d95020a07a42d3461d893a10f20f4c105063607a416782ed05e623bc46f825b03e611b4245890d121e043c310863104fa198c1e7c6bd0f4907a6082861d0f16062c48883cf065a187c0f480ee8c3f0b6c33088de83d3244c2648097121613140418721063607a412488cd1c5623bc397861f11be391c196817f0db61c3c13e82790c36066433e81e303b216c471a472f8e4e1ca438a86d902fe040c0bc81730916048c4878631055907a6390831b069e310439387290d3633c43b286d9122a07a40bf846d0916040c486890f02e610a4269862d024611221e7c1050f16062c488832d0c3a1fbc3f5877f079e020c04b8e311216131417c82fb04b2244c3f488df04b623bc0998e2b02e62334081824902fe1aec3978d148fd3044c71b43cf81de1e2a040c3cf01011dfe17c8259065a1dfc477825b11be187c39485bd0fd2017c71647e982e605dc081846d0916243448784c3085210f430d8e0c8eff003c00d82f904b2244c3f787eb1c4604dc48a81730efe05dc466848b0b72047c487861f19d20dc23c5cd0102091dfe0e58dbc8e431fbc3f583350662245471188ee8c3f0ca448986610c3e)))) (q (q (ReplayFast.packedGroup 6 0x1240de824b00e1017e0cd80010cba16340208d270f0e02ac39c87530ca2195c2b485450ad6017a2b2c4b1096a2a3c5498a95147a1a2c308856480bf066c00089ed0cb2017c0b383fd01c203a42d2842480bf11b42fe83c115821b3402f458d805e194432b85250d820b24693878904a202ac238868d0a8a151c32c83670b1a35ec45589c88d1b0b243c480ab13da1afc6b68b7d0c9a17742f8868d0cb127b655f866b15751a362af858506ce0b243c480ab0d7e33ec3608d270b1a1dec02481bd04320ff42ed89ed0d1627aa326c04b06fd059e4df8a9d00120ff44ef405f943a19344e64041805e117c234804102ce26e2020ca1b01a60a2c038814b00820124524868d13e5010650d80d300e2012c145815b029605ec0be819303a2017c4fd80411cdd286e4d789c90512046c0a5816b00e6011c4d8405f80be046c1448a1a9cdf0d9c0124e5b82d2361e03a828b1cb516362c68a9f1af735ec3358ac09af714e4308866b157e29346abc5851b11196654a866b152116060bd8118833716040cd8a590002195c6dd464d82b60a2a2c0c19b14b216044c983b514a905060bd8457028116060cd8a590b02355c6bd802714ae26dc00089931cde361c32c864d149d355e2928a508c9b1b046a08d27004e19345308a511aae00fc4fa809f14be184414386269aaf009c51080411aae0672326c64d1b75196632c8dbb9b76297a737c17b009601240238a531472283422b814905820adc5308653149d35ee2c0802714ae066c4db80010a3e14ec528804114b2264c1d789931442078c0ee817100be046c5068269033a1bac1648d7a9b7719ac53147bf82f605f428c8dba8b03066c0be817b0b0200940c8819303b9160652a819b14b226dc25b84ab06ce29441f483a707b60ef4413419b936e12dc0bd84ab02fa16040cd802514a229541f483db1326035407787be833706441838313041a145c2c084fb000214cc0cd857d1cd735ac2da419b8a66066a27dc17b02fa13ea49fc393020916062c08a5714a226dc4c983ad14aa0f6c73589f502c624fc6874e6b81aa0eb4013803f1442302439f86c9051601c40a5816902b601245278a0d00be28e20b3c167051516065288027000226dc18983070b0200fc4c9820d1442399452e8a5501aa0ea46fd8c0914a61cfc38d86c9141a011c0384e6787220ee45298dfb14a9399629984b7095617ec2c283e90b69160600085330b0217ec2c28d6b008239860d185b48b0327d45288027136e2974020899314aa03541d48dfb14a60ee42c081d31471066e0cd857e9cab14cc3d7c5fb0afd1606024871b0f060aec506844114c2053c0798e570552160409742c582f60c341888141029205bc16243ef876604120cdc60114c500060008a51000226dc52d87af0a520f7c0cd8201144200fc4c989f507de295c1d681630b7e24fe39f89378d920a2a1f7c993004e394c6b787350e7e33ec364803f13ea264c0bd828b0296053c0b08a0d149e372c0a081d10532115c51c88a114a5066e25584b707de00044db8a5b07be1ebc18383130426066c01f893f034e24da49fc93f13e9066e00089b714b61ebc013899314420f7c294819b0dd61cf46b78e5387522952000ce531346394c3d78a7f138a009c0698e6b145e00fc0008aad075e39547308a8d07fa2ad42f3854118062a6a72ace530f5e29fc01389c51cd628bc01f8001155a0ebc4f280090d82349c4558a9a800329fc7328a7f1cd628bc5018e550d821afc6938cfb1ada39c40008a8d113a39ba000ce67057600040e981d7148a35245384e67940629fc5538e671a1d39c60248e6f83a6291272ac0d31caa395c0388aa7142e012c38d8a8c9cd700c4375873d1cca302454d4e6587522a6a72bc047029e01b272ac16305160ecc54d4e53860e0c4c1098e55130e07fc25b84ab07da26741ee80db1ca5395672a87af004e26fc2f780e11376395c29483a91cbb34b46b74e5b81c226fa72cc3b507fa2a2a72ac4b709560fb406981ff060e0c4c1098e571ca703bc4294c13873e29e249fc10f127d28262dd8070905b261c06d899c903b038406989be90330adc6e5480b90162a0240bc17b029605840a78a2314120adc09f48118da201c2407c0490959202e1d48a9c8e0b087c2a6804904a61c140de4809876a29e23d7c3070626084c25b817b061a12ac0be87af101206440cc8811004a0fbc1b3880f103207fc72a89c7137626f44da880b0476178c10f89c3103a15f44c38399102d20661b384ab096e0fbc189830d138a2ad453f8a8d105a08ec522821f01162062416c54b0066074c4d18aad01a60e6402580710bce1b445be480f860e0c4c109880902fa05ec0c887d3004920263d783070626084c0bd830d02fa20b47358e53101e202411d8193004a395c4e28e59145d2026729880f02f605f44048e5b18262ad4517821f148a064c72c80249827202440784b702f612c40be83dd153a100410f8367182628fa72dce571389394e72d8e531389396e0fd81ff145d279e4f38221043a291a4f3c4b7096212ac25a89d5043e279a416c3070626084c25b84ab14b620b44db47af860e0c4c10984b709561ebc52d89b7102220b61f68a210402203c1ee8a54902326dc52d83070626084c25b817b095605f40c8802507de29441b383df0a5200cc5298811010e20b46b7873f1326) (q (ReplayFast.packedGroup 6 0x29f2069cdef0ed500c60cd804100622a644048aaf0bd226840698a7d02fa05ec1b38193004a009c4e18a990b4a28b401f8a0107b60ea440e81d114de058445c48098336010401889a11532270c0be817b06ce034c0c98025004e000425b84ab07d229f42d28a2d0b0a14ec0d188088b4b0ea42d248098b6a17f4559403181a6000418983070a6600c42c285fb03a60834735403181a60754000853301a6159c0188391101200c44d58a8707522a8a328c65114f60ea454b4651875a0ecc53c403182fa05ec1b380d3032600940cd8001020a0ee44b980310c02273453a8aab02d2361c36086511a4e2a8c5438a3707b600fc6878a068063066c4b9881d01a624dc4e68a750062059403a40318d823504543803103a628da49bc973020a0ee40be817b06ce034c0c98025004e066c0008937137226ec4e08e5b0d82349c234866b139124de4b981050772034c0cd893714f229ac54b8e5b0d82350401881d3000d24de0cd8973020a0ee425b84ab07d205f40bd836701a6064c01280270002260c53389371b0e1b046a081d3144a37fc3358a829307066c189830707b6260c55485e903a6083451581fb1285260e1ed80270336260c2f48a731cb61b046938c091a1e28c401f8a04930700040cd8313060e074c106894303f619ac511865b146525ce08283b90002265c4cf89ab0cb619ac4d3493794ce05a453d48b99c1e361a439c9ff02d227da408c30d06220aec38d82c6901318042bf468d8c0226aa1e9c0711b0612b2069c0d306ce12dc18984b1061a12ac0be83e90d1a08ec1e984068e1328fc1d48a3a8d97012436584ac8d1b0004299831302f60c1c0be85850bf616d410681911a6d197603a8e5702c6282c38d8a408b4b00c46908c0881a701040cd89c313422a645218a7d0cba2abc02480d300520f6c1d480710d821afc6938cfb1ade13dc3b685a48cbb01240698029095a1bd41648071075229f208bc17b007e0a140b88116815f26d45238a3d015e275232bc029005e26ea328c6c11a8200c4543464d8a6616d4285857e8b8300b401489b28b4b0ff44f1456b83a626422b2c3910aca0e646af8a8a8acb0e446af8a7c8843266c1cb899880830104145c28b133a0e9c4cc43d381de02ea145c3af1011042e55480ab14f5036e1e887088083042c0cd80db0082000440e828b130627044df85f10b4a19341bc89b30a4e00b432886c10d860b2469387530f1215c42a08543138e159422a83fd1376109421080e904a212ec1e985c110e50a2e2b4828b056f0ef4082428b896e12ac0be817b05160fa4000853b0322042c1b38025056e161473042b7896e12ac14583e90336036c40e810b008215a415b85f10ad629ec1e083db12e915ae0cd804101b6207414582b70be205f40bd819106ce009401f84b709560fa40858001139627e454088110a8215c42918a830a76069c0d188b889f3050450742b7952e2a7453c85e713950a2e0cd80db103a01042b582b705161a344f0428b8336001c2f8828b143628c2145c19b000e010451580db103a15ac15b865d0d82349c4558a248217066c06d80410002177440e86570052042c1458e5f056f15a425b84b1095612d460682a709f201240228047151e28f44ee8a111aaa0adc0f1428b805220742b484b709560fa41de828b1cbe29da145c02905162a242a2804b0b190a2e0c8817b02fa22ac1ed8c030e7e209c2a286c9004a069c145803f12a604244fd410b81b600040cd80410cae15a425b817b095605f41b389ed152e27845158191004a29ec1f483c1007e22ac1ed89ff0e7e25cc085893693c30a9c27c804515520ff44f049ed8002066c02080db0cae177434689ed143228c40038a1b8a82300c512400d810a003250cc5690002066c06d80410cae27b430485dd103a0d9c0bd817d0322009401f89cb150227e42a088110ae2148c541866b0001204601487870f12349c164828b1cae052c0a0881093970d9c0148a190f0e1e2469382c9139622ac1458e57029605045094a198156352c54e49ed8bba20743468367005216142fe855f0cba1b041648d270f1228dc0c8853b1396147454388ab16fa027c2a18a9f0c222a824e5c17b02fa0644012803f13fa22ac4fc4811942622ac507465d80520a2c00480710296011c0a0865c8d1b2adc15384f90dd6011402382c90516052c0a08a190cbb0ff44e84657903a17744e089bf0b4a0d9c32689b3005a19441648789023a26d40c989bb0bba0c1c25580ab16fa271c29f85430b0a17f409085648ca3361c038814b008e1942326c5a506ce05ec0be81910a7600944dd8027007e26bc3268d871cae052c328c1411361193636082c91a4e1e2404f80ab16fa27244e385430a8e16144e589b50c2236222d2c9bd0a8a012c4dd802f0b1b20445be456b8052397a06dc0db134a066c2f38999130e15ac4ce40c1896e12c420040af80f2030405740db800226ac2fe8999130e15a40cd84b7095626741f485f107b6036c4ba886d077a0ff4074456b91560f6c06d8d2c8813115420440418082000432b81668acb272c51a82a709f2012c0228abd15260ff44f54167950619ac54340418002195c02089a700bf19ac4d540418002066c32886570cba11b4017858d00821cd46938cfb1ada1e1c055805f16fa17c42b581670aca012c326847900e515962b28a908ad7) (ReplayFast.packedGroup 6 0x1afc08b8e57140113f602e8063008613f44e189e306be250a27ec04300c6018402e8009096e12c427e84068013277c4df8a3f001201e410e893c89fb007400085850a76007c2af851d00ba018403180430be213f44ea89d1135a151c01480710d7e0b2467d87890de615c44f585230c2227a227ec06100c6002436086bf1a4e33ec27e89b5115628ea004c075001227024e2c03100ba275c52c89b714aa0ed400486c11a4e22ac52840af815e28e2032c38700c927060aa89b093771f9c0c587fa936727d421a8a50934706241f649879b4220d22b5c17b02fa15aa4c1c307095616d429c867892e705ec0be85150a2e00924a9c39100e11ba629782770dd1250e0048079127b02a435f477d8aa21df249bc21d02b20a741fc8d83037122e61d7810490c733f46b4400180022a6a0ffc3991b1d030e1cc8104800307fc0618001138a0c4c183820f01da1ea2416c17b02fa064c03180248b4b14c401c8d7f1ad107fe52d80c30002271425b8313060e12ac0be820f03fe0f9c05141ff83fe030c5178001138a0c4c183820f0f52268c05e803b14fe280c1d4853102ba041403a86c10592349c3c485bf154e0ee455683fd01562ad20ffc0c3145e00044e28313060e083c3d489a3017a07fc0bd817d151a0e7c08285a5148a064c02d8025007629fc1de8a030a6203dc0ea8a708b4b00044e2831301860c1c10785a50f5312dc25583e7002116960618a2f017a268c016839f05c107fe255817d002e393405140c38002271425b817b095605f40c8803d018629142d281ff004a29fc1f383671b3e2a3405e89a3005e0b820ffc7a9008616940618001138a00f425b84ab07ce367c05e8a5b105a268c0ff810503ae0ef2416c7a9151a16940618a4500b222a44f247a9808616940618a4500ba01844d189e5142e032453f802f14b608745fd8071155a1afc67d81b9053a075c53840c393461ea425b84b11aca00044e2817d007a05ec0c8802506ce04140e983bc8003020c06189e50b4a000441645a58f52268a000c5a51346035406189e50106218c5568001009206cc02e805903ae07fa431c9a301aa00a402480710d82349c4558a7e905b291402d80308b4b28bc53f89a30052169452d4827809201c2061c9a3014e12dc04184b10186357401840c381861ea61d48a7e818701e40618045148a002435f80a9043a296a054c7a9015101361da85470099207610e88568f5b0e7c72c458d8516163453c43ed87da1eb2404ca55153a12b451f468d8dfa1cb21f6c18b109507fe5228a17151a29c454d8553073e3612072c031132603944c4805b10120c1c189868d0426010c06889a3130e07fc40e8827130e268c0ff84b7095626741f685ef07ba250a413c5ff135520764c88993134a178c3b8468d93261a3440e89a50bd2267240ec5851012155434685dd0a6600c4072898900b2263402d899100ba266c00e801f060e12ac2bf839108ba26a440e8120904b007c00e85850a3a003c18384ab062212d40d88e470cf2186440ec68b0172176a346c809006203944c4805b132201644c6898713260c34188882503f6263c0eb899705860a7440e899113260c4c18689a50476087c3468946904b00c4072898900b626444c980d100861dc44d2881d901207441c8881c8ee3087c3b884ac903b267401880e5131201744cd898701a2010c3a18998901300c4072898900ba266c02d89910aa6261c4c989a1133a17c41ce8c031331039601888091336264c0318991043a0c34053831304720392404c0a70109039605380d101ca20ea068c809136e03444c9480981ba20b23d6ce3710c515ae2838509004915961b3840086bf278c10e8a428337287c10e89d281a721442034085896e0de46c6404186260c340be80bb07fa08ea01fc379018100c6042899d00622a240258657033620744df8041007e12dc258840106be0b8451f81d301a6001a1afc0310336010401f800107220742042c00103360104018803f0a6612dc1898307096202141e8835f103a195c20085fb10a208342b281d30ad60f6c53b82e1147515ae4de82e113690d7e042898707b62662042c00103360104018803f010a261c4cd835f131e26640198393135619ac4d3852d1ade1cd46b6889d0ad5196617981d886bf00c425b84b108020c1c1898199041a066c00080410062399401f41d18a660d7a042c00103360104018803f0a6602141c8839f03a22a3c1afc5fb1abd074625b84b11b7d02160cd881d006202144de804b0cae26ec03886c11a4e37bc6b7408583360104018803f000212dc1898307095600a404281990b4a08341f48a7710a237ec540408583360104018803f000212dc1898307096212ac25a8085041a30346fd8e6514610216014819b103a00040208031007e021453b81d3147a0124083c0710d82349c6b7852d0cb10216014819b103a012c3d6804b0052066c40e8041006200fc03886c11a4e074c44e8d8f182228ea01fc4b702f612ac0be89c313422a645458029103a0e7c1b0804b03a220240fd8a2d03220fa41de8a7d104a209c0428025007e280408386c100e1041e69386b1020e0d7a404c9c313422a64545881d03a2012c1cf8029096e05ec255817d101228b40c883e9077a29f449e8827004a00fc0d58a0112a60424087806f0b760d7a404c04b073e00a406941d187b6))) (q (q (ReplayFast.packedGroup 6 0x1e0c22082bb0e362a1450780471cae03cc35f8ddb025e07541508a66801b0034145804c80f3052c0a784f8809b003453e83a9153100360268a59018e290c0858a8b001a03742a98078801b01340638a430092003452c8a7d005e000405280a900e228b4360853b041606c469381e1050a0a1c500809f1561042e02680c7148601240068a5914fa00bc000817d0216003c02e80a50152278c0388a2d0d821afc1058d2719f6028c6b883d11821042e1b3804d001a05ec0be810b145a07a60c8803d0049042e00680c7009a290c52c804914fa00bc05280710d7e33ec2568aaf0d82349c2d28e0103ee0f443158010818f01340068a5914fa0adc1b3882d007600f45008a2d0a62029407b80c714de011c50a8819029605bc03a8aa50d82349c2df40c7809a003453e82b706ce20b401e8a2d0a6200ec500802f000201c42d286c103ee349c6a08d6f013e06741e88ab104d2004429c86270a2619ac2da862b0c1102a653e8531005e05f405280710b4a1b040fb8d27172102960708a98809b0134052802f14f102960268a79009a0adc05280a90086017452a80c7147d02a6052804d056e02a451f804914aa0ff4063c9df018e39a43bd40a9814a149402682b714aa042c4f381e9008a02a4063807081531afc1648cfb0f122e6c05441e993aa2a74024875a8217010454e80bd0a82179c51f80490b19029602682b7001a02940f480bd06ce20b401e810b0f0e349c6a08523002207dc399800683d30ff452a811d818e277a052c00d056e0d9c416803b009a27f415b8367105a003401d803d0a4a094402680a50d82349c6a0852302160ff40038dcd0e65042e54e80ab14a902960ae8074809b0adc00685c103d2003c01d803d009a047411185f1044e0ff4052852504a202ac5be8a31140a150c07b8abd14e60ae46d8821902161ce439f87070d921ad412a8075033a0d2c0a58d3c821702ac04f845f157610240854251801e1e1c3c48d271a820b24128807100ea011c0a582c113de20640a08872858313f440b40a5944a27e42938a810a8215c43c387891a820b2405280751cae299c0a58819141d089e2f8811d007a00ec1b38001058228944fc89db0a4e011403886c1059235043c4819d0ae209dc2a1854115062a141138a80858317c408e803d00760d9c00082c11ab60f44076801103ee1bcc36082c91a821e2439980ab16fa27c42a1809f07a51bce0388075008a05744e742c18e7e349c364878700e201d45be8045008e052c2a189d113d60b046e544fd821a06721e9ca31146a28cc113c5850c2214e46c4422383d2003452882b70b82047401d89f50002057403a86c11a4e027c6dd411d817a03840648a5113ae0ff452e85410bca2df43c38d271a8213f41e98010809b07a400782b7009a02f407080c90082275a026c00d03d200ec00785c1056e013403880750092011c0a589f3141605040b18a40809b00340f4803d007600542e082b701060b243c486f3023a0124026411d85921e243608d2706ce000451c8a3b015227cc2f885850abe027c5be8a490a8614e452586110a39013629386c11a820674399831d05921e2435f8cfb023a01345cd89850bca079c11182268de728945108a1f0a4a17c42a3857083d3170415b8367001a05ec0be882d0de60f4437a81e90f5a01c436086bf1a4e33ec27e8d5b144a28ec0c8877b004a01744ed47ad82f605f40218049004a064450f41e9856e0d9c41681e88deb05f405e80e101360f4c69084fc8de70adc1b3882d001a00040be80a3041607722e0c2b706ce00340008027005e00b4015882d144a27e429d820b03620a140f0452387a2250c53c44fd87a229546ad8a5087a700040fb820b0e662882153c1f70145094e5298d75022f00bc5284079804e35d2006c03100f224f402d800d09fa045c4da8a3d148e37ec51f4117806224f402d800d00f213f408b86570a8e00c402180d100e21afc67d8b9b04a6087c6ba8a5284a7151c0688d75151d045e018804301a229644e18a43155e00a41e9400d806224f402d807901a217040068a8b1386290c01482e0801b01e449e85c10062010c00780d1001a1bd4164807100ea00a4015814b0b0226ba006c079127a1704068800d0a8a195c6ba400d80f224f429185c1001a0004018805900b628f450886f3152615744558a94801b00c402c805b00860864059800d151628f44df8b9a801b00c402180d106c200344e18a430052154c6f9400d8062010c06887ad137e2e6c51c89b514160a9c2f88029143e1f04433807103c20efc35f86c3022e1c1c4f9825301e600324dfc0310086034437a82c900e201d401489c08f5b26fc51f80291cd22e6a2e0c7ad15320e8c5444523800217f4018893d00b2016c03c804301a22a542918029005617044e189b1136a26bc1d185451b0a26e408b83bf0209148e068803100f224f402d80010bfa2a544e2852305c2290a4e4c4b51156048225ac4b1061a0c4425a86190cd61a4a4e2c545074603446ba49438a4a35ba49ec0791a9922ae2c2868b0bfa176a27ec4fd0746148e1cf8a9889fb2a2c1da8a888017274c0058a3080f300c4031807903b90d7e2a684ad037a08a44eb40a99486291c0558a3a80f300c403181e100ba018402180d1138a13f403c89e3076a277a03cc28b138628541af8a99005201e41d980a9154a) (ReplayFast.packedGroup 6 0x2be1ed881c807f0c3418882cf053a24dc16189db07b62172004c043003e2a24416806100ba0022005c00b0cae002c016802f144a00040068015001600ac017804b06f201340bd817d0322082c0e981d7013602f44fc8a3b14ce154c4548d8513b6283c02c8025020a05941dd816d0f8d002e005803e80cf038408e400b802a002c000800d0bf6155405780c7009602f403886c11a82349c1bc80670a6612dc258817d0bb20b846ba84f70a9e100c6f2810b01460f446b78a8511562a1a085c0010b0a0c1c18681f7041635a450f8a351b120bfc45582b906aa26ea063c0010b0a0de425b84b11c3a176a057c17d013a16cc04d40678aaa17ec2c285190a36019c3df400b86f2000400685330062007c00e800b014b16142fd85550a3a019e0338585060e12ac25a868b0241002e02580d100e21afc6b68cfb009a003405280af1aea13dc2a589c70ed6074c00540a581a200c402d80a4815f0de405789e7157102961708d750a96291a033c4b70962042c2ed404d818e295400a804d14a6019c0068a51005e02942ab816709f5029602684b7096204bc0528401003a007c00083070956161408b8120814b04bc0b08a51005e00540268a5300ce012c25b84b10f7e029403886bf19f635b43c08a39080601340008a5300ce029409f8a5d0a96094a09fc2371156298a052ca5514a6012c25b84b1017a03244eb8db30802086411b80a5147104be02684b7096210040268a530096019c0978a5514a200bc0b3813f14c2153c0b08d75017a03244eb82371b6504fe530854f02f628e422e8a0d058a1104246837f027e1d1c14c86f71141059e53081670192275c02d80591472117450641679bfa29820b0c00d025e29440178a55000201345298067009614cc25b8313060e12ac01880d1136e0fa400f801d00e2399c1ed86c10d7e29746938cfb0b0a15544288d6f0a3a083429681d703a6297c5278a390c223524530412f809a0eea08bc4b7096222ac085c0b90805031e0268a53020a019e1cf8a54809b01347298a50809b013402e89d706ce00544168a39001a00040338a570772074452e81171bea2952033c04d00c228340ad8367002a20b402e8a39009200342ac8001022e01cc52886c10d7e349c67d846906be297c52e85fb070e381a026c367002a20b451c8049001a05ec0be8031004a045c0c88a51144214c4729804d14ae019c506815b00e61b046938d411c0235a4054c3d1054d019e0c881d914ae295425884ab00ce05ac4d984ed09c620c2033ca570b0227d44d981630f9d013651c830d06220aec38d83b914c20b3450682a91041005600a8a511ca6003c018803b002a27d401e8a2114a2009c006806714a602a40ea8a4f1b6a013452b80470e362832054c01500ce294c007803114a200f45108531007627d4013800d000228e452a804900f229746fa89d7008202f403886c1020a349c1dc85bf14ad01e62ac8313061a01e41fe823880cf003c018803b002a27d401e8a2114a2009c000800d0096013452781d5147200fc2aa807904320292026c10b02c20b2c3754015809a030400680150ab6013400084b7096201e411b8402802b0054026800f006200f40138001001a0c4c1868a3b143e28f402583990182155403c8a3f047202dc07080710b4a1b040fb8d271c06004200ac049009a009c000800d00ce03042aa8079043200540528a93151215440708df2814b154c3d540158002013400680670182155400a8533002e161428e800f006200ec013861101ba012403882e10d8229dc4fd8e631521019e033839907522a22033cc1314ed013600780310076009c0068001096e12c42ac804d0366019c38d83b91caa101c02080bd020a202c6b086ca80cf01242ac803d0076009c00a800f002e0004299865100ce02944f889fd01c201c42d286c10d7e07dc6938cfb1c0212b41e88851140902963288049007a009c00080a50d821afc6938cfb095a02a407080c70b7e35bc5158aa907a216940fb8850818f00f400084f70a6206f4518821900f102a60038673152d0296038874101c22a5a03cc015002e14cc18384ab0b0a17ec28e89c90bb5019e3288049000227e45128a7914f601e407087410d9620dc35f8a81150633ec2c2851d0c222a142a8876d07fa276a026c0a5009a00340078031007a00ec03380c701c2075405440c7801a003c018803d009a02940338027018e0754097816300ea1b046938d4102ce299c3398a2282cf003c018803d004e00040b38a25013e28cc3358a3682cf00040858dff02cd04be53d8a2b14da14c407b410b8a623762063c00d001e00c402680a50076019c4ff80c703aa27da063c00f006200f401d89f113f214c44fe8027001a00040b480750d821b0c6938d410ea638046b483d103ee214450285e91a7d02a653c89fd000e29ac6da8a96814b0134006800f006200f401d8027147627cc50f8531147e038432e86c11a4e368c520806787720412026c00d001e00c401e803b009a019c384800d001e00c401e803b004e0ea432889fd000e1c6c0ea8531142629ac72b86e51bb1019e1d48a3f13fa019c03583a907221e0c2208651000e0aec38d85311542284c07981d514d6376415086e31bb604ba026c00f006200ec4fc8a3b00f201340708a7880f3058c03c8a7a809b003c018803b13f200341c880270ca2)) (q (ReplayFast.packedGroup 6 0x11bc6834067861e0c0c702405f8652336c14740518b660d72026c03d041606c2021c5391aad010601d81cf19c100fe0bd817d03d10076258830d0579003613b819c8013000425b831302f612c4186817d001200344c9899f008226244ce803f0086266c1b38999074a01344c88239043a014402f8815003a009202fc0090086266c01f8001008201344c98989132208740288367133a033c1c3830d062608e40bd817d004a03b43de4051896e12c403c8406809b0034004899f133a00fc0728043133626641d283670099010e0208084807f00244ce8041131200344cf8993134217c41d8803f133601442a28d8f183e266201fc00d0012267c4ce89a10762264c020898906ce00fc416899117f6266201fc99f133a26841d889930be20394007803b13320f044c58bfb007e10d44c88977178a150c2a089a9134a173415c8db080830024020805d133600344cf8059131a016c4c885530086264c000899d07363604221845d134a1d1c4d486f70aba2ae410c88ab135501060068009133e039400084b1095626742768999074a04141dd83c106ce0104026c82d03a6075401d898f132e36d44c5404186ce267c4cc83a5020a138c0bd817d0afa01043fb8024808326644cf899301ca00ec03c898b134a10d42f4897a804f0bd40ec4015874e0412006c01506ce002400080e5132600341c883b9133a26844cc85f10a4a01044168027007600f44c5898f009a269c29c805f00ce1e1c0558571134a150c2c28d890c2226a2033cd271a82356c01483d103ee004202fc001001200341c8801513320ee44d0852506ce0104416802701ca00ec4c5803d131e01344d3853900c6064c4c9817b1c62025402f89a501561e1c6a0819d04d2189c33585130c12260a02fc62b002901064cc83b9134214944c9899d0be20e444c8854717f62df44c4878519f60ff402e89910a8e0e444c9817b134a1d6c10f805303760e0c3d1898c801b0054004804113421c6c0068993061a0c4402f805d07fa0aec4d280b700ce0754163879280cf26a44c6830d06222644166821f0552232202fc009000201044d084b709620744203404185160412006c1050012000400a800d05162682006c0e50a661564020800d0afd0106072800f03a200ec01e8783057626a44c7898b0e36263425b830709620c444ce8407008207544cb8811051a0544150827110b2225c20c848b129900fe072803d03c50056004803f002a10840824015802a00244d0404d813e09dc6d7403f877a005600084b7096200542fd8400802b002401f89991336264c1c880010a66019c4c880150b0a353402681d7131e00e460e86e30e6a00a406d8e00809b155400080091332264c07283910a6605ec183830d02fa265c02f804d0322082c01e8825004a0d4c1a687e680cf002401f899901ca0e4400081d303aa017c026c997131e00e40bd830706220a3c4d38dff0dd61cf404f8ce1131500fe00081d1018100a601c85311ad100564cd899d134a26644c883931b0100360be809b0b5a0272004c001001a00241c881d1002a030200ec0a5080d00560048367002a20b4026831302f60c340be801d00ba0ff4384880b004a08ec10f87d4803b00241c88001001a156429987af096e12c4203400b82aa284a004c01d00160034004803f03a6289c026801514ee064c54480e102f60c1c186817d0a6200a40218047004a28440ea835314d204141a6816501ee0eec3e6816d13f500fe026800b003a2a240708009002a00040be8a3d009200fc1058a77014600bc1e88106807f00740058a3d0092013454480e1001200545138a77005300b403886c11a4e05f42d280a91c010076004804d002a00340bd84b1095605f41b3882d015e009400e8041017a031c0148a79020a0ee40338a7a80530d9c416817d02f600940c88029005e01c435f8cfb095a0ff401f4029805228ea063c4b1095601240238a3f14161c6c520806789da138c3fb401d86ce0054416801d009201144ea401d861a0d9c00a882d062608e4026806702fa05ec057802503221efc004800d000200742fd80c713b628ec512821d005a205403883830d7e2a1c67d80771ae2154454240c783220d9c00a882d009a00bc03886c10d7e349c67d8029018e0f447008d6f03361c62063c01506ce20b40068001032200a401780710d7e33ec2ac804d0a6605f405181f70afe16941c1819b037a06e42a882990c9228d2014c17d143e00a405485a4815f0024006800106ce0054416804d02fa010c030805d00ce02944f3801d0416075c05183d1018e00bc03886c10d7e349c67d8d6f015e13dc33581bd1499031e5078a3b1502299c2a68d84815f00bc6b784f70a5a06f452440a58ab214cc2fd83870afd0076033803f003a29e4404802f1cd100fe0be8a31150200b42d2807103ee1b040518d271c0500760be85e9003a07dc05183d1005212b46f086f08053287c51d802d1412380200ec771143e169451d40098002003425b84b1006235ac00e805d0012362c069401d809a002c01880d10086007400f8001001a14cc4de802900e21afc67d8d4d00b628f425680a5151d002600a804d001600c406880091ad6010c00f800d06260c34416806100ba08e4074865703ae00fc4da89b1135a24dc4dc403f807e28ec1ed8844807f031c01f8a0f015e2742063ca6713b2) (ReplayFast.packedGroup 6 0x22ba4a1c3231b3124f63c981e0926f0ebc64549159b4a3932457c195041d22a635280f6888710b4221485983fa07ec5b7482b89c213d40c28834904b11d423e8920903312f425d882a81b30cac723867c81af035c6b380d901c62b0a1f3c4cb07cd11a612f826108d11ef60c888a88ce719cc0514661812a0092221c25f1b9d0a0e0c5881884ab0ca412a41db8d42172c26f885904a60a0c1e38d7d0cc2100405a80b103b6110c3de887310430bcc41281d903220a9a3dec0ef10b1076e42c84df0b960a0c6be80b1016a0f1c200866104a613842be80ef012a0f046eb82f303c2076c3c982a7004a1a5e099817286630cc463a428390b203b426f85cb10b2094c35084e1016a02c4410887301de0bcc32c8193054e05e4141817309221a5c09a8309060219cc01242a780760a9a221c4430f2519663de8659014522a60c981d89043216405884e10afa208445482f303c6073c0d388ab814603ba454cdd7077921fe0c588fe90e7062c0c2887c90bb097c14a4485890a205242cc6a101ed205623a8814906f022c422428382f205cc22c8490846f0a0c11b44438b96137c2218345071e18f434b44fb871e1434218405b80b2016c27d42979a260a5c18a4831890a11f4441465983421962416cc51161a0ea4623482585e605e40f0871b02e520862be83c0903b243c23f8920903311d4481481788fa245a40ac47d115d094626784468033006412845ad881a16b2408c33519f2119a136c26d0e5d202e19a89308baf175c3da48098f621592136c26d0df11f3e3e787ed868234aa3e7c8e706b60b3c17482f512620c9c1ac8c79065e24bc44388f711aa0c7c317856502a6188449147cd84b61e123e0c56f02090dee010826306f5035e6b38ac501ae2c2a05dc021003602ea325c64b0d251efe17a80d08f7b0bcc0d381d88f5f0c7c2618bf08dbb1b743d6c18712091eae65b86648dbb2f2427a46538ca617ca19bc1e7066d080e36e820302fd1e8e18b827c8f3b14bc6b44473885612e2086c10d08e51e160f3831d0d59068e1e685b480a30cb40284099834602623c0c32d06291dee07e84b889f315e427c476b8c6211c4331476589be147411385d30d2d026604c820c8dfb1d9437e89508ecb0b6c16a89588eb710bc30c45198c5e1462112c267062902760108013013904c6010809c825b096c11240058262001409641db8322064c0ed46cb821e1b2a3a1c62f0e851d4613182c68de3020c0cc87b10de20832112c6690c5e08923a1c1ad18d11d062be860a8e7316442f947338f62119a38cc10f0c4209f2386c4cb0b52169a384c42908751bf616b894c84db33c40a8420384e209b43a882028dbb0c7436e46f58c223914322426f8392077a119c26f040501fe119807e866f0cdc2dc84d3194d1b7636b86dd0d8e1bf417ec2fd04d6080a379c26306291bc60f286ac82a7096c3d887b30e1a1c5c35b827d055a054c3314355867e0d52365cd1f04f919ce01e803b0519197632e851912c11976317863112fd195e19f8084840b0c6410242418a620902328c00f02310dfe0d3837e81d30e4407445d78d7217ca2e8c5d10bae1472324c03b007a0a4a2c5c4cb0b521d9a03fc07f0b1518fe3b484468c5710b425c461d899616a433e40a986761c040544225866e33c438a82250d8d16061a085808bef36cc0078dc08b9f1a941ab45c98b720cec67b81508b8b0f6407445c1867616e411745bf8dae1b6c678875d0c3a1a1a2d6c56f0bf112de25b82028b4b0cdc19d89608b3b1aec3db458d867624c22c0c6a107a514e62e78538896f066425b4565866e08c22a6c5610bb5150e26f86950d26173c11345398ba6391a293c3290c4a16c433b45238b3a19bc28e45198c5a257227ec397166113ee12e82c289f315d428e44ef89b61002271c30f04190a2e26d828a896f040c14644b58836126e2b785f688d310c425c445f8676119a22ec4311ca106b62ae84530c89017e0d6805e88b7134c0a8444389b60d1431f85cb0d2d08c63178230844b0894341428b8516118a21ac48d07060eea210c66d1a16391a204c34507a7172c166422b8366029c115437f822a0a321aec5a906b90d7e0cb829686630f7c63642e183e20c52054c0a904590b3626f8694844b0bf411282aa859712340bb42c588da05da160c6fd0db90af62be8222842b161410740438ac2064c021851d03e20c5410a803b12e50ae616b88f6856f0c3c182828e854f044c01242a584c2186214bc25f0049089e31e8226851712cc200428586660cc44a242818a0a14043244255862a344c0f8851c84a70da42b2425180420512120ccfd033908ee26f868e83eb01fc0fa423785020c52113c6370a39088e0e181e083ff0684033828c83d307c42c741d18b8a172428e41cf8342078a0dec1ed041d06ee19d87ec833700d441b416b87261d0a0b4c49b0481059e25d876482c3014c14b4151867638ca03cc4cf00f10036297800c8283012c0ff413f868a34ca097c3291c19047601c8d9a822f013c6b840af867202ba085c4d71af9041e263876681ef13844d140e980723802072c55d1155036e02b8ab881a701840a040d1864e2452067c4c909dd013629d804c818f0c9c43f40c180c61e72057c4d318c902ae2b1845b071d02a66788683054a1b1a052c30b0602083a04fc2490f4102163528d2a80f3))))) (q (q (q (ReplayFast.packedGroup 6 0x260c4bd4017826604dc3304003802e000a12ac01704a9148e00b852281b3005c06c435f802e0d7a3f8c01710410a5e00b8296854f005c1534765802e1d922e8c0170ba114e600b853883a3005c0e84543802e150a021c0170085089e00b82268fdb005c725459b802e166a3f3c0171c8d1f6600b8e308fa7005c6ce47c7802e3622090c0170241147600b851c804b005c01245c5875217120acc04702b201b23ddc0c91ae905060a086be89f3005c3de84f88eb71114460474b876a0412354c3ad02090c3e1878305051913f627e88c08cc3005c04786608bfb005c29d8d56807f005c01f80308beb004c6e4450790fe246a27ec18b116d11160c2887484a7111463d41678c5a264a00fc62102cd005e00f801704a61fea00bc4e1002e26ea26cc75d0e95014635580508947105c1f5c9cd02a10eee26c868e802f0eec00b832506820d4c17a83ea877717f425187fb13be13f4283880107761dcc678875a89fb128c3fd8507002e13f407780970be90eee25187fb0d520eea3adc80702a21f62354c4a3097e1fea171c33d05c517fe26881508bfb005c6f583ea8a1f273461c4507802e007c2d586a50c0d0f9634e88a285c70b8c6fc43699a9e33ca1b3c33b0eb5005e1b389bf07d62f2400b83e501060da4265832707ce1a7448985910a1e1f4c4008321100e09b43ec43eb89461f1a1f2c36907d2141c1f54367802e007c1b38915002e17f42c884a3020a00244e1801707ca342c26d84908bfb007c1b38d7883f7030c5a241bb840207ec62a40238b2a06ea00bc4fd002e008c45545f58fe2104440044fd89461eea1cec39d076a2c7a251c01f04a50f4e1d48104803f0f4c3fd84a3098e007c4dc85fd1b8d128e00f83d30ff6128c35487a489471f9c4e283d30ff6007c00b802301de38ec051416982d2128a1e9c7ed1032007c2e685f507a613442db85ff0f6e1d841ddc4e509fa11b41dd45ff931e1a1a27ec4e509fa04122fac01f0bea102c4df81048beb1fb43f843d387a626fc00f43d3803e26f43f6882f1052102c00f836707a617fc64b85f51969210e19188428fdb272c00f45f587322d3228ac98d1791143e7268591099a143a1ffc4df1b89007e1ff89bb1bca007a283c5150a0e132c2da43ff803e1fb434e801f803e0ffc26b84c713721644287c0091a15107612785f487ff143c28a85db0ff6340c20e401f803e27841ff80ec93c3007c26b87ba803f143c28a85db06ce0da420180b7003e342c26487ba93bf134440347bb8ff610760c487ba8827104c208841c87a70d9c1e98e2f072e0e8e1d18b2087a70d9c63d83af1955076e0ed83d288131a6420449bd86ce0da426f89bc93bb130c4edc6211a11276619685ab0ced275e1968ddc9397132c4e549d58d3a1f3a4e9c5ab0379210e171884280cf019c09742c384ba0b8c19e82c293a30a540b8828e939f1dd427249cd9a9e13924e5c3691c310eee1b383ba803f007c00b8d9f0061272619f8d72938f0d3462149c5830e1eea256c54b09591f1e3e387fa92bb25746774373864a0dca4e1c4fd1385067e01c819e93870d9c4e18b2316660e4c5a049c386ce270c1cf83a918f9270e1b38c8b073232a24dcc4c71c99094e26b82528e6f135c25c44ad80ae087c39b84ac89fb26e41b389c2875f0ebc27e49c393862c7c1cd8b2093870e941ca8b3093730eb44dc49c1834208424dfc3671cd926f62e5840093730d9c1d983a118f516ee21b83768a1731742228bd285670ed4292802f1ade16ec02242af85660aba038c5010a1616d2022c04501920ed403848658a5621924dbc40b10fd26d669284e493670c9c1a948678992219a4a4c21f12911b462a380e10be21b420a0cd6d028126c627a882b1095209e02680ee8da315c43688826935f15640f049ad875e33724d4c0f70f5a212a4bac873110e21b60c18904805333f40144867864e26a2432c1fd1ad115862aa856103b9067e298819e883309dc5d544138826219c205886c882710642098974833f067c1bb441d882e10744324651803619424d5c097042126a63538678934f0c9413d49a5849a0d3a4d1c3270d4a0d722bac5750c091fbe16d88108eb719a40f387ee857b0bb415e400d806a0032133c2670eb5268618980090b220c1c109499f805a001a4cdc4d31c811c8e19c8722932f0ca47094993866a3822112c17b04492636352898c8f8f06143e34991830a222a02fc53500bd263e19d87d892ef115c4bb44218842028a4c6c1a710e522a659183a7169d19660c2887a8843008408c41a7884217fc2fe88a90cb202c41fb82f3039e078c0d380ef07ce028a4c5c8ed015e2422416c18b0fc5196607688a888431a94210865905ce05e40bb811302761c3412e88a901da02d4077807b065619cc2d588af1c620d9c1dd887f020a0a0c416840b0fce0d3463944438226110a210c4e1065622a407780ed00f61c3432c825d05ce19cc2d588af0c0a15d42be8e13025e124418981f10cda136c210465991521c3407680ef00f6196433585ab01460bcc3244659915203b405b870d016a03bc03d86050aea34d432c498989a2133c4964985988a2c2c1cc8c4c9307037c0668acc92ff1344427497b969603145c7446389b6118a4bbc061071d148e28e81f10a4525ce195867c92bb0c24180828e88430cac210867c928b03ec08c48af8322) (q (ReplayFast.packedGroup 6 0x15762e9855c84ab0c2c18981f104aa1f1c10b41ff865207fa145c38305151b1626580d88c5714dc2bf43f387e6112a30cc17b0c5514c62a885310f750b7e30c86c505bd1fd60d08cea85bf0b7c16d88968c331b1444d82dd1295095612e864104a90e8e71783a7074631ea215c42b0c311e061fd846a826b04e409a426384c61e02377c6ef16f91fce23e89008fdb12ec25e89168fcf0d0469742ad85e20ab210dc4e1135226c417a84e11352086c1a08d16843713844d489b1064a244c27089b113520bd40c484e1135226c410d883d055b33bc5e483090616265a10dc84f03d6213441d85ff0f661c5c2dc833b12fe0c7c4d3883f0c5e1c8c12d82d5055a0aac09181b30436065c0d6c1ad18791f962058d50826b04d401247e3987218bc16a8cd086d30da42ff47df8c5e36a461c471387fa1812187c71f0d4e1c4a149c30f1c220a4a3c2c1a11a1a084433582b68a271414289447f88fe188433342338df60c5c19981e704661e123eec5b10b4207e23edc32d05ca097409782e10c4a188c17e47d992de18bc4ab41a9868606a23ebc9810c5e257a2cec59d0d091f162478e388e3f240c0c388488b2f0b5c04f435786ae165a389c9290d63062442443578e260d5c38f44ff86ae13fa2b9c3570d61149e2b7866486cb022c5bb436393b216ac293862303a211a42b9860286c31a644eb435786c206143e2818b0fca1f64402836506c6393c3d88c390fbe0bac19e832706ae366435287d70bfe1ffa3ecc36103161f940c287bf0f89170e04185910ecd0c062e1830086c30d843fc44ef87060f1c27747d58d1604823e8c1e702a5136605388a286a3137c1a8429d89be0a721b0c7e906c10f861f084d908750d861b087e48f9311fc082436183061f142648d5908da122c6f287f506c2201231fc4c90f850d8619a836506c218b423384d30c7d04fe12e82e7027d1cce38e87328f770aa415047ab834a15e40f1470f8b3e07e2362c2d705b20b5444c469580ba1e0a330c4c90cf906ee42c81ba8c8b26dc0824131807604c408c463b8632269231ac4d1124d172e2e585ab0c0d0a761a0832709960a722ddc3471a3506e626b86c4809f087402781b883970ed42dd4027804e072a11cc02704710a76013829c86a3009c1a84359804e0d6228bc0270a2d000e01380028bfb009c31d4017804e005a2afc0270abd174601386348243009c090459b804e1982234c02708d1036601380d8854f009c15342fd804e0bf22ccc0270ba114e6013853883a3009c0e84543804e150a113c027044d152601387ec8a3b009c2cd451b804e1f9a288c0270fb107e6013851c804b009c012419580a615220c9c5e10bd631820c8c0350bf9054e19d8cf4804f06440a980270fc506461a5869502a60c6c1a585110326146c0c887d10b321f740ca84c905ae076417987db1bca37b440186450fe618bc26988110e4609340fc87fd0d46308a34ac19303221c3c0ca45c183ce1702186c30d09621a520dec1a503791d96265867c88f318b423384790f5506ae0d5835e8203098c08045138a2616d2379ce451c0d1ba61cf87ba8bfb03cc37445bb81be01d20a2c013001e051211cc17b0fb226820e5c34303da08e40e5832d0b761f640bd86f28b770cb41a181ed1342351c2fe41bb83762d9a291c10f13b90ebe01b85ba874f0e9c1d743018d320c02101c32104050dee0bd837a866f0c7419b446983a2148a188c31108d10bf61a2876485f30be417e405f8a66017a3d6c1890f590dfe179837e8a870d142a1451789ba18d43494509867a02121acc4dd06a30c9c1a0829d8d3a20041f2427d8d320d72118c32d0b6637520a9c153065a2032114c48f1ab1054e0a98599032a13246ac85110a12064c0c8848f04f9065614e87e282a7054c1a8819482a70c9c1ac834119be0cf428b85110bb61ff4401832f0a362f240da835b0c8a0b3c11481850fee1f543ee87db10ce08c4317831f0c36054a114c7c9045216e467147a385a2096c3d1480d8b5622ba3e5c32d13a51f0e2448d588f7b043c40c429f881a041214ec1830f8508a631787ca844308a41108c26815319a40f385b9015109f62bf81dc804f009c17787bc832f065c13e829f179d09f6154829d1849065e61f829d17a9009e0cb8195067e0cf41a0832f0fa21f6c40187dd0faa079c12d831d004e1f0c169880d0e1609f2406c6690d8d09f6084827c86a30d443de46df8dbe305a0cbc197101a18844094197832a186c433833f067a0d043fb881f09a21f6c18e86211036065c411481f903e1884419419783ce1c8a0cac327032a0bbc1a94195832a065c1938315095600242c8867d0a12146c3134691874e3472013c1930322009a2ccc82d0fed163e2c78599176a0ea45d7459987320e7c5d8458f95aa2b4c1c98ad6895f1aac33d411f823e05ca180c59906021a5425284af0cf60c142c7430186020c2c33d84a90b1d18ee11386908abb18ec2ae48a389b60e0c6e2486384ba0b9c148482f87c2128421d482986da130421f47ef862e1fba410c2430f412066310899a900f0cfc677480182421a4a21ec621087918d631d86350a39118e1c184628bfb07b469882391a2217f4106455d89ba1a3a150c02d0092218c0df429d85420a74614429f97aa0a7c5e3400380f600ec00141218aba19ec2c281208abf16142af851c8ff7) (ReplayFast.packedGroup 6 0x16f436986e10d7a1e7c6a087af04fe2adc3334285866a24a43de89228407340c101425985da070c43881d90af202fc0d8420391aa13f4021809f0a92080c142893111ce0ae4195808b098a079c121831b0cd20ccc3fe82f30e4e1ca436386d90df6096425b420389fa1524199809f050a090c0f384c50116080c4b0808b016625f22a4c043013e0a142a488e706560b9c12e854d81de03b405886728a93230426283330486079c0458931040719a410188030467090c18d86d9046605fa152c69906560c0433d8677094a146c34785570c050a1646a8409050a230415c82a50d320cac3fe87290e561bec35b808b1c46164433b861b11ee248c3b58928850b239c34c840906360a14460824303ce131404585490e521ff453282028a93090c36c817f14ca08ca152c6990aba0a921a3c3010d3217f40a3863d0a910a9e3938596813f027c283426b816a009204fc905013e010c681892f054e0cb433f86ab11aa19fc124826b068e0bb43a188f6868f310416d834711cd150e6f88152868f153471642a7925e0c6c19a88d5118209242dc859501161cbc37c86fb19e21ca43cb86830ca618ea136c26d1842054a135c5b90492319a04fc09f1209098e18f871884ab0bcc0d081e304aa07620e6c31f0f5e188436541af8f5e388429141a5862e1bec356826b0409027e497809f126208fc0d240b38b7e347c3d74027868e07b41968027016608e41318d47035e07342ea85ba84ab156c6cb8d34834b235402182a7034a092447b88e705ae0952145c48d0515069617681a5025e239a0d2c32d0a8616c40d286770a6a078a2dfc10f0b7d0bf62918922854f235418d86490e521b64491860d0f5d095619682f304aa1e4c3c2808d1b2e0a9a04fc09f125d0b3639882b785b618ea04fcd0312620c6c262804309fa235404585951c461bfc37d86bb0e5205fc08184df0c92027c47382cf05ae0cac0bc88f7068a218c0b985390c461894166836b05fa19ac33682b68c930b6c04f41158226045401245bf8c421e8a040c1ef01010ade1e68ce6851b0c2c18482f3132d09561798c40846b022c49c412f825e09740f88996842f092c0a940a589921a9c2784043910e1fa4021861f110d010e44380430e1101de23387590469010e4c3888910fa22046f287330086164419684c90cc2186c1998d5908da131418d888b0b7201dc16782d705b621ec43c825d03420a344e088830206020c2df817e80ef09243d088110e56221435b87c30f82199a021c249065a13243d282b70cd60c6c44587db0b720b3c16b82db10f621e412e81a10c460a3431289971b2e318c052804304aa01dc10b42b78636222c3ed82cf05b621e415b81a1051e19246cb808d06bd1f6e12488110fb61e823ffc56505ae1ffa346c68d0e5d1c264c388870e121cce68188768e13220438484c90e66201640d88051149206e1248247111d200e39487fc8fbf37c42e04733911221f443a83190b2a022c136872f09a61bec44287970e651a3634687fc8fb71cb444286b90e671f0c2d647099bca222a25bc4b702fd101e34a84068cfb19a421487328c6f0c7c391423588e21c220e2c1ed038a08d41128510875b0cb42d885350cf90d0e6468cb9075a2d0a0dec32d0b6206f2131c1ed0686098a2fec6990602204c28085fc8a9318dc1138549100517f62e385fc884300ec210476f9bc608b20e4c3450fb504360868968825f09741a282e5025e146c31e81c91a891c961a281da821b18840864657815e117c46445cd816e17343b781d304790f963ef82e990e61c9417484dd0bb20f92174c1851116195c0c28889064e1c946cc81851062104425e850f05d221ea32bc6570e49200605b80268fbf061444047258e4a1e2c43947458642022c14dc595053516b62d681048537104414d86ff0e5d1c960c288810fbe206214dc4bd0ec21c9414d45b58e8a16d23efc7df030a222c26884bd1112104440085fe8fbf1f7c40cc18510ed1f7e0c288730d4a0d6c042830b0f9a13843ad888b03ce021419e86a509a221ec1908723036a21e23e6c6a5064e16ac10781d70c151a0626889cd0d0107d619d86690f9901fe03f8ce503e91f4e18580848443143c464421d843a08845c0821f16fd06be28887dd042608440f887d3035e07e210ecc57186a08745c646d1923a105c485469186721f7a13ac03704e9157e229855e8ba717bc2e945cb8652390a2e0c2470b8114b634c85ca875f14b41d7420d912a07b419f89a1064a08322e8c5250d21168e1da86d0854b1a64180832b1026146c25386770b4615242e882a490270cac28d8678901b12f425d88ac900b090c44848038656189433b48018f6e1d8441884e48fff33a43fec31910411b7e190825b0dbd143e268850e8abf36dc2af44618ab211823fcc339067621520cdc047029e066a3fbc3250e411eee24681788a9b068410a854c8c8315443dd42b18c72190415847c78552251a1dbc135076d10662c285550bf6176a10ac1f104290b867228676846f09cc20c420d846e0832158c2b105c11e4e0d082928ddb1e4c376413d877224f2080c13d020118ae69a862a8ddb26bc315c1e10c5607622f3c1e103b214dc60a411d875a04722efc5df0ba633142f38ccc8ba7178c2f68cc688c705ec37642b783420adc68642e185c207e21dbc48d08c50eae1db83ab1641))) (q (q (ReplayFast.packedGroup 6 0x16e02d83ab0685016e1d283b107662c92013c8a91681001602d8e2702c2009c0da802702c2016c002814b038b0cb40d082ef0f0a0a4c04981c504be04620e2c2ef132e0c2c67741bd895612c40f7830c82c3009c0b0805b065a06f405b8dab139216640e280ee82c3009c0f881df11ce1a9402d89d9000a052c1b986f502360584002805b1262042447b862f04222eb20efc8e703be07c402d8005065a08cc0b088d50b4a042418f866911ee246c12d812d098a24bc36b870b0aca05fc37882788467077c49841f180b61fdc01341df80b6392401341ad816e166411e402788d2001602d80270b56374c013804303d6016c0138043016600120a3ce3d02fd02ce2d587f505e607c4033400580b6009c2d580050b9a1f2a002c04300b6009c2d5832d016627644eb82e10c0e182c5b284a70e8215e40fc861101de365c0768083011a024c28883fd028e1244002813319fd02ce05980ef010600160d68507000a239a0a3c4db026a11aa059c0270086016c2d582ed0f560a1413280ef1b2e03b411c8511026610bc67f809f0922136c31c842b0cda1e0204fc57d0e260ef2028c2871365009e02d8e27004e010c028835b05e21f3a028c0270086014402d828d19d9014602d8027008603bc041832d04f623dc473825b05aa07344914027804e19fc02d8051013d009e059802700b6051c0ef897104271a941ad82118fa61f320efc52d00b506b64ac89670dfa06b44a841d18422084c29e830b0c95051e0a3804300b6027c156878b01de020c4b0895504b60b540e6897c838f098c1e7847e828f016c0218027065a09ec4b8809f06020d1c2d5869912ce25444ec89d710d2051c21f896a804f016c713802712620d2c04f805b0d32276418085ab0a2e239c28d85c70549009e02d8e2700b6071c0138930838f010c1a5809f00b6246c00281c68167132c02d80970b661d9a02dc1df00b6268c482805b03be268c059832b04fa24c44ba861d0c4618942d483350466110c2c581d11c4a166a119c9231252130c117c4d30cfa0f0c1f342038d4a24320efc0b300b6077c35281b483bf24144ba814b040502ce0ef80b303d6016a059c4fd03be016c0f580b2835b096c0e640b391ce06b437e805b0166259c4ac825b039a020c11a858b12c902ce47b89230166020c045858b0a0d06b647381ad03be016c12c88d4835b06b449889050cd2248c26182db0ffa1ca430682328407080c28341df8eb608bc02d897513460c9c35285811262239c19c866900860c74169825b18f223540f386c70e16077a117c8f700b614244ba41ad8812016e02d892e8333186c3b2405b80b606b41938913033106b60cc805b05ea034449888c1064e235439088f70aca1ed438187de8333066402d88070eb6016c0cc82ef01a208bc498888711ee0b6431788d5048e16e40d68c3e82c30b4c0b041999a060662117c05b064e1c820ccc22f00b6230447388d512620c9c3908198845f275402d422b83ce091c136405b80b62412102c3211a8506960778d970b35066647b81f51011058616e894c81eb354c3da405b925e016c1a584fc80b712dc02d40a9865612ba02dcd0300b603d4126831b1262235447b80a9054d03d6115805b0696027c265824d063624c446a85b903ce0694473892301ea24a411786f90f2a0b9c19584cb049a0d2c355867b0b22167c2f98205102615a40cc826e81eb0cac0f389310b72202c126834b09a6116c1b387b30f6a1ee469186b70e061cc4116834f1262134c35586790c5a379c238861b01ea058432f41a591aa079c498880b0696027c126831b034a24a411787270c9108be46a89310b72202c67887010d0e08bc26680a7056f0f1c1f441a583ce19a412684d308b60d9c3d887b90df61cc41a781a50b860be2115c34b12e9016e1a5809f09f2016a0ffc5231c52098a02dc34b013e0dec02d41df84c6248a02dc8d503ce0ccc443834b013e132c126831b1252016c47b82b7057218c42cb87270e521cac38086fb0d6e248c238876b0cca186c2b489730b220bcc0ff820501060664073822b03bd0b4623b8526856f016c46a88f711ce0b4419982fd0c75016e443834b013e016c47388d506660adc47382fd8e5216f417e892887d318641bfc4db1b2237142af838b0ae90dee26e84cb078e097430c82c7816a166c1f4425d89ba132c1e38dc50c320e2c2ae405b865609741bf82e7068a0b1c02d80b1004a045434b42c785da039c00b82c706f513e626f80b709f10b1e1768303068a132c16385a70b77167c2d782268aeb166c3b3437b89be0f1c1a284cb1afa100c3ea837b0256018c2aec59b1a7115262d786c489f317646be44b7869621b2234c14b12e907fe18c868c83df1f5434941c78b56239c17387f5034207fc0e381ef022907c60e781f10c4613e2142c46903a215d2002c203013e00141428517096e24c228bc26913b22d9419685ab11ee248c2df80b30e22020c3a682110426148c29e830b0a2e24a2142c005013e0a1425bc2690dfa0c5c47b88d5124604b438585be850b1a64498400584d2027c10185ab050a275c4ec8b65124600144348147125210fe11381af0a7a3352142c09f0d32001213fc62d19a2117a002c04312620bb416d84c50532010c142813b0882131418b80431246043c310817708da1234488836d18762f6421f80050ec6) (ReplayFast.packedGroup 6 0x1961e384df09960cac0b9811300ca10046e287d5032d01961c3855c80570194173805104d20a340d384cf00de0ba4143802b0676117c3d987b71a461d84272862d020a133c22084e105c612442148079088e048c1c98175020601da032c02b00a209a414681a7099e01bc16987b70ec2139432282e9050e04142518147067608bc171402b80a20ba4134828d034e01bc015806505c609a41468287034e117c3d98d230c5a014403784cf0852111c1bc8e6c80cb0b9c09e8269051a0a1c19d8051034e133c27084fd03ce051c12181510b7208440a987b510fe029c38180e7045a023c00b81b302e6019408a406f88820a0a015c269051a069c267805105a61edc3b084e501521ecc69187b105d20bbc319813d072219a4220828709c213f405e814b0c8e0b8c2148079024e0494015887f131a09e2015c5bd0df626345b0802b0e3a01bc1e283d507ae1b0471187e10ae502a60288269051a069c16987b50e061ec437d82e9050e0cec27084fd03ce04f40a382430b820844053887f01ce132c04180a90b220c8410342ef831623b20ccc59103310ba60c5890885c7062c48042d38316262a146cd03027909460c58e3e846b330c0d2c18b0fe5051e0c58906827b03dc028c05104d20ba2028c2f100a226341ad40519bd2014413488ef034e051c09e81a4828f1104412413d828e24941918721027905ae2c88d00828f0c8c390826911de069c21484cf050e02f4178813d126623e4190862d0cae0cec28787b10f661b64691844904a2048c09382e3028e040c0b58076827b09a44778287048e069c0f382f1099e052c14684410c8e02f427088fb0c62317458a8491027a0e44627807500961afc6b68d8f113a365c29f8d35185101460d282f1064609a4068805105a61a944d181a716ba004422086470312213c422862d06c9014602882038312211a028c2c705e20344101847d00a21ac42148807050e079c123823505320624427862d067605442dc84a30f661ed469187030ede094211ac24703ce0624427883f0ff20c8431686850b720d9c3d987b51a461c0c11a844880a309a4220880700a1080e0c4897e834b22f4178826904ba03440c488c5107213444778203050e069c46181510b7218b43d986811a46104422488bb02460b8c08981a482c30d14173816103490ba640381c485c70bc40b942d386560bc4352835484eb0ebc3c68274854702dc45142938a02140c2a4426d8882191c44f84e10926121466b41f98aee15ec0fc41c5834e0a940c2829310e61104270888b08ea18b40e286a51bbe124c13641c5911221cc1918721099e222c19d84670f66348c4418de7024618b423a8429088e11042708493136221cc3238cd7038a21d4123850a852721cc1a08cef10e5069e0d3805105261454169429380a2069c152892b0526246425e82d3082233b41a08989125a17fc3db8761104a1392149c92b0d6206144428293012e33b41858d0c852722fc12386b103ce0bc40688989125a0a362dc854280a3069c1528051051a0f4428a82e8851b0f4417482f106460a4c1ad828d06a50a4e1e882e905e2034417784d10526230c45e841106d10a4e1e882e905e20344177833b09a212f4108808b0642249423e829311f204ec15182e3020618a42ce817e85270f4417484bd1872143c3d8840b0db20414149817e85df24cc462892708fa1d12011c2c7082206244bf88390046213a0e7c2451b8501460d382a500a20bbc0e78203123a37a448f85ff0f6e1d8448f84d10fda0be440b84e485f310d436841cf8a2a073a177c2ef03122112177c9a31ba20b1c26584bf05de04142418417031225fc1f5884e85df086c24688a309de0e0c2fb876708320efa163c1891099073e1e3844309960b1c0e742d9800605da028c1a7054a01444d183e4832f0bfc0cb405190560f94265835905c20b64222823106160142170c18511110b660f3899109a20f9412385b902a6029c0e742d3830a22120d3c18b034e240a145c98d06c5069e0c581a683df04ec14541a783de04fc0d382b9920223fc1f284350c8a23f41b68c96834f069c1f242b780f600920f7c1ef054f062c481427d865609f20f7c4e101ee07bc4ba425d88fa22f209fc2a501ee062c483813f120507be22181a4827f1fcc43984e103de38fc1bd813f0a0e1d1412a88b683df21cc25f84e103de141c20884e50ee61dd467886fb0bfe081448488b7027e09520f7c1cf06f607bc0538909048622dc2dc87d0839f136c265825d056d017e716805f039d07be1bd81ee84870a9c124824311850a9e4838247116d0a9614388c680570dbc015843a8527040c3dd428790320a4c10182f101a20c8c14388d911ae12fc0c4883b054a09ec4648ced0a1e0c2c2088231119d0a964588321031220ec17880d106460a9439088c8854b234446c84d1097e235c61c850f0f621ecc20884170db2348c46788cd09960a944698de702463452152c44306fe123405a80b1022a05e2151c13b02e50a4e0c588ca850f11f4468405f80be38d2142c24d111909e6195835c84df1044287426d8c8e335a132c6f709fd096631687d8845f16a41174235854608b2108c247042108ce318885e80a31e442d98051135507c631681f0842313442dc85950f3107c62dc84110d0107be26585b30151077e2c1835682c304cc3a84027804e)) (q (ReplayFast.packedGroup 6 0x1d842728051082209544704051934e0954474402b8056007c0118051010205b4496801303750146015801f011a269c03c8023097e02040b680ef0026025c0dd8919125623d420882f500a100ae00f808d134e02cc47d802b124d02ce00f808d134e02cc19d8339119102ce00f8475099e01e425f84670f621edc2de87610a4613940778097124a104448b408d80f2049c27086ab004602340a382a70822123411a408d831612fc23a82e9028e07c446540798046007c10980790516044a03cc01f004603bc04680930106084c0b681bb054e017e0d782e280470414011801f047e008c00f87e700f202cc134813f025e133c25f8483003e051c20b84e50eee1adc177863105a20b3c02f412f8166007c01182e7025d02ce093811303160b8c087860d027901e6011801f0166062c03c88ed003e044c16a825b065a16ac34c836113b2129417181d10106073203cc01f0e4a389c08989b70906062c34c886905c6240c0878078804704140ed801f004605a40de89a711de24cc47d81c711d506f617481698046076c0b4801f03da08c447789a709a212fc24181bd082e143c27288f111b61dd42de81c911e506f647c81bd123905a601181db0906051c20b84bf0a1e007c0c5880111d9008e0ed801f02d2269c011893311f6071c12a88ea838f15bc16a825b038e249a011c16903b6007c4d38483097e007c01188f9037a389c48e416985d2076c24184bf0316241c0b488ca83b704140c5801f097e389c681821304a2232c47f82e9136e120c27287730eea33c42de845f02c2044c17181c9821e188441441c585e604542e541bd881612f4241850e8153020413540518152014428741bb885a0eda0b6c0ef1b2e1442097c345025e05b40e4416788e2059a0d3c67f04b10696163892e8333134c6f3405b88da016a0cbc3170c910626406804282eb02d46ca416d860e06f20b5c2690389058613481a681030234040415389b61e0209dc2b50561049e27085071c4e007a032c1bb000d014609182c48047134420b84a30441007e01188bd00460074459862104ba007c19380510f7e2312028c01f003a22cc3f187211169008e0288203003e07ac0c4801f064e019425d8051003a20f44268621021e0bd448980d1107625fc427802303ce091c19d899b108a172426c884880f312ec2678079139d019623e810500a201940c4801f1346007441e8837108a043c09340658312007c1938051003a019409d869d06b2132c2098011106e2dca09dc4bb109a213c0b489131075019642484cf107a213429184170b7a1dd46794051803e014423680ed01de0bd416c817880a3007c0f5801f0f7e12fc00f832700a2007409d872102c201940a9892504de23ca0a9c4d10c421f8c47c810f0116054a032c92700ca23ea0b4c4d1094604120b0c051003a007c25f813b02c2249448b892711e618d431b850f03ce105c46882a302090586193816111f223ec268816909ca105c21a810482d31dcc67885ff122623220b0c62105aa096c3f1891f099607340418d3882770c9c47488eb0276058446d413b89a20bac09d8d99054a128c16588de82c3143c20b843511bd014600f81eb00a1054e18e84bd0b2a104414d84e50eea1d242de83e3094210f40b04051803e0c9c028801d02d2054c49587451226234a0a9c01f02a624943a2816082a7054c5ba81ae82a7133c25e841102a505a6474874512260a920a9c9b5182d014600f81eb02a6007c1938721003e0c9c02889251242245c265816906a2249a0b4c8f3066e058648988d080a3007c3df862100a223d43f1892c80a31884193802b0852148c47888fb0b7a132c31680510f3e198c32b82cf1b31054e00f801d11d2238414e88e5099e0c844758d010b22052468182a4829316e4115413d920223f4093c4bd08160db423d81270eea139424f849d07c1049e3a485bd105d04961d48b3a803f03dc00f813d016e049c0c5801d09c213f408988cb10fe022c17181250d320ae40d782a6824b022c09286d90eea1b6c3ae86d719e20b8c08781e7097e38fc17487e50cd20cec08286df0d0e23b42db81ef054e11bc214816909c9049e386801e80df10d4153401f827a062c0a380f7016e232c27084fd003a044c00f887f024e240200fc13d0316051c07b80b71196090c00e8113034a007c20b8105086a0a9c480860d035d007e25f801f00de041421a82a7099e13943ba85bd0a46240200fc4bf0ebe1de4272849d1202043c00f413d81da03da093cc1705820812092c7af05c5044e0c588dc81530b5412d869080f316f44ed40658116096c16a81cc80a31ec436c8e4f0f5e0f0c70a402b84b60b540ff401d897e00740288872803b00ac00e834503b60192037c6b90ade05ac2fc406584d20a340d38051027a007427084fd050e01bc0a3874510fe00ac14984cb02c2089c2dd83c8803b00ac00e827d003a00ac09e82f30656076c184854c803b01441778269051a069c03784cf050e138427e814704860074082841709ca1de43bb832b0d721adc3a2887f0ade18c432f81990bf100760288269051a0a1c0a3802b034e01bc22084e109fa1d1443f82f3003a05dc0bc81130292018402c83fe803b014427084fd04d20a3414381a7027a01bc17781470e8a21fc121802b09960cac22084df078e0c44032816d052214e41be801d1a01) (ReplayFast.packedGroup 6 0x76002801c834b0354264801c82f305740bc402b805621220b5c4730a390496092816b16560e7c649412599620494642416b87260e645a4416783e238ac58b839f18d504d65848b0b07262c1a07ac1c716d20f645b540d1877a0694082401d936204d409389a903020bc410880d103ce024407a80890b7205a4187801d0c8e134c10b80a70ff503d609389a905e2034404881810422079c1228135067a210c0b5830f025a117c31684d30b721ecc07a8d23036604e41618123033104d609382130432040c4d480d10122059c6ef8181048a04bc04485b90aca1ed438186b9039e12d40f280a7020a228c09a421985e21eb2109c21913520bc4108c943020507ae3f4800483cb165420a841c830302f408f89b100470014011812680df18bc19c866905aa096c678871500de1b1c34182ab020607946de416b864e173a0a1c1e7048e050a07ac33b01ea1a22089c23902d5022609681810112044c02189a30d65044e044811305ea1eb2089c089025a06dc3d64087817a021a044c181025a022400281eb1069022600283ec810f0224043811283030604107c005024d083616e88e883b3078c71a81d8840f055456d4203815a30120a3cc5f0bc2318206ac4c90009022e26383c70e6d021e043808b028d00ce01983db0752035472e41ff82ba05545cb41f595be05345764109821223a20f8cc6d18e20e6458d41ef8b5e1c3a0f6c4c9075906960d283a3074e0e720edc38b070e1252069c0d31ac50746481890904fe232a0e6c90308f224220e4c183120d071e6378c7507b62db20e2c043037b060c47f41a780aa25e20d2c3a3034a0ea41c98b34834b2c941cf8c7e825306040214073834a119a02ac12d0882069c0398925085211c42618de512660cd4269862d08ce19f43d983c309920cac691844706f2015430d84d708060c4405a80b1022a0bcc1484055866a119c3d98d23033211c426984290c5a111c02a86b70f6216f44cd877f0872197c16b81290a8a0e5c37741a783062222042c1a7010a25ba0ddc4c909d906ae0c18042834b1da40cc41978bae0dc20c5c4c70b4d00fe018803f06260c1c0048591041e1ea2013c3c1004d06265d3815d162106160b2815f15b505ae1948315052e06ac049816a804303b46cb8021015105e65938b4507262cda0bbc3a9073230ba0b6c5d30bbe17a42f88cd882d70c0c271401d803a1462021c01d008505a600e86dc82cf00742c64161803a221a0a8c01d083d051e00e886a827f0074213413d803a109209cc01d124504d600e891a825f007447b412d803a24ba093c01d1095047e00e88c0822700744a04101803a108a030c0610779027608d81010929026642781871211008e3d682f51a5e2f24184830b132e008a048c01d1261008e4d38d2f068237ac0f580d7004602f40d2810304960bd4048809d01321234670817881330414376841b13090246697830b1bd6269c17a8325013202443c88113026a05dc722848d0c55008e05e81a50206092c0118647162a037c62d411385ea006c09c811e8207007446a40f787ea112a057c02f0a4a168a03bc01d00ee24a403b88e5015e086407b40af8992187c114892b0226243a03bc073000b007400240739bca01dc057824d00e60b6c3f789270a4607fc3b182fb059901ce0578077049a0c64475833509a6119c40887b10f660b3c16b86d91a46132446d88e30986066433e8123078633fc0b9848f0206385c03940af9bca049c30f80af1265049e30f88e881ef340c46940eb803a239a057c4d302ce249203bc0af00ee03ac07b812711d503de07588e5003a001426488e91c4e08a4681833508ce1ed435c88c711c2237c12485b9081a126a075c0f7024e24cc496812d11b203ac04181af124d04b60cb87290b7a148c4934127803a379400240f7803a001426480f7024e08a4487412781ee24ac68181138ade0b6c49088d308fe387c0cb40f7803a0b6c19a8005099218b4269846702ce1ecc35b892505a208a4082407780ee22ca059c01d03e6001203bc01d000a01dc6f288c480ef22fc2698076815f007430f800480ef22fc0b388bc80b7165447f4027820a009c02d807706860ea464c4077876a24da039c8eb11c2238c46f833506da130403b406f85aa04b202fc513086101461c88072805718b41194023803a197200fc6130861007600f882b00be007427089a312e9007600f80231056061402884e112ea222c19f801d064e13441a980af059e0c7c39086590672096c61c862f0e461ecc0f287170ada0aaa011c01f030a00ac415805109c225d443b888b05c20c9c2ff87b1016611140fa87210cb1007602f806f0039007e011821b003d01463c580510f1603da059ce2700bd02be0c28878811b156c09540858c5a18c44ad407986da0412037c0970419017e0288023030a06241f28881110a220c40a84cf00be222420884e50ee61dd43c58cf10db2222c057815110f621dc6ef880110f2305c43a405f804606141f2888500a21e2c04286a5067a09b2028c02310e500ae0b588788047340c011402180420712011c01f00561f9c011801f0102044c0b68d970389008e015801f0fce008c03780ef0106017a015c02b003e023402882ad11d5014600f802b004602040b68013037601440b088e480a3007c04689a700f200ac077809709a212fc23a86570f6e)))) (q (q (ReplayFast.packedGroup 6 0x2dec0648bff005e04f43ab86c90089037e57781b5027202b4244848f000e014460280df17f2050460083f1026a2ffc5e1802f032e0f442e840df95de01240288c050a8e04e40038bff0a4a00bc0f287890592037a0dac05103c502b65ff814118022bbc0178051180a001c05687870f12349c1648d5b07a206d40a581ca836b2bbc0cb8bc308ae124a0cbc155008504d62a083fd180d02b609a8141180201446028bff0a4a001c09c83fd015a301c2a081e4826b2bbc0038b7b019204d20a0c05106f2034209cc051180a2bbc3a5800680a32bbc00381391802012c0d38bff005e05e4247814109ee154c5fc81d517fa065c0e8873f0d920594028419787a2059402140df81be254a0a0c1391802069c5ff802f0096037c0a0895282f3037c10741519a4e07420a4c75302a1050e67d81c08273001c1dc8aef07a62ffa083c25b063a050a073c1831275005e00b89010fd204e200bc017030e211a00bc01703d6240200bc01711c60b6c09c84c9004222f40bc8925049a084c4938335002e238c18e834f0e4e1cb467886b90fde041c49089170c7e16542d640178272039c00b890081cf1a9c0da4017842a008445e8179124a093418c832b027213240f38213124e1ffc2dc88f3040a245c0c188831bda248422d84d30f66172435b80a7032e05240738591002e19ec2738cfe832f18b471c846d0f8a1f040cb859102da186c32f4205804222f40bc8925049a04e42648595040a060c37d88830f2e08a42d642139bca04e20bcc13909ae05e2083c3c70272135c4928587124205d430c859b020e164431f87c10be6084c2dc88d0842b340c4684213816e042c08385b70e7108462458076841307a44234203908a07fe0c388fe83eb211403c8846836706cc40e41e9830e24020f2c3910ae105461c88150827f0e4409f413d872204f20e8c3911add01d61c88074839f0e446c74105881e04120e6c487020906f620d810480d301a408241b388ee04120d7c3a10209069e1cf810483430e6c0824193872a04120c4ca29040506160ff81f480e70cd403941798f36001206cc1a501b105de70d800482db06944b941678d3e0eea0adc3a50209054e240810480cf23a4033893a828f051c5c480c51685051e06f8ac881230c3c6c9871e811305a4093406f81d604bc04880890046047c18e806f028d022635585dd0111051e075870b025e0b5412d8263027101ae035810482772014142413581da049a08ec16d0bbe04740a3412596162c3c2f28b12823b177c2f285eb18c5046606883fd0c1104562ac811381ee0e3a087c55510a20cb43ee86130cf103ee6d08183108103560ad811d17bd02862b3855b01a1024e0b381048043008404980ee803f0fec07b801e813b0fec07b84fa80ab021402a87d68103069c4b44021804203ba014c3dd066100860028e3b01aa0cb404180290cc219ec34d808101da02dc01082290f86027406883ad0142155422985db0c4e068410a40a19c4e010c00287e91c76072400280d51ab211b4196867b0d36198430d87e9015203ec08685ef014104365a3815d177503ee00280d51ab211b4196867b0d36198430d87e90bc602860c280a08153062405485e1161605745d240a9962605745d4409d9c4e0354002822900861f0c6ac87e91c760e141dc83f507fa07a406c809d02da177c0c981888043001406a80ed1ab202d411c80810052389c0108043015203e607b84948153041400280d5065a19ec3f48e271c7603442c783ad182a07240bc815d037a04d420685e3168d008600280d501da02d419680290cc238ec6f680211c8a0e3c70380d08143060c0e8409d821a2472040c0ed000a035419680290cc2020471d80b5015208e407d83fb01a2027411481150de5027604e800501aa0cb40148661016a08e405480fb07f6034426b84b9079a356408d84950c4607e204ec0ed01aa00146f6802909ae02d40548003047203ec30c83fb02a60f3408d80d10aae0362014c1f10cd6001434d809d1c4e020c10581b3021e010c2c88009041216c43f480811c76035419680a1005203e41c3802501f60fec07640f9808603446cb8569004a046c07c8463051e0cbc1678183039900a60fb810501da02dc054800301f6118c1fd8349024a034414c857f0ab614fc5708029081a06f2014c0070a5e00a4616817715fd00a615081bf00522c82050c0050cd61a6c2c880090b621fa404080d5065a046c0508119128a194412f8113051e03b405b815302760d2204ec00501aa371c1058081065a19ac04e829510ba0d7c0548212813b0354002869b0cd6020c10581b3021e164400482090b421fa419681cf01da356404e87c304221f741c281ae813b041424a809d01ee0bdc16f8166839f02a407641af83f20342087c5b1000a1fa40408e271c76035419682291bda073c3d28d970cd6009442e807711ba041448081af021e18844b1840d177906ce1058083000a1fa40408e3b01aa0cb40f281b31bda1e943358d97004a217410bc07711d225b40d78968821b23a4084810c842719ac196829504c21f741c68561080906ce71380051c761fa40d9410d898a0c7c0bf86db0eba060c086896c8423099c1128617057e191a0f8c7a5000907962d8820b03c9073e11481cf1ab1079600287e91c4e38ec06a8d590392010c11481cf82e207620d9c1c90085) (q (ReplayFast.packedGroup 6 0x333c0c4814f177101ae00181d5009e1c6c06a8117001614dc09a8007015a14cc29a857b0a3e21940fe86eb05921cf4035806d0296005c1bb849508aa054c21b81c482a72e745c98641177d045e0248047179501ae081806b0322010a06ac04f001614dc0018007015a14cc29a8b4516922b5c0fe8277086e005c0cf404f8a6e000c09a8007015a075429985350af6141428f80d502c6013c5a28b4110ca10cc375873d02a9013e06a80690d5230c465d88650dc633ec4078cbd07fa2e1c0278117053215446608da7030d03560348c8b191e2c84616886503fa1b8c3758cfb0592203c64883fd1706045c1fc855102a6325436680d480d301a46458b21035e31ea034c0690d52030c65440699662064c5a0400b82e2002c0e3806882ab005c1bb40698a6e000c00380ad026a15ec299811510ca1b8c6b68cfb008612640348494822b0454647406988820754001857b00d22cc457f805703c101a6220857b000602b40ea80690196203c03381e1151232d4274815517c61164227813907ee15443b68b84838f14cc0b8857b0323062c24c40cb985a030c6174067838e3242005c171000614cc2bd871b001612a40658c1b0931002e29985a702e21c6c021800b00cd063622884968017000c005899c819705c4021849909d2073a033c17100861c6c00180ad03aa14cc2bc857b0282064410e823d01da019c065818d109a178c648418d800615ec07680cb002e215a056c1d5000614dc29985350af215ec28f8045188a31640568c51184e2c2c096871b17a2053c5d2817102aa06320c8c3f30929063638d8bd118aa31140c688890322316c30785510a6206542c982648323076c15d414f886e053c0c841cd800a26a20e2c14f17d5058e5a486a9197d032e03580cb161504b658580c3189901060108040802f15ec03c8016821b04342f180a8822b07ec65640919b2e1e0a033cbe902aa2d1201dc69b0ce9000e29985790af6024409681c5123a0414426800302b60f641e9800103ce2d445af84e901da365c08a4003812215e42bd85370a6614d401d80f5000622240f381cd02c6069c6058c4300ce31aa0e6c2f311d207345788b1f04ee06845698171164507361f781a7181631f413b8171175d000e2bd8533012215e40e2891d020a213401d85370a0a07340ea81e7036a03b407781eb034e05740aa8baf00062f720f5c14b123a0414096899915e22c7c5838afb03fa068402b877116462ca427484e707ee12e458f81a11646015c2a9849506d611042268ae3070204f43a386f7032907362bd85350a6602442bc803b01ea14dc0f38163034e0594635416395e22c1c58b8067869a07f4139806712ba23a201dc0910af215ec0e2891d020a213401d888901da07ac34a403b8af615e404881c5123a041442680ed029615ec2bc8091038a24740e6812d0076058c6ac403b8af602442bc81c5123a041442680ef0e3615e4048812d0af61a540e2891d020a213405a803b099203da01dc56b0076358a0e6c105109a04b44cc8b2f01da1a540f58889039a2c8c27480f683d704b42648dec838b15e4048812d0a66062a048c57b037a14d404881c510ce049a0e2c005012206ae29a8866812315ec0de820f0af60a7c0de8533038a07ac0c585330a6a13241d6816d0cea1a6c429885b10de09343f780911bda06aa0f5c18b10c10716299818b0af60a7c47f857b0a66062c14f8535099205b46ac8211038907a60f385ef0bc2312c1e98b1283cf079c49f81a7164d079e64083d3166d07861c0855315fe030c61641cf97da05545a6418387fa034202dc18300b5072e03c8c8c838f030c1e98cae8387030c5f141c191d216544a741b5836a05e649f8178836b2cfc1e98c8881eb03d46588b490186324a0d4ccc507a62d520d2c01511722d120a2c3d3199101de179807680b722dc02d8906826b001c4cf8039164103d607a8c85034e2caa07ac3d30269006600c8145014500a60e3802901e905360d2815d029a2baa0d2c2071729062665d8cad12ee2fa20b1c1a50236010c0b1815d176e0f4c5d9416382c61aa41f78bb0830f061c64e8cc307a62d4a0c3c187192e0fbc597418782b61aa45a641819b4221020bcc1a7165d05865a680c31969050602e811482771fa40b0411f898e03b407780590b36135c1e3817b0ef5038e402813b112501862a585e900c1032e06580e3158d040e05e8141091e26a40a0848f004605e408f8245020505e60a0848f02920af40c34149825a093c0c04141828205240bc81878046047c1278245025a040c40382f506b61a8403741798282052401182eb04f60d6c08f8305048a040c0e185e7035105260a082f50d4e0d6a0a0c7ad0916037407181e902822d342748149164201e42d381fe82a3061c483414981ae01ec590807903fe052406880c100ba1fc402681dc82931a542998c150371050607180cb01ba2b1a09ecb2d127e2cf209ccc951966030c5a54135967624fc5a440df85023462064c1e101820342056c0ad160e056c58540ad8d520fbc6224045815a01140f9407580ea0524361406180c2073a056caef02f2001a030cd77027901460178525135a010c36083d102a1011602880d1000e2bbc0568051180a01140c481390912123c1fe8bff16f60acc1e8804302ba05545cc8bc300c236e2022caef0272001c0288c0501be) (ReplayFast.packedGroup 6 0x5745d1400b805a2194372800a818b0f6409f409f813e03b2000c15502a20314066814d0bea03b406280cd029a0164077807b0042000401280a301fa022a066c151023503160a8818b008d00a601480c502c206940d440c582c203140668b4502b62d4404b8b5e8253029c0bb40cd82c2031435483d31976025c66940c582c204a46808001028203145a28acb019a05da062c001025205040b083d317163404062817781da07d20b0c161193e15640c5812682c32c9c3a58c8e827304e409ec13d07a6069c643415f96122cdc0fe8af280d317a4382402782ee009c03481358ab2049a07bc555024d034e07780ed00f6008406880f7014600f406981570389034e24a808701a503de03d80210f1d035e1ec801518bd034e03a80f6810f034c021402b83d2019c01481e9010d004609280d7005600440af8157026a001418781af01a214cc68c8161027106be38d86cd02d704bc0b0c169037504d606b802b026a00420afc0d70056004407d813580a206e44bb80d08257057c56b40d78c020344008802b0c861804015801102d605bc064402b828a00aa05acae715c60054574402b816a00ac0dc80d0805702d4015864d01a100ae00280b50022056409a853b041605a406880d71a3200ec093855b03ae04e409584010daa00aa09ac1f70022001405a815901a214cc68c803b024e156c09c84010a7e2b84027866b096603d42358135061e1b8c67d8631037d04d609a879d000d02d605a8051071215642b1830f000a04940b48161037633220b0c12501a9044e62485e9194102d60938125016a001410180d503960822067c05d022502d600880970b22002407680b50225004609281cd038e00442998d19035e033c0b081b3061d00460e38011039b06e401341c78c02009a0d9c1bb040606cc10480791935071606081dc8383134c22d8465119506f64e38c6a837318040288126815b180468c406980d202b403481b9164624fc59940fb81f6261a0ddc62d013106e603481a707a631f2008c2090196080c00887c100f23262061c0c3041104fe09f8c0f01d105f6038817d079505860b08127011211820b5c07502d50076694801c82cf059c00e408b811600720d7cdf7003906ae0dd801c814b029400e41a19a7600720cfc63f0039066e0dc801c83271e9c00e41918f8600720c5c61f003906263f5801c82eb229c00e410b821600720b5cded003905a66f2801c818f031c00e40cf819e00720b1c79b0039058626a801c82b3139c00e4157891600720aac4890039054e26b801c82a3123c00e41458d46007209dc69b00390496353801c823f13cc00e410389e20072071c4eb0039025e274801c80eb132400e4071898e0072023c047111101460108070808f0074023804301de36b407180d0808f00740218103008e0ee46d64047803a010c081813b01de03b403a80b7012e2c2c6228c53023e2f4402380508207007402180ef01da01d46d680b701c604ec04b87c118a501d600e804301de040c021814501da03441fe813b01de02dc04b8125029e0f4405e80750929053e6d6801c8293007426381031a710516077801d0086131c6ac80e381da02dc00e8043098e1fac08184950772169c0dc869b0831025e2ee8043012e038a097c12f028a2d2c00a8b58828b22e40a2412f99462cb43a58c94825b007426385af0b4d04a66ac801c81bb371c00e4005800a03744224127800615fa08cc82703b9045e03d8672822b046407640eb878e136c0b5401d803a083a037c93f15c900763d684f5022a007409782eb067a03aa00ec4f5003a09a40b4829900dd04563d6869d02d103ae4d987ac803b0074075410595da055c58e4103898e0f1c26b81750c32166a06ec29f000a213206ac7c10197054442640c380f2080a046c2ed00060224046857e815b0fbc0d0815b163d02260018d18802f06d400b406d8bca150409f875503c901ae0da8cb480cb03ec02140418c0a247201dc003182900a60f381148047008c0b2815f15a1008e582815d173d002e0168952800b06f4082891c800714cc00280030a6a19d2002c003000a0222001c003001614d4299803a80231f24104400b839a1a74001c53300060044280857b001631d46478537000e14d466780391bfe315437582c90cb62d1406e80c302b20622008c00b000614dc29985350af215ec03680070046062c056816d03da00a40b6801100ca01ac139827100822ef2035c01102da31dc020823680cb0194108805b008501960e089348053001c03288bb005201ac13988b280d7324c0358b70815b15e4036857b000606ac01140878bc60122011c5350a661aac00283270eca008c24c406d83e6000c29985350af21aac0028327024e1d940948023824e008c0a48011010e2d9a035c3df040222ea033c067168d013e0658afe809304b4622401782c2325a005c0ad03aa000c29b85330af6001c09a806b022a21943718cfb1ada012406a857b000607540568537000e013c005806b0a6a03d409a8533022a21943718cfb1ada0124375873d01862ed400b83ae80932c846168c7b0092228414c81e108820a04318813880d7013c00585370006001c05681d50a6614d42bd851f0e3601ac6478b21185a324c5d88bdf03fa19040cd8c950206115424a406b809e0de4005846d0a6e000c00385330a6a15ec28080d500d6))) (q (q (ReplayFast.packedGroup 6 0x1c7c006813b0316001400381bb02de048c0658209013201cc0cc8d230f660704111898a801b01d406e40078316054400381350035001e09d8040800b05440c5800f011a049c07b8089000604d4286855b033600140038051001606b40158139001a013c033821f0f8d00160a8800f031603dc09a819b0112055c00e871f000a04e400680c304a5006e0448139003a055c01d400f81a2003c0a8801d0316035400d815102ae030400e818b01de365c0768083071e2bd40588051023a1fc401a401b801e05440c5801d01aa01c40a881571a723404060808f1b2e1fc408c400f831605440228007000a055c029800f0312064c0cd8d050d160dd404580b9007d003e0298045000e062c0a8800502ae158c00d815303120e3c0be800f00ba068404d810b18321e42029c01d02ae0114003871f02a205aa022c15102ae2d0c0688be7018230cc0228cc900a61df40178c8c80a7014c038815702a20074068804519922a6405e81470e3e06ec02e809d0caa02ea029c151003a323402980bd0185014e0a880d102ae32345a1802f008a33240608c330efa2f9a022ca990ac6006c1c7808b00ba051c5c481291919006e055801b0c29010604480f70475007603a812501b900660c5802110a201d42aa8127008202cc0a881550002010c0b680d9003a0a24172862302b203bc076807b014600640098d6308b901062aa812700ea06442aa802110a2010406c801d0b120114024c15303550116195802100ea056407780ed0622045a020c02110a215540938001016500ee0dd871e806f03440c4803b033500b60a2801680472cbc3a58ca4801b00345ef81c315cd003600681a707a62f72008c153080100360378ae28017002c0244007800e00b40db815102ae003404880110016008c1a68037027a05a4323403780a60112016c15102ae00340488011000e037c0058023027a0d340da8159014a0102008c18b000e0544006808d000604dc09981d901de03b401e82b6801b001c0ab81510191001e0ab815102de03bc04182f50022003404682e7000d003600882f502a203bc041815705e60034003c0d1018204640038034801b004417a8151005a055c04880f701be049c09e8051001a001c11d8054802305440168157002202441798036808b18a40b38084802303b4068811507fa00443024037806e00340da4037802206d2016c2f501de00b468082f3009900b60778071010603b40b7802d02a2055c6808591001200dc02280d100ba0ff41fd84fb031203fc335867113a200d43e08112808b024404680df00ee04f4020c169010900de680815102ae00dc04885fb033500de0a88157038a034201ac157042d00b601a8d01006e00d4179802c806f054449f803502ae00dc0208045001617bc48e81b707a62c641a688fe80a700ec0da404582a200a2020c151006a0f640144037802a02440608d971a022bd41c78605023a1434280891d035a035c1ec8079186e252466c403582a200541e98157017a1644004803507a201c407780ed006e0244060805d15ea0e3c1fd8b0f1602166c5ab853f0ac6087c07e85e9025e02d408082a900a6050c3a7403781de00d41e8815107a624fc0a5804101ea011456a8037075e10dc39d86cf00ae05bc57280f3022209a413b804d15e5015e56a80ed01de0f440a581731632016413a80f10b3501160a8804101ea00d41e9893f02e22c640688533031202b4327813c808300d43358188806b0544008801507a6055c5ad8091036900b60768151000e00a41ec802d01a20ff46808040805b054449f8157001a02440354023804624fc1e98b1880472c5c0d38c6a801b000404b80ed001a156438d869502ae033c68080430236358a006c001007600a4003800b001a24fc0d38b290b0600ec59484ad15f6156c0a28126801b002c01d8029017a00346418b1f0046302c05f81d31c1630ac0fb8068804702f401681fd10ca1c143738c2b0e0e095c0ea81bc801b00ec014852907a60f6459c814501de00a40448127123a04f429f855b1c8a374c04a8afd01ea382c0c7860f02be077a005c00b127e0f4c584400b960e069c6214007800e04740c180ec800f00042ee80f7024e1564015400182a2046c0a88001013e002c00680ed008e01b40118b0b000e043456b808101ce00d41fe81d510ca2cc457f86e30aa6015c357402381da029c2f785e10bd60114568899501522c3c011852b006a07541fe8af916122c1c1ec80e90e6a1cfc67d86b51142036c6b48107033901b60a88047017a042456b8acf018a2b4a006c0ed008e02f408d800d019a039c0848ad715b21484095806d03062b72095c3d915a5039e2f685ef168503365688b0b161e17ac084400d817e0032040c12b163500360108e0a8017002c05f80ed01de01ec01081b1025a028a005c151013e011c000800b008a03340a6852b005a03b405e80a907fa04fc02589530d82349c6a08d690b2a07440ae8ba08017003406680ef0106054404f8047000205540ae800b11d2031c0108081041a130c18f80e702fe07f45e0400d82a2027c023800102aa046c006815d008e002c063815a801703b405e85ef000e043400583fd00962ed20adc8e90c420202006c151013e011c0008045001a053606381c8801b00b407680bd01520ff409f804b12a61b046938d41001a2e942e28ba0827f) (ReplayFast.packedGroup 4 0x3600780ed004e00540a0809700190056007809101da01740a4802701de001411c8421010d003600780270e360032007c02d01a2049c01b8051018e0014023800f005100360068017169a0054597401791721d2c64b400d830e003400b8b5b169a061c0bc8b3f165e000c011801b08aa2d84082818503aa075c08d8b0315ee09a40ca80390481008e00b81870006010c0388023004a2cfa011c01702f22d3200bc0231996061c00b813500060634551802b039e010a011c1870036008c0018017031a04d41e98a87032e00ae2ac80711a020f1c2fd80eb080d00960c6810280470f4c011401b97da062408f801b15da0f4c5f0401b97c2000c021802507722fbc00d85f117ad006e2928aed00662d8c00d8184804b2f5c068802515da2f9402580e100c22fd42be8019109900965eb81530bba28742f785e917e62fd42aa885100ea0cb4090812701c6043c5fb83b909722bb45f08be507ee00bc2a786e916f1006e08f8aed0006006c5e680a100c606240218165023604c45ed80ed05ca02dc69a401b97c22fb40578bd6801f008402d400d80061252005c17b0062166c01f40078006053a002c049000700740c5815702a200140b7800701de03b40b4807b00b203240448003026a076409c800b012600f41a6802502660212003c01d02ae)) (q (ReplayFast.packedGroup 3 0x58c000819f001900060f880ed016e02c40778125004201d40a981ab000a002c021800d0002108405180130bea358c004816d0c46007c068807f003219bc0fc4009801600140a980ef0042108402180ed0162028c2fa8d63002601d4335801507ea003c29980d0800300840a9800d00021644338804d00fa00240088533077216d2008c00503c6077415782f6801700346cb8071001603bc2cd8011070a169c0f7842f011500460a9800d01da02dc6cb80ef0b360f1c0ba801100e2169c1de866b01ca161413381f8802b017c25c400f8042068c0b6400d801e03b402e8027000a0034038800b01f1003600680d3004d) (ReplayFast.packedGroup 1 0x7402480031b42054c0528001000e00140c04007800a0004003834b00c9001e0038001003a2102003c0010696001c07d400182a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25670 : (runProg 6 (evenMask 217) (s25670,get4 s25670 0) p25670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h60 h64 h68 h78 h79 h80 h84 h88 h98 h103 h104 h106 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s25670 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4240 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,Z6210,Z1114,Z1114⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z7503 u88 88),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2877⟩,⟨⟨Z244,(R (R Z4928 u15 15) u79 79),Z244,Z244⟩,⟨Z1335,(R Z6554 u98 98),Z1335,Z1335⟩,⟨Z2257,(R Z7736 u98 98),Z2257,Z2257⟩,(R Z3232 u64 64)⟩,⟨⟨Z455,(R (R (R Z5261 u15 15) u79 79) u106 106),Z455,Z455⟩,⟨(R u93 Z1484 93),(R Z6812 u68 68),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2506 113),Z3536⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z5859,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R Z1791 u39 39),(R (R Z7110 u88 88) u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2681,Z3769⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4474,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1158,(R Z6354 u88 88),Z1158,Z1158⟩,⟨(R Z2053 u39 39),Z7559,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z297 u78 78),Z5002,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1370,(R Z6622 u104 104),Z1370,Z1370⟩,⟨(R u45 Z2306 45),(R Z7755 u98 98),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3299⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R (R Z5292 u15 15) u79 79) u106 106),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R (R Z6840 u68 68) u98 98) u104 104),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u49 Z2523 49),Z3595⟩,⟨⟨(R u84 Z920 84),(R Z6006 u68 68),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1827,(R (R Z7228 u88 88) u98 98),Z1827,Z1827⟩,(R u126 Z2769 126),Z3860⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z4773 u15 15) u79 79),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R Z1199 u88 88),Z6422,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2189,(R (R Z7642 u64 64) u88 88),Z2189,Z2189⟩,Z3045⟩,⟨⟨Z356,(R (R Z5217 u15 15) u79 79),Z356,Z356⟩,⟨Z1406,(R Z6710 u64 64),Z1406,Z1406⟩,⟨(R u45 Z2334 45),(R Z7801 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3352⟩,⟨⟨(R Z560 u79 79),Z5476,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1583 93),(R (R Z6856 u68 68) u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2576 49),Z3642⟩,⟨⟨Z962,Z6074,Z962,Z962⟩,⟨(R (R (R Z1870 u68 68) u98 98) u104 104),Z7285,(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R (R Z1870 u68 68) u98 98) u104 104)⟩,(R Z2812 u39 39),Z4033⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4850,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1287 93),(R Z6486 u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2236,(R Z7674 u88 88),Z2236,Z2236⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z372,(R (R Z5238 u15 15) u79 79),Z372,Z372⟩,⟨(R Z1434 u20 20),(R Z6766 u68 68),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2435,(R Z7848 u64 64),Z2435,Z2435⟩,Z3458⟩,⟨⟨Z579,Z5701,Z579,Z579⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6883 u64 64) u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2614 113),Z3713⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z6142,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1946,(R (R Z7361 u64 64) u98 98),Z1946,Z1946⟩,Z2843,(R (R Z4209 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4314,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1131,Z6238,Z1131,Z1131⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7514 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R u14 Z262 14),(R (R Z4933 u15 15) u79 79),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1349,(R Z6570 u104 104),Z1349,Z1349⟩,⟨Z2273,(R (R Z7740 u64 64) u98 98),Z2273,Z2273⟩,Z3237⟩,⟨⟨(R u14 Z471 14),(R (R Z5267 u15 15) u79 79),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u93 Z1489 93),(R (R Z6820 u68 68) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2510 113),Z3550⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z5958 u68 68),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u103 Z1808 103),(R Z7146 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2719 113),Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4588,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,(R Z6370 u104 104),Z1167,Z1167⟩,⟨(R u45 Z2084 45),(R Z7576 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2999⟩,⟨⟨(R Z321 u15 15),Z5017,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1380,Z6638,Z1380,Z1380⟩,⟨(R u109 Z2315 109),(R Z7769 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3310⟩,⟨⟨(R Z533 u15 15),(R (R Z5298 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1531 93),(R (R Z6844 u68 68) u98 98),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2528 49),Z3615⟩,⟨⟨(R u84 Z924 84),(R Z6022 u68 68),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1831,(R Z7234 u88 88),Z1831,Z1831⟩,(R u126 Z2774 126),Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4778 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1210,Z6438,Z1210,Z1210⟩,⟨Z2212,(R (R Z7646 u88 88) u98 98),Z2212,Z2212⟩,(R Z3049 u124 124)⟩,⟨⟨Z360,(R (R Z5223 u15 15) u79 79),Z360,Z360⟩,⟨Z1410,(R Z6742 u68 68),Z1410,Z1410⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7806 u104 104),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3359⟩,⟨⟨(R Z564 u79 79),(R Z5568 u106 106),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z1604 u79 79),(R (R Z6860 u68 68) u104 104),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u49 Z2586 49),Z3672⟩,⟨⟨(R u84 Z971 84),Z6090,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u109 Z1905 109),Z7323,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u103 Z2819 103),Z4066⟩⟩,⟨⟨⟨Z150,Z4867,Z150,Z150⟩,⟨Z1307,Z6498,Z1307,Z1307⟩,⟨Z2240,(R (R Z7687 u64 64) u88 88),Z2240,Z2240⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R Z5243 u15 15) u79 79),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u84 Z1444 84),(R Z6773 u68 68),(R u84 Z1444 84),(R u84 Z1444 84)⟩,Z2473,Z3493⟩,⟨⟨Z585,(R Z5734 u106 106),Z585,Z585⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6982 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2628,Z3722⟩,⟨⟨(R u29 Z1056 29),Z6158,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z7372 u104 104),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,Z2850,(R (R Z4213 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4336,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1144 u88 88),Z6258,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2044,(R Z7539 u104 104),Z2044,Z2044⟩,(R u113 Z2921 113)⟩,⟨⟨Z283,Z4962,Z283,Z283⟩,⟨Z1356,Z6590,Z1356,Z1356⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7744 u98 98) u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R Z3259 u125 125)⟩,⟨⟨Z483,(R (R Z5272 u15 15) u79 79),Z483,Z483⟩,⟨(R u93 Z1494 93),(R (R Z6824 u68 68) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2514 113),Z3569⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5978 u68 68),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z7165,Z1818,Z1818⟩,Z2734,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4654 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1173,Z6386,Z1173,Z1173⟩,⟨(R Z2133 u106 106),(R Z7605 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u103 Z330 103),(R (R Z5208 u15 15) u79 79),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1390,Z6662,Z1390,Z1390⟩,⟨(R u109 Z2321 109),(R Z7773 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3319⟩,⟨⟨(R Z537 u15 15),(R (R Z5306 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u29 Z1554 29),(R (R Z6848 u68 68) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2532 49),Z3619⟩,⟨⟨Z934,Z6038,Z934,Z934⟩,⟨Z1835,(R (R Z7249 u98 98) u104 104),Z1835,Z1835⟩,(R u126 Z2778 126),Z3882⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4802,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1222 u20 20),(R (R Z6454 u88 88) u98 98),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2220,(R (R Z7660 u88 88) u104 104),Z2220,Z2220⟩,(R u60 Z3060 60)⟩,⟨⟨(R u16 Z364 16),(R (R (R Z5228 u15 15) u79 79) u106 106),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1414,(R (R Z6752 u68 68) u88 88),Z1414,Z1414⟩,⟨(R u45 Z2385 45),(R Z7810 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3422⟩,⟨⟨Z568,Z5603,Z568,Z568⟩,⟨Z1639,(R Z6864 u68 68),Z1639,Z1639⟩,(R u49 Z2590 49),Z3690⟩,⟨⟨(R u84 Z1017 84),Z6106,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1924,(R (R Z7335 u88 88) u104 104),Z1924,Z1924⟩,(R u103 Z2829 103),(R (R Z4194 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4885 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1321,Z6514,Z1321,Z1321⟩,⟨(R u60 Z2245 60),(R Z7697 u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u126 Z3199 126)⟩,⟨⟨Z406,(R (R Z5249 u15 15) u79 79),Z406,Z406⟩,⟨Z1451,(R (R Z6796 u68 68) u98 98),Z1451,Z1451⟩,(R (R Z2485 u80 80) u104 104),Z3501⟩,⟨⟨Z607,Z5746,Z607,Z607⟩,⟨Z1734,(R Z7013 u104 104),Z1734,Z1734⟩,(R Z2651 u20 20),Z3756⟩,⟨⟨(R u93 Z1077 93),Z6178,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1976 u98 98) u104 104),Z7390,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,Z2859,(R (R Z4220 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4388,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,Z6278,Z1148,Z1148⟩,⟨Z2048,(R Z7543 u104 104),Z2048,Z2048⟩,(R Z2942 u125 125)⟩,⟨⟨Z292,Z4980,Z292,Z292⟩,⟨Z1360,(R Z6606 u104 104),Z1360,Z1360⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7748 u98 98),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R u126 Z3292 126)⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R Z5279 u15 15) u79 79),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u29 Z1502 29),(R Z6830 u68 68),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2518 113),Z3586⟩,⟨⟨Z883,(R (R Z5990 u68 68) u98 98),Z883,Z883⟩,⟨Z1822,(R Z7203 u88 88),Z1822,Z1822⟩,(R u126 Z2762 126),Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4769 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1195 u88 88),(R Z6402 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2157,Z7625,Z2157,Z2157⟩,Z3041⟩,⟨⟨(R u103 Z345 103),(R (R Z5212 u15 15) u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1395,Z6683,Z1395,Z1395⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7797 u104 104),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3335⟩,⟨⟨Z547,Z5459,Z547,Z547⟩,⟨(R u29 Z1566 29),(R Z6852 u68 68),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2553 113),Z3635⟩,⟨⟨(R Z957 u20 20),Z6058,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1852,(R Z7267 u104 104),Z1852,Z1852⟩,Z2796,Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R Z6470 u88 88),Z1254,Z1254⟩,⟨Z2225,(R (R Z7664 u88 88) u104 104),Z2225,Z2225⟩,(R u60 Z3067 60)⟩,⟨⟨(R u16 Z368 16),(R (R Z5234 u15 15) u79 79),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u60 Z1423 60),(R Z6758 u68 68),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2411 109),Z7833,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3452⟩,⟨⟨Z573,Z5658,Z573,Z573⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6872 u68 68),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2604 113),Z3707⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z6126,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1936,(R Z7343 u98 98),Z1936,Z1936⟩,(R u103 Z2833 103),(R (R Z4200 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4924 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1328,(R (R Z6538 u98 98) u104 104),Z1328,Z1328⟩,⟨(R u60 Z2252 60),Z7725,(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨(R u65 Z440 65),(R (R Z5254 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1469 29),(R (R Z6806 u68 68) u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2491 49),Z3527⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R Z5839 u106 106),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨Z1765,(R Z7067 u64 64),Z1765,Z1765⟩,(R u84 Z2667 84),Z3761⟩,⟨⟨Z1096,(R Z6194 u98 98),Z1096,Z1096⟩,⟨(R u103 Z2020 103),(R Z7489 u88 88),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R Z2866 u64 64),(R (R Z4235 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4250 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1116,Z6214,Z1116,Z1116⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7504 u88 88) u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R Z2887 u104 104)⟩,⟨⟨Z247,(R (R (R Z4930 u15 15) u79 79) u106 106),Z247,Z247⟩,⟨Z1344,(R Z6558 u98 98),Z1344,Z1344⟩,⟨(R u60 Z2259 60),(R Z7737 u98 98),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R Z3233 u64 64)⟩,⟨⟨Z459,(R (R Z5262 u15 15) u79 79),Z459,Z459⟩,⟨(R u93 Z1485 93),(R (R Z6817 u64 64) u68 68),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2507 113),Z3540⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z5879,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u103 Z1796 103),(R (R Z7129 u98 98) u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u49 Z2682 49),Z3774⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4486 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1160,Z6358,Z1160,Z1160⟩,⟨(R Z2054 u39 39),(R Z7566 u64 64),(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R u126 Z2979 126)⟩,⟨⟨(R Z298 u78 78),Z5007,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1374,(R (R Z6626 u64 64) u104 104),Z1374,Z1374⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7757 u98 98),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u126 Z3304 126)⟩,⟨⟨Z512,(R (R (R Z5293 u15 15) u79 79) u106 106),Z512,Z512⟩,⟨(R u93 Z1527 93),(R (R Z6841 u68 68) u98 98),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2524 49),Z3596⟩,⟨⟨(R u84 Z921 84),(R Z6010 u68 68),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1828,(R Z7229 u88 88),Z1828,Z1828⟩,(R u126 Z2771 126),Z3861⟩⟩,⟨⟨⟨Z88,(R (R Z4774 u15 15) u79 79),Z88,Z88⟩,⟨Z1203,Z6426,Z1203,Z1203⟩,⟨Z2198,(R (R Z7643 u88 88) u98 98),Z2198,Z2198⟩,(R Z3046 u124 124)⟩,⟨⟨Z357,(R (R Z5218 u15 15) u79 79),Z357,Z357⟩,⟨Z1407,(R (R Z6719 u68 68) u88 88),Z1407,Z1407⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7802 u64 64) u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3353⟩,⟨⟨(R Z561 u79 79),Z5477,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1590 93),(R (R Z6857 u68 68) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2577 49),Z3645⟩,⟨⟨(R u84 Z967 84),Z6078,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1871,(R Z7308 u88 88),Z1871,Z1871⟩,Z2815,(R (R Z4054 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),(R (R Z6490 u64 64) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2237,(R Z7678 u88 88),Z2237,Z2237⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u16 Z373 16),(R (R (R Z5240 u15 15) u79 79) u106 106),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1440,(R (R Z6769 u68 68) u98 98),Z1440,Z1440⟩,⟨(R u16 Z2453 16),(R Z7851 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3488⟩,⟨⟨Z580,Z5719,Z580,Z580⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6931 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2615 113),Z3715⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z6146,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1948,(R Z7362 u104 104),Z1948,Z1948⟩,Z2844,(R (R Z4210 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4316,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1140,Z6242,Z1140,Z1140⟩,⟨Z2041,(R Z7522 u98 98),Z2041,Z2041⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R u14 Z267 14),(R (R Z4936 u15 15) u79 79),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1353,Z6578,Z1353,Z1353⟩,⟨Z2275,(R (R Z7741 u98 98) u104 104),Z2275,Z2275⟩,Z3242⟩,⟨⟨(R u14 Z472 14),(R (R Z5268 u15 15) u79 79),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u93 Z1490 93),(R (R (R Z6821 u68 68) u88 88) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2511 113),Z3563⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z5962 u68 68),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u103 Z1809 103),(R Z7147 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2720 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4596 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1169,Z6374,Z1169,Z1169⟩,⟨(R u109 Z2121 109),(R Z7588 u98 98),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3000 60)⟩,⟨⟨(R Z323 u39 39),Z5020,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1382,(R Z6650 u64 64),Z1382,Z1382⟩,⟨(R u109 Z2317 109),(R Z7770 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R Z534 u15 15),(R (R Z5299 u15 15) u79 79),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z6845 u68 68) u98 98),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u49 Z2529 49),Z3616⟩,⟨⟨Z926,(R (R Z6026 u64 64) u68 68),Z926,Z926⟩,⟨Z1832,(R Z7240 u104 104),Z1832,Z1832⟩,(R u126 Z2775 126),Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4779 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1211,Z6442,Z1211,Z1211⟩,⟨Z2217,(R (R Z7648 u88 88) u98 98),Z2217,Z2217⟩,(R Z3050 u124 124)⟩,⟨⟨(R u16 Z361 16),(R (R Z5224 u15 15) u79 79),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1411,(R Z6743 u68 68),Z1411,Z1411⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7807 u64 64) u104 104),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3382⟩,⟨⟨Z565,Z5587,Z565,Z565⟩,⟨Z1606,(R (R Z6861 u68 68) u104 104),Z1606,Z1606⟩,(R u49 Z2587 49),Z3674⟩,⟨⟨Z979,Z6094,Z979,Z979⟩,⟨(R u109 Z1906 109),(R Z7324 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u103 Z2821 103),Z4074⟩⟩,⟨⟨⟨Z159,Z4871,Z159,Z159⟩,⟨Z1309,(R Z6502 u104 104),Z1309,Z1309⟩,⟨Z2241,(R Z7688 u98 98),Z2241,Z2241⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5246 u15 15) u79 79),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1445,(R Z6774 u68 68),Z1445,Z1445⟩,(R Z2482 u104 104),Z3495⟩,⟨⟨Z594,Z5738,Z594,Z594⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6984 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u60 Z2633 60),Z3733⟩,⟨⟨(R u29 Z1057 29),Z6162,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z7374 u104 104),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,Z2852,(R (R Z4214 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4342 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1145 u88 88),(R Z6262 u104 104),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2045,(R Z7540 u104 104),Z2045,Z2045⟩,(R u113 Z2927 113)⟩,⟨⟨Z285,Z4968,Z285,Z285⟩,⟨Z1357,Z6594,Z1357,Z1357⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7745 u98 98) u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R Z3260 u125 125)⟩,⟨⟨Z488,(R (R Z5273 u15 15) u79 79),Z488,Z488⟩,⟨(R u93 Z1496 93),(R (R Z6825 u68 68) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2515 113),Z3570⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5982 u68 68) u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1819,(R Z7180 u104 104),Z1819,Z1819⟩,Z2738,Z3825⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4670 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1190,Z6390,Z1190,Z1190⟩,⟨Z2150,(R Z7606 u104 104),Z2150,Z2150⟩,Z3018⟩,⟨⟨Z332,(R (R Z5209 u15 15) u79 79),Z332,Z332⟩,⟨Z1391,(R Z6670 u64 64),Z1391,Z1391⟩,⟨(R u109 Z2322 109),(R Z7774 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3320⟩,⟨⟨Z541,(R (R Z5309 u15 15) u79 79),Z541,Z541⟩,⟨(R u29 Z1555 29),(R Z6849 u68 68),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2549 113),Z3620⟩,⟨⟨Z936,Z6046,Z936,Z936⟩,⟨Z1836,(R Z7250 u98 98),Z1836,Z1836⟩,(R u126 Z2780 126),Z3883⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4804,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1224 u20 20),(R Z6458 u88 88),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2222,(R (R Z7661 u88 88) u104 104),Z2222,Z2222⟩,(R u60 Z3061 60)⟩,⟨⟨Z365,(R (R Z5229 u15 15) u79 79),Z365,Z365⟩,⟨Z1416,(R (R Z6754 u68 68) u98 98),Z1416,Z1416⟩,⟨(R u45 Z2394 45),(R (R Z7811 u64 64) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3424⟩,⟨⟨Z569,Z5608,Z569,Z569⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6868 u64 64) u68 68),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2591 49),Z3691⟩,⟨⟨(R u84 Z1019 84),Z6114,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1925,(R Z7336 u88 88),Z1925,Z1925⟩,(R u103 Z2830 103),(R (R Z4196 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4890,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1322,Z6518,Z1322,Z1322⟩,⟨Z2246,(R Z7705 u104 104),Z2246,Z2246⟩,(R u126 Z3202 126)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5251 u15 15) u79 79) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1453 84),(R Z6797 u68 68),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R (R Z2486 u80 80) u104 104),Z3503⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z5754 u106 106),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1735,(R (R Z7015 u64 64) u104 104),Z1735,Z1735⟩,Z2660,Z3758⟩,⟨⟨(R u93 Z1083 93),Z6182,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2015 103),(R Z7391 u64 64),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R Z2862 u64 64),(R (R Z4230 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4394 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1149,Z6282,Z1149,Z1149⟩,⟨Z2049,(R Z7544 u104 104),Z2049,Z2049⟩,Z2946⟩,⟨⟨(R Z294 u78 78),Z4991,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1362,(R Z6610 u104 104),Z1362,Z1362⟩,⟨(R u45 Z2299 45),(R Z7752 u98 98),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u126 Z3293 126)⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R (R Z5280 u15 15) u79 79),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z6831 u68 68) u104 104),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2519 113),Z3589⟩,⟨⟨(R Z906 u20 20),(R Z5994 u68 68),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1823,(R Z7207 u104 104),Z1823,Z1823⟩,Z2763,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4770 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),(R Z6410 u98 98),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2158,(R (R Z7633 u88 88) u98 98),Z2158,Z2158⟩,Z3042⟩,⟨⟨(R Z347 u79 79),(R (R Z5213 u15 15) u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1401,Z6690,Z1401,Z1401⟩,⟨(R u45 Z2330 45),(R Z7798 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3337⟩,⟨⟨Z548,Z5460,Z548,Z548⟩,⟨(R u29 Z1568 29),(R Z6853 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2555 113),Z3637⟩,⟨⟨(R Z958 u20 20),(R Z6062 u98 98),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R Z7268 u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,(R Z2808 u39 39),(R (R Z3984 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R Z6474 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2229,(R (R Z7665 u88 88) u104 104),Z2229,Z2229⟩,(R u60 Z3068 60)⟩,⟨⟨Z369,(R (R Z5235 u15 15) u79 79),Z369,Z369⟩,⟨(R u60 Z1426 60),(R Z6759 u68 68),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7835,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3454⟩,⟨⟨Z574,Z5662,Z574,Z574⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6873 u64 64) u68 68),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2605 113),Z3708⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z6130 u98 98),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1937,(R Z7352 u64 64),Z1937,Z1937⟩,Z2835,(R (R Z4202 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4925 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1329,(R Z6542 u98 98),Z1329,Z1329⟩,⟨Z2253,(R (R Z7733 u98 98) u104 104),Z2253,Z2253⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R u65 Z441 65),(R (R Z5257 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1473 29),(R (R Z6808 u68 68) u98 98),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2494 49),Z3528⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5843 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1787 u39 39),(R Z7083 u88 88),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u84 Z2670 84),Z3762⟩,⟨⟨Z1107,Z6198,Z1107,Z1107⟩,⟨(R u103 Z2021 103),(R Z7493 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2867,(R (R Z4236 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4251 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1117,Z6218,Z1117,Z1117⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z7506 u88 88),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u14 Z255 14),(R (R Z4931 u15 15) u79 79),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1347,(R Z6562 u98 98),Z1347,Z1347⟩,⟨(R u60 Z2261 60),(R Z7738 u98 98),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u14 Z465 14),(R (R Z5263 u15 15) u79 79),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1486 93),(R (R Z6818 u68 68) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2508 113),Z3545⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z5907 u88 88),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u103 Z1797 103),(R Z7137 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2708 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4553,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1161,(R Z6362 u98 98),Z1161,Z1161⟩,⟨(R Z2055 u39 39),(R Z7567 u88 88),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u126 Z2990 126)⟩,⟨⟨(R Z299 u78 78),Z5008,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1375,Z6630,Z1375,Z1375⟩,⟨(R u109 Z2313 109),(R (R Z7758 u64 64) u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u126 Z3305 126)⟩,⟨⟨Z528,(R (R (R Z5294 u15 15) u79 79) u106 106),Z528,Z528⟩,⟨(R u93 Z1528 93),(R (R Z6842 u68 68) u98 98),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2525 49),Z3613⟩,⟨⟨(R u84 Z922 84),(R Z6014 u68 68),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1829,(R (R Z7230 u88 88) u104 104),Z1829,Z1829⟩,Z2772,Z3864⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4775 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1204,Z6430,Z1204,Z1204⟩,⟨Z2209,(R (R (R Z7644 u88 88) u98 98) u104 104),Z2209,Z2209⟩,(R Z3047 u124 124)⟩,⟨⟨(R u16 Z358 16),(R (R Z5221 u15 15) u79 79),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1408,(R (R Z6723 u68 68) u104 104),Z1408,Z1408⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7803 u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3355⟩,⟨⟨Z562,Z5527,Z562,Z562⟩,⟨(R u93 Z1592 93),(R (R Z6858 u68 68) u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2578 49),Z3649⟩,⟨⟨(R u84 Z968 84),Z6082,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u45 Z1880 45),(R Z7312 u104 104),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u103 Z2816 103),(R (R Z4055 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4859,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u93 Z1293 93),(R (R Z6491 u64 64) u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2238,(R Z7680 u88 88),Z2238,Z2238⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z5241 u15 15) u79 79),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R u84 Z1441 84),(R Z6770 u68 68),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R Z2456 u64 64),Z3489⟩,⟨⟨(R u16 Z582 16),Z5720,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6951 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2616 113),Z3716⟩,⟨⟨Z1042,Z6150,Z1042,Z1042⟩,⟨Z1970,(R Z7369 u64 64),Z1970,Z1970⟩,Z2846,(R (R Z4211 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4318,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1142 u88 88),(R Z6246 u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2042,(R (R Z7523 u98 98) u104 104),Z2042,Z2042⟩,Z2893⟩,⟨⟨Z276,Z4952,Z276,Z276⟩,⟨Z1354,Z6582,Z1354,Z1354⟩,⟨Z2277,(R (R Z7742 u98 98) u104 104),Z2277,Z2277⟩,Z3243⟩,⟨⟨Z475,(R (R (R Z5270 u15 15) u79 79) u106 106),Z475,Z475⟩,⟨(R u93 Z1491 93),(R (R Z6822 u68 68) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2512 113),Z3564⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5966 u68 68),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1810 103),(R Z7148 u104 104),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u113 Z2726 113),Z3813⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4608,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1170,Z6378,Z1170,Z1170⟩,⟨(R u109 Z2122 109),(R (R Z7589 u98 98) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3005 60)⟩,⟨⟨(R (R Z324 u15 15) u39 39),(R Z5022 u106 106),(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1383,Z6654,Z1383,Z1383⟩,⟨(R u109 Z2318 109),(R Z7771 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3317⟩,⟨⟨(R Z535 u15 15),(R (R Z5302 u15 15) u79 79),(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z6846 u68 68) u98 98),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u49 Z2530 49),Z3617⟩,⟨⟨Z927,Z6030,Z927,Z927⟩,⟨Z1833,Z7246,Z1833,Z1833⟩,Z2776,Z3880⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4780 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1216,(R Z6446 u64 64),Z1216,Z1216⟩,⟨Z2218,(R (R Z7652 u88 88) u104 104),Z2218,Z2218⟩,(R u60 Z3054 60)⟩,⟨⟨(R u16 Z362 16),(R (R Z5225 u15 15) u79 79),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1412,(R Z6746 u68 68),Z1412,Z1412⟩,⟨Z2382,(R Z7808 u104 104),Z2382,Z2382⟩,Z3385⟩,⟨⟨(R u16 Z566 16),Z5593,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u16 Z1623 16),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u49 Z2588 49),Z3677⟩,⟨⟨Z980,(R Z6098 u64 64),Z980,Z980⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7331 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u103 Z2823 103),Z4080⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4872,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1310,Z6506,Z1310,Z1310⟩,⟨Z2242,(R (R Z7689 u98 98) u104 104),Z2242,Z2242⟩,(R u126 Z3196 126)⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R Z5247 u15 15) u79 79),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u84 Z1447 84),(R (R Z6778 u64 64) u68 68),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R (R Z2483 u80 80) u104 104),Z3496⟩,⟨⟨Z595,Z5739,Z595,Z595⟩,⟨Z1723,Z6987,Z1723,Z1723⟩,(R u60 Z2639 60),Z3735⟩,⟨⟨(R u93 Z1070 93),(R Z6166 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1974 u104 104),(R (R Z7376 u64 64) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2853,(R (R Z4215 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1146,Z6270,Z1146,Z1146⟩,⟨Z2046,(R Z7541 u104 104),Z2046,Z2046⟩,(R u113 Z2933 113)⟩,⟨⟨Z286,Z4969,Z286,Z286⟩,⟨Z1358,(R Z6598 u64 64),Z1358,Z1358⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7746 u98 98) u104 104),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3261 u125 125)⟩,⟨⟨Z499,(R (R Z5276 u15 15) u79 79),Z499,Z499⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6827 u68 68) u88 88),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2516 113),Z3572⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5983 u68 68) u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1820,Z7183,Z1820,Z1820⟩,Z2750,Z3826⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4734 u15 15) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1192,Z6394,Z1192,Z1192⟩,⟨Z2151,(R Z7608 u104 104),Z2151,Z2151⟩,Z3037⟩,⟨⟨(R u103 Z333 103),(R (R Z5210 u15 15) u79 79),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1393,Z6674,Z1393,Z1393⟩,⟨(R u109 Z2324 109),(R (R Z7775 u64 64) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩,⟨⟨Z542,Z5432,Z542,Z542⟩,⟨(R u29 Z1557 29),(R Z6850 u68 68),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2550 113),Z3632⟩,⟨⟨Z953,Z6050,Z953,Z953⟩,⟨Z1837,(R Z7257 u104 104),Z1837,Z1837⟩,Z2783,Z3884⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4814,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1226 u20 20),(R (R Z6462 u88 88) u104 104),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2223,(R (R Z7662 u88 88) u104 104),Z2223,Z2223⟩,(R u60 Z3062 60)⟩,⟨⟨Z366,(R (R Z5230 u15 15) u79 79),Z366,Z366⟩,⟨(R u60 Z1417 60),(R Z6755 u68 68),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2409 109),Z7825,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3427⟩,⟨⟨(R u16 Z570 16),Z5646,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1654 u88 88),(R Z6869 u68 68),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2602 113),Z3694⟩,⟨⟨(R u84 Z1024 84),Z6118,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1927,(R Z7341 u88 88),Z1927,Z1927⟩,Z2831,(R (R Z4198 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4922 u15 15) u79 79),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1323,(R Z6530 u64 64),Z1323,Z1323⟩,⟨(R u60 Z2248 60),(R Z7707 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R u1 Z420 1),(R (R Z5252 u15 15) u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u84 Z1456 84),(R (R Z6798 u68 68) u104 104),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R (R Z2487 u80 80) u104 104),Z3505⟩,⟨⟨(R Z614 u80 80),Z5757,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1736,Z7029,Z1736,Z1736⟩,(R u84 Z2661 84),Z3759⟩,⟨⟨Z1091,(R Z6186 u88 88),Z1091,Z1091⟩,⟨(R u103 Z2016 103),(R Z7394 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2864 u64 64),(R (R Z4231 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4408,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1154,(R Z6290 u64 64),Z1154,Z1154⟩,⟨Z2050,(R (R Z7545 u64 64) u104 104),Z2050,Z2050⟩,(R u60 Z2950 60)⟩,⟨⟨(R Z295 u78 78),Z4992,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1368,(R Z6614 u104 104),Z1368,Z1368⟩,⟨(R u45 Z2302 45),(R (R Z7753 u64 64) u98 98),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z509 u106 106),(R (R Z5281 u15 15) u79 79),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1505 29),(R (R Z6838 u64 64) u68 68),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2521 113),Z3591⟩,⟨⟨(R Z907 u20 20),(R (R Z5998 u68 68) u104 104),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1824,(R Z7219 u104 104),Z1824,Z1824⟩,Z2764,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4771 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1197 u88 88),Z6414,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2159,(R Z7639 u88 88),Z2159,Z2159⟩,Z3043⟩,⟨⟨Z353,(R (R (R Z5215 u15 15) u79 79) u106 106),Z353,Z353⟩,⟨Z1404,Z6694,Z1404,Z1404⟩,⟨(R u45 Z2331 45),(R Z7799 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3339⟩,⟨⟨Z554,Z5464,Z554,Z554⟩,⟨(R u93 Z1580 93),(R Z6854 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2557 113),Z3639⟩,⟨⟨(R Z959 u20 20),Z6066,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R Z7269 u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,Z2809,Z3994⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4840,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),(R Z6478 u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2232,(R Z7671 u88 88),Z2232,Z2232⟩,(R u60 Z3072 60)⟩,⟨⟨(R u16 Z370 16),(R (R Z5236 u15 15) u79 79),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u60 Z1429 60),(R Z6760 u68 68),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2420 109),Z7844,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3455⟩,⟨⟨(R u16 Z576 16),Z5693,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6876 u68 68),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2612 113),Z3710⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z6134,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1940,(R Z7353 u98 98),Z1940,Z1940⟩,Z2840,(R (R Z4206 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4926 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,(R Z6546 u98 98),Z1330,Z1330⟩,⟨(R u60 Z2254 60),(R Z7734 u98 98),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u65 Z447 65),(R (R Z5258 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),(R Z6809 u68 68),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2497 49),Z3531⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5846 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1788 u39 39),(R Z7087 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u84 Z2673 84),Z3763⟩,⟨⟨Z1108,(R Z6202 u104 104),Z1108,Z1108⟩,⟨(R u103 Z2022 103),(R Z7501 u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2868,(R (R Z4238 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4252 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1119,(R Z6230 u64 64),Z1119,Z1119⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7508 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R u14 Z261 14),(R (R Z4932 u15 15) u79 79),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1348,(R (R Z6566 u64 64) u98 98),Z1348,Z1348⟩,⟨(R u60 Z2262 60),(R Z7739 u98 98),(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u14 Z466 14),(R (R Z5264 u15 15) u79 79),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1487 93),(R (R (R Z6819 u68 68) u88 88) u98 98),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2509 113),Z3547⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z5954 u68 68),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u103 Z1798 103),(R Z7145 u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2714 113),Z3794⟩⟩,⟨⟨⟨Z35,Z4556,Z35,Z35⟩,⟨Z1165,Z6366,Z1165,Z1165⟩,⟨Z2056,(R (R Z7570 u88 88) u104 104),Z2056,Z2056⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z300,Z5015,Z300,Z300⟩,⟨Z1377,Z6634,Z1377,Z1377⟩,⟨(R u109 Z2314 109),(R Z7761 u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u126 Z3306 126)⟩,⟨⟨Z532,(R (R (R Z5297 u15 15) u79 79) u106 106),Z532,Z532⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z6843 u68 68) u98 98),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u49 Z2526 49),Z3614⟩,⟨⟨(R u84 Z923 84),(R Z6018 u68 68),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1830,(R Z7233 u88 88),Z1830,Z1830⟩,Z2773,Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4777 u15 15) u79 79) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1205,Z6434,Z1205,Z1205⟩,⟨Z2210,(R (R Z7645 u88 88) u98 98),Z2210,Z2210⟩,(R Z3048 u124 124)⟩,⟨⟨Z359,(R (R Z5222 u15 15) u79 79),Z359,Z359⟩,⟨Z1409,(R (R Z6740 u68 68) u104 104),Z1409,Z1409⟩,⟨(R u109 Z2357 109),(R Z7804 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3357⟩,⟨⟨(R Z563 u79 79),Z5528,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1594 93),(R (R Z6859 u68 68) u104 104),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2579 49),Z3651⟩,⟨⟨(R u84 Z970 84),Z6086,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7320 u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2818,(R (R Z4056 u15 15) u79 79)⟩⟩,⟨⟨⟨Z148,Z4864,Z148,Z148⟩,⟨(R u93 Z1299 93),(R Z6494 u98 98),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2239,(R (R Z7684 u64 64) u88 88),Z2239,Z2239⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R (R Z5242 u15 15) u79 79),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1442,(R (R Z6771 u68 68) u104 104),Z1442,Z1442⟩,Z2467,Z3491⟩,⟨⟨(R u16 Z583 16),(R Z5733 u106 106),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6974 u88 88) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2617 113),Z3719⟩,⟨⟨(R u29 Z1044 29),Z6154,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z7371 u104 104),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,Z2847,(R (R Z4212 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4334,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1143 u88 88),(R Z6254 u98 98),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2043,(R Z7531 u104 104),Z2043,Z2043⟩,(R u49 Z2895 49)⟩,⟨⟨Z277,Z4955,Z277,Z277⟩,⟨Z1355,Z6586,Z1355,Z1355⟩,⟨Z2286,(R (R Z7743 u98 98) u104 104),Z2286,Z2286⟩,(R Z3258 u125 125)⟩,⟨⟨(R u14 Z478 14),(R (R Z5271 u15 15) u79 79),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1493 93),(R (R Z6823 u68 68) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2513 113),Z3566⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5974 u68 68),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,(R Z7150 u104 104),Z1815,Z1815⟩,(R Z2731 u125 125),Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1172,Z6382,Z1172,Z1172⟩,⟨(R u109 Z2128 109),(R Z7597 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3006 60)⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R Z5036 u106 106),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1388,Z6658,Z1388,Z1388⟩,⟨(R u109 Z2319 109),(R Z7772 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3318⟩,⟨⟨Z536,(R (R Z5303 u15 15) u79 79),Z536,Z536⟩,⟨Z1553,(R (R (R Z6847 u64 64) u68 68) u98 98),Z1553,Z1553⟩,(R u49 Z2531 49),Z3618⟩,⟨⟨Z928,Z6034,Z928,Z928⟩,⟨Z1834,(R Z7248 u98 98),Z1834,Z1834⟩,(R u126 Z2777 126),Z3881⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4783 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1217,(R Z6450 u88 88),Z1217,Z1217⟩,⟨Z2219,(R Z7658 u88 88),Z2219,Z2219⟩,(R u60 Z3056 60)⟩,⟨⟨Z363,(R (R Z5226 u15 15) u79 79),Z363,Z363⟩,⟨Z1413,(R Z6750 u68 68),Z1413,Z1413⟩,⟨(R u45 Z2383 45),(R Z7809 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3417⟩,⟨⟨Z567,Z5599,Z567,Z567⟩,⟨(R Z1628 u64 64),(R Z6863 u68 68),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u49 Z2589 49),Z3689⟩,⟨⟨Z988,Z6102,Z988,Z988⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7332 u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2827 103),(R Z4094 u106 106)⟩⟩,⟨⟨⟨Z163,Z4875,Z163,Z163⟩,⟨Z1315,Z6510,Z1315,Z1315⟩,⟨Z2243,(R Z7692 u98 98),Z2243,Z2243⟩,(R u126 Z3197 126)⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R Z5248 u15 15) u79 79),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u84 Z1450 84),(R (R Z6794 u68 68) u88 88),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R Z2484 u80 80),Z3498⟩,⟨⟨Z601,Z5742,Z601,Z601⟩,⟨Z1730,(R Z7011 u104 104),Z1730,Z1730⟩,(R u60 Z2645 60),Z3737⟩,⟨⟨(R u93 Z1076 93),Z6170,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1975 u98 98),(R Z7387 u64 64),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2856,(R (R Z4216 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1147 u88 88),Z6274,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2047,(R Z7542 u104 104),Z2047,Z2047⟩,(R u113 Z2934 113)⟩,⟨⟨Z289,Z4979,Z289,Z289⟩,⟨Z1359,(R Z6602 u104 104),Z1359,Z1359⟩,⟨(R Z2293 u124 124),(R (R (R Z7747 u64 64) u98 98) u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5278 u15 15) u79 79) u106 106),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1501 29),(R (R Z6829 u68 68) u98 98),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2517 113),Z3575⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5986 u68 68),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1821,(R Z7187 u64 64),Z1821,Z1821⟩,Z2757,Z3827⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4736,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R Z6398 u64 64),Z1193,Z1193⟩,⟨Z2156,Z7618,Z2156,Z2156⟩,Z3038⟩,⟨⟨(R u103 Z336 103),(R (R Z5211 u15 15) u79 79),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1394,Z6682,Z1394,Z1394⟩,⟨(R u109 Z2326 109),Z7789,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3333⟩,⟨⟨Z546,Z5434,Z546,Z546⟩,⟨(R u29 Z1564 29),(R Z6851 u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2552 113),Z3633⟩,⟨⟨Z954,(R Z6054 u88 88),Z954,Z954⟩,⟨Z1838,(R Z7265 u104 104),Z1838,Z1838⟩,Z2787,Z3885⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4817,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1227 u20 20),(R Z6466 u88 88),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2224,(R (R Z7663 u88 88) u104 104),Z2224,Z2224⟩,(R u60 Z3066 60)⟩,⟨⟨(R u16 Z367 16),(R (R Z5231 u15 15) u79 79),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u60 Z1420 60),(R (R Z6756 u68 68) u104 104),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7832 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3451⟩,⟨⟨(R u16 Z571 16),Z5657,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R Z1655 u80 80),(R Z6870 u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2603 113),Z3696⟩,⟨⟨(R u84 Z1030 84),(R Z6122 u88 88),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1928,(R (R Z7342 u64 64) u88 88),Z1928,Z1928⟩,(R u103 Z2832 103),(R (R Z4199 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4923 u15 15) u79 79),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1327,(R Z6534 u98 98),Z1327,Z1327⟩,⟨(R u60 Z2250 60),(R Z7709 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R u65 Z434 65),(R (R Z5253 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1462 u124 124),(R (R Z6805 u64 64) u68 68),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2490 49),Z3506⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z5770 u106 106),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1737,(R Z7036 u64 64),Z1737,Z1737⟩,(R u84 Z2664 84),Z3760⟩,⟨⟨Z1095,Z6190,Z1095,Z1095⟩,⟨(R u103 Z2019 103),(R Z7397 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R Z2865 u64 64),(R (R Z4234 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4466,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1155,Z6350,Z1155,Z1155⟩,⟨(R Z2052 u39 39),Z7553,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u60 Z2961 60)⟩,⟨⟨Z296,Z5001,Z296,Z296⟩,⟨Z1369,(R Z6618 u104 104),Z1369,Z1369⟩,⟨(R u45 Z2303 45),(R Z7754 u98 98),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3298⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z5284 u15 15) u79 79),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z6839 u68 68) u98 98),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,Z2522,Z3594⟩,⟨⟨Z908,(R Z6002 u68 68),Z908,Z908⟩,⟨Z1825,(R Z7227 u88 88),Z1825,Z1825⟩,(R u126 Z2768 126),Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4772 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1198 u88 88),(R Z6418 u104 104),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2162,(R Z7641 u88 88),Z2162,Z2162⟩,Z3044⟩,⟨⟨Z354,(R (R Z5216 u15 15) u79 79),Z354,Z354⟩,⟨Z1405,(R Z6698 u64 64),Z1405,Z1405⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7800 u104 104),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3351⟩,⟨⟨(R Z559 u79 79),(R Z5474 u106 106),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1581 93),(R (R Z6855 u64 64) u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2575,Z3641⟩,⟨⟨(R Z960 u20 20),(R Z6070 u104 104),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z7270 u104 104),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,(R Z2810 u39 39),Z4016⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),(R Z6482 u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2235,(R Z7673 u88 88),Z2235,Z2235⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u16 Z371 16),(R (R Z5237 u15 15) u79 79),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u60 Z1432 60),(R (R Z6763 u64 64) u68 68),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7846,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3456⟩,⟨⟨(R u16 Z577 16),Z5694,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6877 u64 64) u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2613 113),Z3712⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),(R Z6138 u104 104),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1943,(R (R Z7354 u98 98) u104 104),Z1943,Z1943⟩,Z2841,(R (R Z4207 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4927 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,(R Z6550 u98 98),Z1333,Z1333⟩,⟨(R u60 Z2256 60),(R Z7735 u98 98),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3211⟩,⟨⟨(R u65 Z452 65),(R (R Z5259 u15 15) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z6810 u68 68) u104 104),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u49 Z2505 49),Z3533⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5856,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1789,(R Z7099 u104 104),Z1789,Z1789⟩,(R Z2675 u124 124),Z3767⟩,⟨⟨Z1111,Z6206,Z1111,Z1111⟩,⟨(R u103 Z2023 103),(R (R Z7502 u88 88) u98 98),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2871,(R (R Z4239 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25670 ok25670)
