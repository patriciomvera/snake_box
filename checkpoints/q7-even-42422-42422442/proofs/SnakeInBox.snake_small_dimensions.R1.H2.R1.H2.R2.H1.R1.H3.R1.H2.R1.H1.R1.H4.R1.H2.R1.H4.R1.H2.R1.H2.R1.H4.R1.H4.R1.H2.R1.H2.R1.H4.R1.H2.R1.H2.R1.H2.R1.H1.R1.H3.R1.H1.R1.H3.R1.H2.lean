import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s30246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 56628540203047) (lf 6641611587432091074604) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906414733) (lf 9002902902068126203924) (lf 15906414733) (lf 15906414733)) (lf 8121131109)) (node (node (lf 1122313) (lf 1008913530458210348) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 8265006135112823734324) (lf 130303739125925) (lf 130303739125925)) (node (lf 1108007568553853078) (lf 108862791794726) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 25502318700)) (node (node (lf 11745222791) (lf 1080987063388209187) (lf 11745222791) (lf 11745222791)) (node (lf 846776247694688404) (lf 85222083723284) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7852564549) (lf 1099005860212703312) (lf 7852564549) (lf 7852564549)) (lf 3473695)) (node (node (lf 118209782210711) (lf 8264898036627138740254) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565801316524) (lf 7305586267904576503816) (lf 105565801316524) (lf 105565801316524)) (lf 16040943787) (lf 3211601))) (node (node (node (lf 1597575) (lf 1008913528579162128) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 8855256905078282829868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 184725470445649) (lf 107762206408726) (lf 184725470445649) (lf 184725470445649)) (lf 1117027414004367540)) (node (node (lf 11342585993) (lf 963869282075574307) (lf 11342585993) (lf 11342585993)) (node (lf 1360147563759878182) (lf 9150449851752004452406) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 2056415) (lf 655416) (lf 2056415) (lf 2056415)) (lf 1157561459784024256)) (node (node (lf 1543675923) (lf 9150341744470226436112) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 11141341222) (lf 65424633159703) (lf 65424633159703)) (lf 7047274567) (lf 3375405)) (node (node (lf 157232243326990) (lf 8264925058224903012382) (lf 157232243326990) (lf 157232243326990)) (node (lf 140750441922748) (lf 78074720927756) (lf 140750441922748) (lf 140750441922748)) (lf 1080994218402152620) (lf 3490145))) (node (node (node (lf 10000343173) (lf 1008913529518686238) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 6715425586424339398702) (lf 92919941079177) (lf 92919941079177)) (node (lf 5704818709) (lf 91270471270436) (lf 5704818709) (lf 5704818709)) (lf 136905775440087)) (node (node (lf 3020038157) (lf 954868685058244672) (lf 3020038157) (lf 3020038157)) (node (lf 3691421747) (lf 8855446067257749012544) (lf 3691421747) (lf 3691421747)) (node (lf 1827031) (lf 15570108496) (lf 1827031) (lf 1827031)) (lf 3178761)) (node (node (lf 14295408787) (lf 9150368766067990708240) (lf 14295408787) (lf 14295408787)) (node (lf 31339772813353) (lf 1269840) (lf 31339772813353) (lf 31339772813353)) (lf 16577781927) (lf 3227961)) (node (node (lf 352291) (lf 8855301933377975222302) (lf 352291) (lf 352291)) (node (lf 15369674949) (lf 127552879132686) (lf 15369674949) (lf 15369674949)) (lf 16040911023) (lf 3342701))) (node (node (node (lf 2617368583) (lf 1008898686447255592) (lf 2617368583) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 8855301942174068244526) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7986667591) (lf 1062939679261130788) (lf 7986667591) (lf 7986667591)) (lf 8121131113)) (node (node (lf 25840603766799) (lf 1008922877850550356) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864371) (lf 85221278416904) (lf 64325255864371) (lf 64325255864371)) (node (lf 1925351) (lf 135256305746036) (lf 1925351) (lf 1925351)) (lf 3227925)) (node (node (lf 10256777044238822162438) (lf 8855301925681393827856) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548443) (lf 108862053597240) (lf 1548443) (lf 1548443)) (lf 16175145189) (lf 3195205)) (node (node (lf 95119098552453) (lf 7084360464600666636328) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503909063) (lf 7305649324896429572116) (lf 15503909063) (lf 15503909063)) (lf 140753663541480) (lf 3449251)))) (node (node (node (node (lf 548871) (lf 810727101253836816) (lf 548871) (lf 548871)) (node (lf 100617059377319) (lf 7895990184446622285868) (lf 100617059377319) (lf 100617059377319)) (node (lf 15839494284) (lf 738672806019235862) (lf 15839494284) (lf 15839494284)) (lf 7852564533)) (node (node (lf 9740061023700435124228) (lf 819750800632234030) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 846771849111306380) (lf 8265096207105371308084) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8120967255) (lf 135251071254566) (lf 8120967255) (lf 8120967255)) (lf 210014640652382)) (node (node (lf 9346855575561) (lf 6346391609265000529936) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 85222217941014) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16443580645) (lf 3309861)) (node (node (lf 1237129) (lf 6641602572536254922782) (lf 1237129) (lf 1237129)) (node (lf 12819292335) (lf 7305658325498614562824) (lf 12819292335) (lf 12819292335)) (lf 7315742765) (lf 3178841))) (node (node (node (lf 7158066364012550996100) (lf 774708756708950046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 8265006130714777223212) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 129752439291926) (lf 1728595) (lf 1728595)) (lf 2023543)) (node (node (lf 2885787659) (lf 1008913530995081268) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 9150539923744552026166) (lf 96218744414351) (lf 96218744414351)) (node (lf 1126021967398977690) (lf 16509747256) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 3195139)) (node (node (lf 12013707411) (lf 7084324422609508073488) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 882796796832153638) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7449927719) (lf 3408175)) (node (node (lf 10671546511) (lf 7822230222052832739358) (lf 10671546511) (lf 10671546511)) (node (lf 680003) (lf 9395896332) (lf 680003) (lf 680003)) (lf 7584211047) (lf 3195235))) (node (node (node (lf 11074117765) (lf 774711505823563816) (lf 11074117765) (lf 11074117765)) (node (lf 92919873962120) (lf 8264952088618760306734) (lf 92919873962120) (lf 92919873962120)) (node (lf 117112149942421) (lf 107763145932836) (lf 117112149942421) (lf 117112149942421)) (lf 1117028513516142806)) (node (node (lf 9731940491) (lf 1008911876090232867) (lf 9731940491) (lf 9731940491)) (node (lf 7717969971) (lf 8855401042256591503444) (lf 7717969971) (lf 7717969971)) (node (lf 193520556818512) (lf 16509747280) (lf 193520556818512) (lf 193520556818512)) (lf 3293449)) (node (node (lf 14295670933) (lf 8264952072126085890064) (lf 14295670933) (lf 14295670933)) (node (lf 66524279136297) (lf 15838961772) (lf 66524279136297) (lf 66524279136297)) (lf 13282196226605860044900) (lf 3391803)) (node (node (lf 1400995) (lf 8855392005370522796062) (lf 1400995) (lf 1400995)) (node (lf 14295801989) (lf 140747018272782) (lf 14295801989) (lf 14295801989)) (lf 62129856946257) (lf 3342703))) (node (node (node (lf 4765048839) (lf 783720904101576748) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 8855392014166615818286) (lf 11745452171) (lf 11745452171)) (node (lf 65427317907479) (lf 8560172045895129923620) (lf 65427317907479) (lf 65427317907479)) (lf 141303956300021)) (node (node (lf 87420906365067) (lf 1117009263874179107) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638464533) (lf 10403020812) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990891) (lf 1044943972181000248) (lf 1990891) (lf 1990891)) (lf 3211543)) (node (node (lf 14429642899) (lf 8855391997673941401616) (lf 14429642899) (lf 14429642899)) (node (lf 1564827) (lf 17181925432) (lf 1564827) (lf 1564827)) (lf 15638241449) (lf 3342661)) (node (node (lf 99517413499013) (lf 7084369471799921393704) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356277897) (lf 7305658332095684329492) (lf 13356277897) (lf 13356277897)) (lf 7986896947) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 864770297789153296) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 7084360466799689891884) (lf 127005875314855) (lf 127005875314855)) (node (lf 16040648847) (lf 9002749780780306956310) (lf 16040648847) (lf 16040648847)) (lf 136905641320629)) (node (node (lf 9731907719) (lf 1008901980485607470) (lf 9731907719) (lf 9731907719)) (node (lf 8707709974640019669132) (lf 8855401024664405458996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 189124053827670) (lf 1044926379994841126) (lf 189124053827670) (lf 189124053827670)) (lf 210014640652382)) (node (node (lf 1224988445433233416) (lf 7084261372214724771856) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772796951) (lf 1130538756467507222) (lf 31339772796951) (lf 31339772796951)) (lf 15906676933) (lf 3309863)) (node (node (lf 1269907) (lf 8264916051025648255006) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 9127460872) (lf 1581121) (lf 1581121)) (lf 13429734148749317144620) (lf 3342681))) (node (node (node (lf 4630585349) (lf 819744752982736926) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 8265096202707324796972) (lf 31338833158153) (lf 31338833158153)) (node (lf 14295916691) (lf 17181098006) (lf 14295916691) (lf 14295916691)) (lf 7986896983)) (node (node (lf 9597722763) (lf 963870386754863158) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 9150593966940080570422) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510338135) (lf 127556503011396) (lf 6510338135) (lf 6510338135)) (lf 3285391)) (node (node (lf 1220629) (lf 8855211853688846254096) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 1130534359494672422) (lf 135802505322663) (lf 135802505322663)) (lf 16040927463) (lf 3309875)) (node (node (lf 1581215) (lf 9150395795362336374814) (lf 1581215) (lf 1581215)) (node (lf 1613893) (lf 82472901722126) (lf 1613893) (lf 1613893)) (lf 7449927727) (lf 3342691))) (node (node (node (lf 13221798021) (lf 810740296400142376) (lf 13221798021) (lf 13221798021)) (node (lf 127554691580040) (lf 7822239238048180518958) (lf 127554691580040) (lf 127554691580040)) (node (lf 1098999269653364932) (lf 129753378816036) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1117028512710705334)) (node (node (lf 11611021453) (lf 1080969474624847936) (lf 11611021453) (lf 11611021453)) (node (lf 16308936883) (lf 9150666041026793046100) (lf 16308936883) (lf 16308936883)) (node (lf 843877) (lf 134155988795496) (lf 843877) (lf 843877)) (lf 3162383)) (node (node (lf 30238650327059) (lf 7822239221555506102288) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524816023593) (lf 16375832692) (lf 66524816023593) (lf 66524816023593)) (lf 13282196226605860028456) (lf 3350935)) (node (node (lf 24741763391493) (lf 9150548917749667250206) (lf 24741763391493) (lf 24741763391493)) (node (lf 1468229558381068294) (lf 6051207677487115059220) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 132507192107241) (lf 3228021))) (node (node (node (lf 13355786375) (lf 864785697394393132) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 9150548926545760272430) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804116164759) (lf 1153029267752779812) (lf 135804116164759) (lf 135804116164759)) (lf 1153058410315284712)) (node (node (lf 9731956871) (lf 1008923970718318627) (lf 9731956871) (lf 9731956871)) (node (lf 11363716797751741530148) (lf 747682759824424974) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1990819) (lf 1099005860212703288) (lf 1990819) (lf 1990819)) (lf 3391773)) (node (node (lf 12282159239) (lf 9150548910053085855760) (lf 12282159239) (lf 12282159239)) (node (lf 2056371) (lf 1130533264412213352) (lf 2056371) (lf 2056371)) (lf 16712016041) (lf 3260743)) (node (node (lf 8412490009117514285188) (lf 8265006128515753967656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13289160840) (lf 107762072190996) (lf 13289160840) (lf 13289160840)) (lf 16577880275) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 963877532305375248) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 8855247897879028072492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15973531790) (lf 747680006884605974) (lf 15973531790) (lf 15973531790)) (lf 136905641074869)) (node (node (lf 11342520453) (lf 819754099167117364) (lf 11342520453) (lf 11342520453)) (node (lf 61026049810471) (lf 7822284278442500816950) (lf 61026049810471) (lf 61026049810471)) (node (lf 1810643) (lf 8781695105466144456742) (lf 1810643) (lf 1810643)) (lf 141303889133792)) (node (node (lf 9731956873) (lf 8855148803294062952464) (lf 9731956873) (lf 9731956873)) (node (lf 65424767508503) (lf 16845668388) (lf 65424767508503) (lf 65424767508503)) (lf 15369543845) (lf 3457321)) (node (node (lf 2326548) (lf 6715398556030482104350) (lf 2326548) (lf 2326548)) (node (lf 2621505) (lf 134149546344456) (lf 2621505) (lf 2621505)) (lf 16175177957) (lf 3539291))) (node (node (node (lf 2483200005) (lf 954849988058832926) (lf 2483200005) (lf 2483200005)) (node (lf 10920724715757726105608) (lf 8855401020266358947884) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8929188018558074372242) (lf 8707754997987748134934) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7986667575)) (node (node (lf 1155085) (lf 1008906378532118582) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 9150539929242110165056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6376054815) (lf 129755660517446) (lf 6376054815) (lf 6376054815)) (lf 3350935)) (node (node (lf 5704425477) (lf 7822203192758487072784) (lf 5704425477) (lf 5704425477)) (node (lf 1107989974220161174) (lf 13154607172) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16577847527) (lf 3506485)) (node (node (lf 1843393) (lf 8264961087021922041886) (lf 1843393) (lf 1843393)) (node (lf 11953940565910645915652) (lf 747675607227482126) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175194343) (lf 3260777))) (node (node (node (lf 1543577607) (lf 864783491928686632) (lf 1543577607) (lf 1543577607)) (node (lf 3020251147) (lf 9150404811357684154414) (lf 3020251147) (lf 3020251147)) (node (lf 1098999269653250196) (lf 17181212708) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 66528440393785)) (node (node (lf 17043571204107) (lf 963886879429279828) (lf 17043571204107) (lf 17043571204107)) (node (lf 8929043885775664726162) (lf 9150666047623862812768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1925349) (lf 17181802604) (lf 1925349) (lf 1925349)) (lf 3408145)) (node (node (lf 47832447049751) (lf 9150404794865009737744) (lf 47832447049751) (lf 47832447049751)) (node (lf 21072592938) (lf 2097307) (lf 21072592938) (lf 21072592938)) (lf 16712016103) (lf 3506497)) (node (node (lf 88253503491431971867082756) (lf 7822194198753371848744) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1892551) (lf 6125057704176870785044) (lf 1892551) (lf 1892551)) (lf 1153054011731837160) (lf 3252619))) (node (node (node (lf 11208417415) (lf 963864884028997667) (lf 11208417415) (lf 11208417415)) (node (lf 1351139264859291684) (lf 7896026217641687826484) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1108007568553951430) (lf 9076843009546522525732) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140754200477928)) (node (node (lf 10671480971) (lf 1080981571400237142) (lf 10671480971) (lf 10671480971)) (node (lf 134702322573477) (lf 137998239203342) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852597349) (lf 140753863868472) (lf 7852597349) (lf 7852597349)) (lf 3522845)) (node (node (lf 118208171532435) (lf 6641584558137745408030) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 78074452492296) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7315742763) (lf 3244363)) (node (node (lf 30239724216359) (lf 9150539916047970631720) (lf 30239724216359) (lf 30239724216359)) (node (lf 15570862216) (lf 134150351650836) (lf 15570862216) (lf 15570862216)) (lf 2007157) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 756694357259911184) (lf 155653) (lf 155653)) (node (lf 56628003266567) (lf 6715398563727063498796) (lf 56628003266567) (lf 56628003266567)) (node (lf 15839494340) (lf 9003056024455457079316) (lf 15839494340) (lf 15839494340)) (lf 8121131093)) (node (node (lf 22541129293831) (lf 1080958479508570156) (lf 22541129293831) (lf 22541129293831)) (node (lf 103915460010125) (lf 8855301945472603127860) (lf 103915460010125) (lf 103915460010125)) (node (lf 9076798001593970114710) (lf 11140726822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3113076)) (node (node (lf 11745353871) (lf 1117015860944044067) (lf 11745353871) (lf 11745353871)) (node (lf 1098981675319574692) (lf 1130494776001740822) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 7852564517) (lf 1108013059601662032) (lf 7852564517) (lf 7852564517)) (lf 3490079)) (node (node (lf 7896026205551422750854) (lf 8855193846986918133790) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 90169080578056) (lf 12953575607) (lf 12953575607)) (lf 1126030764565946538) (lf 3244369))) (node (node (node (lf 1204363) (lf 1080943082922598416) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 9150404810258172526636) (lf 1384489) (lf 1384489)) (node (lf 184724396580880) (lf 108861718052886) (lf 184724396580880) (lf 184724396580880)) (lf 9150688575524852891828)) (node (node (lf 1384585) (lf 1008905279020367907) (lf 1384585) (lf 1384585)) (node (lf 1360147563759878158) (lf 7896161326730020814902) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1826971) (lf 15570108472) (lf 1826971) (lf 1826971)) (lf 1157561459784024256)) (node (node (lf 3422724115) (lf 6420241635954756255760) (lf 3422724115) (lf 3422724115)) (node (lf 11437233557518980268054) (lf 16845684774) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7047274535) (lf 3391789)) (node (node (lf 157236471259158) (lf 8855220868584682405918) (lf 157236471259158) (lf 157236471259158)) (node (lf 565315) (lf 90169349013516) (lf 565315) (lf 565315)) (lf 1957999) (lf 3514795))) (node (node (node (lf 11074084997) (lf 1116979577059827742) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 7084360467899201519662) (lf 128104447402149) (lf 128104447402149)) (node (lf 7852433429) (lf 7305658340891777351716) (lf 7852433429) (lf 7852433429)) (lf 136905775440055)) (node (node (lf 3020005381) (lf 954868679756505152) (lf 3020005381) (lf 3020005381)) (node (lf 3557187603) (lf 9150593972437638709312) (lf 3557187603) (lf 3557187603)) (node (lf 14967038111) (lf 15838576720) (lf 14967038111) (lf 14967038111)) (lf 3211529)) (node (node (lf 117110136283283) (lf 7084360451406527102992) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136309) (lf 2056272) (lf 66524279136309) (lf 66524279136309)) (lf 15503777959) (lf 3277113)) (node (node (lf 417827) (lf 9150449838557864919070) (lf 417827) (lf 417827)) (node (lf 14295801989) (lf 129751902421006) (lf 14295801989) (lf 14295801989)) (lf 1080995317913796782) (lf 3162479))) (node (node (node (lf 4764852231) (lf 1008913530189774888) (lf 4764852231) (lf 4764852231)) (node (lf 11745468587) (lf 9150449847353957941294) (lf 11745468587) (lf 11745468587)) (node (lf 5839052823) (lf 1098968476816965668) (lf 5839052823) (lf 5839052823)) (lf 66528306077753)) (node (node (lf 25840603750411) (lf 1080980466318344227) (lf 25840603750411) (lf 25840603750411)) (node (lf 29140480991253) (lf 137997836550152) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990887) (lf 17181868148) (lf 1990887) (lf 1990887)) (lf 3277077)) (node (node (lf 10256777044239291965446) (lf 9150449830861283524624) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056381) (lf 138001997414456) (lf 2056381) (lf 2056381)) (lf 132506789388457) (lf 3227973)) (node (node (lf 125905692598437) (lf 7822230227550390878248) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430036103) (lf 8560027921910960783380) (lf 14430036103) (lf 14430036103)) (lf 140753663525096) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 810737552788455440) (lf 155659) (lf 155659)) (node (lf 96218610196615) (lf 8264925065921484406828) (lf 96218610196615) (lf 96218610196615)) (node (lf 129757137633420) (lf 7231862349700968775702) (lf 129757137633420) (lf 129757137633420)) (lf 7852433461)) (node (node (lf 1188972292462395396) (lf 963865983540641827) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1062952877763674276) (lf 8855392017465150701620) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8120967253) (lf 17181229094) (lf 8120967253) (lf 8120967253)) (lf 25636552814)) (node (node (lf 44531361898509) (lf 6420178585559972954128) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098981675319459988) (lf 137998776074262) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15638241477) (lf 3326245)) (node (node (lf 1220745) (lf 7084324430306089467934) (lf 1220745) (lf 1220745)) (node (lf 12819292319) (lf 747672310303211528) (lf 12819292319) (lf 12819292319)) (lf 7584194661) (lf 3211609))) (node (node (node (lf 872488965) (lf 783713199668355102) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 8855301941074556616748) (lf 31338833174537) (lf 31338833174537)) (node (lf 5839167571) (lf 130851950936086) (lf 5839167571) (lf 5839167571)) (lf 8121147479)) (node (node (lf 5033271307) (lf 1080962877555081268) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971431) (lf 8265105215404137693238) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843421) (lf 2097208) (lf 1843421) (lf 1843421)) (lf 3219847)) (node (node (lf 14161191059) (lf 7822194185559232315408) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 891803996086911014) (lf 100617327796375) (lf 100617327796375)) (lf 7986798663) (lf 3457327)) (node (node (lf 12819095703) (lf 7896017198347805163550) (lf 12819095703) (lf 12819095703)) (node (lf 1614019) (lf 127552744914956) (lf 1614019) (lf 1614019)) (lf 62129856897071) (lf 3228003))) (node (node (node (lf 13221601413) (lf 783718705078321192) (lf 13221601413) (lf 13221601413)) (node (lf 127554691580068) (lf 8855247898978539700270) (lf 127554691580068) (lf 127554691580068)) (node (lf 134705007206597) (lf 108862657576996) (lf 134705007206597) (lf 134705007206597)) (lf 1117028513516142774)) (node (node (lf 11610988683) (lf 1008911880586788928) (lf 11610988683) (lf 11610988683)) (node (lf 92487031301390908245950482) (lf 9150548947436481200212) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 17248821471) (lf 2097232) (lf 17248821471) (lf 17248821471)) (lf 3326217)) (node (node (lf 117110136283269) (lf 8855247882485865283600) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542185) (lf 16846258284) (lf 35737953542185) (lf 35737953542185)) (lf 13282160193960349040680) (lf 3473723)) (node (node (lf 1466531) (lf 9150539910550412492830) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 9003056021156922195982) (lf 1630279) (lf 1630279)) (lf 62129856913489) (lf 3408241))) (node (node (node (lf 9597689991) (lf 810742501865848876) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 9150539919346505515054) (lf 15772016811) (lf 15772016811)) (node (lf 65426780905495) (lf 8781532974780047196196) (lf 65426780905495) (lf 65426780905495)) (lf 136905775554793)) (node (node (lf 96216999387275) (lf 1117009266760155220) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864357) (lf 16845471756) (lf 64325255864357) (lf 64325255864357)) (node (lf 1925315) (lf 1098987168514752568) (lf 1925315) (lf 1925315)) (lf 3277079)) (node (node (lf 10671546503) (lf 9150539902853831098384) (lf 10671546503) (lf 10671546503)) (node (lf 2056383) (lf 1130538759554515012) (lf 2056383) (lf 2056383)) (lf 16712081641) (lf 3162439)) (node (node (lf 125906229502117) (lf 8264961092519480180776) (lf 125906229502117) (lf 125906229502117)) (node (lf 15637995657) (lf 8560036929110215540756) (lf 15637995657) (lf 15637995657)) (lf 16577896691) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 954842291477176336) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 7822230229749414133804) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040845455) (lf 91269531746326) (lf 16040845455) (lf 16040845455)) (lf 134706483601589)) (node (node (lf 11342520455) (lf 1008913530592428078) (lf 11342520455) (lf 11342520455)) (node (lf 1062952877763625100) (lf 9150548929844295155764) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 189124053827668) (lf 1062940778772758566) (lf 189124053827668) (lf 189124053827668)) (lf 141303956250849)) (node (node (lf 1225023080250851340) (lf 7822131135164449013776) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 65424767508531) (lf 747687708499165220) (lf 65424767508531) (lf 65424767508531)) (lf 15906676901) (lf 3326247)) (node (node (lf 1269899) (lf 8855211861385427648542) (lf 1269899) (lf 1269899)) (node (lf 21475369016) (lf 127552476479496) (lf 21475369016) (lf 21475369016)) (lf 16175177963) (lf 3359067))) (node (node (node (lf 1409392645) (lf 864780749256523806) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 8855392013067104190508) (lf 57728185999397) (lf 57728185999397)) (node (lf 16309215443) (lf 1044917583901818902) (lf 16309215443) (lf 16309215443)) (lf 7986896951)) (node (node (lf 11476770955) (lf 963877534855512118) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 7896161332227578953792) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 794719) (lf 17181474884) (lf 794719) (lf 794719)) (lf 3293443)) (node (node (lf 3556941843) (lf 9150359758868735950864) (lf 3556941843) (lf 3556941843)) (node (lf 135801968320663) (lf 1130538757541249062) (lf 135801968320663) (lf 135801968320663)) (lf 16577798375) (lf 3326259)) (node (node (lf 1843359) (lf 7084369466302363254814) (lf 1843359) (lf 1843359)) (node (lf 1459221260487139394) (lf 6125057700878335901710) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 13503521126143666995246) (lf 3178857))) (node (node (node (lf 7231862348606289805445) (lf 819747502097350696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127554691563656) (lf 7896026214343152943150) (lf 127554691563656) (lf 127554691563656)) (node (lf 990909030104334484) (lf 130852890460196) (lf 990909030104334484) (lf 990909030104334484)) (lf 1112522164304265398)) (node (node (lf 11610988677) (lf 1080969471201927232) (lf 11610988677) (lf 11610988677)) (node (lf 12282388627) (lf 8855446079352376918102) (lf 12282388627) (lf 12282388627)) (node (lf 942183) (lf 135255500439656) (lf 942183) (lf 942183)) (lf 3244303)) (node (node (lf 47830836371475) (lf 7896026197850478526480) (lf 47830836371475) (lf 47830836371475)) (node (lf 11511308765289750364200) (lf 16846323828) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 136905372803303) (lf 3375425)) (node (node (lf 55528357437477) (lf 8855446048566051340318) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736550504384708614) (lf 6124994653782087483412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 141303419363565) (lf 3277173))) (node (node (node (lf 10134610055) (lf 864785690951942188) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964941) (lf 8855446057362144362542) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804653068487) (lf 8560181053094384680996) (lf 135804653068487) (lf 135804653068487)) (lf 1153058410315284712)) (node (node (lf 10671497359) (lf 1008923970718318659) (lf 10671497359) (lf 10671497359)) (node (lf 11363716797751741530132) (lf 1130494775464869902) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8929278100447367282850) (lf 1108013059601662008) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440925)) (node (node (lf 14429642887) (lf 8855446040869469945872) (lf 14429642887) (lf 14429642887)) (node (lf 1400987) (lf 140754334580840) (lf 1400987) (lf 1400987)) (lf 9150666052579048063144) (lf 3293511)) (node (node (lf 8412526037914533249156) (lf 8855301938875533361192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127556637982856) (lf 108861583835156) (lf 127556637982856) (lf 127556637982856)) (lf 16577880243) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 1008885487810928656) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 9150395803058917769260) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15973728398) (lf 8560036930209727168534) (lf 15973728398) (lf 15973728398)) (lf 134705544077493)) (node (node (lf 1122437) (lf 864790095440904244) (lf 1122437) (lf 1122437)) (node (lf 61026049810447) (lf 7896071254737473241142) (lf 61026049810447) (lf 61026049810447)) (node (lf 2056413) (lf 9003056034351061729318) (lf 2056413) (lf 2056413)) (lf 141303889133760)) (node (node (lf 9731940489) (lf 9150296708473952649232) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 137999715598372) (lf 30239992635415) (lf 30239992635415)) (lf 1892455) (lf 3244331)) (node (node (lf 2326540) (lf 7084333437505344225310) (lf 2326540) (lf 2326540)) (node (lf 21475369016) (lf 135249057988616) (lf 21475369016) (lf 21475369016)) (lf 132507057823917) (lf 3318163))) (node (node (node (lf 4630683653) (lf 1008893184392323102) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378440740) (lf 9150548925446248644652) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1744981) (lf 1044917583902015510) (lf 1744981) (lf 1744981)) (lf 113038991888536552793096246)) (node (node (lf 1140957195) (lf 1008913531129298998) (lf 1140957195) (lf 1140957195)) (node (lf 1071961176664227982) (lf 8265105220901695832128) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778271) (lf 130855172161606) (lf 778271) (lf 778271)) (lf 3514795)) (node (node (lf 5704687637) (lf 7895990169053459496976) (lf 5704687637) (lf 5704687637)) (node (lf 1107986125593821334) (lf 16845930564) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16040911047) (lf 3359031)) (node (node (lf 123158188507280) (lf 7822284265248361283614) (lf 123158188507280) (lf 123158188507280)) (node (lf 1745093) (lf 747675608838094862) (lf 1745093) (lf 1745093)) (lf 132507192058031) (lf 3309929))) (node (node (node (lf 2617319431) (lf 954855490918711336) (lf 2617319431) (lf 2617319431)) (node (lf 7181017131) (lf 7822284274044454305838) (lf 7181017131) (lf 7181017131)) (node (lf 1761367) (lf 882795691481956388) (lf 1761367) (lf 1761367)) (lf 8121147497)) (node (node (lf 25839664226315) (lf 963886874261880899) (lf 25839664226315) (lf 25839664226315)) (node (lf 1482805) (lf 747682759421771784) (lf 1482805) (lf 1482805)) (node (lf 1990885) (lf 134156391448686) (lf 1990885) (lf 1990885)) (lf 3457297)) (node (node (lf 10256632915856606773254) (lf 7822284257551779889168) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564861) (lf 2097403) (lf 1564861) (lf 1564861)) (lf 136904835915945) (lf 3522881)) (node (node (lf 88255274378863047984037892) (lf 8264916056523206393896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630343) (lf 90169885884436) (lf 1630343) (lf 1630343)) (lf 1153054011731837160) (lf 3277175))) (node (node (node (lf 13355901063) (lf 1008900880973791267) (lf 13355901063) (lf 13355901063)) (node (lf 1351139264859291660) (lf 8264961099116549947444) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 999917328870719638) (lf 9076897052742051069988) (lf 999917328870719638) (lf 999917328870719638)) (lf 140754200461544)) (node (node (lf 11745222795) (lf 1117010363385823267) (lf 11745222795) (lf 11745222795)) (node (lf 103915996881045) (lf 747682760227078164) (lf 103915996881045) (lf 103915996881045)) (node (lf 7047258181) (lf 140753998102584) (lf 7047258181) (lf 7047258181)) (lf 3359007)) (node (node (lf 118209782145171) (lf 6715371534432717832222) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 8559928836122088685576) (lf 12953559221) (lf 12953559221)) (lf 7449960523) (lf 3293515)) (node (node (lf 25841275035655) (lf 8265105207707556298792) (lf 25841275035655) (lf 25841275035655)) (node (lf 1486246156182241290) (lf 891794094777892884) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 8121131123) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 774708755769425936) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 7084333445201925619756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14765555852) (lf 6125057705276382412822) (lf 14765555852) (lf 14765555852)) (lf 8121131061)) (node (node (lf 9740061023700435124228) (lf 1116987276527599660) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304812884133) (lf 9150449850652492824628) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510272597) (lf 127554489745446) (lf 6510272597) (lf 6510272597)) (lf 3113068)) (node (node (lf 6420178585566483398790) (lf 1117015865977405536) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1098981675319574676) (lf 10403102742) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6778560549) (lf 9076897090125446414440) (lf 6778560549) (lf 6778560549)) (lf 3522847)) (node (node (lf 1237141) (lf 9150341752166807830558) (lf 1237141) (lf 1237141)) (node (lf 12953575599) (lf 8707601867903835865096) (lf 12953575599) (lf 12953575599)) (lf 1941613) (lf 3260753))) (node (node (node (lf 1335435) (lf 1116982327450206224) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 7822284272944942678060) (lf 31338833174565) (lf 31338833174565)) (node (lf 184725470322704) (lf 10066984982) (lf 184725470322704) (lf 184725470322704)) (lf 1103514964915290292)) (node (node (lf 1138699) (lf 1008905283517022260) (lf 1138699) (lf 1138699)) (node (lf 1360147563759845390) (lf 8265096208204882935862) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 2056403) (lf 15972810808) (lf 2056403) (lf 2056403)) (lf 3162371)) (node (node (lf 3422740499) (lf 6641602564839673528336) (lf 3422740499) (lf 3422740499)) (node (lf 11437512781245968695334) (lf 91269867438118) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 7986864231) (lf 3457325)) (node (node (lf 157236471259150) (lf 9150368773764572102686) (lf 157236471259150) (lf 157236471259150)) (node (lf 581699) (lf 91268860657676) (lf 581699) (lf 581699)) (lf 7584211051) (lf 3539297))) (node (node (node (lf 13221568645) (lf 1116982328389730334) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 7822230230848925761582) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327135043605) (lf 8707610890496253411364) (lf 64327135043605) (lf 64327135043605)) (lf 136905775308983)) (node (node (lf 9887652990688889487364) (lf 963875879145439267) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7717953587) (lf 9150666030031676768320) (lf 7717953587) (lf 7717953587)) (node (lf 1826975) (lf 15972810832) (lf 1826975) (lf 1826975)) (lf 3227913)) (node (node (lf 12147925125) (lf 7822230214356251344912) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558569) (lf 15570526312) (lf 35737953558569) (lf 35737953558569)) (lf 1908841) (lf 3309881)) (node (node (lf 1351843) (lf 7896161313535881281566) (lf 1351843) (lf 1351843)) (node (lf 15369543813) (lf 135249460641806) (lf 15369543813) (lf 15369543813)) (lf 1974385) (lf 3285391))) (node (node (node (lf 2617434119) (lf 1080956280485314600) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 7896161322331974303790) (lf 11611234443) (lf 11611234443)) (node (lf 7986667543) (lf 1107975676205924388) (lf 7986667543) (lf 7986667543)) (lf 8121131065)) (node (node (lf 25840603750407) (lf 1080980466318344259) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987412517) (lf 1044920334828765192) (lf 64324987412517) (lf 64324987412517)) (node (lf 1892547) (lf 17181884534) (lf 1892547) (lf 1892547)) (lf 3293461)) (node (node (lf 10671546515) (lf 7896161305839299887120) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 127553751547960) (lf 1564851) (lf 1564851)) (lf 16712016101) (lf 3260741)) (node (node (lf 99517145063557) (lf 8264952085320225423400) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503777927) (lf 9076536755975767752724) (lf 15503777927) (lf 15503777927)) (lf 7986913395) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 819744752043212816) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 8855220876281263800364) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040845511) (lf 8560027923010472411158) (lf 16040845511) (lf 16040845511)) (lf 112434528969722038816768052)) (node (node (lf 1188972292932182022) (lf 1008901980485435427) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1062944631225090188) (lf 9150539922645040398388) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 189122443133012) (lf 891803990382542886) (lf 189122443133012) (lf 189122443133012)) (lf 25636552798)) (node (node (lf 44531361898505) (lf 6641539514444890226704) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 1130512368188047382) (lf 1499191) (lf 1499191)) (lf 15638241445) (lf 3162407)) (node (node (lf 10067542152) (lf 7822194193255813709854) (lf 10067542152) (lf 10067542152)) (node (lf 12819226783) (lf 8707610875103090622472) (lf 12819226783) (lf 12819226783)) (lf 7584194605) (lf 3277145))) (node (node (node (lf 1409359877) (lf 783715955963707422) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 9150449846254446313516) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430150867) (lf 134150485868566) (lf 14430150867) (lf 14430150867)) (lf 8121147447)) (node (node (lf 2885804043) (lf 1116991674574110772) (lf 2885804043) (lf 2885804043)) (node (lf 105015105872015) (lf 8855401025763917086774) (lf 105015105872015) (lf 105015105872015)) (node (lf 1810645) (lf 108864805060676) (lf 1810645) (lf 1810645)) (lf 3227907)) (node (node (lf 14161207443) (lf 7895981161854204739600) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 1130512369261789222) (lf 135801968418983) (lf 135801968418983)) (lf 7986798631) (lf 3162419)) (node (node (lf 8191210140077751713934) (lf 8264952079822667284510) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 130851279847436) (lf 1630403) (lf 1630403)) (lf 7584210991) (lf 3260771))) (node (node (node (lf 11074183301) (lf 810740295393411107) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 9150395804158429397038) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510330671253) (lf 11006509092) (lf 121510330671253) (lf 121510330671253)) (lf 1117028513516011702)) (node (node (lf 95117487743109) (lf 1008911876090257472) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282405043) (lf 8855446078252865290324) (lf 12282405043) (lf 12282405043)) (node (lf 17248821469) (lf 129757942218856) (lf 17248821469) (lf 17248821469)) (lf 3178765)) (node (node (lf 954862087049461892) (lf 9150395787665754980368) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023605) (lf 15973179502) (lf 66524816023605) (lf 66524816023605)) (lf 13282196222757368004648) (lf 3506491)) (node (node (lf 1351717) (lf 8265105202209998159902) (lf 1351717) (lf 1351717)) (node (lf 1468229559387742274) (lf 1153049057485979662) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 62129722695761) (lf 3482023))) (node (node (node (lf 10134560903) (lf 819749701120606252) (lf 10134560903) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 8265105211006091182126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804116164807) (lf 9002893903664964468772) (lf 135804116164807) (lf 135804116164807)) (lf 141303956300009)) (node (node (lf 9731956875) (lf 1117009263874179139) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864341) (lf 85221546852364) (lf 64325255864341) (lf 64325255864341)) (node (lf 1925283) (lf 127550328799288) (lf 1925283) (lf 1925283)) (lf 3326231)) (node (node (lf 12282224791) (lf 8265105194513416765456) (lf 12282224791) (lf 12282224791)) (node (lf 1466539) (lf 1130531063107223622) (lf 1466539) (lf 1466539)) (lf 136905372803241) (lf 3211591)) (node (node (lf 6641602578041397330052) (lf 7822284270745919422504) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15637979273) (lf 9002758786880050085908) (lf 15637979273) (lf 15637979273)) (lf 16443662547) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 954870333050617872) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 7896017206044386557996) (lf 127005875364007) (lf 127005875364007)) (node (lf 15973728454) (lf 747680005273993238) (lf 15973728454) (lf 15973728454)) (lf 136905641205973)) (node (node (lf 1122439) (lf 1116988373152940067) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 8855446060660679245876) (lf 1433647) (lf 1433647)) (node (lf 190221820510282) (lf 140748628885542) (lf 190221820510282) (lf 190221820510282)) (lf 141303956250817)) (node (node (lf 79724190736521) (lf 7895918111459421437968) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 1130494776941264932) (lf 31339772698647) (lf 31339772698647)) (lf 16443547845) (lf 3375401)) (node (node (lf 19059081228) (lf 9150359766565317345310) (lf 19059081228) (lf 19059081228)) (node (lf 21475369016) (lf 129751499767816) (lf 21475369016) (lf 21475369016)) (lf 132507057873069) (lf 3391835))) (node (node (node (lf 2483134469) (lf 864777994370547742) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 9150539918246993887276) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430134419) (lf 140747555143702) (lf 14430134419) (lf 14430134419)) (lf 7986798679)) (node (node (lf 11476787339) (lf 1008906378532012067) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 8265096213702441074752) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510338079) (lf 13288210502) (lf 6510338079) (lf 6510338079)) (lf 3318163)) (node (node (lf 5704425491) (lf 6641611572038928285712) (lf 5704425491) (lf 5704425491)) (node (lf 855784546461073558) (lf 1269816) (lf 855784546461073558) (lf 855784546461073558)) (lf 15638257863) (lf 3375413)) (node (node (lf 1581201) (lf 7822239229252087496734) (lf 1581201) (lf 1581201)) (node (lf 1459212463387459588) (lf 90169483231246) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16175194347) (lf 3211625))) (node (node (node (lf 1105927) (lf 864783491727163427) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 8264961095818015064110) (lf 1400875) (lf 1400875)) (node (lf 1098999269653364884) (lf 134151425392676) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2039929)) (node (node (lf 774698310208405636) (lf 1116998271643877440) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308953267) (lf 9150593984532266614870) (lf 16308953267) (lf 16308953267)) (node (lf 106994141370981130044981282) (lf 17181769832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326223)) (node (node (lf 30238650327047) (lf 8264961079325340647440) (lf 30238650327047) (lf 30238650327047)) (node (lf 11511308769138242404392) (lf 16510050422) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 16175145191) (lf 3408193)) (node (node (lf 29140078338053) (lf 9150593953745941037086) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027736550504384708614) (lf 82473304375316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 141303419363561) (lf 3309941))) (node (node (node (lf 11208351879) (lf 954857684640038947) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 9150593962542034059310) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609976533143) (lf 9002902910864219226148) (lf 122609976533143) (lf 122609976533143)) (lf 140754200477940)) (node (node (lf 11745239183) (lf 1080981565829988387) (lf 11745239183) (lf 11745239183)) (node (lf 11363716796102272647188) (lf 10403037198) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1876069) (lf 1099008059235991608) (lf 1876069) (lf 1876069)) (lf 3473693)) (node (node (lf 14429905047) (lf 9150593946049359642640) (lf 14429905047) (lf 14429905047)) (node (lf 2056363) (lf 140754334679156) (lf 2056363) (lf 2056363)) (lf 7449976939) (lf 3342663)) (node (node (lf 8412526040113556504708) (lf 9150449844055423057960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127556637982856) (lf 9932767252) (lf 127556637982856) (lf 127556637982856)) (lf 16309182643) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 1008895936393117712) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 7822239236948668891180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130856783495310) (lf 8707610882799672016918) (lf 130856783495310) (lf 130856783495310)) (lf 1117027414004498644)) (node (node (lf 11342585993) (lf 954862082686615587) (lf 11342585993) (lf 11342585993)) (node (lf 61026049777679) (lf 8265006136212335362102) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810587) (lf 13153894456) (lf 1810587) (lf 1810587)) (lf 141303889002688)) (node (node (lf 79724123619464) (lf 6641584550441164013584) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633258023) (lf 1130537657895387172) (lf 65424633258023) (lf 65424633258023)) (lf 7449944167) (lf 3309867)) (node (node (lf 19059081228) (lf 7822203200455068467230) (lf 19059081228) (lf 19059081228)) (node (lf 17248559295) (lf 17180983304) (lf 17248559295) (lf 17248559295)) (lf 16175177901) (lf 3375457))) (node (node (node (lf 4630814725) (lf 1008895937332641822) (lf 4630814725) (lf 4630814725)) (node (lf 10920940896786378440712) (lf 8855446056262632734764) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7852433491) (lf 9003056025554968707094) (lf 7852433491) (lf 7852433491)) (lf 136905775538391)) (node (node (lf 3020005387) (lf 1116999922186387510) (lf 3020005387) (lf 3020005387)) (node (lf 8781505959233624260750) (lf 8855401031261475225664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101321431) (lf 135253218738246) (lf 15101321431) (lf 15101321431)) (lf 3547567)) (node (node (lf 10182981059645083369476) (lf 8264925050528321617936) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1107989974220062870) (lf 13288824902) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16040911015) (lf 3424567)) (node (node (lf 303139) (lf 7896071241543333707806) (lf 303139) (lf 303139)) (node (lf 1876165) (lf 9529917454) (lf 1876165) (lf 1876165)) (lf 16175194287) (lf 3178861))) (node (node (node (lf 4764803079) (lf 963862690173468712) (lf 4764803079) (lf 4764803079)) (node (lf 3154468875) (lf 7896071250339426730030) (lf 3154468875) (lf 3154468875)) (node (lf 7986667603) (lf 891802890870915108) (lf 7986667603) (lf 7986667603)) (lf 66528440295481)) (node (node (lf 17043571204103) (lf 963886881576763476) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339638579237) (lf 10402988040) (lf 31339638579237) (lf 31339638579237)) (node (lf 1876163) (lf 135255903092846) (lf 1876163) (lf 1876163)) (lf 3178773)) (node (node (lf 10256777031044682629126) (lf 7896071233846752313360) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548467) (lf 107762541953080) (lf 1548467) (lf 1548467)) (lf 15638257833) (lf 3547567)) (node (node (lf 88255274414891845003001860) (lf 7084333443002902364200) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503909063) (lf 738671706507608084) (lf 15503909063) (lf 15503909063)) (lf 132507124990184) (lf 3309943))) (node (node (node (lf 13356032135) (lf 1008900885470511148) (lf 13356032135) (lf 13356032135)) (node (lf 1351139264859242508) (lf 7822284277342989189172) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1108007568553951382) (lf 11140530214) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056435)) (node (node (lf 96217938911367) (lf 1117010363385823299) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460773) (lf 10403086356) (lf 134702859460773) (lf 134702859460773)) (node (lf 7047258149) (lf 9003056051943247773766) (lf 7047258149) (lf 7047258149)) (lf 3408159)) (node (node (lf 100615985488007) (lf 7084306415907579953182) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559213) (lf 1152999579059339272) (lf 12953559213) (lf 12953559213)) (lf 16040960235) (lf 3342667)) (node (node (lf 56628003282983) (lf 8855446054063609479208) (lf 56628003282983) (lf 56628003282983)) (node (lf 15906611397) (lf 1044916484390191124) (lf 15906611397) (lf 15906611397)) (lf 7852679253) (lf 3473791))))) (node (node (node (node (node (lf 286727) (lf 783715955024183312) (lf 286727) (lf 286727)) (node (lf 88859811120682653817520134) (lf 7822203208151649861676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15839297676) (lf 90170020102166) (lf 15839297676) (lf 15839297676)) (lf 66528305913909)) (node (node (lf 1188959098322862084) (lf 810743601377476654) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130303739076749) (lf 7896161325630509187124) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120885333) (lf 134151559610406) (lf 8120885333) (lf 8120885333)) (lf 25502318700)) (node (node (lf 1187857) (lf 6198817656675055681552) (lf 1187857) (lf 1187857)) (node (lf 1098977826827436180) (lf 16845553686) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15906709733) (lf 1153056760509939822) (lf 15906709733) (lf 15906709733)) (lf 3195173)) (node (node (lf 10134659209) (lf 6420241643651337650206) (lf 10134659209) (lf 10134659209)) (node (lf 12953575583) (lf 91268592222216) (lf 12953575583) (lf 12953575583)) (lf 7584194667) (lf 3293521))) (node (node (node (lf 1597579) (lf 756694358199435294) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 7896071249239915102252) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513271053890756624) (lf 127553416003606) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 1117027413064843444)) (node (node (lf 1006739467) (lf 1008905279020490804) (lf 1006739467) (lf 1006739467)) (node (lf 11142328842320922066958) (lf 8855392018564662329398) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1728667) (lf 16375513144) (lf 1728667) (lf 1728667)) (lf 3187075)) (node (node (lf 10134659219) (lf 6715389541134645952528) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968695318) (lf 137999849816102) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 7449927751) (lf 3359023)) (node (node (lf 1288081172555022350) (lf 7084360459103108497438) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 614467) (lf 9395699724) (lf 614467) (lf 614467)) (lf 62129856929839) (lf 3162467))) (node (node (node (lf 10000375941) (lf 1116979577060089886) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 7896017207143898185774) (lf 128104447385737) (lf 128104447385737)) (node (lf 134704470319301) (lf 11006312484) (lf 134704470319301) (lf 134704470319301)) (lf 135805995245751)) (node (node (lf 95117487743115) (lf 963875879145463872) (lf 95117487743115) (lf 95117487743115)) (node (lf 3691405331) (lf 8265105231896812109908) (lf 3691405331) (lf 3691405331)) (node (lf 1843297) (lf 16375513168) (lf 1843297) (lf 1843297)) (lf 3260681)) (node (node (lf 14295408773) (lf 7896017190651223769104) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023607) (lf 16846225512) (lf 66524816023607) (lf 66524816023607)) (lf 66528037642281) (lf 3359035)) (node (node (lf 1368227) (lf 8265096195010743402526) (lf 1368227) (lf 1368227)) (node (lf 15369674949) (lf 17181032462) (lf 15369674949) (lf 15369674949)) (lf 62129856946281) (lf 3309935))) (node (node (node (lf 4764917767) (lf 1116985077504344104) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 8265096203806836424750) (lf 15772000427) (lf 15772000427)) (node (lf 65426781003799) (lf 140748494667812) (lf 65426781003799) (lf 65426781003799)) (lf 8121032761)) (node (node (lf 9961448974183116652550) (lf 1080980471888609364) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64324987412501) (lf 1130538755527983112) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892515) (lf 891820483057057848) (lf 1892515) (lf 1892515)) (lf 3162391)) (node (node (lf 12282159251) (lf 8265096187314162008080) (lf 12282159251) (lf 12282159251)) (node (lf 1564843) (lf 138005219033144) (lf 1564843) (lf 1564843)) (lf 136904835899561) (lf 3293509)) (node (node (lf 125906229469349) (lf 9150395800859894513704) (lf 125906229469349) (lf 125906229469349)) (node (lf 15637995717) (lf 91269397528596) (lf 15637995717) (lf 15637995717)) (lf 7852679219) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864780748316999696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 9150368781461153497132) (lf 100616656707719) (lf 100616656707719)) (node (lf 14966907023) (lf 8707601875600417259542) (lf 14966907023) (lf 14966907023)) (lf 136905641320661)) (node (node (lf 1188972292932182020) (lf 1008901984982138926) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1062952877763674252) (lf 8265105214304626065460) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 189124053745748) (lf 91264834273318) (lf 189124053745748) (lf 189124053745748)) (lf 25636487262)) (node (node (lf 44531361882121) (lf 6715326490739862650896) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 1130531059885998102) (lf 31339772796967) (lf 31339772796967)) (lf 16443613413) (lf 3260711)) (node (node (lf 1302683) (lf 7895981169550786134046) (lf 1302683) (lf 1302683)) (node (lf 864796144030826654) (lf 9127264264) (lf 864796144030826654) (lf 864796144030826654)) (lf 7315693613) (lf 3293529))) (node (node (node (lf 2483101701) (lf 810737553727979550) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 7896161321232462676012) (lf 57727112241161) (lf 57727112241161)) (node (lf 16309199059) (lf 135249997512726) (lf 16309199059) (lf 16309199059)) (lf 66528440148023)) (node (node (lf 5033287691) (lf 864791194952532022) (lf 5033287691) (lf 5033287691)) (node (lf 131404458746023) (lf 8855446061760190873654) (lf 131404458746023) (lf 131404458746023)) (node (lf 1826911) (lf 13153992772) (lf 1826911) (lf 1826911)) (lf 3260675)) (node (node (lf 7748434236364146507923) (lf 8264916043329066860560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 1044926383417786406) (lf 105015642742935) (lf 105015642742935)) (lf 6912794663) (lf 3277107)) (node (node (lf 1302673) (lf 8855247890182446678046) (lf 1302673) (lf 1302673)) (node (lf 1728707) (lf 17181016076) (lf 1728707) (lf 1728707)) (lf 7449960495) (lf 3309923))) (node (node (node (lf 13221666949) (lf 810740302842593320) (lf 13221666949) (lf 13221666949)) (node (lf 1044928033423917192) (lf 7084369475098456277038) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 134704470204565) (lf 127554355527716) (lf 134704470204565) (lf 134704470204565)) (lf 9150697582724241866934)) (node (node (lf 9731940485) (lf 1008913531800387648) (lf 9731940485) (lf 9731940485)) (node (lf 12148170899) (lf 9150593983432754987092) (lf 12148170899) (lf 12148170899)) (node (lf 140752589668572) (lf 130857453863016) (lf 140752589668572) (lf 140752589668572)) (lf 3244301)) (node (node (lf 1237015) (lf 7084369458605781860368) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 16846274670) (lf 66524279119913) (lf 66524279119913)) (lf 13282196226605860044840) (lf 3522875)) (node (node (lf 29140078370853) (lf 8855401012569777553438) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762288046086) (lf 1153055654555844622) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 1657386792662171752) (lf 3195253))) (node (node (node (lf 11208302727) (lf 864785690750451747) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 8855401021365870575662) (lf 1417261) (lf 1417261)) (node (lf 118211661586583) (lf 9076680879959936892964) (lf 118211661586583) (lf 118211661586583)) (lf 141303956283625)) (node (node (lf 87420906365063) (lf 1117009268907638868) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987297813) (lf 1130537656284774412) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990851) (lf 134148203872312) (lf 1990851) (lf 1990851)) (lf 3375389)) (node (node (lf 14429708439) (lf 8855401004873196158992) (lf 14429708439) (lf 14429708439)) (node (lf 1466523) (lf 1130538759688732742) (lf 1466523) (lf 1466523)) (lf 16175145129) (lf 3227975)) (node (node (lf 8412526040113757855906) (lf 7896071247040891846696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15570878660) (lf 9932570644) (lf 15570878660) (lf 15570878660)) (lf 16443662515) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 963849490866135056) (lf 1335429) (lf 1335429)) (node (lf 127005338427527) (lf 8264952087519248678956) (lf 127005338427527) (lf 127005338427527)) (node (lf 14899789966) (lf 7305658333195195957270) (lf 14899789966) (lf 14899789966)) (lf 136905641205941)) (node (node (lf 9731907717) (lf 1116988376039227438) (lf 9731907717) (lf 9731907717)) (node (lf 25841409253391) (lf 9150593965840568942644) (lf 25841409253391) (lf 25841409253391)) (node (lf 1827037) (lf 8560181054193896308774) (lf 1827037) (lf 1827037)) (lf 141303419248833)) (node (node (lf 9731956877) (lf 8264852992934283558928) (lf 9731956877) (lf 9731956877)) (node (lf 65424767508519) (lf 11007123492) (lf 65424767508519) (lf 65424767508519)) (lf 16443547813) (lf 3408169)) (node (node (lf 19059081228) (lf 6641611579735509680158) (lf 19059081228) (lf 19059081228)) (node (lf 21475369016) (lf 130851011411976) (lf 21475369016) (lf 21475369016)) (lf 15906726061) (lf 3490139))) (node (node (node (lf 4630618117) (lf 954852741804097566) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 8265105209906579554348) (lf 57728185999369) (lf 57728185999369)) (node (lf 16309182611) (lf 8560181045397803286550) (lf 16309182611) (lf 16309182611)) (lf 7986798647)) (node (node (lf 765696608578928779) (lf 1008906383028650038) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 1071952929991475342) (lf 8855392024062220468288) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 778327) (lf 127556637229126) (lf 778327) (lf 778327)) (lf 3326211)) (node (node (lf 3556941829) (lf 7084333429808762830864) (lf 3556941829) (lf 3556941829)) (node (lf 1107989974220161190) (lf 2056248) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15638257831) (lf 3424565)) (node (node (lf 1843345) (lf 7896026205547059920926) (lf 1843345) (lf 1843345)) (node (lf 1459221259480481796) (lf 91268994875406) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 132507192090799) (lf 3228009))) (node (node (node (lf 1006706695) (lf 864783498371137576) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 8855256906177794457646) (lf 3154485291) (lf 3154485291)) (node (lf 1098995421161226388) (lf 135250937036836) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8121147509)) (node (node (lf 1171471) (lf 963886874261880867) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 9150666042126304673878) (lf 16308920467) (lf 16308920467)) (node (lf 1892581) (lf 130857722298476) (lf 1892581) (lf 1892581)) (lf 3375377)) (node (node (lf 47830836371463) (lf 8855256889685120040976) (lf 47830836371463) (lf 47830836371463)) (node (lf 417835) (lf 16846340214) (lf 417835) (lf 417835)) (lf 132506789404841) (lf 3473729)) (node (node (lf 55528894341157) (lf 9150666011339979096094) (lf 55528894341157) (lf 55528894341157)) (node (lf 1761479) (lf 9002686729286012026900) (lf 1761479) (lf 1761479)) (lf 141303419347177) (lf 3211639))) (node (node (node (lf 13355835527) (lf 954857689941966892) (lf 13355835527) (lf 13355835527)) (node (lf 1351104630041640972) (lf 9150666020136072118318) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135804116066455) (lf 9003056033251550101540) (lf 135804116066455) (lf 135804116066455)) (lf 136905708437736)) (node (node (lf 96217938911371) (lf 1080981569252753494) (lf 96217938911371) (lf 96217938911371)) (node (lf 99517816152213) (lf 16845488142) (lf 99517816152213) (lf 99517816152213)) (node (lf 7315726437) (lf 1108019656671526968) (lf 7315726437) (lf 7315726437)) (lf 3490077)) (node (node (lf 100615985488019) (lf 6420223629252828135454) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 76974940848136) (lf 2056347) (lf 2056347)) (lf 7315742795) (lf 3162443)) (node (node (lf 1368103) (lf 8265096200508301541416) (lf 1368103) (lf 1368103)) (node (lf 15570878600) (lf 127553281785876) (lf 15570878600) (lf 15570878600)) (lf 9224480056519836713138) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 1008885487811190800) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 8264961094718503436332) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192721) (lf 10066788374) (lf 62128917192721) (lf 62128917192721)) (lf 1117027414004498612)) (node (node (lf 1187977) (lf 954862087988478004) (lf 1187977) (lf 1187977)) (node (lf 1360112928808026126) (lf 8855301946572114755638) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1827027) (lf 13288128568) (lf 1827027) (lf 1827027)) (lf 141303352131776)) (node (node (lf 1204243) (lf 8264898028930557345808) (lf 1204243) (lf 1204243)) (node (lf 65424633258007) (lf 140754334023716) (lf 65424633258007) (lf 65424633258007)) (lf 7986815079) (lf 3326251)) (node (node (lf 1302559) (lf 7895990176750040891422) (lf 1302559) (lf 1302559)) (node (lf 17248559293) (lf 1062924286098341896) (lf 17248559293) (lf 17248559293)) (lf 15906676909) (lf 3408225))) (node (node (node (lf 9463472261) (lf 1008893184392585246) (lf 9463472261) (lf 9463472261)) (node (lf 10920940896786378424328) (lf 9150593961442522431532) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7852433477) (lf 9076843001849941131286) (lf 7852433477) (lf 7852433477)) (lf 136905775538359)) (node (node (lf 1140957189) (lf 954868679756480547) (lf 1140957189) (lf 1140957189)) (node (lf 1466419) (lf 9150548936441364922432) (lf 1466419) (lf 1466419)) (node (lf 1843423) (lf 17181491270) (lf 1843423) (lf 1843423)) (lf 3383707)) (node (node (lf 12147925139) (lf 8855220860888101011472) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558581) (lf 16845946950) (lf 35737953558581) (lf 35737953558581)) (lf 16577781959) (lf 3211577)) (node (node (lf 319523) (lf 8265006123018195828766) (lf 319523) (lf 319523)) (node (lf 1613957) (lf 9530114062) (lf 1613957) (lf 1613957)) (lf 16040943791) (lf 3244397))) (node (node (node (lf 1543626759) (lf 1008898681950502947) (lf 1543626759) (lf 1543626759)) (node (lf 7181033515) (lf 8265006131814288850990) (lf 7181033515) (lf 7181033515)) (node (lf 6376054807) (lf 1044925280483213348) (lf 6376054807) (lf 6376054807)) (lf 8121147449)) (node (node (lf 25839664226311) (lf 1008922871206674499) (lf 25839664226311) (lf 25839664226311)) (node (lf 31339638579221) (lf 16845438984) (lf 31339638579221) (lf 31339638579221)) (node (lf 1876131) (lf 17181818990) (lf 1876131) (lf 1876131)) (lf 3195157)) (node (node (lf 10256777044239291965458) (lf 8265006115321614434320) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1548459) (lf 138001863180344) (lf 1548459) (lf 1548459)) (lf 136905372803301) (lf 3178821)) (node (node (lf 99517413531813) (lf 8264925063722461151272) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430036103) (lf 7231862348601457147924) (lf 14430036103) (lf 14430036103)) (lf 140753663541484) (lf 3342711))) (node (node (node (lf 7305658333200028598407) (lf 1008900880973979692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 7896071253637961613364) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108003719927611542) (lf 107763280150566) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056427)) (node (node (lf 10671480967) (lf 1117010368419266646) (lf 10671480967) (lf 10671480967)) (node (lf 134702322458773) (lf 16845537300) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852630117) (lf 9076843028238220197958) (lf 7852630117) (lf 7852630117)) (lf 3440927)) (node (node (lf 118208171532423) (lf 7895963155152276619294) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058221) (lf 6124994647185017716744) (lf 12685058221) (lf 12685058221)) (lf 15906726059) (lf 3178833)) (node (node (lf 30239724199943) (lf 9150593959243499175976) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832672909) (lf 8560181044298291658772) (lf 14832672909) (lf 14832672909)) (lf 7852679221) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p30246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6f46d54df98c3a0b443104df7837e1c3a6fac1bf062e08b41038dc10a9d1b4e3ec86d28e1f148c03282068dd71c3c185c7c50dd50c1e185835d060d37ce2598df18d1a37be68d81a29bdb13041eb84789adf01f46b74bad82de130c23e4bab838a01240f6462797562ea42e58bac8c43189c26d86208e4b1f343924deb8a4215326f4c2570545379e28c81f4889311242544de5816203526f1c5eb0c3d37862f585150c3d08861c5838d044134061c4833499db13c40144cc5998a34046764d2b89ae136626c85c299db33146764bcb8cce19945e54d018cca3402677cd2b05453316333866119dd330e2f58d4c8ca302c4082464d8c9a138c32845c7998633142e38cc09b6b0d646da87e69bbf071c6eec5410441376e1c28d849bb320043a7c3590eba1d3a6ebc3270ff61cf63f0873c9ae710bc2fb47cf8fca1f3a372c6e51ae537560e48265005136f602e8dbc9ba70c5c1034dd1803e13ca6e7c52f07a30e941e84cf78cc2199c67b47d38f8a1f4a6e6c2cd06f1372e0e3853d09e5372638686c09b8f12fc20b4dc580d6369a6e1c7e50d85370638687b28f0f1e6c3c34dbf9b661dfa6dec3a507a202243b5c76b0fc61b026ddc4f30cfa17c42544db98a6215ca6dbc3590ea636d63fb8746876f0e8c1db43cd874a0f326d9c7e30ed536c624e840483b706f40ed4dad8cfa36b26d7c3a309f60eda6d6c5ed095136ae17484fd007207726d4c4fb0a99369e13180b50209368e0b784c30359367e25683bb0809364e2b585e29b1713246bdc3990f421e8c3ac46ab88860662354c00f0d561aa26bbc4c90d1e1f0e3fa879c88ef11dc3e14d739946197c66946e58cce196c65446b589fa076a002c005021e368a225c6b50dc90016087805d000a32d2223c447089612a268bc4c703751f0e1998d928e8702d415481048e170b541bc46df895a1022358c6190ced00261668336800b00146cf40078e0e1cfa002c1c70e16043c0418057177e0014657800906660cbc1958cc919422d045a183ad00aa06140ba816717ea197c208840f07ce33146608525000e313428c80511b4202d41bc86df0b8a17742a782850f7207d435882db0e860d4a36fcb411686332c1cf869f0d36133433b84a90bda345a004c10f000a32bc02b8bbf0a86071c041808100aa35f410f82b107ce3284662829516822d0c1d687c3198100160878543038e1c2c041808100aa00146be821d0666332465083b1030a2fd432f83f90012362a002c10f00ae2efc0d48b411686071c3858083020e020415482ad1aee0ccc104832b194233241bc83b1030a2fd4220865f07f20024626850d000a0b6c0f7837d0376131c6b94005800a000436f835280131414004800108820ba41dc8d7b06a536963e287428e17043c3858da380b23092385c10f00ba1c2c65a4da18756071402880289b3310b42544bbb85f20bf41bc400785d2001a36fc13d0dbe1cfa003c0070002147433384fd1b311c2e186810f020e016c02b80550e1635f45dd81a9020a008c1eb81828e171c2c6cfc10f00b6320a6cec4ad09511c2e385810f0106015c0408bbf195e36741f38cc09ac3358409e46df8fca1b7a6cec2b1198a2d045a18ca1061a01540e38543043e0a541d685450f87199c28e825300a2103c07d8029025a12a41fe8cc309ee171c2ba854d0b661ecc3f187c29b370dec0dd47d58d6a1f526ccc54d03ba1c1c3da4d978f161c1e3f287069b2717ac327412982520de2385c30d1b251ae635c870a816f064c05b4d95820e06ea6c9c10f00b230946bbc10f0106061402d805d00ae0154004800500022efc65a8c8317ea328420881c70a861104662821f1b2633041218c4d0a0a0ba46bb83b89b27002400084fb0a3a199c2a68d5d077136463dc878d8f8a1e326b4c2ed15191bee6b486fa9b1f07840144d8d8b460ae26c5c24318991afe37d86bf0f3a13226c4c541043d361e0e382209b0b098c15c4d8382060ae26c0c141028e00a26bfc4ad08a535ae6b584c89afb071c2a182209af71d843f2873e9af312ac20246cf8fb21b3a6bbc13d0eca1b8e3e286e28f7f1f643df4d758bd618726b0cd610dbd35ce00480010926358c1da4d718fca1d826b7c543043d35b6378879e8e471fac3914d6b8fd21e7a6b4c7f70fcd1c263b3879b0e11359e1be8d449acb123c6b1c7611ac31f943c54d5f8e6e1f843794d5d8ec21f943da4d17888e10e2300c6010bf6164426a8d170f79356e2be85a09ab31cdc3f087ec9aaf098c15a4d5584c6167c0f1828a9aa7135c3254d518d761fc26a7c0b90b0a35126a6c5390c95052e0a583c908b1352e3fa87e69a931fa46a04d478392072c1bc4d4584c60a3a6a1c35f0569350630286829a7f1d54378c7eb0de134f669683949a77077c1bf82889a730ebc2544d3781a607a41484d35826217e422a4d338b1a1a12698c2cd1a5f098c1bf83789a5b1fa43aa470d8fc61c323d3c8010eb70e5435ec6bd0eb51a9e35387a709a934ae3478d298ffa1cae3e6872a8e4f1fdc3934d27824e00a2692c42d08a91f2e34287cb0fd31fac3f44d23873234860d28d1f8ea634763fb86fa9a371ffc381c7a30e051fd63fb87f49a330dfc1454d178fc61e9a68ac3991a271fd43fb87529a230e64687c0c11a1b1d640cd86bb8d761bda089c0c10336044c685c6f10fd61b62684c4b50345) (ReplayFast.packedGroup 6 0x193c6268c07031601841f683eb013e373c624876d0ee21e342318bdb02ba0e94637464f989a06240c58061040f0fac62540618f5e01846038e2b1881018662087af00c231c4627406180c2312c1f482070c9e313a636c5070ae50e966268c6d0912122c4b287ab0f8a114a0aec52f074a01840df812100761aa406c815c98e31f3432a86670cc23174631853f1c6931be220848e98db373c6df842298d31424299866b0ae5316e3c6877097bf38442308bde98171bc40cc4be589ee17342a44bdf8ee21e34248476180ca389a375c7611ca9081e1038c6918f230347308be3064238c2103c5230dd613ec6ae820717a20c845f246eb981631bc5ef832108ca1baa327c52318b61ecc386818b0a46193c7138c0b1aba2f42635c5cb18a6315c62a8bdd18b1316e2a6854f09f213ec2e58c6d18d631c45eec5eb0cd23942327cc5f0a46316c5ee8e0d1caa357429f875f0caa19843868c631c8e17ac186864e9ccf12ac2014e65828604ba731c4f90cc6153201bc0371b5d140628083b89c5738ac6234e6188ca31e272fc46518ad3976262838b0359396e6d2800e9c9700cc2a8c55101cd390e3b8830b1c4138ae18a87da9c1b316c5ee8c5f0f9a3572701c5330cd638d26fac1c70a7a087c01482d3025d1ebe3d78c468aa31b4c356454f8aa213442a74deb980e118c1e78771061638845ed4c65814e1aa23fbc51108111f363e68c650cb6317a3cdc65d0f351fae0858ba28fc734740d147e189f6152a3edcdcf1c1a384a3ecc67b0bd619e23e6c65f0cce31e23e2c49f082d1ec63f48d328f5f313c1168c408f5b14f410e47ab892e105a3d1c6e3001d1e8669c8e4a82bb019c0ae479b8a4637d23ccc0691c551e5e1d58e028d6b0e946f543b3837a1ad20a5c4ad029507660de81d883bb06f40ee43a387460eca1dac3a3076908160df820487ab0e941ea475d8cd2390a382c75d0e091be63ae86f88eef1e8c3bb47518f461e8238fc7510e3d1abe3a886ae8d6f1d4435b46d58ea21b52365c7510d951cce3cd87328d671e6c359478f8f361e3a3b9c79b0ee51c663e687188db71f3436d47378fc21cda3a6c7eb0e991cbe3f5872e8ef31fdc3bc473b8fee1cea38ec7c50e391e563e287da8e971f643a5471b8fb21c6a3c1c7d90f051d263f187488e5b1f8c39646a58fc61a9226ac7b109a91e4e3d784d48efb1eb426a477b8f56135224ac79909291de63c984948eef1e5c24a474d8f2a12521fdc77d07f51d2e3bc83fa8e931ddc1fd47338ef60fea1acc74d06b11cc63a583588e5f1d241ac42cb8e620b2a396c72d05951c7e39982ca8e3b1cbc16542618e3a098238dc71b04c11abe38f8260801f1abc00746ad8d5a003a352c6a5001d1ace359800e8d6f1adc0074e5989d21682709c0691c2508860e382209bcf07146f34d738cfa35ca6e7c0691b9d368e0c78da29b5708cc6d5474380ea1d0a097c191025d17de33e85f684db0724136421d838e087210dc1c7043507d60e281f483e707140f941ef838a07ba0f8c1c503e108660e382188b0719fc2c142d983960b6221cc3af087107b60e281ec835b063c0d64d8980f236226bec07d1af937061b68367066d0a4e0b28028840f148c0df8dc1040d0a36146835f05251c3e2de85dc8dd701940df8e210dd61c3a714c3a309f638a272bc4c10835395601d8e009ca701141f74d31871234c237bc6f706b21e8c3a647138ea21c4a713c22d1c4d394629c86489c3715f42794d5d807636a46ae8e008ddb18ec70d86ec9b8337042a64d89838e0ccc6c44e2f9c5e0582727c4c5082938061d184fb1c01393669f839287a70e941e94e4b9b5a12a409684389c9313140dd444d825612a2224c44d08910ee61d183b89c8f06fc1034e27837e148c7134e45821202226eec079038e0ccc6ee4e438a1e35d2720c52107a138fe016808a9c7b03ec01443d388c60f4a71dc5211c1111ce6e1808a88db11cc2364d77881e12a23f2c4ad08a9002e00580e68fbf12cc6bb400d8a4a00323ebc38306711ea628084450c191b463f186d08e8f1fdc3a38358801b15d431d87d70fbe1f943a887a90dda135400681609c730484220803b027938de25f84ce9c6b17ac3244e2b88c60e94115852f1c560c547094d6f838e35ba22cc6450675115e22b849908b138960348e249c670df41444e31824211040b0848f1c5f1bb43a887909c5b191423f4e2b9c1a0f4a714c03b088204841dc81610ebe1b9e3f186e69c4f0c5410347d58ee61f5431d4e259c223834047c1bf011d1d863b084410fca1e2c2494e238aea1642710c12102c1387e27284e70051383670687729c3b0ffc254446d88da12a2198c4c109510cb6196833106f1386e3a887de8fbb1f943d484d48fab1e6c3ee421f838e087a3b3c7d50ecd374e0df805b011f14b46e9408d811a00040474e19874600c41dc4e178de21bf26e1cdc30ec138560188e069c2706fc29782069c230e94295846107a5383e6b8876c9c1b1e6c3884e0b89d2170a704c3d11b661eca703c3a30a0210fc1dc47758d961d443ba83d0879f0e941e74481897e06ea23fc47f093e1202702c42d08f9380e2f5851509e5380622083b89bff37ec0b04dfd8062022a6fbc3211bed05761d283d302ba37ee18587709bd714ac23583d28d9337ac02e87bb01160cf63cd86c886770cec1b2833c9b57)) (q (ReplayFast.packedGroup 6 0xeac1d68b39167a14846d440418cce010459c84fb1c0e3a3c6d48f6316a22c8428d851d16aa143c2f581c71c362d32020c191032636847ae8b17005213f40e3854d0a462c8201acf5b168a2cd43338ae9008207140e38b17164200d427e82330a4615343da87b31ae23d7c1db8b3d07d22ce2020cf5b168a2cd402086670322064c01483ab075a2ce459e84fb0316062457e8b0508c63592020c0450086010459c8b1715fa08cc72843f587560eb41fa4f658792114a7b1c51f0cb615327b0c4fb09fa2ce40288b169ebb01440278b171b562bf2676c191032613bc6764f5b832212740c98f5d1eb600a41d584049eb73d540e2836106e60a2427685071eb616827afc1c7164201a429781c5162e06440c7870d1b66018c1ea8b0508b6060c1868b35044a384a70fc1910326387a7aec3bf1b613d6e2eb8b589eb308c459a408580ba02127abc53704393d5624e84089ea706440c981f1038a13740144f518a8601f47424f4f841209427a6c14903193d2e2b6818d009a094a7a4c5930b3213ca7a3c3af075a11ea7a2c4c30c8a060423e4f438cfe12a27a0c1c9038e0aca0bfc3bf07f105e60bc817f00513cfe1dd84029e7b12cc3a64f3b84d20ae279cc3ab08053cde1048d0104a20db42ea82b49adb3cac6b684c89e6b15541ee83ee9e671fd468e8f07034a168c06b841c9e63130420e4f2f885a13041eb8ded08f63cb6314814f1be53cae060819a9e53082415b4f27841e0cea792c5ad19ad3bde04e8ef69e47145c0fa42bb841e092215bc2bb06ce0ada790c4c102d211f278fc5bd05713c763108ce29b83370415a4f1b872a3c66689868c9e2f168c0fb838505693c56393829e9e27150410d4f11886a04ba787c49908f93c3603a82189e1735bc20c4f098b5a3c1e25d868e9e0b0b743a34ec782623b1a705c4e31c153c0e31682c11bb21a32780c12b1dff17c421c4d8d81ae36320f7c51303dd35666ac82f09dfb16b43454efb89663a72193c60b064d3be610580289def15b41294ef581da02da779c2131a013bc635987928b2b166c2ca84f29d9f12dc7674eef8bf21a0a776c7f31d513bae30586829dd3077c16783009dcf12e43158e9b1d513b860668ee09dcb0d2c1ca4ee38b5a1a3a770c0c700513b7e16683049dbb18a40a7833a9db712ec74e4ed9872a34b43424eb182921152193ceb10d05069e25c81590c5e069c19386ff8e7a1bfa76bc53d04353b563fa868e9da710c40974ed1844e3212767c62b0d193b362c286849d97077c1814ec9885a11ea763c5f906093b160fc83249d870d941824ec180ea00a275fc09304a53af61f1817308fd3aee2ce80d1051d1cc616081f90e623ae639582a09d4718e41608ea28fdb1a3468d81a48e73182c09d82f30e721cdc35d87ed033a1a1c75bc0b91d6b16141474eb38d5e1352758cd5905e53abe6a487f89d5b0db41454eab86ce0a2a754c6030d053a9e6a586829d4b1ddc3ff4ea39bb21a42750c38505713a7e31c868c9d3b18b43464e9b9a961a3274cc53704353a5e0a78c178c520ce25c4c20905652e0628681ee96ff305c5c0806900ce2dfa5c0cc17171201945c04c1780b2016c02e8c168ed7016c297808b0ed60f526b2c441007635941dc4e958a1a3a4e02181f09d23077417580069b8714246e14d2780e6349a327c0750c9d0016002808a9c031cac3984dc38a621754337857288e711cc7034501805a38fc6e18e00888b11142804bbb802602d45dd81f287a701d41e94e8f8a46199c6d44e8d809207c2745c7530731076617481d89d1300440f94e87848607ca2f7c3790bde0b62742c51900a2390a741c755072d3a060158dbc9c8b00ac02b8e44800b00140464e478486391a281c7830d890776175850303b939fe28283b69cfb149c015810f1b7939ee0a483049b930b3419c4007800e0d4a102c52900b6043414e80891b92081273cc0791c8d39de2a1821c9ceb1a9436680c49c1f0f4470783b69ce7145c0f94e71859a0e2419c4e6f892e11f2736c37f1a8939ae06884069cd305a40974e618a1a07c2198c42d0661394601e85051ca20ba43b486b903b9394622083b89c8f14dc2868e43843e08740f98d3103e138e628c81f29c630d9c1474e2b8a3207c2714c04303d9389e4b88975090a25aa6fac59d0bb937ae20287ad892e1052327c2b10a7a361a1e9c2b10f59081e21b85f3025d018e03383d280c32ed4030864f048a01bc29b821f061a062c0c4820700c637aa3b7c38307411b4e39287308c9f193c0318c4d07960fbc36987eb189e0e9429083d11b661ecc5f2840118a11b4e369864f00c601843b7853d00de028c0c58189043e2f8c606830d08c6390c1e7476f9c4e193a369c64f07960fbc713864f00c214f4031852107a21dbc369804507560f2c03780a30316062410e829501ce02943e28df49c4f0f2c20c4e118b96314a706c2cd060131e62a0821c98e30b546b9464f8c9e312a635c7f90d1d193e03080a31ade150c18683e90c9e313a371c26b09e5193e327818b189a06243714765893e106a371cc49188e301c5ed84fb00be395471487651ae2119472f86e30f6a316471c82ed18aa31ac5ee85490a3a314a327c6670cc2193a637c4a3082d1f3626281ac8b031604059826c8c9f19543e68e3518c50e963338c4680c301845da415d8cda3162030cc410312) (ReplayFast.packedGroup 6 0x3e1e3788f2a9f0b079c1294f838c5219da7c0c5b70bb53dfe1668f7d82da0ce27bdc3bb08ad3de66998d511e553dde2798f61042a0cda7bac36d05213dc609881989ec318fc32184f29ebf16d42dc84f29eb7028c7acc1df04a53c861bf81eb1d97098c14545bb87ae11fa2dbc5b70b7613ca5ddc19317752d761c28b5c8a0b09042824e79848639e2763c4351e410aee04982ba9d1f08b47474ec186fe3b2a0ecc03903b11cb60e1872c8597070c165471f83861c7a38ec1c30e3909860e082608d5f0704357471b83821c6a3a5c3a70e950fee1d383fa8e670e9c3994749874e1d22758c4bb0d193ab625f841a9d3f12fc5b04e9589561022102c5390409111601d84449d0f143474346b580ce1ad267bc65b19ed35962628d649d0b0eb47ba4e2b80a238aa740c2471d29379e0288de69cbb34743fa84bb0d1a068c314814f08f939463f98e458d7a0e62707c6f10fd2066476386828fc717e4334868306721f9c0a787e29c1308246804df7896e3a7a6e8c63f0c863d226ccc4bb1a3a1fd40d18d6b86321a326b2c38d020606b23fbc7f70809350e279867d05a234ba5c4c2cf165d2d960c08e5c96c312ac267476b814e00cc3b54b5d9a860e825acc7c30d192d361c48b889693125c24f8b458c323ac25a0c16d07160cd259cc36d06ba077c1454b2f856a0ae40588ec096570dfc7568302964b0d9c1ad8b138b3a0a3a584c19b16031be43f9868495fb01d46ef4af195e2106a35fc6bf03492bd62ce840895e3194403b841495db0c3c14f4ae987fa12a2243c50f00810ee601884fb0a42022c36486c30d8235c46d983b9090e35923f0c30d062a0c645db8bc50eeb150410f4769895a3662384c4ad0661141603785411d090ede3088304811306440c98088807b150c20a4037806e2b745848f5f1692025401a8401007a064c14380d4807b2c5c59c803d076d076e01e850503b5140603b8f5a87a300846e843b389461da42e14037806e2d2428083d1169a0ecc3f0803487672d2438483b30a02128c2008b39076e045c20b43b795ca2d240c980d504de0a1c58b8505076d0f465a4870916820ecc2808b3d00ba2b940c985271cfa36f41e88ae9020e1db420080d51ae22ce41438e7f162d1c26015877515d10ede1db870903b51f862988b59094608143b4c101082d14061ed85008d7317442e14501875a0ecc7ba8b2100b62b945a48191032600d401487750802071459c8b1701161b0c6b88e7e8767004401a804715fa012458b804b16722b947288b34849b034c2d04037806e2d12044c1c5009200a201bcb41006e1ae459580890096011c5728b3915fa093457a80570a0109365728b4908222d3428e85cb0fc22bb43da408996561ae41d6803715ca2d247ba83b301122c940c8819300aa016c01481c51625022601b8b2b07661ae41d68f7501022b940e6824d1602022402b8af087672d240c9810701aa0ecc384876895e32bc40444b0196022d22578c1910326015402d802915e2045c4014b2b806e1dd45a446b98d7200da594ce091cc51ae65728b49167a017435c8775164b0224580c6c315db35c43b4c4011b5e2ce21d9cae5169209bc14383b3162d1ae602e8b490eea041c5728b4903262bb406a840104de0a1c59c8daf162e1da435c83b295db012c59c8f610a42383a3bac03108022ce201bc037167a00d402a806d15ca2d142908e810a421dd47b88aec840b15f42e985c2806f0da401a807706e601f4159807b003e2b945a48b2115ea2d145748b051682148c01582051c8a2d3436186c1067a15f429d8d710e1a1eec01b8df716722d543cb8b5109f2152c2e285c295f735ac3424ae589fa2d2256dcb45046e2cd227ec4fd0446128c56d88b1006a2b74570807d00ea105a570cb2104562cd2458c04911612b6e27e8add1eb22c5a46cc5a30839002e00581608f5323645728adb045a2b823b3c7670f51236646c8b65045e2c9246cc23704562cba458c513050e07c227ec189031613f47af84a3094e2c041f683eb08f622c459e8b05094e12742298193032201bc0e3802908c6237457e8441167122c625184a708f60da41b78335160a236418a8b3d08c602540c88193116222cc01448d9894e1274229819103262bec59588d916512c2608d809100692c065808b090322128c24e84a703260fb41f5845316ba11ec5b088d98882118c46e88d9012a00a227ec4fd1ebf004401f803489fb2d1427e8b21045a2cd227ec1910326071c0378f5f00520eb41f7444f889e13f27bac1910326071c03e80289ee712740c980d50096100a7b8c23701193dbe05c84089edb12ec0d24f53809a3d4a73bc07d1ced3dae39287568f4702443d14f69872206ea3d1c0f102391dae3d1813c80e3118c3b5406d806a0dcc2518369094e2ba47b48af502122b74036806f00e22c141598b3d08f6118c5908b0506d20dbc0c78b35066a0c544db80e114a53da6035807700ea01cc56e8b3d16422c143cc8b349ecf0eb420a4f6382ea191419c4f5f8322064c1d5804500513d762de82b49eb70dcc1b48193031e041420882b49eab03d408e4e1b848615ca3f6c4bb0fd9381e0ba818c9033206424288149b53104408e4005805600126b2c05d07a913f617f814c808315f46e540359eaa2ba47ad8b45166a199c01a8add005608dc00286c3067a35c438387bb0082))) (q (q (ReplayFast.packedGroup 6 0x41ee25c8d22a0f329d44ea901b15a940e681c89dea0ef18a4192507583ca0c02839c1e5060d169e53381f915490a8e12f85a7054541c61f38406a0df08245a0506d8b3a0a2a835c19b0f8316743e0474b8e961dea834c9df01c22602833c6290ce941967638028a08b264478385a32089418e8318990a00b041c80250639ef2274a830c5710cf5417e7bc8aae9e9f06247a75045943e26446fb8f6d146e40de06b8e5690c7218c50f43df87be11fa5c4c36506da2e22054d03701524114166839907121d4c3aa8d1d0fea1bc4800904309763a5e7588e970345417626285bd20a5416e24c840aa08b40dc054810703760e643aa86f10ea61fd481f8df71fe2411282cc56d0bb540f60a482cf2079415e06b841aa0ab1d541cc50538206106a827c1cb1f8940de1cc87551e2a02a2805c9eb1b3226026c6cf071b1a3db27f8c16f1ac93fbe3f48ecc9fcf02e45844fdd9aa2066a78ac7e90de2066c34280b90b0a39b2054c0a91eb63c547e0cfe714e53c5605483990eaa1fa437887530fea1a7c7ad8feb0b5a3c54345903f1dde18a433a904e9eb70e643aa8fef07321d543f486f106fe0db40cd8eb70d0902a60548f5b1f813f260fb829f01ae1f327e0c3990eaa1bc48208f1587321d4c68e86af0eaa1bc482183990ea61fd4166838b168205b40fb81c7067218a42a0868d0d1612bc25b85a3035a035c03a8f15043a28dc3238fc89eb73fc40544c358cfe099c1bc4b8b86fe07ac30b8302863734743938fc10e8d02a605483990eaa1bc418d904090c728fc76d8990863702a41cc87550de21d4c68e831b0eaf410c357c4bb1f510c6e05483990eaa1bc481f87530fea37dc3f4831b01ae066409884c51e56066c3428a37017216140b78417080e0fa40c6431b8d5e02a42e2831b07321d543f48eef0ea61fd42b686850b0a19dc314868b0c03168c2ee431b87321d54378903f0ea61cec393869d20160d1c300862d179240cc0d48747053e0c6c61a46af81520e643aa86f1207e1fa477786af1ee2035c18381cd0eae368c1b2835b06091abe1cc87550de240fc79589db068a3f747868bbc852f1f9c3f98d990eb502a66ca829701511a060b5829281531714054429787321d543788f7107321d543f486f10d5e035c1bf86811dde0c141b284c50f9a40dc0cd841b03120a5c08581091dae2e2a3abc3990eae1c643aa86f10ea61fd46fb89fb03360d140fc810904711abe2e2886301530e641bf826f0eaa40dc37887e903361a0c34280a909fe1aba431c3990eaa1bc47b888628d030dfc0ef868090c70e643aa87e90ea61fd41bf8f5b20a615ac777901f060a19dc0e582cf0c521a2c34685a3095e218c7f6841aa0a71a748038caaa0a3163412b8278a09f1a8c805834719553fce7f98a72a09b400c0cc460187321d4c3aa87270de21fa415282a3207e06fc100825704be21fc34186010d09412e1bf8379060207a46ea4ec58c2e157c33d486391763b14431504983d6185c1834fc987321d4c3aa87270de21fa4707829f03321a0c342835f026217e42c28583060e079c7e450478b0a1a1a822cf2b146d410e7958990a0833cac505503f9e56287a81ec1651da53fb607f8fec8d030c041838681167140ee0ac84b91a3f0e4c68f81a29d8b1cec39381f9068a3b1281cc981203627ea3e0c0b90dbd1abe2bc86af0f82164281bc7550ea6383c81ac2bf0e8d40ce1ab8299064940c65148f79158138f60808e3ca05f06441678d2ea05b3b04815c301205317e40989027a0320662812c29f06ae0ca2811c41107dd408652f8fa313e13f5607e8fd4a03f07a40a28306a03b2ef47868c7ca03703847ca50199aa21a0a80bc7250de91a062c28680a02b16742ec5007a02a401c4ff501586a20d145584ec59d8a0d5c14f4fc99f9213cc12b88929fe30b347f85013873240467078754a01f383c37e500d80f2087278ac39904ae3c543a9500b9a2228fa804c61d0609401e1a389eaa00b40040dd50039a7e0e62800c16d1ac93ffe68f83989ffb0c1c71584569ff7160c2794ff9829e06327fbc16f03753fd61bf836d05ee0a227f9c0e113a53fc61cc87551fdf0dfc7074fdd94163f7450f4fed81f200a27f5cf2b14793fa62b88e609fcf3de45054f979f2e0db47074f979f2e0a3a7f2ceef0ced3f8e1668e0e9fc309541bc4fdf8f3232fa7eec1f9068a31f27edcad91ef228fa7dbca1f146e3edc4c84fd986da0d7c1b986e29faf0db41af83029fab03dc01444dd89be13741b6835f04d20c14181804d1fa704fc0144fd1830a0c127e7c2d10bed1d9e3b384449f9b0c0c1828fcb809a07c27e4c87d110213ca7e3ce510d093f1616780289f870dfc6978d4705a213ca7e0c29f063606827decfbd0ddd3efe2c28b0196023caa7decd1d03493eee05c86f103353ee615a8fad05713ede0ac81a29f6b12747b984089f67012c1fc46e39a8e1b8c1bc4fb1809239827d7c0491bc93eb603a821e8d0317e43404fab85a20de27d4c0e103493dd653a80e113a90c267ba83089f4f0de46a3826709e53e960f5828c8be317c42794fa383f2322a7d0c06f04313e7e05a826c9f3b07a41464f3f895a3cfa7cdc0d300513e6634181310bf2115a7cbc0b903353e5625c81a49f270e2c1bc4f9184ce160a7adc56f1eb53e3e1668b409f1b056425c81a29f170eec7c4c14908ad) (ReplayFast.packedGroup 6 0x43a41bf83a108d20b3470f83390c5244241bf83a121d211a41668e1f0672150410e8075004239dc0e38add11b22dcc2b985d508312dce1bf8b7291b318a41668e0f0ff22f2c26088d90d152f2e8058e3517953f465bc911717792f2e182813102922f2c0708eed138d2f2e5e58bbc9e6318a483487ed13012b76166837f16d219143368c351fa22b6e56d8adc9c3f0b34874837f00f206140ba8167043a0c047e884e50a6e07a46ea8e1f178a0de266ec6fd03452f1656f862f966e08dc5a344699cee07dc10d8ed71e260864786853700f211a485990f688d311a45d8911901c23dd44dc8f31069227343178ca8976327ac8348bb1203a0c645e244698d2a43c488c80e11fe63cc42d385ad139a1fd46158cdd08d21a3a874cfa100de0b3487450df80ea437a88ecb7916ee042c5c8511b8c3a0c0a88ccb79203a445e11b8bc08107020c887c1df21ab028c12450798bd61424279504b83be0dfc8168b3986da2ce469d8b218b0a3f9a041c083059a0cdc3148b2103622684166837f220d2c865908082a0732e1c5db810917492eee81c8b36964306c408382cd066a062419b837f074205c40c2817502ce0c041828bdd1fa22c8459b8c7d194a0a7486a4b2183d6041c81c8bbb20f22c845db904b01c2210283cc22b16f20a745cb4bbb9776041281ccb2304562b7a805d00f20f13f46807903890770b341bf86691fa1020e41d81b1010629544d084bb0b4e34743fa8d9903463ac41908c7c8b4f0dfc37787e70332066c7778685026202e40d3c3050b0a0db4147408383620dfc1d081a7010627ac4dc80e1222a0dfc1d08767156226e44f58073201631f42d3818ca0172ac432cc0e10d5e1fb437e86592231020e16d8083221e402c0fc8c7d176e0d2403990f3a22e2752805c98113fe43cc5de8bb7062a402a88cc7e90d0543ce4c0807321e631f460f83210fd943ce879911798260c643f650f3862e1fb20d3c1b106fe041c0d389eb1372038487990f9222b2edc5bc822b177943e66d38651051d43ce07085850d0a1f9c3f88d1d0d7606843f0c199029e43923b3c69521e5069e0d8837f07420b6c0838083221e069c0fc8b87176e19445d2810f1905069e887837f020e26044ff8767166a2cdc5de8da70ca20de414482bf05f2069c65389fb0c061c244fb476793021d9c3f0900b83421bf43f48c818cca1a0a3b3c37f020e369c328828f0b0a1a1480587e68107195434a90f121f22e1c63e8083046e3214336866f1912321c18c8bdf0bca304c640818507ce2f9c3b38c7e9077025441d4d61977a2ec418a8bb6907706240d8837f074220ec1bf8d6121ee444e26083d7082d35864d0810701ae3714328828f0b0a1a143f38d1d034a12e453690dd07ae0816102847e9077062c0c481b106fe0e846b0883aa22327fc87dc62d0fd920ee16d883b21f6443e83480e11eea26e40fc834918f943ee5de8bb121f61f8432f8ab0a1f72ef45d887e10fda26e241dc69521e243cc87c8c7d176e304c5f380df01c23fcc18c8121107e20ec2d68c890d1619a43fc8c870de243ec0cd4d61820e06c4082837f1b8a194414481eb051e062c0c483a105b63584886c59d0d3143761eb8d069ac3195434a90f121f2304c5f38ba5164604840198bbb190e110c6b084929a0f130420a4b7383d614241814b69859a437258fcb6916e608cc58f4bcd8a8201d410e4b7d96fa3cc487b4b7d96fa43cc7f980e11e6216b44e686391a0d2df65be8bcd046e2f22885c5a3083144264d091078976436a882c1310601440e299864a8b4f04c40a485a71ddb066437c8eeca2031c240c150ffa1e6295287ec4390951342e0cd8d0b022143ee221876aa1f307e487950f794aa29b44d090f5897237dc0ac8deea1e72abc86289b8a1e3277c4fe90c5130143be26d8572a1db1c2453350eb85ee0de2874c21d0a82062419c50e78bf219da872c1310319438e0c7818903161f347f682cf025e12941bc50e181723f7264acac30d3a0d2464a50df80f21f3286ecb8b1ec1436e3468e0f0ff1436608182b29f3734c481781931f3601b286bc0e10fd9435659a90d51779412e1bf8379209605146ea50d586f201cc6d3424d83d20a2c1268288a1a7098c1598d5701ae168c861d0c31ed9434606b8f1ea19f322c7868bc6a19b085415a50cb80de31e2864c2b9056614f4037821e8dff062c18043298dfe0ca20cbc6f1032d377e129824b00de377a863c391015143162d686af2187346c78350c1986a13cc7b08211066d42fe25b8ee2a17b098c6c14f218b363c826c1c38d1b0542ee3228181067142e60e68238a1633b5c85850b784be16bc15050b58f8a11ea859cf131afa086403c847ea16335f47868418a1330b345c58d310cfa4262857c9cd0e12271a84fc131213d42b62568d24a15726443578a0aa1531d4c1cd50a794ea1abc4ea50a581ae3db260bc16d0716305a6c1c5bd1b05428e3168f131951415e2d190569817302c3aa50a1830a359284fc0b90329427670b86aea06740cc345509b8b4637d284cc2cd1a620e2433f8f76a11f423c2ed4f818b0a3e0284bc6191ff9425630c8149060d424e29c8652a12318a4847c5a30d2142362b583f6a117185c0f38306a113167414650878c2219da842c3d907e13ede51b84b91f6d420e1358582a1030f5c20a507f87ae0fc283ec0e10635)) (q (ReplayFast.packedGroup 6 0x3582150c9a12082385c7b641d3810641a417c907921be038406f81d1837a07e44c8883f2086095c0e881d30dde1d1c39382c7059242dc15086b70b62135217cc08314aa268482084bb0dde34743fa81a31db6056453a8a6d0c2e18447af8e5684db06c481c81070a2e020c0f8801300220414021804920960be41bd849d00da0e8434c84e50cd20cdc10e84e104da2bdc1bc8bc520d1127681c81070a2e020c0f880130022041417f80430092412c17c8e2b039a0dec882907922121ea410e84e309c218741368af306f2129c24e845295e7129424d84528f53020c805833702ea17ac3248e0309c209b479887a915e62be41bc4af38f522dec579837895ef01b457b8378a2130dec883c69507412dee116822b16f54416203858521dd40e608380830a2e07c402180490026004481c50ef94164104874c0c121c71bd4392827ca1bf40fc84e89b8a1b33474357431b86361bba83cc0e120862644836c6f50182095c3928276a097041c1c18387207308640828ffaa05b27ac4c0906922213fee81c8ffb13be282c0608ba704562dda7fdd0391ff607e44ed906901822e827fdc9eb1372038488a4ed19ff606ea64acc95189e3b445c94c95992a08bc11a8c40857b2f9c2218c86842f02dc2e08029042e0af2810c1cd22093fee0c28b789f9f01ac03782b29f3705c47794f8f82122e3a755ceab074137c65ce8c8b044e316264acb8304522e1a5cdc53d0b852df629b85729627086c76b8fa10a6e2e5c6528237199d1dd6314814f1be106ae29990ef0c95020e04181ab070a0e346ca46ff88fe01bc3ba424d8b463c1a0d5c08306ca0dfc0d581df205906ae863824d13e22c4c73b80830dfe0e2c0d58a9d04363c4c7d0853708fe2aec31c8ca9173608dc6694b698c561fb2589c24d218e020c37f838b153a06ac1b2910f14be27c40fc8c7d1826325418c8c8916261a7c8104b1393e207e463e8b69179608dc5894b6986fe062c5b4866906091bfe1268d9489d7154c33c424d81060e0c1b3836506fe093427581df1a760a2c1808d7d0802062c1f844eb89d6020c1c1824d1afa0e1c878821b1dae3c4c7868fa10a6e0e745be44eb81060d9c1bf84eb03be41b2275c0830706093410d8ed70a6e0e7480a424d81060d941bf84eb049a020c1c3838306ce0dfc37f8a551e4326e478ac6af0dfa1bc441d4def8b3a177a6a1c4330c7a18447e74cdd8b2a3fea5b9c71b0d592da663e837f0312062c6098305063232243358b1f8b3a178a589c56b190920ee0cd80b916251bfe041838706ca0dfc37f8083073a322c041838706ca0dfc0fc89a10976436c707832119b91bfe4ef8981201e1aba126c08306ca09341bf84eb83be1bfc12444e58cde1a62126c083070e0e0c87890ff073a32ac645822b062a2e740c48c308107093486384eb137e12ec041826309ca0ae42d18def1e0d13964df80d709ca0692275c24d218e350c46588cf0106063c27582cd042608541048f9b21322da44f8869d03d62dcc58f44eb849a431c54e808304c620ec15c85a309d62b0c316868b1bdf3c543fc44eb8106098c12690c7107613ac15c4d43a18e09340418f8f21a626fa5c5c4bb0b4f37bc78344eb9196233c0c78d650b7e17040c290491a850936825824c88d32ac43158aaa849b169c0418469042a084c0d881c7049a3c842de8ddb01ae2da4275884096d33e6c33e867f09e50936126837f15c31a641d044698b4e020c12681b106fe0e8413186990b7a376c7dc80d70a8211a4275cf6d09cb3c5437e4469930226e44ea83490c5a32a21d9c4690d0509361bf8083074206c42d381c7049a084c10a83b30cfe13ac7cd43b3859a2e2c1bf83b306720614182861109e6210425d87e287670b341bf862916d2441c420424d81060dfc1d086950b4e098c6b7824d057214f410f826315c200842df83d10cfa0ecc7e1424d8b4e020c1bf83a10d2a06c41318fad049a13927bec18d05fe19da272cfad0a6e150427280d7038e38f4167813f205e3b1c252812f03122f144c089eb13f618e43f6483b8206020a126c4e109ae0dfc12645a7a21e0dfc04183a11f1e355c2d3883a95c30dfc0f5859f051520ee2de86988b4f0dfc1d0883b21be169a41dc2cd066e20ec80545a79aae168c83c85a70fea3c1c42089b90d162eec3148f7d0b7e170486c8ae1030a41247e150df8312402c86ccd570b46098c15985a70fea3c1c4dc8df70d162734314841108fd41e68698980a0170b3419a4f8f8106098c86c4f7d971e2e1c18b8b9a9c3f2e740358bc6979707e45c34b39a032066a56ec7f30d0d11a63f387f51bed020e863810701062b745e58469042206ec1bf82cd031e30d476081df218e232c4678b3902da094c83c833888d3020c08381bb218e020c56e8bcb03be2ce42344bcb820e43a45e581bb21be0b3410e85411ef92f2e52f89f104360864786853700f23f4407087cd137d2b76863808315ba2a740838f8f03752b768878adc9673077c1bf818b16720c0256ec083020e06ec863808313e2297c0fc8add19152de67f687cc95bb431c4f881f918fa0d2456185a70fea2de4609831106321d1c644825515b92de60b78df715752b7686389f118fa232c467837f0cda19a4642901f046e438c5c34083a096020a234c2530a6e437c6c34083810606c423448d996f22e840878bbe88d3) (ReplayFast.packedGroup 6 0x55604180db02aa21ec888838506f60e848318699059a0dec25d87e3222921ee06d838506f60e8404181550d2a28fc0d882cd13222be474b8af3060905560d881548d5b040c6b2821f00f20aca0aad0d701b60e141bd83a10d32020c06d838521ae418c43e888102aa4114356836d059e406471e82b30572082c2d18029221202e405b46ad86f612ec707830521b61bf40c286290b763eda0aac08301b60e141bd90d720c612ec50f887b10fe0a548229115057e0db488b85a322123c1c05f80bb0ff21ffc37887e90e5e1c0c0cc86850af21c6c0d1812102aa1ab288bc2b51f72150429b8676a22b0c1418190db1f9a06140c586290a1a3df2822c0831dde1f9c68e87f52089435e0d8808301b60e141bd83a10d2a28fc50f862d1322435c25d85bd01ae436c1b682b8a0df0b348375111870a0dec1d08699070a0b3410483371c120dec1d086690cda0c140c382509e6f0dec06d83851e6e0e82887c2b71e76084c0144f378d2a0b3406d838506f607442fc8305030a062c0a48f37221d0c7e25d8eb1063e068a482c37b070a3d0415c82b71e760db41828131028a04fc0a4910f041600a44828eed11c1443e4fb860313fd44260cd91058f523c1a7d5c67d1f5543ce0238049060d41d61b6826901aa011c83a50d7947e43ec50f421f843e0ae25d4cde501aa006c1348f3b043f0acc29e821e91b3030451f4109a23a2364084810d1751431e68e872703420a7c0a790bb83ee0cd285bc30520f236b430e507d871642ea746d0791d1a0c0274bc4bb1a3a1fd474b50798602145c182471f8e3e135217cc41b0b6a0be27c9c2cd1f25074e0e98a0aa0e71c0c1ac505f84e61cba825c3030a263f326c3c24b04a601bc6c34fe18c5a435a37bcfe10ded40e63fa8eb0a02f405c13d503383ee0cda80cc14520e5036e86380da8403161436f41ff840207fc778500f8fea1cec81987469ff70304768c25704ed232e201826d809637920d6c4c30359036e06d808304da297c5148f2b0182095c37786f50e4a09dc0e68307028a04fc81a830306b6232c46781071da135863848a3095f304c40a48eed146109b6041826d1f8206c457c4bcb8ad619ea136c37b1ac22f2c0d880db04da095c57682bf1fa3095c7b8c7471e631bbc7954aed81821bde1818305039a1bdc7b8426d810609b41668aec9ac30dec06d808320821bbc37c87f50fe62f2c53a8ea914ce052418282cd14aa3b6c0d889a097971a54041837b01b62f2c1b283a097970c0c18281450cf615b473040db81b62f2a68dc651002237925e6cd2d0d052f2e2fc8083015207445144bb9895a100a5dbc6170c223d7a5d9c4c508352ec6261818103591f5e16687d681b706c406d47a98d761ffa06dc5f90106036c57c87a896f717e40e84af981060a860e982c720c5074e4c890c51479036e1bd85f901b60b3413681d1a0323caa06dc0db03a20dec2fc808321be0a841d0869515da074c12b907d15e71f9c7774aeda156346c43142a181060a8486f837b020e0d941368af915e60c040a28de504ae2dec18d9043174e1bbc3938aed0e8d2dee12b86af0e021cac14f818b03ee0922579c083039a0e745798caa95f3020c150839d178d2bde2b685e2893b12743574af384ae1274357831b20861bde80b8276893b1bf4380872f0e562bb2136c083201e42aa0e8c5f90106037a06dc1b104da12740e880da8db3417c50f42c983f20d2480e41d186f60b341c186f7030a0c0206dc0830bf2036c3d486d9093a035c136837b1e1a437c0fc82c903a2407462083a10cde2b761198c848f53282c53990410b1a139637c8adc893b020c06d826d06f617e406f86d9093a0e841c180830bf2037c36c826d0592437a24ec4e520c603845de8bb504662f02164c37b06ca0e7418081490592086c78984e309ae14dc24e40db8362036a3abc0c11a15037e80c904081b709b41bd80db059a0e0c18080df030a1bde166900b179a0ce236cc9db13020b1e84e8f2a81bf17e416380db0706037c36c826d06f60b34180818b11b11b6604185f9054303840e9d0192085037e04189a1208212ec37786f91a3a1fcc0d18687029e161480584091cee1eaa06dc26d0106036c06b82a121be074c78680df03a11b5e28785090bb107460fc81d118fa06241a490f281bf0dec06f9106863703044c840db8106036c15090df03a60c6c10d85371f423f4224ec6790c390c6e0fc8bb681bf09b4041837b06ca0c0406f80d71e1a0a8486f81d30593062c0e841d393b6260412b831b1e5507460fc8bcb188208c463e40df84da0dec1b28301058e020c06d80df03ee086c10c85371e2601e47d091191761037e0c58ffa81b7020c83481d320f2437c07080df01b607420e9c88f1126268406c81d2858f06c4083808304da0dec16382c9059a0c040a280d5003606148058c7906710be620d85b909e63d2428a840285930dec13682c9058e041c04180b90542437c17c81110dae004c008810509391b5e05c80830542437c17c8111020e379406a801b093b086424e9109205912760fc8bb904622eca17cc6d90de21b5c68e87568593041c04180d70592035400c8017028a0c0415f82f901c2264482182570ded0b2606b8025004e02940e942c7820e020c136837b06ca0e0c18081451bca035400d8025004e029410c81d30542020c1c190df030a)))) (q (q (q (ReplayFast.packedGroup 6 0x66c3428d618172358241dc1b121e21a5481646d98276066200dc0830db244d400d883b14f62a741cd87550de21fa481f819b1dd61a1413180b9154a35862c291589a1f1bc43f490ec864f04ec193483b8db2041c0dd801b22a620ea431ca291fe62b0a41dc083226a20ec1608d0f04aa1cbc3a3875510c5343e08391510375218e7988397145120ee0418a81142e343c1c94739898605bc21688628e631bc43f487308db3127400d83850e721d9c36c8263162634743fa8d8d036226e23b3c08314f61a5455886051a8207443f88a1f0d76098c41d4739893a006c3b381b10e71218e314847c8e73218c1a083850e72418c59a8b370dee43d437787e722223cac7758d608e730d04160838504c62c4c39c8b35166e3b1a431c3850d2a0d0459a8b371f1e218c37787e721db3cac6a08a3e9fe718140e848638fea1bdc4318ec713aa180c0e84f8f966e2cd4160826316261ce4763c7f50dee37dc8574aab8fce35023b3c0830ece2aac0d889ac95570e140418aab152a3de450b8d4f8dee2c4e37787e70e612aae1c280830d2a2a5c37b862d0dde1fb40cd810b19411d9e041834903622a5c4d68695152a36647bc86ef0fce285c398c19b1a9e1a12164d01d01ae44ca00dc2c9010644d400d8a7b153a0e5c68887530eaa287c37887e90332066c341868505ce02e42c2874704aa0a3a00dc083226a3d4c2f782c1010644d4083873103f2407463e80d71f42086c10c8ed7224a14dc00d80111bea0352398ca5f072e1d4c3aa87470de2095441d90408bdf020c89a8a8114920e5c0fc8755203a31f437880d71f423e3c0cd42c9893a44dc16481b1166a2cdc0418a7b14aa1d9c4dc8ab10c0a350465387e70c42347480d870915550b260d8849d226e0e7404182c9214617bc0fc901d18fa3fcc2d68b128bdf2cd459b90f70bde329c30590ec8bdf1a6404185f90cd21cc476382550bdd428e0418a49226226b2164c695059245540fc901d18fa428c7ba5155934229d489cceaf1db50b2652489ad152e03841645137810606c489b8a7b14aa1d9c1a78ab0a26f020c1a08349149226b454b86952261127624e9137223a020c89c5137893a020c4f289eb22aa44dc4f8515988160a448abc3c9078e07ca8aac49d036244ee4c089df22920e841b38f1521e11276041849d2275454e1319151871a1ab224ed11d093943be2998652a1c703048718f2aa0db020c83650cfa19e43a60418a7b155e287c81f858d039e43a2867c083068241b650b8f7915293c8604190cf14911276041849d227538e60288e388da71b4c13b449d81063c8424e8a7b143e2954836903e893b3c841d08387093a32aa867ca0b039e43ba790d0cf1e413bf677e8aaea29f1bf48a6c6f10fd2452e0cc82ed0d053c8652a83a106ce0e1c79090fea19f32ac0418341036229244d681f90106292407090cea293020c4f289db13be27ac8a3c2c11fa141b60e7906ca28b020c52489ad058e285a8a1c1b1093a437e86f8a54893b020c1a08a49135a285c070825709394506284861ea27f297c5e6cbcd072544f6041913ba26a32aa89cc9e513e227ac89bc33f195544d689a8a7b06962a7289ac341068a2a02899c1f906820b045de8c7d16260a6c3a34e019492297c6afc34b19550bce6af82f28e63020c87f913303f238044d689d30b5a1cc2700c0e122620a7c1608e00a26729241608db59b6a1a0a898c083218a2a52897c61509e544b605c84e589ca066a895c049008e0c02234c469225318b431c8ad4a24f03045145125974e3e3e7c78bbca24715b433d512181822eba026c305009a0c0a88fc4bb034544660c59118a23b0e141d0440b895a102a88ccaed00860c0288bc7f51db544567bc89fca2232b4c887cf79146d44262de841aa20b0f741fb50db8a1a142418350d79d020c1a85ac3d720eb130485a4fdb82063f6a822c5a301ae0ada7edc5bd056d3c2e78582b69f7310b47dbc3bb1afd3d4e34f8caa9e6f143c2d04ef98f4e1a3a779c269016d2f160e481c705692be671e910e95e708d45c74aed860241e40f841559c7a0acc05b8ef881b7144c2d040a9955e1bdc4e9408382aa020c08380a91452036c0dd8f7920ba2b02482c6390d2113763d4868e84e30b3430b86111eed055648284dd04e20b340aa837b01063f6c57685f90c060c140a48f7915992bb60e8815489bb09c4166815501b60e141bd80831e6e088c5bd830506063f340c2818b0a1a3bcc5e28f5309ba0de2482c271059a055406d838506f60e84041869516f60c141818145030a062c7798e091a020ce48258fcd1ea6398426e832d178a2d2c2c689fc84e306c4138487b8b7e170427947e3885a12b41dd845084e3020c13890630fc6055237bc7f5049a34743fa8f6d063e035c37b87468fc7020c36c887b0fc6168c8828f2a8fc7036c5bd90190106041c3f1838506f6379483a82b890f7036c1c280830db22dec083887b0fc703047958ba71b321bba37bc255057109c606d81550fc616f41bd80db070a0e8434a81d10bf240641118083020e24146f2806d0bf2036c0608f2b16022bac35d85850dee0afc1b685dd056a090c5d1827106b11f8e1bd80db070a05545bd85bd160216143f1487ba1e62ea23f1c0db0fc60db415a8fb90a6e17723f1c0db01062bb47e6825509ae3ee20aac1b102a905de0be81770051) (ReplayFast.packedGroup 6 0x271c6a28289095a167c0f98d498792101246cc083135a098c2c28d45051602e4024819b03e61be428c87f31dd62ee44e34719870640fa38bc1cf175e2eac62c427d8472006c1c183a106ba0df4655801b20c63a5c86742398036003413e808321c61a5411c90b9222208f637786f91a3a1fcc87642398036003413e90e30e2e1a541c18b8f031606245f7823906da4104868909d1a161bf46a488d88473020c68081f704723cac8218a1684731bd437c87190fe608e411e86830cc20bbc54b47178d2a0e7c04187310dfa1c5c85c90ed0fe21aec888c19b021e328285cc10d19411c5e1cf87310e2e098c1c18083171e42e406b8d0b01723514144859b21e142e61318ddb0566174c0fb90b9051543c602181f2a1db3db4874c9ad1a822752871c01b001a09f465550439e56410c51f831b9d2e2aaa13ec383010609f41cf8695063640fc86790d99a3a1fd474b836d1b19433e04186ef0fce3cac0cc868305da285a81fc2630e621fe437e8d8c863726b41a789d484fb0e0c1d0835f06fa41041a7827d147e073c867427da07e08c411b827d0336043c2b58cc084fb1bbc37a8d1d0e4a3c7c06b8f6d0636264413e856b214716142f1503fa082428c0cc82ed1e3e035c84e86fd0fd240fc34350a38dde3474868909d9eda0c6c68550418106285c4d68f2b1e431bbc75acd1d1e253ace37786f91a3a1fcc6a090a696e735046a58ece85931bbc1648d1d01b23db22bbc64502ea116473b847e815b223444889a114e602b425d80bf01762dcc164c6ef0df21fd474b87f31e0e0afc34286830b5216943a3858b0bfe3aca006c1b1059200341508a0b1e421634539400d80360e0c1be82c9214615dc00642e184aa0b822bbc577166a2cdc2bc819903361b6405c8b390d5e274c85790bf0ff21fa434286830b0a0b9c14782550e5d2ce637e87030fd21a14341858505ce0a3c12a83588af31bbc68e86af1672274a2bbc74b0aee02e42bc474b93a616b459c81990db20bb44e386830fce1fd477190bf0d1612bc4e686290e952ce62d686ef0df21fd43f98ee3217e1a2c77584af139a18a44e3874b82ea38122bcc57903320bb434190d90fcd15de84e819a801b006c16490a307060df41d089a114e62244446830d0d3212ec75a8b35166e003405c80bf017615e40cc86d90266299c3848a6d16723db43f686fd0c6a18c422e87e90e9a1a142bb858b0e952ce632a80dd0d4a1e24249400d89761954448819b16721bbc37c85ff0c1234743fa87f3034a068c7588f070d0a0374232800c9d6b12ec5398891111a09bc05680b9017e02ec2bc8b73833204cc16f82ed0d061f9c68e87f50e8e069478380dd0b4a2dca2bcc6ef0df23a5c3f9836d05c33ad434240ad89762244446819b16721bbc37c85ff0c120b8468e87f50fe61d1c0d28eb11e0e1a142bc80ad0e3614943bd4ffb8b921a127bac585080d196651f8f8f21550b260d88659059232ac34a914501be3dd48218f2b0d5e28fc7c7cd490df9037e53a860501bd39ce2fc86748593196400d8e730d2a0b22739c38307420d748a2834f1f1e39cc53a4f8f9eea410c795819903361b6435782ed017228c437e84ad0fd2411c2044f758dde1bd468e87252156073c7fd4e73911e224c82089a11e421bbc25d85851a3a068c0a785df0bc60ce42da855f1ec12ea60ba8af58982381232cc65906fa006c1c183a10d2a0b240d8838306fa0e8434a808315ea18146a08ca70fe21aec0cd80b90b3a041c147828d04ca39cc0088043020a449257ad0a70dfa1bc40cd86d901722b3c356c59d0dbd19661be801b07060e8434a8083152e06c40418a49135a03847b687ed0dfa18a431587e9151e3aa40ba84c11c0a2a22164c1b105920d3c7ba89d5229e3db2164c08314922a5c32c89ac80370b24356808300360e044f589f10106279419f83930eaa1bc40cd86d9017227dc2568af51ea520ee2ff860903fd1ab6164808313ca006c1af835b020e0df44ed914901821ab44fe858d09ca438c17782eb17de2e9c0238ba88d5b276c79586ef1a3a3c4c0d889808593006c41d810703760b241af835b0d590c8e1918325029e18a431c8abb09862eb470286750cf217b428486249077006c1cf837d05920d7c1ad8f8f1076287c0e790e9219f438c81fc585205b16f42ef483b80360d6c1af82c906fa0e7c41d8f8e9fcb10b42568d35833234d43414f8f8106041c50b80c11e561bbc68e8f8f174e2eac5d48c47002200fc10f8b8f046a089c6518c7d0a6e3eb27c7c083219e06c44d68f138b7a429415c449d898a3812164c01b010612741c082c91f1d17be3148fe48593020c89a85ef05922a741c987550de21fa40cd86d90d0a02e455285850816455c14642c9810644d42f782c1064e1a7481681f918fa0b24789821b0fce14dc7f2502d94be299c89f83930bf21d4c3aa87f50de237dc0cc8a6d095a04c469245ef810617bc53d4f8f893a44f26b0c2ef0d05353e30a867a90770d04655449d80360df41cf91431955006e041849d003627944f582c11076353c4f8833f07260c9c3a9875513ee1d1c37887e904aa3cac0cd86851ac2276a6a7c3851e62276c1318d4f0d5a2602798c08313ca074488a86050d2a27fa6a7cd4f13d520ee00d89eb01062794160849d229220ec4f8833f072a0c9c3a9875513ee1d1c37887e904aa)) (q (ReplayFast.packedGroup 6 0x1fd4378889314f6066c6fb859d098a02e45478df508122c940b784991b46104423d489381521bc436c87f50b3a20ec552914d033637dc16084c501722b1c807840902de18a4787483b895a3dbc0cd47398de21b62191c1ff02be06c4191856d073243443aa432381060e643a987550fea1fa41918a950d0616b42fc90670d150c8e1cc87550fd21d4c3fa8323067e3d4a191cefd0d0618a473941ff82be06c40548323153a1a7c2b680831502180455a859d03fd180636c8d511dd507fe0418a810582233446486010ff21fec37887e90e5e453439e819b03321a14341825d04be02fc09984ff0bf217fc0ff90770ced18063008738864740c40418a9d158216b41918df71dc61a2c55d84af0c5205bc5d686790cea381421985670c490c8e0418a810582233446487f90ff61bc43f4872f229a1cf40cd81990d06097412f883b06451ce66fb868b0e722aea0b1c16d0f99057e1c581b10152020c0b1869f0ada37ec0af8a491126297c0b685ef20c6423c6358338a11f18a4322868d096e29b20afc15f0d3d31ae1698b788bdf078404c825282bf15b4847816d07160c34041815f17620e643a987550fea1fa42f7868a97630e2c5408c6b229a2ec422c87291e0b035c782415f8caa067c60f8ca3194a174c85583990ea61d543fa86f10fd21a3c34581990d0612dc28f81210bca1bb40af50ab81062a0485587f90de2066c36c80b90dbe2ad2855c68f0d1612dc31487cd082211fc55d508f8ada426c0544c6b95022aec8a684b718d5058e054903102c5418e3fc88010eb745343ad50419fa232aa818c56d163d37ee0e281c704951f6e322867882c70e2c18681b1010605b40b18a492146297a0b1c1b1033e020c7a98c31206216b466f87cd01ae104465f80670fb60a9439587fd217e0f3c6fd8162a0632a545608fd1a29a4152179c13b05e53f060f080d305193c8e7058c351e453e0626b85c29e530b4c19c4f238b86135c8604f218fce1bbc0cc82e70d053c160fb82a49d6b18b48074dc1869a0e5a686c33f068e2a5a5aec34d15612aae1398746910310bc32948638ade178a3b3c24b1e46094238cc5eb0c951b4e29a84f28cb334341cc43278b0a177a16fc03f03190a8617482df0da509ee2b8825083a70e2410481d30e061ffc7588f070c52168c6e041d389763db40d180d7029e037e7948b4c8153218c054899101be287c0418a17058212ec87a8a370982074c68e87f51b32068c7588327029e18a47028a3083a7020c50b86ef0fce066436c8683026228c425685f91a49037e43181071ed2218c05489910106285c7828a290706037c0e98b5d0d2a28fc86c8aaa83a728f40418a1720c61c6206fcf0510c602a406f899110fa22040418a170cb212ec855856d0d2a1c0c3ff86790c52374484740df8152218c0e940a990c602a40838f688153218c782827b020e02a40dd8f2b0df21fcc04180df070a0a848748eb506be44741c286ef0dee1d9a75ac0831e561be43f98f2121d10a861c28f2b0dde1a5488e835f20823ad479586f90fe6030441e884105423bac4e342a18ada19e433d85f90bd618547c084e481bf3cac37787f50182451486f82c11fa2037c4d0856d0d2a12ec33c867b0c5217e434884e50b4616142ed40a9854240c47e083851e561bbc7bc80a89e530db4704427b9e561bbc68e88631e0a418c13d89bf1eda035c0708a5f0b7a3ca213dc8631e561bbc83186f90fe61bd439287f51a3a0304041838304f6431c8788d4121b22752878d0d913592d7610485bd16b9431e7958eb3228909ee782838310c615b434a827b07420d748638f4f9e9e3822863c9a10976068c0a783390c521a442d185e0a0c70a848318fc11e630e2486c486383623c1443190c69a1f095c14f872f03ee0afc5a04863810643c479888631a1e4152798c0831e6243c654090e39a22285a798cf3121c643c450f833f145143c679586f10eaa0e6482e8a9d228e297a871cf3121e21d541cd90e32222417452f511184ae0e4c7b882c115393cc62b68f3121e31bc43f48f2b03361b643428a3121db02e410050cf85a63822798c755219e3cc4871c3991451433e1cc90cea1a31fa434185f90cf5433e5148a5f1e561bbc393816d07163f2612b8f71057e3f245a050c78362431a16cc431085e0b62863d06d2062428e1cc87550de21fa40cc868305da3d4a751c5ad096e3a8a16ec6ef0dea1d1c39282dc9e63082479586f50e4a03041258251039a020413b875704aa035c5a64f2380863c8a16ec35705ba09da13dc257214609ea41dc0bf026620ea6ebc6391bae37da35bc133026e1ada782c1071e0a3cc40dd4f058036276c79586f10eaa1bd439286ef0182020c4f281b113e240044ef825707263c1413b4f31801a006c86789db1e62276c79586ef1a3a0e0c1d0835d06be431c88a898107063c4a863c98113b6277c8348257218d433e0d890b993020df41c183a1207e260404189e513be431435789fd0dfa1a543f48d4113fd00360d8800ca13b144c878504384260aca7f5c28b009214340f9427d85aa08e63078d72801b08e4006801b070609f4831906d21b21bbc38c8fea91b302e46cf47198fce3bac37780831ef2433c0cc819b0d061a1451880b905de16142058de7188d09f6006826304fa0e7c00d80830e3226b446c86850fe21aec0cd86d90172) (ReplayFast.packedGroup 6 0x13620afc6f10fd2066c34280b902bd181e6a08ad485e7181c1794d5f841203d41594d5b9a961a126aac2c1162534e60b8821306752f3e2838d5a979318146b04bb18e860cb25adcbc90cca2f3a16ec8bb05ba13ca544d13513d6279419f89f08e2f1734665401d8046007408245f19a7217c425443d186960d3c56142dd87a2009c08242a185d60ba45fc41ff8f4e37da0cec6191cf501b60ac8dd680370b74150819c801b020c38b800d152a006c04189ad0106431452484bb114e228c2bc8a811a460e6406e80d90ea61d5468e87f50de21fa40d18eb11e0e066c0cc86830d0a04842f285a50b5202fc2c58ef08037020c006818f1aaa06c40369001003501b654083990eaa1fa434186f103321d4c3fa8a95149242fc5ad8a8f0e12110c544400d801a041c0dd8d55003640046aa81ff00da006a0ffc00d21462b02036c06d001a020c0b68f531c020d2c2d68bb103fd1c5e04187171abe438a205c1ef1756379c2054d5f8e2e357c03647178e2e41b26b0c60315111c5e6aa808300da003451491270e2d0036036800d1aab088c036429d853a322a296c4c11cb914a6294852d0d152ce631e8b389a1b10cc2544b5d8c7a10cc23c4b398c823d22592c53f1b752c7e1048fda9627095c39747758712082425d8e090eea0cda172c7230e5e0b9413c4af59ab615f47c049fd8dfa1c04397872b057e40cc14f49f7825a12a2311cd610331145628a8622920b15b412848cf8a2a1872179c2f30db122ee012801f02090b6616c837886af0d5c15f90bb053d21060b6833a907b3c1419d47c186fa0e820afc58505190556398875481530cfc1c9406d82aa01b4054810702be06ec4c08579870a0df481f415f82aa01b40d8808313ca18044fb89f120c640044f5833f1bee0e4c4fd87550de21fa47f2415582be05546ca4497892e2a046868a7a892f125c6868b5c892f2b0c1a18a9c85e30b5419b42d78712434a149c2c105e108f624b841a841b08241c48d5682ab01b405482631b0605520f0d0630d1d05560aa806d0152057c0818263169a1a7c1c68da305ae1934149415580da02a4420815f02aa0e3413188bb0f820784800857905660834121883d09de02dc11e47c18f8201b245dc2830f8121061c681031e8120f634f8da30ca619e23e0cd6503121d2e2b8825285af020c53d904115390a4e8948ce482ab02a4036815f010640043a582d7015201b4131828903c2078c0e28d45071a063c2bc8d850566010414981548af3040c03642d7815201b40af9001217a01b41c6818f0152020c34f857905ae1d2e45488cf11761cc419f8e828af32d6c6a342d780da02a413180d3019608f2149c67d05ae0de211ec38d1aca040c159820b0525057e03680a90362057c1be823d22390b8668e87f51b1908f61be838501061a6411e80b90b3a351211ed03f1fba43a2100c7a90329057e1be83850106057c81f89ac82bf0e141be911d02be08046aa837d070a40fc5898601107a21043fa89c71bee273411e8ddb10f619f431e860f1d8e0dbc6b9423d885a12b408080fb1b0234946bf866907924192100d03f1371057e1c2837d04c6020c10481d3169a355c4d6883d108218044e38d55095a040407d887b1b02183c217845480db057c036906913023db468e875304020e644f8420181520df44c090691eda1bf43f489df010627948628d4113fa27fc34a90b9227502b625b890480db057c054806d010602b45248a751342350430084bb0fce299c68e87f503463b3c758814f14da18a457a40ad820e08047b480ac8403020c4d68a9701c21abc37e823d0fd2066c75486850172080454440ad815a26fc56182c99f1e1aba056c37d05920b8435786fd0de202b2170c08321d21fc435d860103361f044e342c986fa020c34c8eb30ede066c0cc90ff01722ce435790a721d20d0c44987e680db057c0838f6900d902b60cd819901722ce2036c15f0152020c0368a81135a29241be86af22621bf488386f1033602e4592406d82be02a40368a5f015a268487b86010982299c2168e5d0dde1f9c7f240ad82be2684054837d112222341378383220e02b453982c90336066405c8b391eda035c051912480db041c2bc81bb06fa01b42b68695163d01b687f860105821d2c0cd8199017201b459c86af1e1e1fe43f482e10e5d3c3e4e985ad138e37dc771868b139a12bc31490af085a11e433f8b4f07c2170a3a5c6ef0df234743fa87470fe61abc6fb82550d061a1441e884113a6271c4e685f90b0a16b425684c1085a3494147868b019618a423e847900f636022bcc10703760df41c191070af218040cd8199017201b459c86af107a21044e9874b0b5a2cdc65290af1e4642fc1b687f91fde0a3a0afc1b102be27c404189e50c020e644fb87551dfb1bc43f48eb5833643b43424de181721614204489385823ad20afc15f03621a744494d2d87ae0fda449c15f0362224a635cd411a5a3702449c1ff01060e643a987550fea1bc43f48893152e1a0c0cc8ecf1d5217e40988a8f215a2a22449d04103fd0c8e8a68caa83ff020c5408ac31a8218043f387f1156a1fd435d8ecf03322aec098842d095a11542298de11759057e0d8808302be07fc5248a5514be0cfc1cb87530eaa1fd437887e91bee1b645368fe514cd07fe0af81b103fe0c8c34f856d0152020c1cc87530eaa))) (q (q (ReplayFast.packedGroup 6 0x16f405c85b90baa168c0e3821d201a00840c68bb7026219dc31484b304021a2200cc019002e2edc8794b2b8292425a0f2c35b067103ce184802701e615b412789051dee17740f28b2b01e203b408b8deb19da38226f5c0291b420eb46f54e0981ea35f41fb49b39bee26ca576c56b1be903ce184856b004e0c242ee8e0901da03c407a8585006e39a411780f30aee2bb467683f7075a4104093c127005103ce2c283090d2a03cc2608d431ece10541f08f491f8e215a079c02701e616642c983f707ea0fe41ec840f07fa14047244e699cee0fda704c0271c032cac2ee4ced827e059c0c64b2b823a10041fc4aed829218647a6909508ae059c6d0485d9c9a066a184c4c706121a722d3ce011ed9160609f8e68825704ac0c643c19722089c6414309836a009a0cbca4f21ea2972093c85d090a216a03cc4c108f5009e013837f00f2174c7d685b50b72168c5958197073a1a5409383f707ea0fe41eb83db077605fc1de84f30cfa0b4467683791baa10dc09f812f029e169a03ccb2b1bea009a01ec49f0839009e09384c7007a0c242638027024e16042ea869d06f605240c683f707ea0fe41eb83db07820f0c576824f04a23d7c309807895db3f9457682cd030516060a4823d0eca0eec2294309824e131c01e90091656049c26381bb06f60e7470485bd0ba6009c1fb83f507f20f5c7da83bd1ebe3eac2c083088b4f40fc25a85a680f306341828079059a3e02825c54309e540265958127004e131c1fb83f907ae06ec34a85dd08020c22642c48513752cae2ea8027083208f42eb83e708050c260848f04832f345c093d009190a009c0cb837f0ba63eb42da85d5098a063c84683f907b60fd45db83090cee2cac0f58f5f164a0b4418283ff051e0d9c6ea81270f993376279826719b932160138c850ba62eca5accb59099132160cb8c850ada3f6c1288f851e9f0fdc1fa85dd0e1e2edc2da8dcb1e9e35f2818c4b30d19058e1c58162990b065c34a80270ad6177438785b902fa08bc642856b07f20fd47158bb7060e40c40c287cca0630d941ad830282fb3b5c10e838b02fa1f32804c02717653f3620883f69f5b07147d64f4f8c7e19da013c02708223a362ea83f6832f06c48324027832e009c63cc59d1e7d1d0e03a8c7885bb128420a403d8d2a06ea013cfcd032e131c818802703760dec1ce8149020217742c28037031a12b42cc8593007a0b74167904a85bb0c14180861305ba127c250900906f21d0c12842dd9ece105416e854307c209447f28182807b0b347a783011d1a38ac2024027898e065c8188fcd03760dec1ce814911763fbc00e85dd0b0a00dc0c68ef1020a009c05a8fab1e92412c576837904a2128401e504b86e20b348805031832e175c256840920622ee27f2c015059e050c5764fcd9fca065a732c4311cc935ce1688d729f27063c7c94fad83920a2a786c585006d39a621a8e6898f33c3463c8dc89bf305d48054197832e15bc7ac8df89f3f18b431c8abe9bf3065c2b783f7032e15bc6fc825303ce3f6c2ee8585006e103c1ec83ad07f20ff42c98e499e922c948434df9832e15bc1fb81970ade17742c28037075a0f64832837b1fb609442c98f4903e23eac1548f9e83e30e0c1c28d7c832f07c484681968613014418441979bf237d47248df903e2175c2aa837f0f5a035c1ce81b10812105486e80b90942128c7e68fad1aae43e47788131207e3db40cb86fca07f3f74244848b13893f764e5848513a13f361bf8d311ea643e2724c1f1098e392420a4df983e20fdc6fc8de503e21eb42eb84089f030b3c0c14df983e20fdc26381f1002e00642eb85550ac237e484184f305a21a741bd8f81009e01441804f8183e20fc26fcce4f1fdd140642e882721ea214a0f8c4c70a021a542b583f90bba14442c290411bea07c41d681bb02063f1473b8f8f192a200c58088488a030f5c1ec840f075a37e4832837b1c1214047c085d707f20ff481f8fdc9f0314041eb8077081e0eb42ee856107ce3e02280ce850a013e061bd839d03623e0424d840701623794328904f1a5d3e06704903f216e04fc7c0802921f202d47e68fab0c3937e61ec83ad028a41941bd8df90bba412c180805107f137e62eb8df8a0cb131c34e503f859e40fa825c01705a23d22820c56b02fd3f766fa8f491b5a412a6fccdf91fb940fe1b882d121f940ce6ee8478a0630f246f2424f838a071c1274fdb838a3f6a067c0cf005139961678e64a01f144c7494e69859e39a26b9c6131ae54026715845305fe11427f7c013002204127d3c37f1f4d3f960a48fc49fbb41c42ee4fd3808e3f4a7edc1c704913f160d4818c9f1f051409f8fec86130dfc025804f0611321642488031a22215a117c22f18fa321411b8b86845f08bc5c9822d171d08be117822b1945375e6eb8abf09162aca16ec4f3178a0b727c0c13f028a38f27b7c2cf027e04ba7b4c18b21ad3d4e039807520153c8e6a38fc506f13c3e3a884c89e0b131c7138489091625926fcd12b21e637e428785090bb938260e281cb1c113bc6039806b03193b1e2fc8eb39ca21a0a741c1df0491382627884df2235348e25a8d2292ef25dc1a289989c0334748544dd78912121455c4dbba0f240226c6c7f51a3a098c1c48d8c8c1f183c8974d8381a21b7a3d3c7a71d9d358671581ef1756101a26ccdb90a62) (ReplayFast.packedGroup 6 0xdec76f46a18d4200323e4cd3d1dd51e6e1c183348ee7053c68447118c323e2236ac1b302091b4e6a58ea88c5f189433d457f897a11ea277c3851aad11463e486d501cd0ebe0e081c30e5d0eb61bd8f6687570eac22883af11c218043b9862e87570eb41d584b309de13221d7c4ab0afd0eb61d583ad075e0fc404f857f095618bc300845111c118be410808311510ebe25983ae89df18bc3cf43af87560eb41f783f1075e13bc2b584510e221b4c47c4711890a239c369c41f013e2062277c3af0da6114427746d3890a122c47f44ef91ba122447743af87561c441d786d30de21fa47cc8198875f0eac1d683ef09de0ebc3b98815083e239c2b58ded21ba01e40ba8d4c8ee70eac1d6809f07e11c4670486d38ff20ebc6f6909121b9198e259868e8c5f1bc43f4819b0d0a02e47ba457f87563ce4590840488a30eac1d784ad08a22ee420285f90b0a44b22aec03f1f650ae62be857f0571126e3318e90861333041198ca085bb01440388e851ea101c60388b42848f1b4c591407180e20c2428c83ab0cfe19f41f48711061201c41f482dd061201c41f48f810a72091c59f8b37164622f45ab424780e20c241f68b4680e32b7c03883091f02091c2a18b3e848f01c424d8247167d126e0388b3f06123e0428c83ab0cfe0ddc250849b038a2c9429d855d166e2c8c02d879b16ad01c61e5867f06120eac33e85190e222b7c52c877306123e0428d8071169622c4575802b15c618bc6de4ae38a622d3c5dd8e7c94b31dcc038810f169622c457547738ee62b7c03883091c5616141ba8363051e2b8c52c83091f0201c471c8051075612841b884a5038a105c2e0806b022a02c40828da11f1e1a040974ae385ba29661f48308917b08b4712477381020c247c088bd048e1dcc1fb48bd81020c247c0854511670f641fb47998b92388a3b9c53105b91c466e582dc8da708b459b46c98cae2b2a227c22b1ba50c26038849b080a22c42014247968e0714286853480e32d0c36980710486088c0e283090d92091c2a1844f1f0213d45a385cd0a961ed46b887111675091e1238b3e8e2300c46d746c98d92144c5a546c9848e01c40e28b3f089f19fc33e83ad20950c261238071048619fc33e81c50a363e04184844f16da2dc41d6851309e5113e28d8f810612147c123867f06ee128424d81c5167e2d5c5a583ad0a262c92184c49b0b0a100a123c24715be01c41218b4700e2088c33f867d06120eac28c8dcb166e113c3338fb50a9d15762e58b4e86130c2459d8b5309f600c402e82230cfa145c6fe86c90d8619546b8861d08761572184c52100ba088c1848b2916bd0c2611183088cbb19f42a086488abb13ec70c4071848e09442ae81c50a1a14d4038867f0cfa13cc3888b570ae2197425084a50c7218b423c88fe8cbb0dc41b583370942129423c865c8e2315c433e864902ea192a369c24715bd14d633f867d075a1b4a227c05d1c750e8e1d68b24811f0144227407186e20dac19a82470446128425281c504a214341d180710a36156c2ab85310a6a120c0478ae716ce2ccc588879916dd023e5bf836b06e20cd459b8b3f06ea0dac15a808f16062cc418c846b0f2e16b4556408f811e1c443b98f4f160d1e5e52c862b14a501c60e2837106d60cd412382510a1a0e8c33f867d1f0201c4279465d916618ac45e4071875a0dc41b58335044615c432e8ae3164e2c2c5b1807116bd197625084a5075a120c32e8b03165a2ccc2308319116519761d684a1094a120c32e8b111c4a2c3232ec3ad062a22cc45e862b15ce2dbc5b58071806201c21d1c67f0cfa128429986531e8e13ca123c247168e398c12082230e1a2c8c59b85230ec22c1c1d18b57062e384c59f8b3716ae19743cb83e916751e5e6ae818715fd0e8e59b87970f6a35c46d9867f06ee128424d81c51b9e2cfc1d6853f164a3e04289851716762d2c1d18b528f2f07143cb4e638482091c11181c50f662d1c5918b370f2f3e145ab85231cc62d4c33f8e8f0cce2cec2a787970a723ed65a785cb16853e16291865d0a9e153427d8b3b1f022d0c71285cb167e14ec5a74f818cfe19f40e283ab0a3213ca1d1c4ff087e0e8a7b3c69522393d3e033846b07a93d2e2d687de9e67107c78cc0e10d7d3aae25a8d8a9d13163457d46bf896a1afa73dc4b515f539261be87309c5b1d54704c6f10fd237ae35586828f9f0d1c1c9478b8c1a1f3c3c5404f809e01140c64dd9844a322a676c66d1955330e3058eb298c30c1c098904c988b12dc78c83988f8712d426487c31d612e7e25e8ec8971b127c2674b85988a2e145cf822517193116630823104563112630cc61044e324a5acc4b316b12ede256845097130df47554b2f86ce0e823d3c695179519a60cc8e17034514061668e7a87eb0b4443d8b8887b716347e343b9869a1e9a10dc2571bb23b8a10cc21b0432135c744430980ba0ee2127c669198508062df9082824f0dcc01b858506c20a3a079cbc5165d026625d8f32804f02647a5402182ea38b200cc0f30baa3f3407985d50ba6009c26381b50032093c1288f851e9e1a7200cc0270032034408e401981e6009c08e83090032175459580c9004208bc696820107ee0fd467683db024d08060798027035e1754010822f06120474064850107ee0fd41fc83db176e38ac7e9830680430c2401380f3023a)) (q (ReplayFast.packedGroup 6 0x46e00b802502360352113c0f304923f6c0e381c5044e37c4424422790663f6c00b802510c2227c11381b501a9227e0e381c504ea23aa113c1c7038a2e945bb8227174521860e381c910c206d42c688031e5621943778d1d0362209c25a8fa91eba212a124c1c903960e7c1bc81b51cc503ee124889f0c0622b2079c0371a8e03cc07d4b3b89da137c0e381c50f5e2cec5c2479b98aa321c1138b9881f70dec07d839f07822d6c0da81c5100a06240e7879b101a0d046334b5b86f603ec1e081c5038e06d440281cf11d72e0c3f5cc4704563102272cc47171e089c63e43c1836a202a124c6050c1623aa07dc24901f60dec26f84f1073e0f0417b861e87830bdc04e882519c50bde2b88dfa8493071c0e2824901f706d440140f3806e351c7368017004a041c06a837b038e07140798fdb01f62e8c5d28ba7044a213c17584e481f73f6c0e381c501f60f040878b8f170608945c340f389da137c2d08107002e009406a837b09be071c0e484f1073e062c0d88d9f0c4a1e9c17b80f31eba22ea17bc1c70392071406b87eb05660bda3f5c7eb189a0a8465047eb8fd6042c1508ba681e7005c012810701aa2e845ad80f29cdb0e7c66c4e63802e007c01280d5006939260e481cb06fa3eb47868378904b2094302880a9c830df42ce8fac9b5f071c0e28c4718fa089c6a5c09f171d34c604e8fda95b712fc56d4833837220ca697c3991b9e1d4a419cb0510651f5637887e90fa920ce0d9883316ab373c6934b518d262d8259ec6931d3d2c16801819b01723a54579c5851f8d1e6e0e381cb0f352b6e34984ce910b0d041a588ae88b305d422c452b8ade37ea003c2e9000e36aa1fac58d11550bde41780e1110d0a1e442860510d507ae336857283d30d6c19a40fb81822122079c0c1110900261048008811325d4316895480eb01d40938e41070a40bc131837b06de44ac07983a105ee0c1418081df1b8602247e78e8f038a2c0c1278b5515b6093c25184a7031e15e44bd863908f225fa03ac075070a3904697837b1a8e098c07d8d1903d601241fa40fb80ea0e14131837b1c820bdc8178287060e143c06580d30802165c6d780f31a963f3c747853107e501d67208d31070a34bc131837b1a760a240f480751b7a03ec10f446b9c921e7a03ac37b04c60a241c28e411cda144c7d58d4710f6376c03a84ee85ef098c720837b070a0bdc7fa812706f10bde7208385205e098c1bd83a1008e03cc5798d1903d6077c17b82ff06f202247478e630baa36e432a866d030a2cd459e8b5516a22c1429585e5063211aa731c38504c62bcc68c837b1c820bdc1bc80891cc63a3e03b807d0565398e1318af31a320dec1c28e4105ee0de40448fcf07ed2bce2cf8e6291f323e4747823315e53a3e5c18e7d846e311a731c3851c82161401b8d2f06f6351c02383f49c8713cc29d853107dd39061b8837b00e238f6815830297e7092c3d78848890f0b34581867d00e22374243830297ab2f542318bf2883341d420c8e3b829e168c5c54e258a1235d2172c2e50d0d386625a8fa89c27030480b8f2a9bfb0f5c03c404184c601026a2c2631b0a01061598d4500820a22228c4510b65302e605839a9b7f34746844d358de21fa469a428185020a141bc4c8986320c546444c13985e0c5c6094b718136025401444e38f8a37b2270c4211b7e39021d5c0b1008e0eaa26bc4e1059a138c26b8b709bab38ac80784069aaf098c6ab835b051514ee2be853b09e5374e39982609ba31fe43ff86f10e0606943b5c1990ed6066a6e7c4bb0d69349e37787e70fab066c34280b90b0a3a5235acd1d0fea3db434780d70b463ab2235c6b508d61f521d5c3ab1a4d0fd61d583f49b970eac7d34cdd875633726dec3ab209d36de1d58f8e9b5f0eac791460f8756183a0bbc3ab02ed1a061d5868096730eac59c4af987562be2138c3ab04e121ee1d5887a85f30eac17c42178756085a6d4c3ab1ebd2de61d58b789b1f0eac71e4d8187563fb26aec3ab1fa9352e1d58fc28dc70eac3714d3d87563f625efc3ab213103ce1d580f296ff0eac6e8408987560222243c3ab090d16561d5859496e30eac7bb45b7875616da5b7c3ab1ec105e61d5817896d70eac6c04b6787563d225b1c3ab1dc12d7e1d58dd489e70eac2794029875600a25abc69900192c660388b18964f16345a54b1b89661f9c3f887f50ea21a3c2e584c8962b352c7584b07807e3792114cb0704522c6a583c071046608b458a4229846608a459344a1894a128423e837106d60ce45838b36969f01c459b8b1905d62d4a5a1c66f22812c1e5838b570632119453c4b3f8a0e2cee2eb85a0966701745ef4b319b6e0e52596c06f09ae0872594cda90bb92c96038837506c60a2420088dc964719f48814b1189ae1922586c41f1b152c2e1d5828f051602c46c74b0387560e2413182cd1a6240bc0c98127225600a47a9904295ff0db41af8300819f0eac06480ce80830eac289804095d70eac044803495cf12cc7714ae3883e3d2a14ecbc7053a337a56ec37d223923e66278b930462328a3d7c7af11f2089456e4adf8d2a15ac33c4a5981ea0ada47fc56b0bc123761ba88dc87830f0462648f998fa08a465148ef9ab63c1a473c1170069238606b80b902392376038828a917b0cfc81d48a986f60e82410c0711c8520661c58f7e902b) (q (ReplayFast.packedGroup 6 0x7143d7811b0396226c012866d066e200c6d74025802e072446a809f069e0ada00bc11b002e071c0e481c50f5e088c27384df039600941be8e410ae619b43378303073a20345dd8b4f03121282012c017070e007e08d81c7039207143d784f111362d0c00f802511aa16841a7824918c500960e381c9038a15ac3d7401f911e046a00bc1c9002e009400f887101aa203c060861e90cf027c00c485791aa180c460411b82360722124c1c9038e321c1128ca6839309240e445a191aa181444d41c98392168442b41c98392071400f889706fa02e4433828a912f07240e28e33003d223e419869e911304840198550910f12cc34788858b462eca441c41f1d1121f668e8e188f9f344c3e7486d9a3a1fd488f8edd1d610ade0e381c509c904061058101056d03f62f0857d0bc503de07e80f7005205dc867424b8ada0944021824a90d30cbc19583788aa3017c053855090cb0b4c788484b80fa212a3e8c7bf0fa1216631f82d50671214624f8d9f213e3eda426c42f1b39121e2b28d4e88e700c4239439b850609fc196431b82420c640b04153835e054a0f0c4b303c1054e1c48f4104c60acc109886510d20344093837906fa36142d18b4d052a0c6c1cd897d13ea2e2c7b189ef0976216442a8107029e055c0a983390c521a443fc87ff0de21c0c0cd81991eda029c725439b863621b41c48f4104c60acc6c28487042621942d18b4d061a2e2c7838e970ffe418c37787530e062134428819b03320e6c7b680a7024200cc1a9805f1cb521b618d83891e82098c1598d85090e2d344c28263169a25e41c48f410566084c4328d850b46418c3478f63096e25fa18dc3891e82098c1598d85090e2d3418d886d18d625e2436c3891e82098c159821310ca361424385a3169a31ac426885109761a3c5c58e970ffe1bbc3f381990e063aa40908f6d00be3742435ce39080d0c6e1c48f4104c60acc109886510d20344093837906fa36142438b4d12fa0c6c4f0430986123132434c363071219f46a280b9108a219e2c28b0890cb0e241ae82d305aa2d8c6a2448786fe121a430c14f1715216e3228ba88a7b0e2429e428180e20a020bec3d302f9214e1c48d5e8a0b01c4282484f80e239e2425c0711c8d21262e88bce86eb0d9c1ba484586c6237241bc5971f21085e27382168a7b2f1457c4271871209c20bec53d02f920c66d48cdc86eb0dd469e482f8e1231bc0c9819107c6033c01483c91b6120b616a85f6905310b46fe482789824422412cf310ea5114e2188452903b0344844406d858201b2406ce49003d202e25a8eab0732042c69048078032020a402c41f096635b2401c88511360d1444c461f838e07145d18ba5044a2e9a271c3d709c516861cc904d1d6638b409885f91ef6216a26ac6090bfe1352295c4651d610fd6759904d0bf204c47bd43c19c5a0e621c3c37f044d0c8675985f918c10c5e31c8c4485ef18ac622429d9eda41147834287a22610e2124c1c7038a4352079c4b31619007e00f80f306b6089a0c3c187045308a41248c13183d09261908c8918f908a66548c89185d046e0e381c518b203ee6ec8caa81e7007c1c184df09e2071407d811b0452187c079886d1132214c0e78c5481e7137c27882290c3e007c1c184e70c96046c07d8385070e07140798869110e225c42581cf0c5a31ea079c4df09e2187c12488271092219c42784bb01e509260e381f9190d08a608d801f070a0a1c124886904522122124c287023603ec00f83850492221c42582c1039e0d046ac868284930a1c124822983f2071c1148c8a84930a1c08d8249109d08a614380fb003e0e1427684e70d2a170c1144287823603ec00f8383038e0714436889910a6073c62c8c550cde1eba08dc01f07060e141438889023603ec34187e71a3a1abc698880c850f03ec00f838305ee0a1a114c4ed09be168414e822911560fd4792429d90c2220c2d68cdf0cde336a143c4e709be13c4325861f19c2071c6438317194d092607d82298582095c6da411b81f6007c1c1838705ee20c427384df09e2192c422861f0c5a338207dc249003e0e1400b802501f621a40da880701aa448207dc11b0492007c1c28387038e03ec7838229036a22ea114c5a3053903ee08d87ff0e061abc1e087ff0e061abc00f838301f606d440640fb8ffe1c0c35787f905822c4c07d411b8492046c00f838507060e1c414882f106220b430584b30582095c41b82290e8e1f9c3428585050e1a3c58987f8850f168c2ef4229905a08a44144249873a007a114c2c106d60da4589821b0ff237dc38488f6823720cc00f8385070621f445b888f114a095c16087470dde3cac0da881c81f706d440240f384ae3c0a00fc01f045203cc08d81b9036a092426f84f10c3e005c01280d501822bbc6cf80fa8493137c278861f038a20944058b1d16ea073c34c852b1005046e11484df09e2007c079861f050e2d4a079c229003e0d8c27684df07421a542d0824901e637ec08d8860849313b426f85a109e22d0c1248b4f07ea2d2a124cb4f10d508a600f8363044f072c0e28e3c82372c9c43240f3838e07141148b46803f089c0798585003e092408d48778d1e1724264411b86f621ac08d86010dbe21da430c1c7038a2fca124c2270492007e0e4801f03960de408d803484930e7c11380f302362ebc0e2827518b1) (ReplayFast.packedGroup 6 0x12ec40b81a712ba0e6472887530eaa34743fa911f1eda1a3434780e50a4a0a6c2d7831f0e5e04942f480410d061a142d384ff0e3d069e41a837d033e24ec25d81a71a3a1fd47b6868f0536222418f8952834f20d41be86ef0fce066c0cc879b0d061a1405c8131128e17e40d3488987060ea44b8881f128e350443f87e6906b067c49d892d04ae20d44ae83990ea634743a3831f223e3db409280e501c601041cc87550de2205c8268e2103361ba406186a890ff1d1c15f8e9690e7163441ccd5b1e110c7e68e87f5063e1d1a41ac92d033e24ec12b88351a3a1fd43a3831f057e254c1c18e96906b1bbc3f3819b0d0a1a0c05c85850d561b7c4b2481f86f61f3e1668e0f0e091e6e1be819b0d0a350405c858512e20a3c34a8b2e892b1f3c74e419f833e25b424a8d2f12b9169e02083990eaa1bc47598fc7033606642ba80a70d6e135224ac19f037225b20cfc19f128e0a5425d8817092a257482683991d661d5417686f10b4e217440f8d1e892b0a5440b8579125a20d44b78495070a1a5488e8cab06be0b8437787e722951ad63cd8398833f12ec0cf896d0372257435a8398833f20e44968295102e067c4b78835808234cc2c687e70fe22c2468e86bb0186447c7b688350331067e0cf8495892a25c20cfc4c7033e0eb40dd483f86f6447241cc295102e01d44ae83990ea61d5468e86f1223e3db440f819a906b04842a8481f808222240cc481186b63a5a3ebc0410c0a017c6a090270fe2048409b86bb02c2066c63286e88e0b1bf43fc8eb1223e18a40a787d6892b122c468896487531a543b743a7813a0472020c811092a1c1402083a9074e3cf437e87f911b606c441c88159e0e3db42d190368eef12cc314868c892b0e9c1d4804109661ddc3f88685008212cc1d483a70eee1fc477788110e0a20543d38494902b010425983a9074e3cf43cf84c90ff217243474495874e0ea402084b30eee1fc424a86f91bd62392408c04109660ea41d387770fe2125437c8eb48fc718643f1470580820ea41d38f3d0eaa1c141cc804109660ea41d38f3d0dfa1fe441a8f0711d63db42d19037118d1c160d7804109660ea41d38f3d0f3e132424a86f90ff21c14408841f1e56234c439859d1e7e23b4461470580820ea41d38f3d20a915862b085e28ce7186440a449580820ea41d384b3092909f627686730abe09f4014463d8c8218f4014452d84d205da23ec42d0a59010644c8041119a226c44c84bb096e20fc47981af02de207c44c8041119a020c45383990eaa1bc436c88df07ae223a020c1b51132207c44c8b1d074e0ea444c897f0ef21bbc0cd80b91e5621fc1be847d11e6125438286af11763db47c68891029e035c45c83851bb60104406885916ad11f644c83a7075225fc3bc86ef092a1c143bb87ff11ba237c21681b1107e1abc45d8f6d1e5622440a780d710fe376c260909108f925fe44c84bb1639237644c88dd0dde1b644bf48dd9132237458e42f385820d0c1794b1d836220fa585c6570d050cc6256833092ff25fc45348dd87520e9c46e4b038c323e2a1d5c42d22263edc1d58d9e91fb0eec42b48ed8d1e211e2d190dc907320e4245884691b723b447e848b11b523b6244848511d923ae1d483a71d4a23aa57cc3d9030d230e463848511852bbe5ae83ef077a104a4bfc083036a207a074c0ef01d200924bccd9d08620cda47bc69f001922660dc8b0511310cc6198842d03260644473817307c63b22473c1c51eca009230fc7090c3e03c447348eb8a5622ea46ec4bb0ef1226e1d483a711352356166907c91a33cfc2c28fe71b3d0f161eb80791a0e41d421984350baa408c20983c5066d23064568684913322640d9883491770ea41d384950e0a068a45bc4bb115f106406b81a50e061ffc126c24d21b922b62c28f3e915731142328fff223d22962328c44913f027c0c6489b9c8a125244cc4bb07520e9c3bc8d26912f035c20cc3d70831223e2618ec890f70dec6e641e383c6158c1294877859a41e40e38dc88eeb095c59842b58712082415a836d0ee921c60ef8dde8d6b1ad43a948578ad60fe2419cbc9152e182c56748319d5e3bea417c3970cbe19947539030901f09cc32c480d8b3a359a401cb9d0456322a3cdc7590ea21d4c3fa84b310ee3f1a340c4bf082917de2fb80f78932102200bc01701ed187e00b882e8757005c1d5460f802e2dc229dc0170a7517c600b8e4289af005c26b45b7802e2c0a2d0c0171615033e00b80ce8a6b005c29a4595802e20c2279c0170be113c600b8db689db005c30743a3802e0e8a0bbc01702ed139e00b868089bf005c59c4271802e09c2250c01710f50be600b82f88827005c6d44387802e2de21b1c0171b1d0cde00b8d80856f005c6ae4249802e2f7a113c01716fd072e00b85948393005c2db41c7802e2dba0bcc01702f1071600b8b6a830f005c5b3411b802e2d8a014c01709e5009600b8028803f005c2be8539082617c200bc11b002e20cc1c8869f038e07240e287af0ad620cc08d801707221a7200bc017036a007c1138017038e07240e287af023613b426f84f106b60d8c406802506fe2cfc0c3809f1e7e187442b879a830f0d6c1b1880d004a0dfc43881c7039207143d7811b039619b43378337060e22bc0c38b3b0b1a15ac4684187838e061a012c35b06c6203400b81c70392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115c0cd842f07920f1c05c82170051181e75983990bf21d4c33a87f50eed10f621e812501062a3c15e83990c023f1c3aa8ac70b0a2332247c3bf080d10f615e843d0376049424785a99f8e0e642c287550de234440cd80b90dbe38b4517448f9d663f1c1cc85850eaa1bc40cd80b90b52181c1cc87550de2066c05c8fc70b0a195436f83991c5a1d4c3fa8fc71d6613fc53288d7150e12cc34785ff091e16c42d7878f0f2516a61cc87550de2066c05c8fc70b0a3acc2d486078dbe17f63a987f509661a3471686c88b533f1c2c283990eaa41340988eb30bf20dfc378819b0172412480f8e0f059e0b442048413066e08f22c5c5511c4510f615e8125087a344445c443d857a3d6c15e83990eaa1fa435a8a910c02230456442bd824a0af4163843d0b52020c547858b146e3cac37786f91a3a1fcc30383851ece0d7c0d88f13139916a621e858b0b5204940d885bd0e36177c7df85fc8e3704942fe81d11e562c042fc86ef0b0a1fd42ee871b0e9e122c32b8eb110f91d3e5498f3f0c022b2a38dcf69003117f651d848b11a228ba2d4c6950b7a23fa2c5c43d00ea098c1be859d101a0a2c06985bd09df1c3c74384ee887b049421e8ad3221e06c42bc89cc887b04942d481b10b16107c47a89cf147212d40e88f2b160222ec27f86ef087a16242fe8d1d0fea1de47b68eb11e0e0364292863b8e661e4a2c5c4b3112213243ce879f1a3a1fd437887e91e56066c0cc86850d0621e451c80bb017e162c2c387c31eda447c78385e50a4a037409086378d661e4a2d4c37d036212cc398879f0992107c2bc89ce858f0af4163905d03750b1e15e8abd024a0b1c7bc8a26858f2aec0928abd083e12cc264879f0de21fa40cd81990d0602ec09885f9058e29fc7758f7b15650b1e264879f0fd21a0c3ce87f515f6161c2c587a504de231414a837f1c1e1f7c15f868d0e9e16a42f2871a857b18dc15e82c7036218ec56a812503622734536808305922a3a31dc1250c761d445388a09091622b453247518ea2122c46f887d91a227123a8c9d1113628ea31dc1250b3a12cc31d899f14e221f444487e70fe2347435d87511eda066c08584c890fb0df4445881f0ff23a74529463b86fa167409288c711a6122c43e88df138a18ec87086de91bf03844728e1890fb237c6a088310fce21f44db48df93563f8453c48d393a22a4c70c86010dfa2b2c466c6f11075231e2ce888b0dfa386479f903e91171bc47cb42c7824a1a544458a6d0362273445382c7146d229e1be859d07420d9c14788df0d5d222e09281b11115226e4758e189117201c44588771411222e4458e190dfa1fa434185f90f4d222e4c7887796f61e9a403c69511310af60928a5d15760af44de8e190dfa1bc44038f2b144d201e0928a5d15760af44de8e190dfa1fa437886370b3a066c34186ab01721b7c55942bd8c6e049415e8807144e2afc0e88b010c062332403cabb157e122c63c8ab2857b2aec25982bd144e3cac0e886ef0bf21fd434687978ad63e0a15ecc791566180453f82bd0ef70dfc0c782cd02da0e2c0b18c3509e221da15ecc791566180453f82bd0ad62f2c46d9014857b2a6c2ce8abb096629743bd89ef216207e463e834114fe15ac46888070bba2acc0c588db05791dee2ce856d0bba168c2dc868f1b0e1fe40ef87e911a629fa31bc125118e06c431b8b57114e222c20f90c50f86226c3cb837d0ef5222e56b848b11a22b223bdc41f096a3ccc264879f0fd23f8c444463b8d063aa46a085f9138a14044d5463783620494453863714da43145694637824a06c445384bb0caa18dc45c889b14de23d40708e1904ae1fb437e870119de1cbc3f4872b0b6216bc2f48685053e163c18e863a8c6f06c409288a706fa09bc0928637103e1dec5378a9101c2386437e86f10fd245340cc8685177a04c42c28ef121f11dee25d841f218a1324523879f229a328231bc4bb0ef629bc47a8aad01c238643f686fd1a3a1c0c31b86330fd21e743ff86830d0a132434784ff0f3215d42a8477b8976107c8628e7b0fbe1afc3e184c91116294c2c585870b520364319879d063e1c6e38d877a91e73ea4475ce171e55014e1df8052918f04944638aba91cb1fb437e87e916151e5e538862d0f2d229e45389cc8f7f1a4c57b44d58d6e13523cac60d0fa61df2385c67d0e1518ee31d87950ef915463df877a808301042a844d5808213523b5c0410ed51ade02086b6801f010400746a580821a923bdc0410ef51e4e02087928fbb01043ee477d80821df2353c0410d4d1ace02086b28d53010435448df9f761bf246ec37d07511a1e305868691b7184430b841291a71a1477588cd8b0a3cfc55948c794ba2b8c55e48c38ada1ac245dc41f14722b24456c8ad160122e645c841f147122e65048f4b14711f4671187d10c19202e4058658914f267c57189ce913712d47998883141122662ce8d92911322245384891931e220c4e7488f8d5e038412b87ed0c5227f2444cd41148d1f2e68a8ee28b9f1f2c58d85ce824b0494444895c824b04940d8891491133acc8268fc70886161479f8964906b017c40bc0e3034f1bc40d3479b8ea61f9c38fcc81072d067e7908b12824b205c41a826f024a25bc0cf893b053716b45c58f090ff21bc43ff87031eda039407181a7808206640cd8121006639d2092c19f1276) (ReplayFast.packedGroup 6 0x23925a6c13f028a009237dc6fb1f1921960ef88649697099477a4b4786a227920e1c1c103861d1a369c6d31d9d2d0e2a981cb0c8105560aa8396815b02b47c64a9383be34ec549902915fd2cfe36c834b1c992cee12a8eb6907b39dc06b910a8eeb0cfc16087748fbb145c3fc418196ca060441e44f589ea1f7259cc0ed00491dae090876a961712cc37786f10df21fd43cf87f31e0e3fec264485384d20092056c7030ffe02b2296c36d06be0c12125c71d0ef9037e1318852802f08241258017169a14b406f480f9e76009211ec5a3047916de7cf862b15410a5e7458297063e203c342424984920ddc2db482f905e1e6c3aa87f50fd22c2c81847d79a821f9c68e911f0fae3db2598c6f10e112c7609b81330081028610480a104f52bf607a8e5695df03d42de8f0a81330f5c04c459b8b363e9253cc18102f60e1a04cc4c1013105e61eb8178873701c41cd42899c160a223d2c59b0f49222617d888885e30e24178497186fe3ba2445c693179521ee1c1887a909b19f442640078cce001a431c205042d212e3358e24902b3a1442540098712002226bc38909ad17c62be85f0800f08cc003449b8466126a2dbc37f0b6d200e06b87651cb91d462dc83e11a0d120e72b84830a72138a384c7f90dfa205220ec4131cad0e861bf8516851334ac29d41798ad605e48464205883a0df41448385040a0e82144c289075710b41d58dfc8b43028c2b782508ab335f42ac807886d30da41b587088a2f1fa42d04289851210740d8851707ae1d423d5c8031955170e11a8c588b433b3444545599afa40ca241c3d718de0f5c2608e570f561f142e14289883a081456e85a1040a156420e837d090606c4889806b1b8a437414490f90ca229e46cf909d0b3a382c1d0861d03163b0a241c2050ab210741be8aef15fa167443185e321f237bc3b7807700e6120c4b884331bf9120e26084db0a163534241840295fb16842ac88e5a1ba0f5c58e4863840a2592327c59d10c5168620e837d040a1dbc260911303623fbc00e83a106d20dac3b490dd01460f5c327825115fa1ae403985a08c97192c23f480d82d237f235cc57d0a621ae2144cda70ca20a22359c3830e1513be06e80d90d65081620e837d040a098c03a88e5101a1674069828b09de08142de88e4965f39a4117412f86da04bc5af4b1d87ee0fc42858db8840b107458e83d709820df4889806b0362062420a820521f12c9e2ea90dc890712642414b1d87ae239474690dc9637136c6a94afd831a11fc0a68afd1d05192e219864a90cb2bfc69d433189820cc2416c43310591eae1eb87aa82f705ec43248e58ab2131c34c482d8c8e20b22d0cb5f0b4121c66a089ca8ab310741be88e5223a1562320cfeb051d1566472841d06fa0e841b584c10662145e472841d06fa1dbc28b90b309820f5c5ae81b12226035c320855911362c6c87c807319da387c6188fdf1915190633c83f70c82025444d90f88a2f15c433c88710cf219ec31785171bbd211633e889b108918f631e84ed0ce92c6e8898b139bda0f7c07b4af791363cfa472c8e509820f5c86e8b5d0b7e128443c83bd07dd239620e837d22262bbc26083d716ba239403590f9113606243e148e5a2262bbc1eb841d0d2a0df486e83f70cda15641ef88e495df06c420e4aad8df61a1254dce090df904a60c881289527077c7eb8d3a8c5f1f6431745c39e86170a1efc65100e60f7a543c87907ed29e614785130511239670585c311362392537cfef0211294e70487f89413167441b85db0aa600a24f7c37f1a6d274624c840292e313042ca841312e126de0a48fb892ff19042ca497187c210520bcce5302f122ee2eb8553117513762d184dc92df10b47a2496d81a61e4a4b2cccb178e04345ce47a58ac617723a8c4c1115a420471d87508eb71e7c3ad87a492bb250c300895a92a713041eb856b15de43720bcc3d709820f140bc80f9082d251e68e87f5122b3db482b8f06883b131c0dd891509820f5c23d8433094e129424c847f12a6107443e89470a72437220ec4c1083a2d946a64953922a131c1eb81bb098211ec25384a509322d743e1894710fa41d24a3c4991136034c204493b866e1e4a496c35b1c6124562638ff691e3243430089128f271e4c065802491cb099c14748df8ade028c69648d783be3462469c95909162542466ceeb1219225e44b87ec918f19dc33a856b0d3d231624c8e6e9177160c01448b992263aa448d48ad9226122c48d489b8b3e165c01447938f260092448c2630511222603890ea90fb0cdc21a8d7700f121e62ac856500511f0e1f0864108fd1e4e5af80b6807b00f403c477782ea39c20b4c17302d11d4623f86290fda035c83a474f9376122c4e1471b8c16180c4d8416982d20092108c21110d90bc610482f085f336b417c41d7906e00a20eac1d503ae18da364c0d702c517f60b085a98616003a2d3c4b30f9510f62a08652857b15b42f74217842e06e415e42c789b6396215ec217160a06cc5aa89bc842f085c1c882bc842f049415e821711e20b1c4e68083151e12ec1cc87531a3a1fd47b6868d0d1e037429285a6858f085c21e812520ba23da10bc1bb058e10f40928217217a16a210bc2c7087a049434f82171a221ad451c421784c6181c1c681031aca06140b28fc71d660e642c285f90eaa17f410086f10fca)) (q (ReplayFast.packedGroup 6 0x37747a649439336261c1ed893b8f2e268a473ca0707b629a244acb0d14d120261df80248f6319140ba8577013a15b47be8ef687cb17640218809134a06d43d883e5110f121443143e592820f9437884850e1229c2404c5d9036a202402185d9110e225424489b7042d225644a848b140d225624589391e56074437786572071221e0da88871216122c4ce81d10bf23e2a443c809130d1ec64688a6a8bb3010c3d884b50bb22254531879b9ffe34240d283c120061daa38fc79b0916347468481a50ed61bc437c87550fe61c7a3b5c05f0ed606622ecc0430f6212d4244848b0bb23ffc0d181a5029e035c46890b514c91ec64d2882f1335054625a8d1d1b3234240d2885d181605443d8484d8086345a3e1c365220d1ec601980408e87242c20f89a28ce329846998a04808706bc02142df8f3a1e7c3fa87e91bee34cc501404380860b7c33881b1148519c60d889370bb212cc3388a050ef6218c5278df70ff2294c3f488c114b519c644188d114c2296c242895314b91766531848b11a2296a1f2cf2b141d010e0d780428407080c152404387ca081402182df036229fc2dbc48511a229f21f2c04305be0f940d8894289bb12245dc43e58362010c16f8a11100a2a0c26e8a85098a063c245848907ca29f226ec04305be23444a98a7d090a29fa1f2cbbb14fd05f62628e7702fa1052089c41f02250f164268af6808706bc16f8043036213741e2896310120f921e2c4dd15c62b1424488630789137626e896312f205bc4b1848b1052256a26ec4dd040a23446eb44dd89ba085c2ec8629103216da2ecc4b30d1a1fe424486f11e5628b226ec8df098e176434e90b309ba322c33881f9075627b2338c3ab153117660b7838b02c61d0c6fc44dda166322c26e81f9091627d226ec48b1541010e0d882df0086137410282170bb22584573820506fe131c34f865317891766571848516062ada26ec3c507cb24a44b08ae70f621fe21e2c4b315c628ac12b8f2b15f21bbc54f87f51bee05e6476821680870b7c021820502f2085a167c48512b505e61f2877b02f20064242837f153237dc04a809b0ff224ec1678e0e82f317645e5404385be010c1e2801902f2085c242895b212a1c440518e2a878b0c9c10b84851606256a193cd431d8a104c86e40438086085c1938019078a12144688a24878b02043e143278086085c19384850ce22892193c4b31e561374193404382de0f1402147c39e5603043778d0b0fea035c443404382de1f0c6a185811d8a104c01488e71766061c2c181451f8a010c57f432784ae0c9c7094bc594a6256a57cc2cd02c620645a080d70c5207dc3468d29053d239e19b8bb291b7168c47345d98ad6184446d8e4f15f21762338c4c5031e19c25ddc3c721b90b7e0d782de977312145464bad8246092a2dcc7f91bee1214528448f86fe194a0a1ce65028604b43f243c78b722134209818701df0f1c5dc40e981de03a4067848e84cb099405b47dd81a20dfc1c884c71d76166c1b682670bee168c3ee86628bef03442ce8def1bea1a742a9866d0cde17dc0144aab901228024bcc489042d2026244886285bf0b7c404882f07321d543788fc70b0a066c05c86df1c5a25aa404c7d1042e12c42448b0d1a2211523e8c3990ea61fd425988ec85bf1ad416f87d110122804431865508a9202616f87d11a2224d23e8c7d10ef61f4e102886306fe0e4426387970d3e295c3298df714a629a23e8c797127e344450647979d660e642fc87530fea1e5c81842df85be218c32a826f08ab121422a46538c320674280867b0cea0b44877460d9d6631142fc879688ab12c41cc8eb31f8e11543a946078c32067428086750cf60b442a9865288ab1fd427f8c450d1e18c43e843e5898a063c0a49095207a1864256814b08aa21348248071127625e43e283e50b290b7e32a82df0c0e24941cc87530fea3f1c2c785891d662024259868f206216c42f2877d0fa638b430648c59bee2542303ceb30bf20e643a987f5098a12cc34790310b4618a45d984150cee13c41f58fc485bf0b7c1cc87550de23cac0cd80b91d663f1c35585850dbe284a16fc391098e0b7c34f86068d6318a47398eb285bf0b7c10b83990ea61fd46fb9031090a18a440c8d11143a0c8430c814b0d62230c73042df896605bc1cc87530fea1a3c81885a30c522eb446284a51a8605bc0c787c31766061c278887d05be1022473c0d7176519c62b58619095a0eec79f867107de164c2cc83a290d715d42c5472981a21674435881c8b573a2c76c8aab10b90b1e25688e685470b1c21c41d584ae16346998b09017a0b943f387ef0dfa1ca43a38725034237a414f82a3058a0b0c82880650b5607525d7c1671e510b963f482e4906b0e643a987551a3a069441a81a2974b0e2474b4ba18ff21fd40cf435781ae0d5a5ccc83319f103360668f9c970b14e401445fd84ae0e643a9831f0ea61d5468e86f11eda447c0cd819900be030c05e85fc94b316f452c41e986ba07a20a0c2d302823b4a5bfcde704a52de66aa87f8865305641948f8c96ef156c0144b479d721ff213cc2791bc209da2fec1350bf90f461c883d1168e2a5a5bac0cf08112dc612b83991ed609e2412c825072d2dbe0d789ac96d706bc4ea4b67813a24125b1c0f100492d6e4198f1c96a7024401243d187a20d344ff48e5813e) (ReplayFast.packedGroup 6 0x1a1434183af0e8e13fc2ba824a81931fa4384405380a6009205bc26901d6032405b44d79ade1bfa1bac0f5222509c626b86170c2209c41ba81870392160a2d0c42f030d166e66a85c3173910f621e8678809b087c2ac836d00991566429821e8aa7186c30984a088fb192c23d42b985723cda216c4ad01e203b40678d490049104e4e48d3313190f1e3d4876a864342fc55b4277819a052c13b430384ae34cc3f387ef0fe21d1c39286bb057e4144810819884ef06d410b414b819a06d413b814b019a08141bd84c10e121bc43f48e0f0332066c3428683059a04c405c85850bf210242038307093238ac2ac85a084ef03340da827685bf1dac0d14277832e052c4db8205096a27d413b8f3310e624aa13bc96911e628ca0a1c4130285099e5858198829703340cb8043029606d41334097812e2d4a133c953040a444c86e83d71fde346c57a8409093237f46f6818503120fdc3358fe9060d052e0da814b040a0dec1bb88ad0b72074479580c104ae17e437786f50e4a09dc0e690350605052e4db88ad15c6275c24589c88287177c2f08553030d04be25a879a819b0b7c0cb842d0ce60334097821704ce1864256814b02862d245a284a7078e105420d80771671099e13388671131099e25a8267003215dc34185f91795099e04e839906421d5471681cd1baa1c8c3038a2e825f04bc77e87f90dfa2d2448a412f842e12d45598a530d1a18a42b5809f0f2d0336339842d05be065c23e83f5042e131c2fe837f0b3a3aec06880cd1696166c1b6826708121e8c5a685f70932168c430812e8bfb20bc47d8acb0bfa28ea23ec67308f91b86495848b126519ce21684b5115d17660588024885b010c21689bd07323f1c75987550b0a1bc40cd80b90dbe1aac4e2442d85be010c4a9842d137a0fd481f442d885a0dde2608377177510b621685810bb216e468883e5115917661f288628b732654245898c885b0eac3a742df832e10b410b82df157a16e451c83991f8e38b42c28d83159116e612b839906421d5471681cd0e462b24256827885bf10b416f8197008619cc2ec82170d9e289c0688b4b0b722acc84a87110c32050c3d18da08d9f12d410b8d33013e15da339c6b5137919c668e87730319181e05c8ed08bb312d43e545b994a63c222bbc7e70fe2347435d87e10345145e46889ba85bf0b7c25a842d08fa145c56b88f50e3d145e0cb884d05be10b423e84b5020e0e643a987551a3a1bc439181a51a12038c072904d033604840198e2d027a1b7437086a50d9e06f482880c488fb2afc24588d1156510b6214884c878710b426083d7013e0fc41e1880d01da105a214c58107cb0f5c04f911307e203c4076880885bf010c0cb82df139e169c4de42df8086213416f83e5105e275a1f2c3ab07c90dde1bb833087cb0e643aa86f103361fa48268eb30886272c05c813107ca219447243e59d520f6c4c642df936e1d3a0cbc1970086046c4cb847d07ca290c16f8517036a10a228bc8dd21ea2902214c11b126a292c20f82df0086265c25a84c90f3e145c3a68429085629142568d348a2f010c08d8997096a24d4525841f08fa0f9452184c90f3e1bc40cd80bb15f6161c16f879d1a3a3e34520838304de374c43f42df82360f9452182df08fb046c1f28a4308fa046c1f28a431402065c0218997096a220c43b8a4a88fb06d449a43e582360f94523848511a229121f2c0430236265c74583c108fa29120cbc197036a17620cbc11b149a24d4555811b149a010c4cb8f2b0dde1fd42448a471df63ac42458a410c522ea4522411b87ca010c08d837b032e15dc34a81b511ba081443186070a2e16e22bbc1b50aee065c1bd8863090a1f3c87a8b0314a115de0cb81b509660dec431874309921e743cf87f51bee3f8c4cc42df836a218a0cbc197036a0b7c28d893910ee281a28dc37b0f86067216fc19705be12d4529868d0c522b7a16fc1b5130e21dc4854197832e06d428d84b50aee248c5068a07083e052426486730fc60b7c10b4577896a15dc319c8d114d115de44188d11271146e0da8a048a032cc47954197930e268c2598883036a242a08dc3e5008619c40cb811b0a3615dc3ee83c106fe131c34f85010ca61ad453445018a021f8c528457780860f943388197023612d41bf85170ff21bf43aa8d091ad60e5a28dc3c1096a0dfc102851b0b8a1f4c166819d101624e228dc4c70d3e194c44a45018fb615c42bb411b80860f94338819706fe195441584b3023626740a490950c32067482481df0a020db4168899912ee3b645e683971df216142ba84ff0ea6168c2c187f5005240c428d86330f29046e3d88a531c5a12148188397133e18a42c08ebd02362a4c2bb89768f6312cc4858b0d1275065e1bf899b0f62296c30c85010fc6065a3d8c37f110e239c5278fe30dfa3db424280d714ba1ec424148e7861a065c126ca530499225644a89388ce30f9402184c70ce2425438886191c56239c46189791a2d239e34f90608f2f006433c467187ca250c47387970ce128164fa8a03890a085a4fac4b513bb294c47648e78ce20f04473467193ea281433889dd090a29724eeca030f62027c2b583f71afa2d9c11789dc8ce319c424287e90e122972501c4b5126e220c5308953042e12144facb0314b5250e021894307c9269684a87111c56230c4bccb67013a))) (q (q (ReplayFast.packedGroup 6 0x4c13b811b098e1a7c0b582b90c322cac10a8f2d0ce90b1e16d801304d609dc163851b02d50b1e16d801304ee046c0da82b9a1ea249c8628a2085670594405892a84d72344135427187323dac768426b85b6004c13b845b008640fc13582db002609dc22d8489090a23a409781b51bad09ae16d801304ee116c021903f05b6004c13b845b02360ae4782826791d6406a126c4891379085604e8f4c8027234400941c18fce1fc468e86bb0381082e77e879e82f312d474581791b7d07060d181799a3a06940e1876a82d7121487a8a1c82cb28942428a2682a3272424289ce81cf43d454c40c3901605440e0831e8033202c25a8399209a1d4c3aa8d1d0de234240d2819b00be048406180bd027a039c36886dc8027004c00c816502d6263448481b5131605e441783c7132905e60098909036a262c35a899282d705ac25a816500320b6c26381790722099c1268875041620bc314821514690936133801902ca05ac0bc8391096a131c529848b04d60934758426b896a23b41354267803205940b5817912561b845298a9b1c5a12147588d09072e049418c8417124d05e625a84c702f206d45128a5309163ac41268a2c82f324ac494848b075a24ca0b5c16502d60f0435a8a3282d7059400c829502d606d4515886f144a2c2c1338a9b033604e4159416b8032059449589311536121488f8267024a053c0988581058e06320b2c16b02ca006400984c702f2244c0da89bb096620bc74589cb0fea1a3c34685a30c5206d404f856b118e42342ee82710c22061c4da83dd0c7227120bcc179036a0dd41e3c1b5013e12cc529868f0b46013447f437589160f044e141798916246c1d683c1122105ae0b28019002605ac20989130fe606d435e8399137505ae009801902ca12140b581b502f20dd41e089bc86eb027c6a18afd07ae181c83f417986ea40fa0b5c485024a12cc4ee41658032004c0bc816b02c9079e2b5809f1a5905ae1d684b502d6079c1e38e8b1a3a1fd468481a501ae0a5c7988eb11e0e11942d18e5715450f1e1d682db096a131c45f829d841609363148215813e231c2bb8eee841737cc3f683c71d61079e4ad8e8b052e13bc4a8416b94a62a6c0b5856b013e0fdc88f829d016e053c03e8b4d031905ae1d68d1682cb00640f3816b02ca082c7458297105e3cc4554420b8852375a0b5c2db036a0e140b5896b1026170c0e988d283cf05e400c8a53153638b40f381650732375c7588f6d013e160431480d71d7a033c08e41e7836a0e140b58f05053a028c2b785811e0e3db40bf820b0b46035c40741798032079c16d8179042a34cc1ed87e70fe222fc68e86bb0c25092e3b5911e842b2adc1258e8a82f3121410a81791a661fa438486ce82f338b4242817907322af2125c29709de2a9a0f3c019036a12d410a8969103e34cc4a887e721ea1fd40f34215896a121452981e791da04920bcc0f50831040e2de80d71cae085a00cc24b020e131c0bc810303ce0854051883f00321a620f3c24b020e05e408180130bfa085c0e981e682f3092c2ac880b020e05e410b8485144a43d440f8a1c82f305e416d84b5049a107c264879d0f3e347437887e903321a0c22188750c27447c3b58f6c849b09345194179901612d408383ad144a121452981788c0f0fdc28584a08ab3092c2ac83ad1e561bc43778d1d096a35b420f81070bfa085c7c684850e0a2a9a2fec5010495156679586ef0de2202c08385590b731c2410b45599a3a3e342428a9909df0b345d2424b820e004c12584ef02ca26341d684851326263c20f88470fbd13be79586f90fe6041c12584ef075a004c58084130b0a121410082171a86160416383d7150d13be0838164882f19143bb424b802605ac81f85b91ef23cac37786f90fea1fcc2778385082e092c4eb85bd21b913be2dc8d110e9d105e1048df8856704d488f80411ed909ae15c8a3a842b202c2fe416b91a208540b584171e09085610a810302920aca10ac103029208540b2826b1ffa17e427785538756085a277c48914461bec3414215820608540b58013131626541bd84891fca0b1c10b410382d6040c0b2826b09de004c28081e7042d13be15c8217082f1604163c4c101360f5c1b18416857312142448a3484d70dec135816a820708540b5808100261d3c2dc837b070a07443ab85f901ae06240c581030a5a4322159cb7b1ff90986277826084d70b3488c421f8912389a10ac39102c905ae26380131b3605941c2816b15c1079e81f8485091243d4554416b8026131c6cd8165003244720b2c4c7002606ea081c389059a39c47cd8d01042a3b7c70690790bd601c457586e2802706bc8008012809b131c00c869e802706c41c6818f098e004c0818d652142417434f81652116013425086110fb20c1c2969019109e0aca0b2cd6502d6059482e90a102060e348a8855906da0d7c134826b15fe14b48958da11e6e101a009c1b100263fc4850864d009a087c18381e7094235cc303421f9fe206c42a98606809b13148294013871a004c0818d6502ca05ac8a8835f0099004e0d8838d020635947f890a120ba05940b582b90ab2087c009836d06be2bfc8958e2b20b60b1c303c217098e375c24484851c4e344451a45fd944a122c51645f78ad619dc113870e8b8718b437b8df30fda1bbc3b5424b9df63aa44da40eb8fd2) (ReplayFast.packedGroup 6 0x13400983990ea61d543fa86f1033602e412c82bf095a2bcc2044259935e2b9c0cb423d9e0e168c15a400b809a131c00581ba83cf0b9c2d541c1858241cc7c6419f8ff21bf47588465034505fe0e089c309120ddc4de413790621f5a09ac09f0776421482681311e7e16847db40e78eca0a243e2404182e2063200cc8d90335002e468800b008204bc00c8a25002629f40738a5b026a2acc2608947033e1c2209ac01308b6375c2b5809f07f20fdc6f38ef713da39dc64a40e781ce209c55940e7816e116c6eb856b013e0fe40bf80e7077a09ac31f86250bed04be02680130143269c30089ba8083010400580a114b6444c559812f0dde1fd4190412fa2262acc0cc8131009a26ec52d84b5013e06340a781a30e061ffc19040a1890a02848898abc8143004c05086ef0fea444c5738a5c81431b648898a7e8083002c0268013016e00644dd809f22262acc6eb80e70142358402086ef018734743fa80538a56447a020c19b033202e4098818d02e2059c02940198016004c24291130c0229fa005c2790032002c0208cc32006066c05c83a713b20d2c1cb81350ea501060098a13090a122c50a81e71435002e097800b008212d41cc90030ea641340cd8d1d0fea070c09b8133017a34240d2868d08ca03942d48e208017330c0058e8b096a34743fa8d090d1e1a3423285a31cae2992020c7750185002e083823d00161bbc3a9819b1dca370405c83a713f1002e14a85c5096a34743fa8d090d1a11940208dc10eb2002c7874041896a34740d28d09052a1714020423d852a171425a81070caa418c745868d1a3a34240d284650081030e05480c30ea505e61608178825f004c11e889d025d08f62e284b5020e121411e839904ae1d4c755904d084a34743bf8d09034a1b9c02f831f1c4108f624285c5096a041c6bd84c91d16002e68e80c3001501063fa805f0d1e1a34292823d0e8e010418f82c50dd908f612c825b08a1002e25a8d0900160692020c31f0e8e0b0c0b0401984f200640208cc31d1604d625a8d1d0fea3424818868f08ca168c72b8a2e808309e400c8cc3096a041c0208135047a29a209ac8e3096a0a541cc87530eaa34743788d09034a066458e819a808309e400c84b5020e0e643a98755209a34743788137026634240d2819b075e1f2c020400b80be10943bf86d10dce002a00cc0130032284c24291131429006625a8013026a2a2c3e58018826b12d40838013090a0a743e58134853b12140099113152104d625a83990ea61d548268d1d0de204d409c8d09034a066c0209113114109e6026801305660a742598601131a0b1c4ce823d8732095c3a98755209a1d1c3fa872305c61a3c11e8278858f44242de84c1207e15ac04f8e00857f413409d89c90b4e2672159c04d0566330c35a89c88567004c14ec9a9090a444c4d5414d829a0644226426b9a720e245d78024809b2344026420b841613220a3c16d071605041c3814701360632133cc2508c632d210dc1470792115a0e0c09f11f905e619f85aa82d74004554404d82d601340d881c109661f445128f2b02f21bba0e0c04d036205ac0d787d112b505e63fa88ec809b05ac02681c102f206c40218a5b144a12cc12b8f2b1ee21bbc15f82c10fea2a6460b868c838301340b5817903622894259888320ba2ada0bcc04d02d606bc0d8895a809b05ac0d7821702f2010c0268d1102a228741cc816d07161d4c82687cd0fea04c407c9031031a18a45d7860e809b05e4021816b035e24e4495839904ae01343a9874702da0e2c0b1872706ad05e60b5801302f234445098151200228720bcc16b035e004c4a28151200225420b5c1af0c02280c7f8804282a337dc68980a8809b25445bc88c4802707040bc816b009a0b6c135801304ee010c08d8151134a121410d415185b6004c13b811b008601340b5817904d6131c34f82c702a1086e0a8860d1375070616d80130086345c0bcc1b502f1054622d848502a2104c2c685ad0b9d05e61bd82db0026046c0b58257009a09ac13b84b1008605e428d819d057e086c7b8891882f30b6c0098277090a05ac026826b0086046c4898ae310ee27220b5c16b009a09ac16d801304ee010c0bc898b0d6a264c24289a5131905e60da816b85b6004c02184c70376013416d80130086242402682db04d6004c13b804302362b8c4c9851b090a26320b2c7a712d101360b2816b04ce0c3415982db002609dc242811b04ae12c40e086831a661a142fc858f0b1205e416d801304d609dc258804d165608540a781a31be619a437e86350c620ebc5d6872e809b2adc5e5809f0099099e0b5826b05b6004c13b829d05662694242826685670b6c009816b10990a7616d801304ee05ac242826b08b6131c34f82670292186459586750cf6156c44087e484cf039c0bcc3991a7e05e20b5c81f02ca09ac16d801304ee046c242816b0a3606d413390f512a105ae16d801304ee12141bd816504d6046c0b59095033a073415f81b504ae1cbc3a386fd0e423e3480d905112ad05ae1bd8267060606d44b4416582d60b6c009811b04d609dc258845b0086131c40f848502ca0dd426382b310ea0a720b2c4c70d3e059416387cb146505960b282c78c32418459542b990223f8a0b5c26b05b6004c13b8043098e0b1c15c816b06eb2cac461897903750ae616382db04d6)) (q (ReplayFast.packedGroup 6 0x9dc08d84b51dc616b43fc87ff17161c0c0ab8f6d090a038c40981a681b309e406c827d090a18ca06cc27d003209e420f8197096a13245ac86bf0fbe1e743cf80dd01b2169468e911f08ce1de41fd86f103320ebc35b42798032386437e8efd1e32386438187ff1e0e16bc2d880e10fda431437e87e9053a002c43184850c622a2c47182e6803309e449f827d090a2c2c00c893884f309f42428279063b23444b44279896a3b8c2d688730ff22e2c1d7827885cf1a0c34286090aa21e6213cc27902ae205a171cab9058f221c00542c5840a002a152c485091229ac2588b0d18f229da14cc485091223444b5427d90c6002a12ccf3311a2096210fc45b098e087a12ec4870c7909362b582b50c5d07f62de80d71d4107262b6867b0cf21f6430a84df0392176a0f2c29903c907de2c9822709d609f20f2c2c1065103961ae81e4819b157c2f140a1836a002c16281fd0142033400581f7018e0c0c00a80e4847f065c3008a5a82bf2adc2428abc81cb12d4263869f01ca132411f86ef0e2a1f9c0f3824d03321a0c3428ee30b5a17e435585870b9a1fe45c59061156622fc4f6827902be1daa072c79d0f3e34743fa81c30de21fa47b6911f1d623c1c0f3819903361a0c34280e301ca04842f285250b5e00cc27f8636849b2adc24286d904ee2a0a11fc7f50132030c7838abd0b5a297211dcd1d0fea21b47b6883d1e0d07f616380a0802b00541f2415fa29a0b9c177872f047608fc12e805b03fa1352050c00b058a06bc0af81f713760284242827683ef0c74005415f801606bc06682e3060612cc005831f1b16057c1cc87551c5a0e844d4415f8016034404f811d01ae033416d824d07323f1c3a987550b0a1724393815f1cd60a9471c81f704f50c7e0cb860113390c0e068859d013e15ac594908c85c7002c5798d82849b180446889c8819b002c16280cc8297008c17140cd836a0934005814b01a2367c55c8601090a0334542414b858e06d400581af06060b6c0a5903f063b03446cf4303849a06bc4e18303073241343aa813b0de200644e542c7813e0e648268753026219c20d2c7e70fe2347435d81a511c2066a126c1b50499005600a82c6849b09342448277105e29fc1e1848b14f9093618e824d09120c7c245832106463abc7844323956e0f0c55e432194ba3cbc52d431f896a027c1a68d1f029e4394826431d836a002c263869d091209dc18f424d849a06bc417831c849b0b6c0d7824d078620bc050424d98d6093218fc64f0e510c764d3848904ed0c0e0d789b085c72d344b842e1818e2d8a163c43510190b1607a80d1013e0472161c4ad16e904de2af8136856b16642b0417da0ba05f2159c38b14f1052e22d814a853f065c524429d84de002a13bc2db04ed0996065826482370b6c08d40c7818e2d2a130c223165d07460c7887c826f175445d40538dfa014a064d1390fad002e468800a809b0ddc10b400b83a20324026898d10ea004c509800b146a122409b400b83a203240098a13053e24ac130804d131a002c34a829d140e386419186fc853b1a541c28f67205a0d7c2c282e10fce1a12130c0c9009a07444c6829f125612d40098a33083e3ccc2648e7b0f3a1e7c2c38a130fd21a0c378892b10ea066c0cc80bf017604cc1738d1d1eda09843a341d181920744159848b05390ace3008013090a254c50a429d8026180450d41d183a20324159829f05390ace25a800b002628640da8925083e1324704879e853b0b0c25a86d90dde1bc42428d1d0fea1e7c0d286630992035c2d1841f1cae28e20e8c0c9009a004c300898882cb220c54540c982ca074414f804d00260a740648f2b0dde1bc406185b88193004c026829f03a2059414e894512d6350424480c9042d0a7648989a91e561be43f9887082cb074414f800b009a059414e8877096a3cac44186ef01860264564429d90ee0aca0b2c913056a25a40b28adf0bf218a414e42b59a661f9c06182c6856720144e441d1858a0acc15a804d0026140438d81d0856b004c159829f05690b1614f8a0285670acc14f848512a6085a15ac60105690ace14f82b3058a3cac3778485058f026410b42c580260a7c15982c3129634cc3f3848501320492159c013009a0a7c1598601100a26ba161c485024a2cc436c42bf8c523c9a15ac48b12990ace300890c853f06d4005429d962a1a0a149c09f10ad0a262428ab684f311943f640eb839e03aa12dcf310fcd04be2b8812e84b312142448ad083ab15ec2d987330f8d05fe2b5870e825f028c5bf83f8822712244e540eb86820a4a005c04d1a2e03ac00580d7022612d409781a51dfa1bf2097c0d703a9044e08980eb009a05fc09741d580263db437e8d1d0de21fa40cd81d50db22894790905f0d0907567048a7c822703ac0098113150618044688ab68227013400580eb11a2004c050811314221804512411381ae044c0ea80f512b9075625a825904b622fc0ea8a5a84b73ef436c4259896a29f454d81a483cf065c36c8a5a826b03b4078842d038a0eec2188d7e81d7013426381bb0016035c691825901d6013400989890c0204d44c640eb8016035c12d80eb03ce4152075c1970966095c1cc904d19de1d4c3aa85b10fea1c9c3a39031053e0c742f4812301d5096e07a800a83cf1bc40cc87e9229a079c341414182ce050212cc00b01ea) (ReplayFast.packedGroup 6 0xf6c0a387cb142e0a7c6c68e8a8177002c0db80df015e06bc0a990630c020f6c0ab80f5017612ec783868d0b46057c0638d8506b605543988a89067e1bf404e8101154a068c0e28ff882bf002c50f8639146d02ee00580bb1399055e005812f09761f2c3468a6d0c7229520a9c5c50d3e418c1ed815701ea0e240af800b104a08f41a5815313b5057e00589cd132212dc34785a31b09055e09784bb0d621a32097c00b139a42fc4d040af801606dc06f81af02ae2a3c54a89ad0606051c0578e8b052a04bc11d4157801606dc0d788d10c022b1c45589c6829308ec3a9414780162a3c4d690f514f502be25b8e8b1a3a1fd488f8f6d1d623c1c31a84670ef202bc0ea40df81be051c0db800b15aa002c0a483db15b1052600584b70d3a2dac0058149152d051e00582f7036e31ac54740df8016051c63580df036e2b5206fc14718d606bc00584b7020e06dc4ea8a3f120622f441a8ab114ea037c6c680eb2151051e0a3800b036e2a5a0a3c00b036e2a3c45181468293418c78385a30bbe161476c868501d602740d241478c5612dc76786d30ff21ffc378870316de0b7c3f64133826633dc678865f1a0904ce2fc865719ee1994679411b8016285c3e48a308227002c3108b9882172e3c650810f174d03ce0868bbc81d7002c1e88ac315020d3c4f840e38c0618144f14019801600644a440dd8cc2199465140d980162d6a061c56d22461d9c3ec843c817f12fc25440bb82a226e2041c00b010502861a1889280333bac4b3401388d2002e00c800b002602ec85e800b00260374258826f05b6030c41780a1161a1152050c0c301ba0c5c00580dd0026030c24284c7003201d434f882f04c6028410280bb071a02fc1bf89590ca60362061c00b0026028410280dd003201d4263869f01c6030c31c848916b2107c0af848f1589030e263800b0026006403a869f01c6098c050820501760e3405f80dd09620dfc0618a9e81c7002c009801904c6028410280bb071a02fc06e807506fe253c6fb848914a6258c329895a8187107c57d84c90b0a1e7c4f786f1033602e41488071205e0adc13284e71ac902fe1bf877b1f2605b440c865d201502ee00580a10026006403a8d168017028405f80bb0032002c06e80c306fa3d9c46884dc818702fc2e280c30caa037414e80bb08aa037405d85b68187002c05f859d0032131c34e902c817f234405d80190966030c4a28a8b01c6059420f80bf1425038e4a28a7d01e62a2a061c48501b902ee05080ba817f11ac26440bb81c6006400580dd0962121407580bb06fa3d9c2bc87310ff21e7c6fb84c9083e02fa05dc0e30176002c2ce817f003102ee005820501d6037424280190176054440580f3017f23445539001139102ee46880dd096200640af80bf083e13243ce80c3017503ae06e84850016006407581b10af2234408d40eb8016055c0f085a30d6a2bb418e40e381c6234406e8485001600642bc81b10225038e4688019001603741028489090a087c6eb880b02a205ac08940d992a203cc55340bf81ba121454c814902be18e420f8b588177400464240438bf203aa00cc8d101ba006405f81b1001612c406c8019098a02ec021848514b6054415281e120c629442d1868d071605b420a88370c52216419d854300521e940be40d981b2042c09980190176041c16282170086038c0a880f3028e295a071c133017612cc0718a608267041c0cb813304f9065e05d84b3083e13243cf86f101e6079a099c0bb090a29a2085c0bb014224fc35a893681bb028413e40bf817602842428938817703640cb8107053a002c4318ae301ba23440cb8ae30032010c083800b10c61224242829d09660a2417188bf033e13242b581a70ff21ff43fa86f10fd21cac790819b03321a0c342872f017e02ec08581330bfe182412f85910f7a1a9c35285b10405069e84d868e833f1e743cf87f50fd21a3c34686830d0a16c42d786310c12162a0cbc15711a2028400588630032010c0a8829909661f2c24284c5102625440f090630eb60e2c0b685a30b6216bc34684c910b2105441b8631084a0f643c084f50051055e050800b10c6234416741498142002c167886281b306c400cc0a10016006406c81490b3a218c2428f3f1339052600c80d9029231e400541498016218c2448205053a171408d8fdd100e321406ec4890732311422a87550c6218d422e81e11e7a16bc06e411b90c6121448940dd8fd21bc40cd86830d0a0ebc0a440d98016218c06c8efd096a067a06cc01902360374163880b047e002c431837d21ea03641d48a5081bb046c00c82c71c321bf437887030ffe12d434785af01c21fb429285a30fd2002c431859d091218c422e874d01ba177c34a88e903361a0c3428149817613fc31d40dd81c21fb43148e190dfa1fa406e86830ad6439a08dc019058e002c431821f21ea254446e88ab12b5036624480d881bb03843f6862b090a202c55c40d9890a29aa00cc8d10032036416389c881b309f425880dd01b2038e20f820a81bb09f406c801915c612144ce40d984fa12cc00c891912163b8c3fc87e9090a2304489401981b2046c13b80dd0032038c581825881c7386424286fd21ea004c1bf8fe3154d037606c811b1e66046c00984b501ba052477185ad0ffe2e2c381814f1eda399406b82650c1e063206ec01304de)))) (q (q (q (ReplayFast.packedGroup 6 0x6c40c081af00320b2c6d1818b06ca0d6c041830507f617e45e642cb8b0203e430741d187261d4c3fa88850d15013e16383c7074e0bcc173403d830205bc02783d71bfa11fc24c84a5086607440b18d4d0079044e34e8112830306c40d9818112a6002a164c2c70c020e9a0c0c1b3035e3fc44a98180826f19dc09b8674830306c41fd842302de029c2d683990ea61fd4393868b0c5211fc0c08d7d0452109215cc2df167e0f02153c46108c630fa146c1b700a50a1e0db80a7814e24640d98412814f029c4b081b90825029e41183991d663f1c3a9875509fe34743fa86f10336066401984bb0d1a3c1c88f8f6d0a4a17942ba805f0242029c31b417782ee3ca4012425f99b21c5c66a424b859a1d4c15c875483f709f40e782c482d30f0c1a082c482cf3cfc143415f8956232c74a41458cce0f6201ac03515d60dcc1b080370b0a0a2c7b940778322128c2538193004a05a403b847a827f23740a083fb027e05141c5816d02c603e41c380ff038a063401f86ac828b0ca47b686fd0de241aa09fc0d702c60ca407081d504c60e2478f41358c7e0bc2093c1b5063e020c198837d0c021cc41d787f9024e0cfc6fb83ab06e9049e18f8083066218041d7837d04c60e1479f85850b3e165c01b86b309424334014411986fa0cc402688dd064203ae30083af10b604bc3fc87f50de21fa4790819b0d0a2cec397404d86460cc4075860116e601341d740eb88d20c7a06cc67718e2159c5bb40d188960b2a063cff305310066063844d0032020c0f140198032031c226834701061092063c019018e03447e882c481a300641cc87530fea3b3c10b83ab01b1031e041801903c60d4410282cd037641bc211801b05660dfc0ef8ec12052383200dc3990ea61d5439386c91a1d00661fd8019010603aa00cc3fb0032020c226401987f6114400c8b1f037500661fd8083058e0b9c00d80c702da0e2c163845101a200642ab85630b29034616a83390c8e02ec1ab40c783aa0fec1648328803707541fd82990182095c00d40c58ff21ffc3f686f10fd21c0c754824a81570c7417380bb0191004e009864d19c9014e05580d1018e027c00a81b5023a02bc02940ab81a20dfc055886502320314203846b0b3e0fe4842889b05a215ca062c0c701a2031409a8119036a03c407a80ab06fe049c0d783bf077a36f4012830100e2227c0b3813f1b760e3c1bf8c351b9621e4459413f818e034406280f1077e00941bf80ab1b7a06d444f8167060a0054029886505a217ac21e80130d3a33ea08cc0c701a20464062c11d0312025c7b784990f8a0fa420240ab818e051409f809705c20472029c0d1035e014c256842d080a2c940a0861f02be0f1a029c0f101ea07540d7832901a203b406b80ab00a6207414683030b0a20e2055c1af065203442038585155a4292029c3a703aa041c137831d1b42005408f835700a612e42158f9503be1bf438082070de21d343958199033602ac09c80c50d9a1d24352857b04be07ec15342d185a20eda048c091013a087220bc08d0d8a1e0c20b446b81a21674203419f8cce10c20cbc19f032e26ba005c00b11ed11a60058b5688cf002c419445d80161382044c00b011111560058b3288a3002c350400d80160032226c00b092d10f600590068863002c3754429801622d2213c00b1035109600589548847002c49e44218016282a20fc00b13411066005888c882f002c211441580162402209c00b12e50fee005895e87cb002c24643dd801612421ecc00b09250f460058a548793002c53d43c780162a721e1c00b15610f060058966875f002c4e343a980162a921d3c00b15690e860058a668737002c5674377801628da1bac00b13990d5e0058aba869b002c569433f801626e2198c00b13590ca600589be8647002c4ea43218016274a18fc00b122d0c7600588c88607002c56042e780162b0a171c00b142d0b7e0058948859f002c54742c780162a02162c00b152d0ace005892e854b002c50f429d8016264214cc00b14510a460058a3c8513002c518427d801628fa13cc00b10bd09de00589fa84b3002c4f2423f8016277a11ec00b13b5087e00589808417002c4f54207801627c2102c00b123d080e00589fe83cf002c21341e5801610820f1c00b12e907860058a7283ab002c52f41cb801629d20e0c00b1599069e0058aae834b002c56c419f80162d5454a4197801606cc54a416b961e118c5b641658cee1a6a0afc00b137e43d455d41578cfa19fc01441118a1a386a00cc16301f203fc06b81af0716063c2f7802505a605045d78b410c52055c05c839b04a637d4040818b0b460acc10b84b70d121fe43fe87e90db6044400c415782c603fc07c85ef004a0b4c5a0838b175e15040b681570482062c14682070395055e1c5818f04a6078c14085950bc618fc34e40d98d3a03620aac00b12be255419f894881bf002c08380de82a7002c0838aaf13a62a5430090f50aa62b3206fc9a114aa0a7c87a8601042e0cc45334053801602bc0d789bf14be2aec25c8a8100a616b4771887311de1fe451485850fd23bac6c18ab480a7002c0578abb1582037c02941018c7207040f280ac81bf002c54083030175014e00580af035e26fc52f800b14522a0455d860117422ad477e80528177002c5b98ac2815f002c05781b7035e02ec54789ad096e) (ReplayFast.packedGroup 6 0xdf43b781b10db201b409d860b0dde1bcc2c28d1d0e6e02b47b38b89039a0bd4160833f0d5e0f42056c6d90dde347419186af01432b740e54089836a005a03ac00d0ada1f640e0404f8cf208e42b68b42804f006c00b80270362020c1e48c6b078d009e00d80170106009c0278605058e125425b803d059d013e32a8027002e1a740418019003601d402783b3042d013e261816f009d01d65e682c8809f381458d8de319f1009e0d8801b802e020c00d8331067e350463587e7065218b41a182c10fea1cec05087470d160c9420f82551e2d006e00b8083003610a402183c8803743ec00b80e101ae195404184690036445c3f3401b9a820a7c4138146802f005c00d81ba802f005c0f1801b063e009c16f842700872dcc0644027804e109400d881f063d009e00b801b063e0c340f18427011244e40628eda8037010c00d80268087009c0d883fb002e006440c8629032d009e0d880170032069200dc16d02a60b7c0d883fb002e00640f1804f07720a2c78d4017808606c400d8425002e010c1fd802700ea0b7c01e8151024901d6056820506fe01d421181df1d962c8444840ad87f60d140ff81d080eb0fec05481530f95009e021801700360fec212807502aa0d14102856d057a077c75f814b16be235c2c28685004e1f9a03ac043003610941fd83970ea6009e3fa80ac8037006c00b804307f6054c3bd82df02da0e2c831868d0c520ce41ae816315e6046a00dc1b10085005e00b801b0845005e0218153002e02a40d887cb07f5006e00d90010085006e212804303620fec1cc8753007a1fd46fb8124802f010c00d81b107f6009c00b820500ea04940b680c3103218a462240c38566081416f834b167e073c1e0840b114a302203ac8d512de0ae2013c043003606c41fd842500ea05541a28205004e0c5c0924027871a16040b781ad004e0ada03ac04303620fec21282b300ea21747458ed9018609cc81a40c382f20e4c80882de80eb010c0d883fb084a054c1af83811e362f3431486390bf2085c6a181368037010c0d884230566095c0a983fb0036109405687f90ff61ff4400872f0e7a1cac35e839506260c44187807511b64092056cdf70302085a03acb470d2101b636c8d510d0d010e18f84270086108c03681e1015101b60dd869500da010c18f807505660df43e08def0b3a0d9c0e285e280eb1a5416f842304ae093405680750df902b67b680d70976068c0a78695015a04940808425070621640fb80cd028502b63a88e570b6a097203ac6f105ca066c36c858501721b7c1e0406d8086108c0dd831f084e0dec0f080a70d2a1dbc21281bb084e0c7c021842303c2029c34a837b11520d940ce83c100ea01b410b4075884e078405384bb1f1a02b40ac86fd0b4619a43f485df0886411a036c1bb084e0c7c021842303c2029c34a8326808706ec18f838500860eb403a80a9056634cc40f87e70dee1092021c1bb063e010c03680a904b615e42c682b280db0c7c16f8f670d2a01b437786d9078207dc816406d86be0d741c284bb1a3a1fd40d18f6d029e035c19c90911d41010e0dd831f084a0a440218d1d1eda3e3408140439ece0df41598695084a0b7c377873503321b6409883c100860494061806d06820812021c4ad0d2a0724692804304090a4618f80a9070a1bdc3f385791a660aca0f0c873053507068498a08834f416437785a30fea1a420d2c3fb0112065e78d8153896e00f409240a9834a069c0a9834d0382029c6fb88010d7a07840d281a70606020c054819683c3054c1a681b1034a069c87a8320838306d40f0415382a607040f0c303035e0c840d281a7052e0a3414841c1836a054e0538083014e00f40a981a583c20bc40dd81e106060b540cb860118d60b840e0885b034907860da80a707060bc419082d5032e105417981e11e6215e43778f2b05210bce35780e1111e1bf486187e90b5e16c4342868309fe388c2ff855085e306bc05381b100150b86057830285ab020c05381b506060b3416a83211ffe345488f8eb1029e18a46e4835b20250b5604181af014d0b2604182c885a7136c58842d19c22313a165c21f069e0c8a147cccd0b92333a071c0e313f2182c4f3425b84b61a1205fc4ab017d0a2e10b86290939074601e8216838b1ae42b68640831f119c813411b86da0b4c145828f00920cda089c29f0db20e82027c3fb07820b2c09d82de807b06cc08d8113031606c40c081af031e0fec22881d10236044c07c803d02de130c0e2804f02f6183a0c7c2d10237063c0e881b1030206bc00c803d05aa0b7c22882e102350b560c78163030206bc7f881b105c20b540e583d105e60e8216ac019072e0b543aa873907510b561cb87530eaa028437882d485c3063c0b181b1030206bc00c803d02de130c7028ec907c21c6422b81311815063e6d1836b02c606c40c081d10986063c3b4804e822705bc089818c85a3044c16842d58db20e6a168c1d1036206040d78019007a05bc26183970eaa1fa416881e31a820b7a168c451038a046e08d80b910b9046e1cb87551f0e046a0e2ce051d92115c6f184110d3a1b5a08dc4070b3a046a089c0ff01f206c40d7818103a200640e281128597006460541d1835e06c4165808307f607445b284f11c0d07461658181035e05bc04481d109e206320e8c1b1035e060400c81d08597)) (q (ReplayFast.packedGroup 6 0x1b415485830a86023c01440ad8b8e049c147408f86c603d421b80bf002d01b6011807100a23a141f483fd1aee017c1b1402387ae01c402888151d0a0b74002808f01660fa403e8d77004603b40958024804701c40288e85102a0b7400283bb016635dc207841100da161406b807d039a005c26780d9004602d407c8eff087217b42fa8677026602b448d894112c6430c5b885ad126637d405340d98daa005a036c0710a32014440a8e8505ba0014059854300fa35dc20480b1022e00940368de48167088c1f484ab07fa1044059408f800a01c40288e8505ba088c1f48815011e04b420880d9017e0ff4059c5dd0152171c20b80f2811f01447428d7d011e0cac6ee814f000a01c403e8815039a009405880b510d202cc6f3887b05fa19dc09980db0812161477a893312822dc44b140df88de11d457440db81ae12ac1fe801704fa072c0748257064627f40d040b381620a0420484ab01da005a047c2ad065e35f2002c07100a23a140598de7010602fc1f4800500bf04b4095400580a20fa402f810900fa009407c807100a23a141f4805f021201f401280b501ee02cc6f38083095612fc16d83bb05ba042c0838223102a036c0c2808f05f622241568d7d061a2ec469684110266085c1a987410e8a36943c1833d0f72037c313800501e72e445c985cb172d037e0f2854f1876119468140db85b6042c038818d08de3bfc21c81830f4204cc274830d06a6036c3a08da50b8a1e0c3dc81e50a9e3302059c07100a23a1428c854307d2017c0858109020e205406f80b50166126424f80f70b3a165c44d8285074617b42fa83790cee07c400c816500e9037e742854307d2042403e802500da02ce08484111bea103c05f8ae90152049c2e38627021e2e4a02fc10700a23a142a1807d0a3201c402f80b1004a0ffc7d78d7700db10dc20881d680bf014416e822307d2205406f811b0cce03cc1dd807100a23a145df8103184a017c1f48b9100da0b7406f88150236199c1118e1d0166153c3dc87bb0f1a0cf41ee8e3f08b611945fa8f01199102ce02882dd07d2040c200881502361714093896502023d640418815020e3a1403880d5016606340dc82fb05fe22241578165065a35f2080c05100e214641f48103023101b602883e9102a046c20084bf00da103409340f381e6043408041278b8e172c2e68cd682372f045c9810d198104661ff810700fa07d43c9828304fe150c03e818d025205340f882210901044e2ee8ead015101b6206806c82070b7402883e901be088c40a810317222e4c33380f3880203cc5ca410385ba0144742807107d2037c1118815020633045df866700ae06145fa8e3f0d8e0cf43c687bb028a0f742a7843b0886116c2008cc707fe171c20687a082070b7402883e901be088c40a810d1782199c080c401178603ce2e6854f01d71edc073c78303c9037e65080f3171d03660968d76819b328c65085cb194903260298016818b16640c381571a19030e0fd8202815b0e741cf83788143014c02740939ef202a203fc24b073101d624c8b8c80db1774054404d809a18041d0404d85b60e441d580af03750126024841f0832010a024c1b118d6075200dc075036a013401381b1003601b400b804900fe1a540548093067e43141e84093803606d400b806d03620134049829f01be0d0459b4093803606d400b804900da06c4026802700fe1a54054822303f2431419880ad068216b476b8ca480ff088c0b483230786072c07081f92039013603a8049036206d400d806d06fa01fc198804d015203ac20f80a90b5a088c1658323194a151c26c8ca2809b1a54026407f80fe012434a806d036a005c05080c3053d01fe02481b5003601b400b80a900fe168c0da8017218a01b400d81b1044608ec37781131b3e2144578407f815243148618f0701ae1fe43788113028209943078f3f07760984073910d0cde2eda00dc1b1003601b412c81b5002e012410f807f218a1abc05486fd0d2a024a03fc579047d006e03681b5009206c41ce807500360a7c20f80c50c020e8425683ab042e43d41e8814100fe16142cf85970d0a071c06c87e7042213b203fc1b106fa3f0403f80d721f21fb40b882be818b006c03a80490362107c0da801700da0a7c23480c388321a5402181ca803701d402481b5002e0e740d8806d06fa006c34a80a9218a0cc408c8601067e0ebc25683ab042e04bc75183b30ff209542fc914d1a6a2d3c59a82d8803701d40d8806d036a005c00d80a18d5e1bf43f48efd08ce1a0a049c7e90de21b646a08efd0735006e08c801b064501fe3c981710126083c15d833b066a094403f80710be60dbc336853308da192203ac1b10af2049a036c1b5009f020c00b404981120034083807501060df43b781b1003602847b387c1083e0d941b3806d0976013c31484870b3a2e2449680b90092066c0d381f280eb0df43b781b100ea229c19f4075820e06c41be876f003601d4453832280eb1f04061856d06ce0d941be876f010601b402787d9090e25fc03a40c3820e06c404180c3043e096408087c100da0da410b40c386fa1dbc14a80831f4608647d08e990b3502b6198834118f901b61be876f036206d400b801b0106030c03682c506623d9c3e080ad053d030e0d8837d0ede06d400d801707360ebc7b387c1074202b61b38f1480db) (ReplayFast.packedGroup 6 0x210406d82bd02f9013606480a101aa0e643a990051a3a1abc02640d5866218041fa811281a31a147548585074e050416140c78de21fa4397819903361a0c7548033024604f42fd80d0815b0fdc00283f8811706bc00b40879862118c65f407b8d2a15ac3d38adf0bc203f415a80f680bb111c467405b897a34744018f6c80b30d8c05f80ad0d01015e20085d707f10126134826301a9011e0e58049053d00c606382e6805b1c4c3c8402b8056311c0308b8300b6310402e8c4b0a86016460380030caa199432f8c5508ee315a015c003023601845c18057005600b4627800300f601845c183e7189200c4239808b18aa1b1c3c68128805700b46278533000601845c18223188e19941158c5518b2310428485eb18d2175c014802b040239da016c3a5000500ae03080571705000e0308b83005a301c623804704a6000c1868315188235bc02b400380c22e0c6238047189e08dc0168c0700b2000c045802d180e011c6278c470d821c343b08c4100c22e0c363878d07ba118c62582531cee35bc11b833d0f76153c0438c4d07f217341688c51082216fc2888401023a071c0848920800701845c18c47008e313c11b802d180e0164001802b00622e8c62480df189a100462885cd0a9e1ecc3dc87bb0dce369419e815b06aa0234086907a81bf38bc1ee408780c22e0c6238047189e08dc0168c0700b2315c72f831907ba1e243c886e70d960584001808a808f311c0308b83005a301c02c80df18ae397c22a831918960f741f387890f223124626870d0dce1b2c018844f063605840438c4117b6047c087810d00fa2e8c5da80470bb1037e0308b8302ba037c1f38c49006204b462a85090bd6187421d812a81bf01845c1802d180e01646258463026d00b60308b83005a31240188119025500b60168c4f00c22e0c1f380578102312a016c061170639f406f87bb005a015a06fc0eb025e01841dd854516322c5c2a6854f09f213dc62a8c5107ee037c1fe8c4d0f421034168412f80c21514291851f1882315c1298d88805b01845c1802d0289015e3c3833d00c22e0c2a2808b00ae2ed4097805d189504be208812e81d715141fc806180c20fa462583ed189e14840758c470cce04ea082c5cd08b90186030810507d604ca082c06118960fbc08285270a5e314c6208245188e199462a8dc318b104662208144820b312c08c87710f1a3124075810508820f92030cc4901d6052462580610277046409d8770823303ac1e64061989205241f78c4b0a5e31041228189023242d4030414987d6313c0c58bdb033e311a09dc78d07b904ae1ec8d63076901ee32a807a81d7311c22d8061189a04ac62583eb07d210446278c4918a60b4433384fb0a3a03ac2a4407b80f604ce1d28c4e825f313416881e480f701ec1f58c4b0257118c0c48c0680f701ec08dc12f18ad01ee03d845b188e199408d407b989e196c62b812b189e0e9403d8c0708be313c5c18c47036e094c0c68237124204c40d98985189a043c0868fbd032904ae62783a500f6301c2318c4b189e04ac1f48c49086204160c58bda80f7313c03d83a5020a04ae5c18c4f188e094c11b8202820b028c6c487af040501ee62783a503122e0c0408c4b07f2313403d8c4f188e06dc12982371b122484087810d17462ed42ae81a90822379405881050802355a08dce0318a9020609980810446046c09541278a42198409d40818102301c231812a8103061402e8bdb005a022c363878d010231542218126810304cc04083cb07ee01743608db3079e116c701414780ea15fa0a2c18517b504ae099812b189201740408145188d050e3338142828b31641e583f70a1619b41e787710f1a0f741f28665087635d462a41438a4204ee1ee8c5b07a904de1ee87891b660f3a099cc5708aa04be32f8c46825b10fc70a8d6307b104ae1e5808107620fc2094c3e50876212a093c3d90cca311a08dc463180e36243f541198a4e14bc62983d31881045e3518c58822b2bd42044113822a044c4dd411583720eba089cb05075d04460a4839882170b9c7678356820708f41ed8206820312fc00b40f78bd62e12079c1930322183a074cee712b5008e153802281b70e2c0bb40af872202ba06cc115160d02d629b81108167055c279404d809a0a7a047c00d002d01c62868fca80db118c2308c2e80bf14cc0f540519846119465e4023986e119467f400580e20144742802307d2001408e807d102a033c200806d00be103470e40058046001400b8ead011e02cc5cd85430a3202cc0148005002e12fc02884ab00e23a14267808f00460b7403e8815039a1a5c2e987bf081202fc17c83a3017210dc09987931282258c13889328167001400b84bf00a212ac742802307d213a42be8f4300be059a047c023000a01c40288519011e3a141f4807d080204747798017004a12fc57484370a763ab2047c0710a3201441f480b303ea036425584bf011e06340a68e8507d2063425f8448811f01c428c8051102a3a1416e80050412023c05981f501b212ac0d9807d0169036600280c8816701c40288e8507d20b7400288150046082404782af055601f4444818d01b206bc08e83d707fe02ca06cce8500fa005c25581b3016b0f5c059c40d13ee060a056c4370941023e2ee80ad050e02a2036c0ad0225008e011851900a201c474280050562))) (q (q (ReplayFast.packedGroup 6 0x2a020c1b9001500f60d9800a8067133c005402f899a002a013c4cb0015005e255800a8027004c00c80168027002c25f84ab0b8a0f5c86e8e370b7e1a6c5ae84a110f20ef400940198faa002a00bc00b0956266c2d685c50ff242fc771868b042e12bc314801709060f5c86e85bb07be2d74204811511361ae40c49104802f002c2e2869b1c6d00566c8854c80270f5c1f7400f8a0e14d2006cd79001700340058017002a00f4019800f013a09440568252801f003400780a90016005c0818cab19aa08dc04f8b9c801b002c00b81b5001a004c111800f004e002c35180b50032045c5ce8cab005e02343618d710e0e07746718e7f196601041f38ce5197e197c22a40418ad2009c021800d0016005c199884b042a378a009c00f004e1a8c00680b5003214dc6368cd9022e2e7400982311955009e021800d0a6e002c00b81b5007a011c0488571043a39dc013804119562e7465f805300e208c4040404780860034104800b002e06d401e800f0152027c02980f5020604746558b9d1f6208c4015400d8016005c029800c807b003c34f400d801a00f4005809d002d00f600a800d1d02003c01580a902061a7c07d400d807a010c00a800f0d3e1eac2b8800f01520034081802705ae087a01ec00b002e014c00a800f00161a8c01e8223173a105c665403d801e02a43d58102804f003c054800d0016087c13c81e1047d004e005800f0152005c2c6828d0479004601584e5044a08c45c3400f8016005c0298013001e011c01e800b002e009c008856b013e08ba008ce2b1cee01b41f98e6100223d5a036cb2d1d25009e009800f008e00f432a800b0b8a00ac0138233046201ec73b806d17260c2465b90cb19a6079c3c2878d08c20f7203dc01300da1eba009c015008e004c01e800d040e044410f40278016005c0158d4b001632842e2806d194608d4013406d8ad6003a023c00f02fe00f4005801715de002c00b800f008e084c1c48227016e2ebc04b80cf1ea9011e0058a59002d00f6007800b007a005a007c00f00870054009400f80160224007401580160222007c00f00160b9c0068329002e005405582c7059a3e6c79887e701a10056019800f0532075412b82e7061a00541ab810b0176031c3fc403380160322007c00f0722002c0098017006602ba007c3910026002c0078016807b027401e401b89820312009c01500361a74009402783ce140c046401b8016005c04f800b00361a7c0548015002e014c01380431ade42c40238f550b1a0fc42008cd88087010c3a54047801a0a7415290f506ed010e021802784f6006c34f80150f56009a021c00b002e014c05682431f623d54858401b8016005c00c801b007b241477b856d0159006e00c800b002e005457790b10036009c2b58c94804f003410f820b21ea09da00dc00b002e014c71582928033002c04f8016802b002c00b911301da0052006c08b001700340d880470086002c00c8083004e00f4036802b037a030c00d86ef1e6208ea036c10703de2eac5c08e2903da1c3c537403d807a011e005807b0019010e005800d00f6010c46f800a8087041c10b8043001a01b41c180190106074c02380e116d2223c13e4043808600f2036c043004f002c00680190106041c0138323058a09f41e18f2b09760b0437786bb11e60d6468e804704aa07f47b640438362003201ec019053a020c042833080370064041804300d9006600d800d801a041c1fa807e801b365400c83c7020e01fc01e82171bee3bf43fc400b8152002c00682db003606c404990c5020e18047bc828908420eac10b90f5054a3cc40e986ef0fce102c311802a812702a47bc829c801b020c00682c70036024c171400d801a0e4434f40b1816235e2050c3a715b62ae405e80a114b616f469383a70fea016c7678ab2817b06dc1d340a192b61abc38180a10ffe2adc05e8ab909763b3c4768ab2817b2cf41d340a18e061ffc7844099886a15fa007c09f02ea063409881b71052003a047c06119a22fe40038ca6801f06d40c7800f05ce3bb41d340859fe60c8a027c4431ad1013667483ed19cd00c625090dc803306c400c81af002e01341738451010a013c1638d4100621fc42ce86bb107500660d7804d0032021476c90ed10b901360d88099010a06bc047804d027d02668008085035e005c04c80c107ea0a6204cc16d0716066c37786f10e4e1d541cc81d51f920a62047c1af0d3e023a042c08b020e06c403fc07f009e06ec04282c707920e643a987f5007a37dc10b4085802e0b2403f81bb0c020ea40a881d080ff013c00b808500fe0b1c688804d05c502161d38d11009a0a2203fc6d90de21d541cc82c9002d01b679582e280a301b402840559b221522019c04d01aa171404182db061a00cc03f829c80673a2c0e187f507323acc7e3875509fe16243788199033600cc13a827300561d1c09185e70e5a1c74360875f0efe1df422281e70a5232bc6418e2b048200141118b91010a32d2007c04f01060b6c02a83db1d1602a4007905480ab03540268e8b01320a72007c1c3061a1bc43f4819903361a0c3428131006602f413a82730bf205ec0158747105a048c2f3872d0e3a1d7c3bf800f088a079c02a8caf1b421464076841c809b013405080d5835e013a050c03d035e005c10b800b0b3a058c07c80ff1e7e3acc62284670c52) (ReplayFast.packedGroup 6 0x106a01fc189008200fc021833b045227a401b897a808707340c5804100f6020c006875d01720c1c150865913c100fe0e6801700560fbc07980010312011c0c580411ade014c73b830d0066020c0068389009200fc3ae82a1011e037402e830713c2344448e403f81ca0ce45d7870b06e243f201cc02b031600e401f403b996e118c6134039808e0fa40c4800104ce085a015c047008606241f6803b0146116c1f5805100561594169402b808a014429980210ae61954220801701061014458802b007204aa022ccad08c63082021c001042d00ee02383eb0316000410b818917a9000e11183f907de03cc04a809b031600ec5f78bf70cce08b4119800300862f9a01dc3f9031600fc01d8c9d194600d472a854701ce1d8a01dc3f9012a0fbc000809b01e60114658803b088204ac32a86e501ba14fc71a8cd0808b088c0cf822d046631fc62480438a8620842898082807f32bc6608ca1033e2fd201acc9d194610c45f7402d81e20232010c0350042010c020802d007a00fc00b88d10da6028201fc6d30a2d00860218041005a00840228f2b033628b405c803e808b010401e89c3005a00843778d1d20363e5453180d70b7a0202021c037007a00b401085c5096e0bdc4218043073231141378fc71d661d4c31a863109fe1fd4435868e808734444ca402d805a011c10b4021808e010401e802102022444045896311a203a2010c03d096e025c021891b1d9e18ac3fc8efd0041010e7638092807f16740384035808601ea016c06d005a2c9c03f402d800234b2010ce9b1171005610b80910b4612dc76a8088800f00fc00b808d080601ac3288507006a0162000c0a300ea06241f480ab0132183c00d8045000200b400a807908660fb40c5845b009a135c1868021119e0c1c0038c7317c231d4333804e800f001c5ff8cfd05d201a2003c667000e08cc60082eb13cd013664b8be91886199c6d58d9707b9011671580cb00e1000622d818b031201d405183e907da0054016800100aa011403c8433013211fc020860f003602a405280651836013426884d30a4e32646a6824f0caa326c1ee82ed08861e2a026c12100ce0134031876d0ee21e341ee83e5068e0d2442a81390d510196333852107ba1e243c78db30f760f540338c1917ca307202acbd317d6019c0a14045800200b400a8189014601d41f480790866126405583ed0132062c22d845903d2183c00d80a500aa383428a804517d62f645f6823301c5015671580cb081101160f4830d1c1a14540328521000e01346024001805a0624051807507d201e421984a708fe18a405583ed013201140c5803d08b6141403784d7004a0c34010801b014a233c18380ad0cce14841ee87891b660f540008067015e001c6268c11181e173427c8054815f2f4424d8bd6815b116c0328c0317c619941758897136101960328c0d18ee019c090866501bd01961748065187a01a6332844315190196033812100c9013603380ac805b0624051807507d2026430780a5002a01e425383ed08fe0ec40c5845b005a01346488bfd1866141426b812100ce317c18680659c4206f401c85a8805b0624051807507d2005403c8433094e11fc055818b005a32345fd850509ae317401088cf060e33ac330844305de2a32016c189014601d41f4801b002a01e421980ab005a135c010845b077a187460f8ca700ce049a016cc15191e324c0338104802b00b400a852f00d206fc0c480a300ea0fa403c849901560fb404c847f0316116c30783d500361db40578065186502be22d852f00d20f543b8878d07ba0fb4093865500d20ef46ba8cf5020a3312032c0a507da2ff409086a9007210240588c5e805b00542978069031201d41f6818b08b60f543b8830b0f1a0f74333802d062a38845fb402d87da309a00ac0af00ea062405183e907da02640c5845b0c1e006c0168c371872199c291822d09ee00541ee402d814a06fc03c849907da116c0328315005a2ffc0908e210dd21aa401c840918e602c60658e2a805b199c3b0802d07b902be03a83e9193d0156221866100aa0f92056c1211bfe0f5203ac01b010501761a9873f0e0e076c0ec8bf0806302c486d80b1015e16041d5806d00ba00c42998b23035601d423e4031807a011c00d806d08f210cc2718031162501d60518173015a0fc202ec0b1015e0eac2c0801b00da155423e8157031205cc1f880ad08f2129c03a843300ba1754014852d0b0502b6036847110960c1c0568da0816302bc036818508fe14cc23e40af82ea02a4593869a815b005c0c984a880b700fc006401b8036161434288ef0fce168c02d401b8082006c01e804715e6004e00989c0810b025c4884037873202143a9401b80da01fc2c28037005e006c79a80ad0312062c2c2806d002e00cc02185d7006e02bc20083e90b3a028c23f8dd5018a1d742a083070f5e038c6438ca7185a0c5404740af87d202aa056d07f00da34b42eb85d107ce1eb4019400b8162002a04cc099001502ae5cf800a8153051c005405b80b6002a02cc059001501d603a800a813f02fc005409d82be002a04bcb550015024e445800a81231a04005408d9b8e002a045cb5100150226693800a810b373c00540839cce002a040cead001501fe5b0800a80f73a7c00540719d2a002a036c4bd0015014e25f800a808f06dc00540438d26)) (q (ReplayFast.packedGroup 4 0x1c204801b042e00343fb8091011a000c1f68189001e007c0058022801f091c0b54007807a011c048808d001e0fc406c9023000e14c4422400f807a011c048808d009609b400783f700d60ef432885c1108a0162007c047011a09b4025803d00420244029850b0a62017c0ab83c5013e0164705801d07be10e2002c08d00f6005c111819303222b942c284090106012c012802d00e601ac010807707ee085c285805f00a1000e111801500060f9c1118003000a00546b78e77071201f4029801701061014283800f09fa027c019805700be2df400d8baf0cde009c29e821b01a60a8a013c849082225b2002c3eb0029000e1118005000623e2002c015000a00fa00ac08d07a60242005c0030a8a0fda001c0a30002002c015800307d2011c00a400b807a009c02d800a804f011c020802107d2000410b8027006a27ca013c3e9005600bc0798026805f00bc1fe825e804f00ac01c8189008e000410b8051010e009c01d85cd0b9601142318c2b008630a2022ccb91976010e288857d0a7202ca01ac98320f6035c046400b8056000c000802b0316002c64e8ca317de00d427d8e550cc21b946b88ca719561ed45ee80cd0a961474652400b8016018401fc08311620032005c18b012a00fc00b8fb708ae114c217849f13a20094287800b0be2) (q (ReplayFast.packedGroup 3 0x5c7bc898b000602243fb897d0fea3b8c4d9899b026a12841064007808e0084009400191a2000401e8009116e011c4784001808e0024000801b013a444a000c07b0002160400d807101a6032c0128ebd07c60fdc3368006801300f40238125001a044c023800b0006241c0108047096e029c1cc8c450f961d54314863912161fa448780091199003601b800b8082011c01e8084800f010401840058052226c1004003800e00141f383e9000608ba003c003044600fc3d78223007e001400183eb002100160028091011a01ec00b8223000e10243fb800d00160fdc29883bf02ae016435c400b80f6011c00b8223000a) (ReplayFast.packedGroup 2 0x1ec02080030caa00f4000400380421a6a000c00100324152000c0410042000404b89c08003010404b89c30002011c7bc898b000e085c25b80030172034c065819b16121bbc2c287f51dc626cc4cd824904d6269c31f86430c02044c0778004800700040238217096e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30246 : (runProg 6 (evenMask 217) (s30246,get4 s30246 0) p30246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h44 h62 h63 h64 h76 h80 h88 h92 h100 h102 h103 h108 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u103 (R u102 (R u100 Z2057 100) 102) 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s30246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z954,Z5418,Z954,Z954⟩,⟨(R u102 Z1969 102),Z7262,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u62 Z2957 62)⟩,⟨⟨Z141,Z4352,Z141,Z141⟩,⟨Z1128,Z5603,Z1128,Z1128⟩,⟨(R Z2240 u108 108),(R (R Z7569 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u103 Z345 103),Z4693,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1354 u92 92),(R Z6190 u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u49 Z2530 49),(R Z7805 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3464⟩,⟨⟨Z557,Z5203,Z557,Z557⟩,⟨(R (R Z1552 u78 78) u126 126),Z6770,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,(R u113 Z2720 113),Z3690⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,Z5450,Z988,Z988⟩,⟨(R (R (R Z2051 u36 36) u38 38) u39 39),(R (R Z7333 u24 24) u88 88),(R (R (R Z2051 u36 36) u38 38) u39 39),(R (R (R Z2051 u36 36) u38 38) u39 39)⟩,(R Z2995 u126 126)⟩,⟨⟨(R u100 Z186 100),Z4445,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1170 u24 24) u31 31),Z5660,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u109 Z2320 109),(R (R (R (R Z7635 u24 24) u88 88) u92 92) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u1 Z408 1),Z4796,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R (R Z6402 u24 24) u88 88),Z1380,Z1380⟩,(R u49 Z2578 49),Z3527⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z5230,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z6889 u24 24) u88 88),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R Z2782 u126 126),Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4236,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1018,Z5509,Z1018,Z1018⟩,⟨(R u44 Z2151 44),(R (R Z7489 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3033⟩,⟨⟨(R u14 Z261 14),Z4526,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1255 29),Z5743,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z7661 u24 24) u88 88) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3351⟩,⟨⟨(R u76 Z489 76),Z4823,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1415,(R (R (R Z6462 u24 24) u88 88) u104 104),Z1415,Z1415⟩,(R u113 Z2616 113),Z3583⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5264,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1752 100),(R (R Z7112 u24 24) u88 88),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u103 Z2832 103),Z3817⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4294,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1065,Z5538,Z1065,Z1065⟩,⟨(R u44 Z2197 44),(R Z7517 u92 92),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u44 Z3066 44)⟩,⟨⟨Z308,Z4656,Z308,Z308⟩,⟨Z1311,(R Z5986 u92 92),Z1311,Z1311⟩,⟨(R u113 Z2511 113),(R (R Z7685 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3415⟩,⟨⟨(R Z536 u12 12),Z4855,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1487 93),(R Z6498 u92 92),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u100 Z2666 100),Z3633⟩,⟨⟨Z921,Z5341,Z921,Z921⟩,⟨(R u103 Z1808 103),Z7206,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R Z2891 u88 88) u104 104),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3997,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z967,Z5425,Z967,Z967⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R Z7309 u92 92),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,(R u62 Z2964 62)⟩,⟨⟨(R Z164 u36 36),Z4374,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1142 u88 88),Z5633,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u44 Z2248 44),(R (R Z7576 u24 24) u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z354,Z4769,Z354,Z354⟩,⟨Z1358,(R Z6250 u92 92),Z1358,Z1358⟩,(R u113 Z2550 113),Z3495⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5209,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1590 93),Z6809,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u62 Z2743 62),Z3725⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4194,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z993,Z5459,Z993,Z993⟩,⟨Z2083,(R (R Z7338 u24 24) u88 88),Z2083,Z2083⟩,Z2999⟩,⟨⟨(R u1 Z200 1),Z4452,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1186,Z5690,Z1186,Z1186⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R (R Z7641 u24 24) u88 88) u92 92),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,Z3319⟩,⟨⟨(R u65 Z440 65),Z4802,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1386 u31 31),Z6410,(R Z1386 u31 31),(R Z1386 u31 31)⟩,(R u49 Z2588 49),Z3538⟩,⟨⟨(R u80 Z755 80),Z5240,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z2792 63),Z3767⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4254,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5516,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2171,(R (R Z7502 u24 24) u88 88),Z2171,Z2171⟩,(R Z3046 u127 127)⟩,⟨⟨(R u102 Z277 102),Z4533,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u29 Z1267 29),Z5839,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z7665 u24 24) u88 88) u104 104),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3357⟩,⟨⟨(R u76 Z501 76),Z4833,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1422,(R (R Z6474 u24 24) u88 88),Z1422,Z1422⟩,(R Z2649 u36 36),Z3591⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5294,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1756 102),(R (R Z7127 u64 64) u92 92),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2843,Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4314,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),Z5568,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2208,Z7525,Z2208,Z2208⟩,Z3079⟩,⟨⟨Z328,Z4661,Z328,Z328⟩,⟨Z1321,(R (R Z6054 u24 24) u88 88),Z1321,Z1321⟩,⟨(R u113 Z2515 113),(R Z7699 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3424⟩,⟨⟨(R u76 Z542 76),Z4885,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1491 93),(R (R Z6532 u64 64) u92 92),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u100 Z2670 100),Z3641⟩,⟨⟨Z926,Z5352,Z926,Z926⟩,⟨(R u100 Z1848 100),Z7218,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u49 Z2908 49),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z5432,Z971,Z971⟩,⟨(R u103 Z2022 103),Z7317,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2976⟩,⟨⟨(R u76 Z172 76),Z4403,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1146,Z5639,Z1146,Z1146⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),(R Z7582 u92 92),(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4773,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1363,Z6288,Z1363,Z1363⟩,(R u113 Z2554 113),Z3505⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5217,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,(R (R (R Z6821 u24 24) u88 88) u104 104),Z1606,Z1606⟩,(R Z2757 u38 38),Z3732⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4206,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1003,Z5489,Z1003,Z1003⟩,⟨(R u109 Z2116 109),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u63 Z3011 63)⟩,⟨⟨(R u65 Z221 65),Z4490,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,Z5699,Z1193,Z1193⟩,⟨(R u45 Z2383 45),(R (R Z7646 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3324⟩,⟨⟨Z459,Z4809,Z459,Z459⟩,⟨Z1404,Z6436,Z1404,Z1404⟩,(R u113 Z2602 113),Z3560⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5244,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1712,(R (R Z7056 u24 24) u88 88),Z1712,Z1712⟩,(R u63 Z2805 63),Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4263,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5525,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z2183 u108 108),(R (R Z7507 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3050 u127 127)⟩,⟨⟨(R u102 Z289 102),Z4538,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1287 93),Z5847,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u49 Z2490 49),(R (R Z7675 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3382⟩,⟨⟨Z524,Z4842,Z524,Z524⟩,⟨Z1431,(R (R Z6482 u24 24) u88 88),Z1431,Z1431⟩,(R Z2654 u36 36),Z3613⟩,⟨⟨Z895,Z5300,Z895,Z895⟩,⟨(R (R Z1788 u36 36) u39 39),Z7174,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,Z2867,Z3845⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4326,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1102,Z5574,Z1102,Z1102⟩,⟨Z2231,(R Z7530 u64 64),Z2231,Z2231⟩,(R Z3099 u108 108)⟩,⟨⟨(R u103 Z333 103),Z4673,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1329 u30 30),Z6118,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u113 Z2519 113),(R Z7720 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3452⟩,⟨⟨(R u76 Z546 76),Z4891,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1495 93),Z6656,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u100 Z2674 100),Z3647⟩,⟨⟨Z932,Z5368,Z932,Z932⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R Z7228 u24 24) u88 88),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,(R u113 Z2933 113),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,Z5439,Z983,Z983⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z7324 u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,Z2988⟩,⟨⟨(R u76 Z181 76),Z4422,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1161,Z5656,Z1161,Z1161⟩,⟨(R u109 Z2314 109),Z7619,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3311 u126 126) u127 127)⟩,⟨⟨(R u80 Z384 80),Z4780,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1370,(R (R Z6356 u24 24) u88 88),Z1370,Z1370⟩,(R u113 Z2558 113),Z3512⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z5223,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),(R (R Z6826 u24 24) u88 88),(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64)⟩,(R u102 Z2772 102),Z3741⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4227,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1010 u24 24),Z5495,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2133,Z7365,Z2133,Z2133⟩,(R u63 Z3018 63)⟩,⟨⟨Z247,Z4495,Z247,Z247⟩,⟨(R Z1198 u88 88),Z5735,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2395 45),(R (R Z7655 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3328⟩,⟨⟨(R u14 Z477 14),Z4819,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1409 u92 92),(R (R Z6454 u24 24) u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2612 113),Z3569⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5253,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1736 u36 36),(R Z7096 u92 92),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u103 Z2819 103),Z3797⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4271,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1050 29),Z5529,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z2188 u108 108),(R (R (R Z7511 u24 24) u64 64) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3056⟩,⟨⟨Z302,Z4650,Z302,Z302⟩,⟨Z1304,Z5863,Z1304,Z1304⟩,⟨(R u113 Z2507 113),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3393⟩,⟨⟨Z531,Z4846,Z531,Z531⟩,⟨(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R Z6490 u24 24) u64 64) u88 88),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61)⟩,(R u100 Z2662 100),Z3618⟩,⟨⟨Z904,Z5320,Z904,Z904⟩,⟨(R u103 (R u100 Z1797 100) 103),Z7202,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,(R Z2887 u104 104),Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4345,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1117 u24 24) u30 30),Z5592,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R Z2236 u108 108),Z7555,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R u103 Z341 103),Z4680,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1342,(R Z6128 u92 92),Z1342,Z1342⟩,⟨(R u49 Z2524 49),(R (R Z7731 u64 64) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3458⟩,⟨⟨Z551,Z5195,Z551,Z551⟩,⟨(R u93 Z1499 93),(R (R Z6736 u24 24) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2688 49),Z3665⟩,⟨⟨Z941,Z5400,Z941,Z941⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R Z7235 u24 24) u88 88),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,Z2946,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3986,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z955,Z5419,Z955,Z955⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z7280,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,(R u62 Z2958 62)⟩,⟨⟨Z147,Z4354,Z147,Z147⟩,⟨Z1138,Z5604,Z1138,Z1138⟩,⟨Z2241,(R (R (R Z7570 u24 24) u88 88) u104 104),Z2241,Z2241⟩,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u103 Z346 103),Z4697,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1355 u92 92),Z6244,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2531 49),(R Z7806 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3465⟩,⟨⟨Z564,Z5204,Z564,Z564⟩,⟨(R u93 Z1580 93),(R (R Z6794 u24 24) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2731 u101 101),Z3691⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4033,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,Z5451,Z989,Z989⟩,⟨(R (R (R Z2052 u36 36) u38 38) u39 39),(R (R Z7334 u24 24) u88 88),(R (R (R Z2052 u36 36) u38 38) u39 39),(R (R (R Z2052 u36 36) u38 38) u39 39)⟩,Z2996⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4449,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R (R Z1172 u24 24) u31 31),Z5687,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u109 Z2321 109),(R (R (R Z7637 u24 24) u88 88) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3316 u126 126)⟩,⟨⟨(R u1 Z414 1),Z4799,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1381 u31 31),(R (R Z6404 u24 24) u88 88),(R Z1381 u31 31),(R Z1381 u31 31)⟩,(R u49 Z2579 49),Z3528⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z5231,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6947 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2787,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4241,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,Z5510,Z1019,Z1019⟩,⟨(R u44 Z2152 44),Z7492,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3034⟩,⟨⟨(R u14 Z264 14),Z4527,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u29 Z1260 29),Z5744,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z7662 u24 24) u88 88) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3352⟩,⟨⟨Z495,Z4827,Z495,Z495⟩,⟨Z1417,(R (R (R Z6464 u24 24) u88 88) u104 104),Z1417,Z1417⟩,(R u113 Z2617 113),Z3585⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5265,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1753 100),(R (R Z7113 u24 24) u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2835 u127 127),Z3818⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4296,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),Z5539,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z2198 44),(R Z7519 u92 92),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3067⟩,⟨⟨Z314,Z4657,Z314,Z314⟩,⟨Z1315,(R Z5988 u92 92),Z1315,Z1315⟩,⟨(R u113 Z2512 113),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3417⟩,⟨⟨(R Z537 u12 12),Z4856,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1488 93),(R Z6500 u92 92),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2667,Z3635⟩,⟨⟨Z922,Z5345,Z922,Z922⟩,⟨(R u103 Z1809 103),Z7209,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R (R Z2892 u88 88) u104 104),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3998,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z968,Z5426,Z968,Z968⟩,⟨(R u102 (R Z1975 u101 101) 102),Z7310,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R u62 Z2965 62)⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z4397,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1143 u88 88),Z5634,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u44 Z2254 44),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z357,Z4770,Z357,Z357⟩,⟨(R Z1359 u92 92),(R Z6252 u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2551 113),Z3496⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5211,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1591 93),(R Z6810 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u62 Z2745 62),Z3726⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4197,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z997,Z5460,Z997,Z997⟩,⟨(R u45 Z2084 45),(R (R Z7339 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u63 Z3005 63)⟩,⟨⟨(R u1 Z201 1),Z4454,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1187,Z5693,Z1187,Z1187⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3320⟩,⟨⟨(R u65 Z441 65),Z4806,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z6414,Z1400,Z1400⟩,(R u49 Z2589 49),Z3540⟩,⟨⟨(R u80 Z756 80),Z5241,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6976 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2794,Z3769⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4258,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5517,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2179,(R (R Z7503 u24 24) u88 88),Z2179,Z2179⟩,(R Z3047 u127 127)⟩,⟨⟨(R u102 Z283 102),Z4534,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1278,Z5840,Z1278,Z1278⟩,⟨(R u80 Z2471 80),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3359⟩,⟨⟨Z505,Z4834,Z505,Z505⟩,⟨Z1424,(R (R Z6476 u24 24) u88 88),Z1424,Z1424⟩,(R Z2651 u36 36),Z3594⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5295,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z7160,Z1765,Z1765⟩,Z2846,Z3827⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4318,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),Z5569,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2209,Z7527,Z2209,Z2209⟩,Z3080⟩,⟨⟨Z329,Z4662,Z329,Z329⟩,⟨Z1322,(R (R Z6056 u24 24) u88 88),Z1322,Z1322⟩,⟨(R u113 Z2516 113),(R Z7702 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3427⟩,⟨⟨(R u76 Z543 76),Z4886,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1492 93),Z6564,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u100 Z2671 100),Z3642⟩,⟨⟨Z927,Z5358,Z927,Z927⟩,⟨(R u100 Z1854 100),Z7221,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u113 Z2921 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4021,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,Z5436,Z979,Z979⟩,⟨(R u103 Z2023 103),(R (R Z7320 u24 24) u88 88),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2982⟩,⟨⟨(R u76 Z175 76),Z4404,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1147 u88 88),Z5640,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),(R Z7583 u92 92),(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,Z3307⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4777,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1364,Z6350,Z1364,Z1364⟩,(R u113 Z2555 113),Z3506⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5218,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),(R (R Z6823 u24 24) u88 88),(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31)⟩,(R u102 Z2763 102),Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4210,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,Z5490,Z1004,Z1004⟩,⟨(R u109 Z2121 109),(R Z7347 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u63 Z3012 63)⟩,⟨⟨(R u65 Z226 65),Z4492,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),Z5732,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3325⟩,⟨⟨(R u14 Z465 14),Z4810,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1406,Z6444,Z1406,Z1406⟩,(R u113 Z2603 113),Z3561⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5247,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7082,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R Z2810 u39 39),Z3793⟩⟩,⟨⟨⟨Z87,Z4266,Z87,Z87⟩,⟨(R (R Z1041 u88 88) u92 92),Z5526,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z2184 u108 108),(R (R Z7508 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u102 Z292 102),Z4539,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1292 93),Z5853,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u49 Z2496 49),(R (R Z7676 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3385⟩,⟨⟨Z525,Z4843,Z525,Z525⟩,⟨(R Z1437 u12 12),(R (R Z6484 u24 24) u88 88),(R Z1437 u12 12),(R Z1437 u12 12)⟩,Z2659,Z3614⟩,⟨⟨Z896,Z5303,Z896,Z896⟩,⟨(R Z1789 u36 36),Z7175,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2868,Z3847⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4327,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1105,Z5577,Z1105,Z1105⟩,⟨Z2232,Z7533,Z2232,Z2232⟩,(R Z3100 u92 92)⟩,⟨⟨(R u103 Z335 103),Z4675,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1330 u30 30),Z6120,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u113 Z2521 113),(R Z7721 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3454⟩,⟨⟨(R u76 Z547 76),Z4894,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1496 93),(R Z6672 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2676,Z3649⟩,⟨⟨Z933,Z5369,Z933,Z933⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z7229 u24 24) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R u113 Z2934 113),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4029,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,Z5440,Z984,Z984⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z7326,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,Z2992⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z4426,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1164,Z5657,Z1164,Z1164⟩,⟨(R u109 Z2316 109),Z7620,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3312 u126 126) u127 127)⟩,⟨⟨(R u80 Z390 80),Z4781,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1374,(R Z6360 u92 92),Z1374,Z1374⟩,Z2575,Z3521⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z5224,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R Z6827 u24 24) u88 88),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,Z2773,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4233,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1011 u24 24),Z5496,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2136,(R Z7371 u104 104),Z2136,Z2136⟩,Z3023⟩,⟨⟨(R u14 Z249 14),Z4496,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1199 u88 88),Z5738,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7656 u24 24) u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3337⟩,⟨⟨(R u14 Z478 14),Z4820,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1410 u92 92),(R (R Z6456 u24 24) u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2613 113),Z3572⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5261,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u102 (R u100 Z1749 100) 102),(R Z7099 u104 104),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,Z2820,Z3799⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4286,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1051 29),Z5535,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2189,(R Z7512 u92 92),Z2189,Z2189⟩,(R u44 Z3060 44)⟩,⟨⟨Z303,Z4651,Z303,Z303⟩,⟨Z1307,Z5978,Z1307,Z1307⟩,⟨(R u113 Z2508 113),(R (R Z7682 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3395⟩,⟨⟨(R Z533 u12 12),Z4852,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1484 93),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2663,Z3619⟩,⟨⟨Z906,Z5322,Z906,Z906⟩,⟨(R u103 (R u100 Z1798 100) 103),(R (R Z7203 u24 24) u88 88),(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,(R Z2888 u88 88),Z3855⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4349,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1119 u24 24) u30 30),Z5593,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R Z2237 u108 108),Z7564,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u103 Z342 103),Z4681,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1350,Z6182,Z1350,Z1350⟩,⟨(R u49 Z2525 49),(R (R Z7732 u64 64) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3460⟩,⟨⟨Z554,Z5196,Z554,Z554⟩,⟨(R u93 Z1527 93),Z6742,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2693 49),Z3668⟩,⟨⟨Z942,Z5403,Z942,Z942⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z7239 u92 92),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R u62 Z2947 62),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3990,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z959,Z5420,Z959,Z959⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z7307,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,(R u62 Z2959 62)⟩,⟨⟨(R Z162 u12 12),Z4358,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1139,Z5605,Z1139,Z1139⟩,⟨(R u44 Z2243 44),(R (R Z7572 u24 24) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z347,Z4700,Z347,Z347⟩,⟨(R Z1356 u92 92),(R (R Z6246 u24 24) u88 88),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u49 Z2532 49),Z7840,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3467⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5205,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1581 93),Z6801,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2734,Z3692⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4038,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z991,Z5457,Z991,Z991⟩,⟨(R (R (R Z2053 u36 36) u38 38) u39 39),(R (R (R Z7335 u24 24) u88 88) u104 104),(R (R (R Z2053 u36 36) u38 38) u39 39),(R (R (R Z2053 u36 36) u38 38) u39 39)⟩,(R Z2997 u126 126)⟩,⟨⟨Z194,Z4450,Z194,Z194⟩,⟨(R (R Z1173 u24 24) u31 31),Z5688,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R u109 Z2323 109),(R (R (R Z7639 u24 24) u88 88) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3317⟩,⟨⟨(R u1 Z420 1),Z4800,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1382 u31 31),(R Z6406 u92 92),(R Z1382 u31 31),(R Z1382 u31 31)⟩,(R u49 Z2586 49),Z3531⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z5232,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6959 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z2789 63),Z3764⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4242,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,Z5514,Z1025,Z1025⟩,⟨Z2156,Z7496,Z2156,Z2156⟩,Z3035⟩,⟨⟨(R Z270 u38 38),Z4529,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u29 Z1261 29),Z5747,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z7663 u24 24) u88 88) u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3353⟩,⟨⟨(R u76 Z499 76),Z4831,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1418,(R (R Z6470 u24 24) u88 88),Z1418,Z1418⟩,Z2628,Z3586⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5292,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1754 100),(R (R Z7116 u24 24) u88 88),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2840,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4298,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),Z5566,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z2199 44),(R Z7520 u92 92),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u44 Z3068 44)⟩,⟨⟨Z317,Z4659,Z317,Z317⟩,⟨Z1316,Z6006,Z1316,Z1316⟩,⟨(R u113 Z2513 113),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3418⟩,⟨⟨(R u76 Z539 76),Z4883,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1489 93),(R Z6510 u92 92),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u100 Z2668 100),Z3637⟩,⟨⟨Z923,Z5347,Z923,Z923⟩,⟨(R u103 Z1810 103),Z7213,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u49 Z2895 49),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4002,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z5427,Z969,Z969⟩,⟨(R u103 Z2020 103),Z7314,(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2970⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z4401,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1144 u88 88),Z5635,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R Z7579 u92 92),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z360,Z4771,Z360,Z360⟩,⟨Z1360,Z6260,Z1360,Z1360⟩,(R u113 Z2552 113),Z3498⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5215,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1593 93),Z6813,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u62 Z2749 62),Z3729⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4198,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z998,Z5461,Z998,Z998⟩,⟨(R u109 Z2110 109),(R (R Z7340 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u63 Z3006 63)⟩,⟨⟨(R u1 Z206 1),Z4458,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1191,Z5694,Z1191,Z1191⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7643 u24 24) u88 88),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3321⟩,⟨⟨(R u65 Z447 65),Z4807,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,Z6416,Z1401,Z1401⟩,(R u49 Z2590 49),Z3553⟩,⟨⟨Z776,Z5242,Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6978 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z2796 63),Z3771⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4261,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),Z5518,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2180,(R (R (R Z7504 u24 24) u88 88) u104 104),Z2180,Z2180⟩,(R Z3048 u127 127)⟩,⟨⟨Z285,Z4535,Z285,Z285⟩,⟨(R u93 Z1281 93),Z5843,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u80 Z2477 80),(R (R Z7673 u24 24) u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3372⟩,⟨⟨(R Z510 u78 78),Z4835,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1426,(R (R Z6478 u24 24) u88 88),Z1426,Z1426⟩,(R Z2652 u36 36),Z3595⟩,⟨⟨Z883,Z5298,Z883,Z883⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z7162 u64 64),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,Z2852,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4322,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1091,Z5572,Z1091,Z1091⟩,⟨Z2229,Z7528,Z2229,Z2229⟩,Z3083⟩,⟨⟨(R u103 Z330 103),Z4663,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1323,(R Z6058 u92 92),Z1323,Z1323⟩,⟨(R u113 Z2517 113),(R (R Z7706 u92 92) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3430⟩,⟨⟨(R u76 Z544 76),Z4889,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1493 93),Z6580,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2672,Z3644⟩,⟨⟨Z930,Z5366,Z930,Z930⟩,⟨(R u100 Z1860 100),Z7224,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u113 Z2927 113),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z5437,Z980,Z980⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R Z7321 u92 92),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,Z2986⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z4409,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1148,Z5643,Z1148,Z1148⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R Z7587 u64 64) u92 92),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,Z3308⟩,⟨⟨Z380,Z4778,Z380,Z380⟩,⟨Z1368,Z6352,Z1368,Z1368⟩,(R u113 Z2556 113),Z3508⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z5219,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),(R (R Z6824 u24 24) u88 88),(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64)⟩,Z2764,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4211,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,Z5491,Z1005,Z1005⟩,⟨(R u109 Z2122 109),(R (R Z7352 u64 64) u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u63 Z3016 63)⟩,⟨⟨(R u65 Z232 65),Z4493,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),Z5733,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2386 45),(R (R (R Z7652 u24 24) u88 88) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3326⟩,⟨⟨(R u14 Z466 14),Z4813,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1407 u92 92),(R (R (R Z6450 u24 24) u88 88) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2604 113),Z3563⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5251,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7083 u24 24) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u103 Z2816 103),Z3794⟩⟩,⟨⟨⟨Z88,Z4269,Z88,Z88⟩,⟨Z1042,Z5527,Z1042,Z1042⟩,⟨(R Z2185 u108 108),(R (R Z7509 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3052⟩,⟨⟨(R Z294 u78 78),Z4542,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1293 93),Z5854,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3390⟩,⟨⟨Z529,Z4844,Z529,Z529⟩,⟨(R Z1438 u12 12),(R (R Z6486 u24 24) u88 88),(R Z1438 u12 12),(R Z1438 u12 12)⟩,(R u100 Z2660 100),Z3615⟩,⟨⟨Z900,Z5304,Z900,Z900⟩,⟨(R Z1791 u39 39),(R (R Z7176 u24 24) u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2871,Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4341,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,Z5578,Z1114,Z1114⟩,⟨Z2233,Z7536,Z2233,Z2233⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u103 Z336 103),Z4677,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1332 u30 30),(R (R Z6122 u24 24) u88 88),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨Z2522,(R Z7724 u92 92),Z2522,Z2522⟩,Z3455⟩,⟨⟨(R u76 Z548 76),Z4895,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1497 93),(R Z6708 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2682 49),Z3651⟩,⟨⟨Z934,Z5370,Z934,Z934⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R (R Z7230 u24 24) u88 88) u104 104),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u113 Z2939 113),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z5447,Z985,Z985⟩,⟨(R u103 (R Z2029 u101 101) 103),Z7327,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R Z2993 u126 126)⟩,⟨⟨(R u76 Z184 76),Z4441,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1167,Z5658,Z1167,Z1167⟩,⟨(R u109 Z2317 109),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3313 u126 126) u127 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4786,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1375,Z6392,Z1375,Z1375⟩,(R u49 Z2576 49),Z3524⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z5228,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R u80 Z1642 80),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u102 Z2776 102),Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4234,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1014 u24 24),Z5499,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u44 Z2139 44),Z7385,(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3028⟩,⟨⟨(R u14 Z255 14),Z4504,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1200,Z5739,Z1200,Z1200⟩,⟨(R u109 Z2409 109),(R (R Z7658 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3339⟩,⟨⟨(R Z483 u12 12),Z4821,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1411 u92 92),(R (R Z6458 u24 24) u88 88),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2614 113),Z3575⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5262,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R (R Z7107 u24 24) u88 88) u92 92),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u103 Z2823 103),Z3810⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4290,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1056 29),Z5536,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z2192 44),(R Z7513 u92 92),(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3061⟩,⟨⟨Z305,Z4652,Z305,Z305⟩,⟨Z1309,(R (R Z5982 u24 24) u88 88),Z1309,Z1309⟩,⟨(R u113 Z2509 113),(R (R Z7683 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3412⟩,⟨⟨(R Z534 u12 12),Z4853,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1485 93),(R Z6494 u92 92),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u100 Z2664 100),Z3620⟩,⟨⟨Z907,Z5329,Z907,Z907⟩,⟨(R u100 Z1799 100),(R Z7204 u92 92),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z2889 u88 88) u104 104),Z3856⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4350,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1121 u24 24) u30 30),Z5601,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R Z2238 u108 108),(R (R (R Z7567 u24 24) u88 88) u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z343,Z4683,Z343,Z343⟩,⟨Z1351,(R (R Z6186 u24 24) u88 88),Z1351,Z1351⟩,⟨(R u49 Z2526 49),Z7784,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3462⟩,⟨⟨Z555,Z5197,Z555,Z555⟩,⟨(R u93 Z1528 93),(R Z6747 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2708 113),Z3670⟩,⟨⟨Z943,Z5408,Z943,Z943⟩,⟨(R u102 Z1967 102),(R Z7242 u92 92),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u62 Z2952 62),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3994,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z960,Z5424,Z960,Z960⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R Z7308 u24 24) u88 88),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,Z2962⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z4370,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1140,Z5632,Z1140,Z1140⟩,⟨(R u44 Z2245 44),(R (R Z7575 u24 24) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩,⟨⟨Z353,Z4768,Z353,Z353⟩,⟨(R Z1357 u92 92),(R (R Z6248 u24 24) u88 88),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2549 113),(R Z7851 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3489⟩,⟨⟨(R u76 Z593 76),Z5208,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1582 93),(R (R Z6806 u24 24) u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u62 Z2736 62),Z3694⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4190,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,Z5458,Z992,Z992⟩,⟨(R (R Z2054 u38 38) u39 39),(R (R Z7337 u24 24) u88 88),(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,(R Z2998 u126 126)⟩,⟨⟨(R u1 Z195 1),Z4451,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1174 u31 31),Z5689,(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨(R u109 Z2324 109),(R (R (R Z7640 u24 24) u88 88) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3318⟩,⟨⟨(R u65 Z434 65),Z4801,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1383 u31 31),(R Z6408 u92 92),(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u49 Z2587 49),Z3536⟩,⟨⟨(R (R Z750 u13 13) u31 31),Z5236,(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2791,Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4243,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1031,Z5515,Z1031,Z1031⟩,⟨Z2170,(R (R (R Z7501 u24 24) u88 88) u92 92),Z2170,Z2170⟩,Z3041⟩,⟨⟨Z276,Z4531,Z276,Z276⟩,⟨(R u29 Z1266 29),Z5838,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2435,(R (R (R Z7664 u24 24) u88 88) u104 104),Z2435,Z2435⟩,Z3355⟩,⟨⟨(R u76 Z500 76),Z4832,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1420,(R (R Z6472 u24 24) u88 88),Z1420,Z1420⟩,Z2646,Z3589⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5293,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1755 102),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2841,Z3824⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4302,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),Z5567,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2205,(R (R Z7521 u64 64) u92 92),Z2205,Z2205⟩,(R u44 Z3072 44)⟩,⟨⟨(R Z323 u39 39),Z4660,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1317,Z6024,Z1317,Z1317⟩,⟨(R u113 Z2514 113),(R Z7688 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3422⟩,⟨⟨(R u76 Z541 76),Z4884,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1490 93),(R Z6528 u92 92),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2669,Z3639⟩,⟨⟨Z924,Z5349,Z924,Z924⟩,⟨(R u100 Z1847 100),(R (R Z7215 u24 24) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u49 Z2902 49),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4006,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z5428,Z970,Z970⟩,⟨(R u103 Z2021 103),Z7315,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2975⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z4402,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1145 u88 88),Z5638,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R (R Z7580 u92 92) u104 104),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z366,Z4772,Z366,Z366⟩,⟨Z1362,Z6272,Z1362,Z1362⟩,(R u113 Z2553 113),Z3503⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5216,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1604 u127 127),(R (R (R Z6818 u24 24) u88 88) u92 92),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u62 Z2752 62),Z3730⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4202,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,Z5488,Z999,Z999⟩,⟨(R u109 Z2115 109),(R (R Z7341 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3009⟩,⟨⟨(R u1 Z207 1),Z4470,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1192,Z5698,Z1192,Z1192⟩,⟨Z2382,(R (R (R Z7644 u24 24) u88 88) u104 104),Z2382,Z2382⟩,Z3323⟩,⟨⟨Z455,Z4808,Z455,Z455⟩,⟨Z1403,Z6426,Z1403,Z1403⟩,(R u49 Z2591 49),Z3559⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5243,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z2802 63),Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4262,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1039 u92 92),Z5521,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2182,(R (R Z7506 u24 24) u88 88),Z2182,Z2182⟩,Z3049⟩,⟨⟨(R u102 Z286 102),Z4536,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1286 93),Z5844,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7674 u24 24) u88 88),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3375⟩,⟨⟨Z512,Z4838,Z512,Z512⟩,⟨Z1428,(R (R Z6480 u24 24) u88 88),Z1428,Z1428⟩,(R Z2653 u36 36),Z3596⟩,⟨⟨Z894,Z5299,Z894,Z894⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z7171 u64 64),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,(R (R Z2862 u24 24) u64 64),Z3843⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4325,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z5573,Z1095,Z1095⟩,⟨Z2230,Z7529,Z2230,Z2230⟩,Z3089⟩,⟨⟨Z331,Z4664,Z331,Z331⟩,⟨Z1327,Z6092,Z1327,Z1327⟩,⟨(R u113 Z2518 113),(R (R Z7709 u92 92) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3451⟩,⟨⟨(R u76 Z545 76),Z4890,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1494 93),Z6596,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u100 Z2673 100),Z3645⟩,⟨⟨Z931,Z5367,Z931,Z931⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R Z7227 u24 24) u88 88) u92 92),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,(R u113 Z2928 113),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4025,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,Z5438,Z981,Z981⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z7323,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,Z2987⟩,⟨⟨(R u76 Z178 76),Z4410,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1160,Z5644,Z1160,Z1160⟩,⟨(R u109 Z2313 109),Z7599,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3310⟩,⟨⟨(R u80 Z381 80),Z4779,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1369,(R (R Z6354 u24 24) u88 88),Z1369,Z1369⟩,(R u113 Z2557 113),Z3509⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z5222,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R Z6825 u24 24) u88 88),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64)⟩,(R u102 Z2770 102),Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4226,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1009,Z5494,Z1009,Z1009⟩,⟨(R u109 Z2128 109),Z7364,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u63 Z3017 63)⟩,⟨⟨(R Z244 u101 101),Z4494,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z1197 u88 88),Z5734,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7654 u24 24) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3327⟩,⟨⟨(R u14 Z476 14),Z4815,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1408 u92 92),(R (R (R Z6452 u24 24) u88 88) u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2605 113),Z3566⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5252,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7095 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2817,Z3795⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4270,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z5528,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2186 u108 108),(R (R Z7510 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u44 Z3055 44)⟩,⟨⟨Z300,Z4649,Z300,Z300⟩,⟨(R u93 Z1299 93),Z5857,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u113 Z2506 113),(R (R Z7678 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3392⟩,⟨⟨Z530,Z4845,Z530,Z530⟩,⟨(R u29 Z1477 29),(R (R Z6488 u24 24) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2661,Z3617⟩,⟨⟨Z901,Z5307,Z901,Z901⟩,⟨(R u103 (R u100 Z1796 100) 103),Z7185,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,Z2877,Z3852⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4342,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1116 u24 24) u30 30),Z5581,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z2235,Z7554,Z2235,Z2235⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z340,Z4678,Z340,Z340⟩,⟨Z1341,(R (R Z6124 u24 24) u88 88),Z1341,Z1341⟩,⟨(R u49 Z2523 49),(R Z7730 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3456⟩,⟨⟨Z550,Z5194,Z550,Z550⟩,⟨(R u93 Z1498 93),(R (R Z6719 u24 24) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2687 49),Z3661⟩,⟨⟨Z936,Z5398,Z936,Z936⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R Z7232 u24 24) u88 88),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,Z2942,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,Z5449,Z986,Z986⟩,⟨Z2050,(R (R (R Z7332 u24 24) u88 88) u92 92),Z2050,Z2050⟩,(R Z2994 u126 126)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4442,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z1169 u24 24) u31 31),Z5659,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R u109 Z2318 109),(R (R (R Z7634 u24 24) u88 88) u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z406,Z4794,Z406,Z406⟩,⟨Z1376,(R Z6400 u64 64),Z1376,Z1376⟩,(R u49 Z2577 49),Z3525⟩,⟨⟨Z724,Z5229,Z724,Z724⟩,⟨(R u80 Z1648 80),(R Z6834 u92 92),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u102 Z2779 102),Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4235,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1015 u24 24),Z5500,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u44 Z2150 44),Z7386,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3029⟩,⟨⟨(R u14 Z258 14),Z4525,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1254,Z5740,Z1254,Z1254⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3341⟩,⟨⟨(R u76 Z488 76),Z4822,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1414,(R (R Z6460 u24 24) u88 88),Z1414,Z1414⟩,(R u113 Z2615 113),Z3582⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5263,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u103 Z2829 103),Z3813⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4293,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1057 29),Z5537,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z2196 44),(R Z7516 u92 92),(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R u44 Z3062 44)⟩,⟨⟨Z306,Z4655,Z306,Z306⟩,⟨Z1310,(R (R Z5984 u24 24) u88 88),Z1310,Z1310⟩,⟨(R u113 Z2510 113),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3413⟩,⟨⟨(R Z535 u12 12),Z4854,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1486 93),(R Z6496 u92 92),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2665,Z3632⟩,⟨⟨Z920,Z5335,Z920,Z920⟩,⟨(R u100 Z1800 100),Z7205,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R (R Z2890 u88 88) u104 104),Z3857⟩⟩,⟨⟨⟨Z139,Z4351,Z139,Z139⟩,⟨Z1127,Z5602,Z1127,Z1127⟩,⟨(R Z2239 u108 108),(R (R Z7568 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u103 Z344 103),Z4684,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1353,(R (R Z6188 u24 24) u88 88),Z1353,Z1353⟩,⟨(R u49 Z2527 49),Z7785,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3463⟩,⟨⟨Z556,Z5202,Z556,Z556⟩,⟨(R u93 Z1531 93),Z6766,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2714 113),Z3689⟩,⟨⟨Z953,Z5409,Z953,Z953⟩,⟨(R u102 Z1968 102),Z7259,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u62 Z2953 62),Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30246 ok30246)
