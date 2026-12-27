import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s33356 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375437) (lf 1153055659521900632) (lf 57349)) (node (lf 15637717129) (lf 819734300642705424) (lf 15637717129) (lf 15637717129)) (node (lf 98531217821735768159698950) (lf 1080962874132316212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 91268860657676) (lf 1925227) (lf 1925227))) (node (node (lf 40133852209159) (lf 3539325) (lf 40133852209159) (lf 40133852209159)) (node (lf 35737416622125) (lf 1134986279256768528) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322920488879339913230) (lf 1135019264605536332) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856913457) (lf 828743699055116308) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 26939175854089) (lf 878301994438541356) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407855638) (lf 1008918473160097816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 140754334023716) (lf 778333) (lf 778333)) (node (lf 7047159865) (lf 7305793448880598712356) (lf 7047159865) (lf 7047159865))) (node (node (lf 48932092846089) (lf 954870336271843392) (lf 48932092846089) (lf 48932092846089)) (node (lf 1024061) (lf 7084369475098456277038) (lf 1024061) (lf 1024061)) (node (lf 1990887) (lf 1130538762775740532) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 118759604551736) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 8264916043329066860560) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 8265060179407863906358) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722662957) (lf 130851279847436) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1138699) (lf 864780748316999696) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 810743593928343576) (lf 3691421747) (lf 3691421747)) (node (lf 102762089264516544363790356) (lf 1080980466318360660) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13651122103080490516530) (lf 9076689878363098628116) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 12013707411) (lf 819750794189783086) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1135030259721961496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 138004279394352) (lf 2056395) (lf 2056395)) (node (lf 141304224653501) (lf 140748628820006) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 794641) (lf 109962102227016) (lf 794641) (lf 794641)) (node (lf 12953575599) (lf 900815588757667886) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 6789077433839769534472) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 8781541999571487998020) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 9297969740255699828752) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296242312) (lf 918839882334961728) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104396091597) (lf 1153012773601722382) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95117487743115) (lf 107213926793240) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638464533) (lf 954862082686615576) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 1130511268005314572) (lf 48934106587207) (lf 48934106587207)) (node (lf 134706483601589) (lf 1153052356423565332) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 116558232961156) (lf 918833290969448500) (lf 116558232961156) (lf 116558232961156)) (node (lf 12416639157) (lf 7084369473998944649260) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 1130531062973005892) (lf 14832804045) (lf 14832804045)) (node (lf 141304157569248) (lf 8781623047872106397734) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 11611185285) (lf 116553870327875) (lf 11611185285) (lf 11611185285)) (node (lf 140750441922744) (lf 8855392014166615818286) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986815079) (lf 140746615554056) (lf 7986815079) (lf 7986815079)) (node (lf 3211569) (lf 135253218738246) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764852231) (lf 3457393) (lf 4764852231) (lf 4764852231)) (node (lf 61026049810471) (lf 8855301925681393827856) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629957) (lf 9298167925027583557696) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960495) (lf 1153052356020912142) (lf 7449960495) (lf 7449960495))) (node (node (lf 9961448974183116652550) (lf 10939449368) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025301) (lf 105558351282200) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401673) (lf 1130511268542185492) (lf 5973401673) (lf 5973401673)) (node (lf 7986667575) (lf 127553416003606) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346069) (lf 100066497577014) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564843) (lf 8265060173910305767468) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942040) (lf 16846274670) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3547567) (lf 16375513136) (lf 3547567) (lf 3547567))) (node (node (lf 11745419399) (lf 123151745466435) (lf 11745419399) (lf 11745419399)) (node (lf 117111747322053) (lf 8855301945472603127860) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 1153049057083326472) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 130857453863016) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3359055) (lf 1153055660595642472) (lf 155659)) (node (lf 127554490237064) (lf 79170071887888) (lf 127554490237064) (lf 127554490237064)) (node (lf 1035937878814244998) (lf 7379562420672666271798) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13355938164705535279146) (lf 1044912086343614476) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 9740205138888510980100) (lf 3441023) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446959) (lf 783720896249823256) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309199059) (lf 8855446073854818779212) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792662138928) (lf 140747420860436) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3288473613) (lf 918828892922937388) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 5772001304) (lf 101717107957927) (lf 101717107957927)) (node (lf 778315) (lf 1130512369261789222) (lf 778315) (lf 778315)) (node (lf 1693417238545760312) (lf 118758262374436) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1279072875734794252) (lf 1008911876090257472) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12685058221) (lf 819750795464851502) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 78074452492296) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 134152767569976) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 783705505234534416) (lf 59926403964965) (lf 59926403964965)) (node (lf 110514274869385) (lf 1008906378532274230) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 8707836057283482812428) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476770955) (lf 918841536031588368) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 918829986595848216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311307530389) (lf 1080987063388209238) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880243) (lf 134150351650836) (lf 16577880243) (lf 16577880243))) (node (node (lf 945853788350218387) (lf 900827139535339566) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653868811560468630) (lf 783720898397323308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 1130511270958104632) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345000124) (lf 7305793449980110340134) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 303139) (lf 1080973874818842696) (lf 303139) (lf 303139)) (node (lf 1564847) (lf 918829986730311726) (lf 1564847) (lf 1564847)) (node (lf 15906709733) (lf 8707538817509052563464) (lf 15906709733) (lf 15906709733)) (node (lf 3227943) (lf 127556503011396) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3260777) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 819734302253563920) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214667) (lf 954868679756595264) (lf 5302214667) (lf 5302214667)) (node (lf 139104127393965) (lf 101164599672846) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112709673787525) (lf 100066497314840) (lf 112709673787525) (lf 112709673787525)) (node (lf 93089501971846011145191444) (lf 1135006070465789976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426781003847) (lf 1130537656284774412) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135041812513980628) (lf 90170020102166) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237015) (lf 98966985949236) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 7379562415175108132908) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 1130538759554515012) (lf 6510338135) (lf 6510338135)) (node (lf 141303352131776) (lf 12348489776) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 99517413499013) (lf 123158389325902) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 1135002771931185198) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 107761266884616) (lf 7449927719) (lf 7449927719)) (node (lf 3375413) (lf 9003056051943247773766) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 7822338300747308433424) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464516) (lf 1080973869248528456) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110620845065368920025317422) (lf 7969669061156398088212) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 96216999387275) (lf 123156241842200) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759956) (lf 1080969471201902616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385289) (lf 1130537656821645332) (lf 5973385289) (lf 5973385289)) (node (lf 135805928259766) (lf 135249997512726) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 31337759301641) (lf 1135007172595253302) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056363) (lf 1080958476085739564) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 1130531064315183192) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 1071975465952673840) (lf 3227913) (lf 3227913))) (node (node (lf 15503515783) (lf 138546787303491) (lf 15503515783) (lf 15503515783)) (node (lf 117111747289221) (lf 8265042163909842763828) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584161895) (lf 1153055654153191432) (lf 7584161895) (lf 7584161895)) (node (lf 3547567) (lf 130857722298476) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1153056760509939822) (lf 1204357)) (node (lf 1400875) (lf 1080943082922508304) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 8855301946572114755638) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 140746883989516) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731907719) (lf 116561319460899) (lf 9731907719) (lf 9731907719)) (node (lf 62125695672337) (lf 900814488306286616) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 1080980466318344270) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 8707691946493453205524) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79724123619464) (lf 1008900885470511148) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107859607) (lf 116554004594712) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 1130537658029604902) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 134151425392676) (lf 2072701) (lf 2072701))) (node (node (lf 14899396750) (lf 1135012670153392192) (lf 14899396750) (lf 14899396750)) (node (lf 1564735) (lf 864786791201767470) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 81372987424776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 9076843020541638803512) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 7084360451406527102992) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 9298167919530025418806) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091627) (lf 1153051256375050252) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 954870333050617872) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 1008901980485435416) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 1130504670667014152) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852679221) (lf 8781623037976501747732) (lf 7852679221) (lf 7852679221))) (node (node (lf 3556974613) (lf 95663283527726) (lf 3556974613) (lf 3556974613)) (node (lf 3825655861) (lf 7379508371979579588652) (lf 3825655861) (lf 3825655861)) (node (lf 8389369941) (lf 1130531062167699512) (lf 8389369941) (lf 8389369941)) (node (lf 210014640652350) (lf 8781541983078813581350) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1400995) (lf 112163272900684) (lf 1400995) (lf 1400995)) (node (lf 4362543153) (lf 8855355985369596788782) (lf 4362543153) (lf 4362543153)) (node (lf 16443613413) (lf 7305658325498614562824) (lf 16443613413) (lf 16443613413)) (node (lf 3391789) (lf 135253084520516) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 8855256889685120040976) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1135012667535769664) (lf 1679437) (lf 1679437)) (node (lf 9298240007368015970476) (lf 127552879132686) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918813498284261508) (lf 109964249595928) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740197) (lf 100060793061400) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511405016791359471638) (lf 1130511268139532302) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1135041811574325428) (lf 1062931982679670806) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 84023517546404981246148614) (lf 1008913530995081268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516139) (lf 8265006130714777223212) (lf 516139) (lf 516139)) (node (lf 778327) (lf 1130531063107223622) (lf 778327) (lf 778327)) (node (lf 3195139) (lf 1107986671322202160) (lf 3195139) (lf 3195139))) (node (node (lf 30239724199943) (lf 138551552344142) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663171) (lf 7084369478396991160372) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 118756383326216) (lf 16040927463) (lf 16040927463)) (node (lf 3408183) (lf 1153056757825585222) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 105015105872015) (lf 79170609201168) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 9298113886230101524552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317913796782) (lf 8707601874500905631764) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11745222795) (lf 131954482479128) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 954873077803057176) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 16845553686) (lf 6510288921) (lf 6510288921)) (node (lf 7986913369) (lf 91270471270436) (lf 7986913369) (lf 7986913369))) (node (node (lf 3825410069) (lf 900825483422752832) (lf 3825410069) (lf 3825410069)) (node (lf 4362575917) (lf 1080958476085805100) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 1130534363923857512) (lf 876647) (lf 876647)) (node (lf 3391755) (lf 140753461166128) (lf 3391755) (lf 3391755))) (node (node (lf 12416508069) (lf 1135030262339436640) (lf 12416508069) (lf 12416508069)) (node (lf 8412670170696942895236) (lf 8855355988668131672116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404873) (lf 8707529812508821061644) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342661) (lf 134156391448686) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 6715389541134645952528) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 900819986804178998) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 108861046964236) (lf 1941613) (lf 1941613))) (node (node (lf 110510650499205) (lf 878296495001272336) (lf 110510650499205) (lf 110510650499205)) (node (lf 11216124826914795126800) (lf 94563771711512) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 64327403610133) (lf 138546787303502) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753663541480) (lf 1153022669609173012) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731932296) (lf 1135001675037114412) (lf 9731932296) (lf 9731932296)) (node (lf 135801968418983) (lf 123151745466392) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827019) (lf 138001863180336) (lf 1827019) (lf 1827019)) (node (lf 1711436585126035516) (lf 9003074047650059616292) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 204817) (lf 109962102161480) (lf 204817) (lf 204817)) (node (lf 4228309039) (lf 8855301942174068244526) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 9002677715489687502856) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 1153052358839484472) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 7822230214356251344912) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296258756) (lf 900825484362317888) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104127639725) (lf 82472901722126) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217707533) (lf 1134996725959720976) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 864790088797028376) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 1130484879725854732) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 9003074038853966594068) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840614172431630340) (lf 1080971124630487086) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639449) (lf 810742496698466348) (lf 3825639449) (lf 3825639449)) (node (lf 1024093) (lf 140754334187576) (lf 1024093) (lf 1024093)) (node (lf 141304224686305) (lf 130853024677926) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10773348923200854310916) (lf 1008918479804039244) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115624304824) (lf 1008901980485697582) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 9127198728) (lf 16443547813) (lf 16443547813)) (node (lf 3408175) (lf 127556637229126) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060967) (lf 864770298527350800) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285601153036) (lf 1008911876090413120) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584211051) (lf 135249460641806) (lf 7584211051) (lf 7584211051))) (node (node (lf 918828891648401540) (lf 13086867480) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103916265447573) (lf 1080963973643681816) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348821) (lf 1130493676355878932) (lf 53332287348821) (lf 53332287348821)) (node (lf 974935) (lf 107762206408726) (lf 974935) (lf 974935))) (node (node (lf 100065692762246) (lf 864791194952532022) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548467) (lf 8265042159511796252716) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348696) (lf 140754334302278) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3416479) (lf 14496235568) (lf 3416479) (lf 3416479))) (node (node (lf 10847144907794593103878) (lf 1080980471888609364) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926090784102505085681668) (lf 7379562419573154644020) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 134149546344456) (lf 16577847527) (lf 16577847527)) (node (lf 3309881) (lf 134154915053656) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 1071952929991475342) (lf 8265096187314162008080) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879339946054) (lf 9298239987019668127816) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 131407344877742) (lf 6789149498030877360148) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9346855575561) (lf 783720904101576748) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 1135017065582231576) (lf 65424767508503) (lf 65424767508503)) (node (lf 15034163412) (lf 1130533259848810532) (lf 15034163412) (lf 15034163412)) (node (lf 7986683961) (lf 1098968476816900132) (lf 7986683961) (lf 7986683961))) (node (node (lf 48932092846101) (lf 105564055650368) (lf 48932092846101) (lf 48932092846101)) (node (lf 499765) (lf 7379508373079091216430) (lf 499765) (lf 499765)) (node (lf 1990885) (lf 1130534364192292972) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 107764488110136) (lf 3244301) (lf 3244301))) (node (node (lf 15637880999) (lf 1135039060579942512) (lf 15637880999) (lf 15637880999)) (node (lf 56630687948871) (lf 954862082821095476) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145189) (lf 6789140486433576091660) (lf 16175145189) (lf 16175145189)) (node (lf 3260743) (lf 17181868148) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3391821) (lf 1153056759033544792) (lf 90117)) (node (lf 15637880969) (lf 864770297587499024) (lf 15637880969) (lf 15637880969)) (node (lf 126457260597442) (lf 8855446060660679245876) (lf 126457260597442) (lf 126457260597442)) (node (lf 7449976939) (lf 828739301008605196) (lf 7449976939) (lf 7449976939))) (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189365777) (lf 8855446040869469945872) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644899552838074382) (lf 8855392030659290234956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695729) (lf 9932505108) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288473615) (lf 864785697394393132) (lf 3288473615) (lf 3288473615)) (node (lf 93696104703966975552176150) (lf 1080976068271767576) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761939) (lf 137999849750566) (lf 761939) (lf 761939)) (node (lf 1693418338862825560) (lf 107763145932836) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 84628054252196339615170568) (lf 105564055715904) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953559221) (lf 7379517380278345973806) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 140754334679156) (lf 1892547) (lf 1892547)) (node (lf 3162391) (lf 127555697705016) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 8855211853688846254096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101460469257547055112) (lf 100061330128950) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 68727060930637) (lf 134149814779916) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1006739467) (lf 864770297789153296) (lf 1006739467) (lf 1006739467)) (node (lf 3557187603) (lf 819750793317302296) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400632852) (lf 8855446078252865290324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 127553281785876) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 864786796906020910) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1135039055815114776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967398977738) (lf 138004682096688) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 139104664527037) (lf 101166210285606) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 794689) (lf 109956934729795) (lf 794689) (lf 794689)) (node (lf 1581247) (lf 8265042160611307880494) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 7305586267904576503816) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 9002902928456405270596) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884109) (lf 7084369458605781860368) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663051) (lf 8265060184905422045248) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 9529851918) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112709673787531) (lf 95668450738200) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864357) (lf 98961818288152) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 16845471756) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461525) (lf 9076897043945958047764) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 116560313360530) (lf 918841538447507508) (lf 116560313360530) (lf 116560313360530)) (node (lf 12953526455) (lf 7379517379178834346028) (lf 12953526455) (lf 12953526455)) (node (lf 16980353237) (lf 1130533261996294212) (lf 16980353237) (lf 16980353237)) (node (lf 141304157569216) (lf 9076770953051996094502) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 15369347237) (lf 10939449422) (lf 15369347237) (lf 15369347237)) (node (lf 140750441906360) (lf 9298113871936450363438) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 101164197019656) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 17181491270) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 9298023783451228373008) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 9298239982621621616704) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076637231) (lf 675621311187435540) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 81605370723237347941498886) (lf 5771911192) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702322458773) (lf 954868679756480536) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106505241) (lf 1130512368053829652) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577872102) (lf 129752439291926) (lf 16577872102) (lf 16577872102))) (node (node (lf 1677910025) (lf 1008906383028650038) (lf 1677910025) (lf 1677910025)) (node (lf 2056383) (lf 9298077842039919706156) (lf 2056383) (lf 2056383)) (node (lf 140752589668572) (lf 16846323828) (lf 140752589668572) (lf 140752589668572)) (node (lf 3383707) (lf 16509747248) (lf 3383707) (lf 3383707))) (node (node (lf 15503581351) (lf 123158389325910) (lf 15503581351) (lf 15503581351)) (node (lf 125907840344261) (lf 9298023803242437673012) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 8781713103371979554824) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 134155988795496) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 1153056760107286632) (lf 77978150488493595035746308)) (node (lf 1044936279761125512) (lf 954842291477086224) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 126457193447558) (lf 864791189248278582) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040960235) (lf 1062926485121531916) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205143286557491204) (lf 3473791) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 62125695688721) (lf 810742494416699416) (lf 62125695688721) (lf 62125695688721)) (node (lf 14295916691) (lf 9298167931624653324364) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 7305739396888977145876) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3288473609) (lf 918841537910636588) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957911) (lf 123151745400856) (lf 101717107957911) (lf 101717107957911)) (node (lf 680011) (lf 16845684774) (lf 680011) (lf 680011)) (node (lf 2072827) (lf 127554355527716) (lf 2072827) (lf 2072827))) (node (node (lf 12819030159) (lf 1008913531800387648) (lf 12819030159) (lf 12819030159)) (node (lf 16980091061) (lf 8264961095818015064110) (lf 16980091061) (lf 16980091061)) (node (lf 1925283) (lf 5534689829625983565832) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 135252279214136) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 8264925050528321617936) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906183) (lf 1080963973643943990) (lf 128107668906183) (lf 128107668906183)) (node (lf 110016382146554406048989228) (lf 8781695091172493295628) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624254603) (lf 79170072240144) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 95662746484760) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 1135030259721961558) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 135249863294996) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 95662746656814) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 7822203208151649861676) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 1130512370469748792) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513899808129212) (lf 107763280150566) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 319523) (lf 1135017065582231619) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 7822338317239982850094) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 9076473698983914684424) (lf 16443580645) (lf 16443580645)) (node (lf 3260711) (lf 129755526299716) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674252) (lf 7822239221555506102288) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 105558888267840) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368016167116) (lf 107761669537806) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552868493) (lf 105564055535640) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337380) (lf 864791188308672536) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 1130538755796418572) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 7305658333195195957270) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47832447000599) (lf 1008905279020367907) (lf 47832447000599) (lf 47832447000599)) (node (lf 499763) (lf 7527136367765052981292) (lf 499763) (lf 499763)) (node (lf 6510338127) (lf 140754334285892) (lf 6510338127) (lf 6510338127)) (node (lf 1157563658807279808) (lf 1062950674377408560) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 125906229502117) (lf 131952334995534) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 8855446057362144362542) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 108860778528776) (lf 7986798663) (lf 7986798663)) (node (lf 3391797) (lf 1153049061244076102) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 918813494592765968) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 990904631520952460) (lf 1135017065582280776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192090799) (lf 8707538824106122330132) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731956871) (lf 123151745310744) (lf 9731956871) (lf 9731956871)) (node (lf 9002839869819446395028) (lf 1135012667535654936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972287513) (lf 1130538756333289492) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577773750) (lf 17181098006) (lf 16577773750) (lf 16577773750))) (node (node (lf 48929945346057) (lf 1135014320695902262) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126004373065187498) (lf 1135001672419491884) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 942181) (lf 1130534362850115672) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 1099008059235991600) (lf 3260681) (lf 3260681))) (node (node (lf 100617059360903) (lf 1080987066810892384) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 8855337974269622157364) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7584161893) (lf 78074720927756) (lf 7584161893) (lf 7584161893)) (node (lf 3178821) (lf 134156257230956) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 1134986279256260624) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 9298023804341949300790) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 8707691942095406694412) (lf 16040943787) (lf 16040943787))) (node (node (lf 110510650499207) (lf 89619861536784) (lf 110510650499207) (lf 110510650499207)) (node (lf 62126769446929) (lf 918828887084204056) (lf 62126769446929) (lf 62126769446929)) (node (lf 46734814781461) (lf 1135023662652096590) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731837160) (lf 8781478922788425629716) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 79724123619464) (lf 1008913530458210348) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669479) (lf 1008922871206674456) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 1130538757541249062) (lf 1810635) (lf 1810635)) (node (lf 1711436585663037532) (lf 135250937036836) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 14899724438) (lf 1135012667535679552) (lf 14899724438) (lf 14899724438)) (node (lf 4362592311) (lf 7822284274044454305838) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 7969660047360073564168) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 8781713129760258621496) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 90671650296583557193433100) (lf 7379508356586416799760) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502109321) (lf 7527172407557188288576) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873101) (lf 1153055654421626892) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5167489035) (lf 79170609111056) (lf 5167489035) (lf 5167489035)) (node (lf 16308953267) (lf 1080959575597105176) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 16845438984) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566565) (lf 9002983966861419020308) (lf 8389566565) (lf 8389566565))) (node (node (lf 5704458261) (lf 1008901984982138926) (lf 5704458261) (lf 5704458261)) (node (lf 4362543159) (lf 7527082324569524437036) (lf 4362543159) (lf 4362543159)) (node (lf 761941) (lf 1130534360702631992) (lf 761941) (lf 761941)) (node (lf 210014640521278) (lf 118758396592166) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1466531) (lf 954875276826345539) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 9298077843139431333934) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 91268592222216) (lf 15906676933) (lf 15906676933)) (node (lf 3457325) (lf 17181474884) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 26941189349415) (lf 9297978747454954586128) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 8265096213702441074752) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 129751902421006) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046280383705464964) (lf 112163272884248) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025331) (lf 954863182198259736) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215052822) (lf 16845488142) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 1071939182068629526) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238822162438) (lf 1080962877555081268) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 417835) (lf 8855301941074556616748) (lf 417835) (lf 417835)) (node (lf 778319) (lf 1130534361642156102) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 891820483057057840) (lf 3219847) (lf 3219847))) (node (node (lf 56628540203047) (lf 116554004594755) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728707) (lf 7379517383576880857140) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 127552476479496) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 127557845188696) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 1008885487811280912) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097415308) (lf 1008916274136924232) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080995317913796782) (lf 9002749779680795328532) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11745222791) (lf 138549404860440) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 109956934729752) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973286937) (lf 1130531059885998102) (lf 5973286937) (lf 5973286937)) (node (lf 7986913337) (lf 828752495148138532) (lf 7986913337) (lf 7986913337))) (node (node (lf 5972893717) (lf 900827140743299136) (lf 5972893717) (lf 5972893717)) (node (lf 532541) (lf 1135001672419557420) (lf 532541) (lf 532541)) (node (lf 106994141370981130044981282) (lf 1130537662458789992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522827) (lf 140753863868464) (lf 3522827) (lf 3522827))) (node (node (lf 11208532105) (lf 1135030259721961539) (lf 11208532105) (lf 11208532105)) (node (lf 8412670172895966150788) (lf 9298077846437966217268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145191) (lf 9002677717688710758412) (lf 16175145191) (lf 16175145191)) (node (lf 3162439) (lf 135255903092846) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 7084324422609508073488) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 8265042165009354391606) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722712141) (lf 118756651761676) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13490004101) (lf 810727101253836816) (lf 13490004101) (lf 13490004101)) (node (lf 11216124835161333678096) (lf 1008900880973791256) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 51132995510293) (lf 1135030259721961550) (lf 51132995510293) (lf 51132995510293)) (node (lf 140753663525096) (lf 107762072190996) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1204243) (lf 1135014320024813612) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 131948912230424) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 138001997414448) (lf 2056415) (lf 2056415)) (node (lf 14020088509751603462204) (lf 1153055656032239652) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 532505) (lf 109964249645128) (lf 532505) (lf 532505)) (node (lf 516151) (lf 9298023799943902789678) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 9076464691784659927048) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 1153056756886061112) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 810727103535677456) (lf 130303739125925) (lf 130303739125925)) (node (lf 972888033719779464) (lf 8265042170506912530496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104396091621) (lf 90169483231246) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3020005381) (lf 1134986279256612880) (lf 3020005381) (lf 3020005381)) (node (lf 31339638579237) (lf 900818886352863256) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406084) (lf 1130493675819008012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 1153051256911921172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136283283) (lf 1135002771931029550) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543129) (lf 8264952087519248678956) (lf 4362543129) (lf 4362543129)) (node (lf 15101305045) (lf 1130512371275055172) (lf 15101305045) (lf 15101305045)) (node (lf 141304224686273) (lf 134151559610406) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10773348927598900822020) (lf 1080976073842098252) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027620231151800) (lf 1080959575597367342) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 1062924286098276360) (lf 15369543845) (lf 15369543845)) (node (lf 3457327) (lf 129755660517446) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (node (lf 61027123601455) (lf 7822284257551779889168) (lf 61027123601455) (lf 61027123601455)) (node (lf 130305886871749) (lf 1080969471202082880) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211023) (lf 17181032462) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 116559171977240) (lf 1171471) (lf 1171471)) (node (lf 134702859493557) (lf 1135007169977434136) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973401685) (lf 1130494775867523092) (lf 5973401685) (lf 5973401685)) (node (lf 974903) (lf 108861718052886) (lf 974903) (lf 974903))) (node (node (lf 1677910037) (lf 900827140072210486) (lf 1677910037) (lf 1677910037)) (node (lf 1548459) (lf 9298059827641410191404) (lf 1548459) (lf 1548459)) (node (lf 141302345490649) (lf 16846094424) (lf 141302345490649) (lf 141302345490649)) (node (lf 3449251) (lf 15570108464) (lf 3449251) (lf 3449251))) (node (node (lf 10847144912192639614982) (lf 1135023665269669972) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 864790089736650804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 135249057988616) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 135254426697816) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260750) (lf 9298113855443775946768) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322848423038629232654) (lf 954875276826361932) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1974385) (lf 91269397528596) (lf 1974385) (lf 1974385))) (node (node (lf 1140973581) (lf 810742501865848876) (lf 1140973581) (lf 1140973581)) (node (lf 65424633258023) (lf 112155421147160) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564360392) (lf 1130534359360454692) (lf 14564360392) (lf 14564360392)) (node (lf 7852597337) (lf 101166076067876) (lf 7852597337) (lf 7852597337))) (node (node (lf 3825410057) (lf 105558351306816) (lf 3825410057) (lf 3825410057)) (node (lf 8389107765) (lf 810743595673223214) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 1130537662727225452) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 9076680890955053170744) (lf 3162383) (lf 3162383))) (node (node (lf 15637733513) (lf 774698303697911824) (lf 15637733513) (lf 15637733513)) (node (lf 47834057990151) (lf 8265096207105371308084) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241481) (lf 90169349013516) (lf 15638241481) (lf 15638241481)) (node (lf 3293511) (lf 17181884534) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 9076870068527682142312) (lf 90119)) (node (lf 101166211170440) (lf 900799095143333904) (lf 101166211170440) (lf 101166211170440)) (node (lf 109964519030918) (lf 9298167918430513791028) (lf 109964519030918) (lf 109964519030918)) (node (lf 7315742795) (lf 9395634188) (lf 7315742795) (lf 7315742795))) (node (node (lf 9739988966106397196292) (lf 3383707) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 62125695688749) (lf 9298167898639304491024) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 1008918473160179788) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 1062930883168043028) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140957193) (lf 900814494413422636) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407757334) (lf 1135019264605519896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 1130504672680280102) (lf 761931) (lf 761931)) (node (lf 1693418338862694456) (lf 108862657576996) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 172045) (lf 105558888177728) (lf 172045) (lf 172045)) (node (lf 12953559213) (lf 819750794927980590) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 140754334695542) (lf 1892515) (lf 1892515)) (node (lf 3277079) (lf 129754720993336) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 9297933711458680799248) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 1008906378532208694) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930605) (lf 135249326424076) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9814001136676590682123) (lf 878307490117713936) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 7717953587) (lf 864786790262095896) (lf 7717953587) (lf 7717953587)) (node (lf 119311307530437) (lf 9298167936022699835476) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 129752305074196) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 864786790463569966) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 7084333445201925619756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 138005084799024) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 7969822193439333613606) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6510092305) (lf 109964249710664) (lf 6510092305) (lf 6510092305)) (node (lf 12819292335) (lf 8855337970971087274030) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 82472499068936) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 9076689904751377694788) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 846771849111306380) (lf 7379517363785671557136) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302231115) (lf 8855355995265201438784) (lf 5302231115) (lf 5302231115)) (node (lf 132507057627309) (lf 972855590743572494) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835723) (lf 107214061027352) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864341) (lf 1008905279020367896) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 1130533258238197772) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461493) (lf 1153055654958497812) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954862087049461892) (lf 954862087988478004) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526453) (lf 819749695953223724) (lf 12953526453) (lf 12953526453)) (node (lf 16980353229) (lf 1130534361507938372) (lf 16980353229) (lf 16980353229)) (node (lf 141304157438144) (lf 1153052357631524902) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 12148056197) (lf 5772001347) (lf 12148056197) (lf 12148056197)) (node (lf 565315) (lf 1008901980485763118) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 7969822176946659196936) (lf 7047274535) (lf 7047274535)) (node (lf 3309873) (lf 8781623065464292442182) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764917767) (lf 3424627) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122169894) (lf 8265042144118633463824) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 109956934778952) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 6789077440436839301140) (lf 7449927759) (lf 7449927759))) (node (node (lf 9961593105863934074886) (lf 13086933016) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 6936804533563976614036) (lf 105558888153112) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401625) (lf 16845537300) (lf 5973401625) (lf 5973401625)) (node (lf 135805928259766) (lf 130851950936086) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 3825410071) (lf 1008906378532118582) (lf 3825410071) (lf 3825410071)) (node (lf 1466539) (lf 954857684640317484) (lf 1466539) (lf 1466539)) (node (lf 140752589668568) (lf 16846340214) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178761) (lf 2097200) (lf 3178761) (lf 3178761))) (node (node (lf 12282290311) (lf 131948912230467) (lf 12282290311) (lf 12282290311)) (node (lf 112713432342661) (lf 900818886755680308) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266164902) (lf 1153051256106614792) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408193) (lf 135255500439656) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1153055660864077932) (lf 1106053)) (node (lf 127555698213000) (lf 79170608758800) (lf 127555698213000) (lf 127555698213000)) (node (lf 1646665) (lf 864791189785149494) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 1071933684510490636) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740205143287027277830) (lf 3506559) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 35737416605713) (lf 819749693805658136) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309182611) (lf 9298239989218691383372) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363565) (lf 101165002326036) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 79724190736521) (lf 107213927071788) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669491) (lf 131948912164888) (lf 135802102669491) (lf 135802102669491)) (node (lf 1558297154291384394) (lf 1130522264866586662) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 2056435) (lf 129753378816036) (lf 2056435) (lf 2056435))) (node (node (lf 14966513807) (lf 1080969474624847936) (lf 14966513807) (lf 14966513807)) (node (lf 16980091053) (lf 8855256906177794457646) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 666607514862911496) (lf 1990851) (lf 1990851)) (node (lf 3440925) (lf 17181376568) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3539291) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 8855220860888101011472) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502125705) (lf 1135007169977696310) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016824881924623630434348) (lf 1153049057351761932) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 11476787339) (lf 954842291477176336) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 954858784151683096) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 9298240000213807661152) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 17181081620) (lf 2007157) (lf 2007157))) (node (node (lf 1677893651) (lf 107214061289518) (lf 1677893651) (lf 1677893651)) (node (lf 35737953558581) (lf 8264925065921484406828) (lf 35737953558581) (lf 35737953558581)) (node (lf 794717) (lf 16845832248) (lf 794717) (lf 794717)) (node (lf 9335178535360133824700) (lf 108862791794726) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351843) (lf 1135017070347386952) (lf 1351843) (lf 1351843)) (node (lf 4362592313) (lf 918829987267182638) (lf 4362592313) (lf 4362592313)) (node (lf 15638241477) (lf 90169080578056) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 130855037943876) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 819734302790434832) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1008911876090347584) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368016167084) (lf 108861181181966) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112711552835717) (lf 107215269134360) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 900819985864507416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 1130494775464869902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513849524) (lf 91269531746326) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10256632912558071889926) (lf 1008905283517022260) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 499755) (lf 864785691690139692) (lf 499755) (lf 499755)) (node (lf 794719) (lf 16845946950) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 1071957873766367280) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113556504708) (lf 131954482479182) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 9298167915131978907694) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 8560181037701221892104) (lf 7986798631) (lf 7986798631)) (node (lf 3424565) (lf 1153051260267364422) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943849737030778894) (lf 8855355968876922372112) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062962225558880396) (lf 954873077937373256) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192058031) (lf 9076473705580984451092) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96216999387271) (lf 123158389325848) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 918844280247222296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385241) (lf 140754333892628) (lf 5973385241) (lf 5973385241)) (node (lf 135805928259766) (lf 8781713111068560949270) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48932092846103) (lf 900825483422728227) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548349) (lf 954857684774584364) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 1130538760896692312) (lf 827459) (lf 827459)) (node (lf 3293449) (lf 140753326932016) (lf 3293449) (lf 3293449))) (node (node (lf 127005875364007) (lf 1080987063388209219) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 9298059832039456702516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584161865) (lf 81373255860236) (lf 7584161865) (lf 7584161865)) (node (lf 3195205) (lf 135255768875116) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 3154468875) (lf 6420241635954756255760) (lf 3154468875) (lf 3154468875)) (node (lf 57730333745223) (lf 7527172402059630149686) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772246187) (lf 107761535320076) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490004103) (lf 107212047581200) (lf 13490004103) (lf 13490004103)) (node (lf 11215908654132681342992) (lf 94563234840600) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 64327403610181) (lf 123151745466446) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507124990184) (lf 9002839851673342902292) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9731948684) (lf 1080958479508570156) (lf 9731948684) (lf 9731948684)) (node (lf 135802102669463) (lf 1080980466318344216) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056413) (lf 140754334040102) (lf 2056413) (lf 2056413)) (node (lf 1711436585663037500) (lf 17181212708) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14899724430) (lf 918844280247222339) (lf 14899724430) (lf 14899724430)) (node (lf 4362592303) (lf 864786791738638382) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 8707529810309797806088) (lf 7315726437) (lf 7315726437)) (node (lf 3178785) (lf 9003074058645175894072) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 7527082309176361648144) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595131529) (lf 900825483825446976) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873069) (lf 1153056753933271052) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3020038157) (lf 1080943082922860560) (lf 3020038157) (lf 3020038157)) (node (lf 16308920467) (lf 1135002771930857496) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 1130534357481406472) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566549) (lf 8781695095570539806740) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801155093) (lf 1008913530592428078) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655833) (lf 810742496161595436) (lf 3825655833) (lf 3825655833)) (node (lf 8389369933) (lf 1130537659237564472) (lf 8389369933) (lf 8389369933)) (node (lf 210014103650366) (lf 127554489745446) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1351717) (lf 954875284275494988) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 954858784151945262) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 8560036922513145774088) (lf 15906676901) (lf 15906676901)) (node (lf 3506477) (lf 1153051260133146692) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1006706695) (lf 3309933) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060971) (lf 7379562399781945344016) (lf 61026184060971) (lf 61026184060971)) (node (lf 12249124504285601153092) (lf 8855392024062220468288) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9298240007367613317292) (lf 130851414065166) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828891648401546) (lf 10939383832) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322573477) (lf 100061329932312) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038389123694614) (lf 1130538755930636302) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974963) (lf 101165136543766) (lf 974963) (lf 974963))) (node (node (lf 12282159251) (lf 1135006073083625524) (lf 12282159251) (lf 12282159251)) (node (lf 1414164371881738282) (lf 900814488709169196) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1843423) (lf 1130537660177088582) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 13153894448) (lf 3293443) (lf 3293443))) (node (node (lf 10846928735012479320070) (lf 1008922877850550356) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613893) (lf 8264961099116549947444) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 129751499767816) (lf 15638257863) (lf 15638257863)) (node (lf 3522871) (lf 129756868477016) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 855780147877691534) (lf 1080943082922950672) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028197556295) (lf 1080973869248593992) (lf 61028197556295) (lf 61028197556295)) (node (lf 131957436268718) (lf 9076536755975767752724) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 783705509597364358) (lf 138546787147800) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772698647) (lf 1008916274136809496) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622493385) (lf 1130504672546062372) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986815065) (lf 11006246948) (lf 7986815065) (lf 7986815065))) (node (node (lf 31337759285257) (lf 918839888039215168) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389140541) (lf 8855446056262632734764) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 1130538761970434152) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 140753998102576) (lf 3178765) (lf 3178765))) (node (node (lf 15637733541) (lf 1135030264486920288) (lf 15637733541) (lf 15637733541)) (node (lf 1630279) (lf 1008905279020580916) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 1153002877862707212) (lf 15638257865) (lf 15638257865)) (node (lf 3211591) (lf 17181818990) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 7527046280379342618640) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 8855337975369133785142) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722712109) (lf 127552744914956) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13490069641) (lf 810737552788455440) (lf 13490069641) (lf 13490069641)) (node (lf 11216124835161333661712) (lf 1080958476085461016) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 64327135043605) (lf 1135039055815114830) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 9002893894868871446548) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 810743601377476654) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 138546787303448) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 2056240) (lf 1728715) (lf 1728715)) (node (lf 141304224719085) (lf 11140464678) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 794649) (lf 954873077803057219) (lf 794649) (lf 794649)) (node (lf 516143) (lf 7527172397661583638574) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 6124994647185017716744) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 108864805060676) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3228003) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 8264952072126085890064) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044945627757707400) (lf 8855337980866691924032) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823949) (lf 91268994875406) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5167751181) (lf 1135014318145765392) (lf 5167751181) (lf 5167751181)) (node (lf 29140480991253) (lf 918833285130780696) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 1130494775330652172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576213) (lf 9003083046053221351444) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136283269) (lf 819754099167117364) (lf 117110136283269) (lf 117110136283269)) (node (lf 11511056563710617616408) (lf 8855247897879028072492) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15101305037) (lf 16845930564) (lf 15101305037) (lf 15101305037)) (node (lf 141304224555201) (lf 135251071254566) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88255274414894044026257412) (lf 1135019267223158860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 1135002771931119662) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 1071931485487235080) (lf 1892455) (lf 1892455)) (node (lf 3522863) (lf 130855172161606) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1543626759) (lf 3375473) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060943) (lf 864770299064221712) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 1135012667535835200) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 8781623034677966864398) (lf 7584210991) (lf 7584210991))) (node (node (lf 43433863553039) (lf 116553870237720) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973625493) (lf 900825483422728216) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603545) (lf 137998641790996) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986667575) (lf 9076689879462610255894) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 918841538581725238) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056381) (lf 7822338316140471222316) (lf 2056381) (lf 2056381)) (node (lf 141302345474265) (lf 16846225512) (lf 141302345474265) (lf 141302345474265)) (node (lf 3482023) (lf 15838576688) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120685952352403462) (lf 1135023662652096579) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 7822284277342989189172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 17180983304) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 17181638744) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 3473789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 1008885487811346448) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920480632667160590) (lf 112155958034508) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129856946281) (lf 8707610881700160389140) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175854093) (lf 878300894926897196) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633159703) (lf 954875276826345496) (lf 65424633159703) (lf 65424633159703)) (node (lf 15034163400) (lf 1130537657895387172) (lf 15034163400) (lf 15034163400)) (node (lf 7852597305) (lf 8707691955289546227748) (lf 7852597305) (lf 7852597305))) (node (node (lf 5972893705) (lf 954868685058244672) (lf 5972893705) (lf 5972893705)) (node (lf 499757) (lf 810743596210094126) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 1130537662861443182) (lf 1876131) (lf 1876131)) (node (lf 3244303) (lf 108863999754296) (lf 3244303) (lf 3244303))) (node (node (lf 12416491657) (lf 783705503086870544) (lf 12416491657) (lf 12416491657)) (node (lf 98531217785703672605851654) (lf 8855392017465150701620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145161) (lf 7969732107153134878732) (lf 16175145161) (lf 16175145161)) (node (lf 3342663) (lf 9076870059731589120088) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155655) (lf 3490125) (lf 1153052362060709992) (lf 155655)) (node (lf 127555698213028) (lf 918813493921251344) (lf 127555698213028) (lf 127555698213028)) (node (lf 1035937878814244998) (lf 9298239976024551850036) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742763) (lf 972854491231944716) (lf 7315742763) (lf 7315742763))) (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 35737416622097) (lf 9298239956233342550032) (lf 35737416622097) (lf 35737416622097)) (node (lf 5839167571) (lf 1080976068271849548) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171696) (lf 1098959680723877908) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 26939175837705) (lf 900827139401121836) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730988573316399126) (lf 116553870327832) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778323) (lf 1130511269750145062) (lf 778323) (lf 778323)) (node (lf 1693418338057388088) (lf 8781541981979301953572) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 761877) (lf 1008911880586788928) (lf 761877) (lf 761877)) (node (lf 16980123837) (lf 7822239238048180518958) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 76974940848136) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 130854232637496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 7084333429808762830864) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 1135007169977630774) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722466349) (lf 17181016076) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9597722763) (lf 900827137522073616) (lf 9597722763) (lf 9597722763)) (node (lf 7717969971) (lf 900815587817930776) (lf 7717969971) (lf 7717969971)) (node (lf 134704738771155) (lf 9298239993616737894484) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880275) (lf 130851816718356) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 900815593925050414) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 7379481350381815316524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 138005219033136) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131196) (lf 9076626837863919976486) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1297089473536000016) (lf 1008916280780783688) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 1564855) (lf 9298059828740921819182) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 7969669054559328321544) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 118760409858116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674276) (lf 7527091316375616405520) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7181279307) (lf 9298077853035035983936) (lf 7181279307) (lf 7181279307)) (node (lf 139104127590573) (lf 140747018207246) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743109) (lf 98966985670680) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987297813) (lf 1080962874132037656) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 1130534357749841932) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664330421) (lf 1153056754470141972) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 116560313360516) (lf 954870335466537012) (lf 116560313360516) (lf 116560313360516)) (node (lf 105565532897460) (lf 8264961094718503436332) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826911) (lf 1130537660042870852) (lf 1826911) (lf 1826911)) (node (lf 1157563658807279808) (lf 1153055656166457382) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 15369412773) (lf 123151745400899) (lf 15369412773) (lf 15369412773)) (node (lf 581699) (lf 1080959575597432878) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 8707691939896383438856) (lf 7449927751) (lf 7449927751)) (node (lf 3195187) (lf 9076770970644182138950) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 91277957880799342247591950) (lf 9298059812248247402512) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629901) (lf 1008916274136858696) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449731119) (lf 82473304375316) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956875) (lf 123151745048600) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424759972) (lf 1008911876090232856) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288981) (lf 1130531059751780372) (lf 6510288981) (lf 6510288981)) (node (lf 16577872054) (lf 134150485868566) (lf 16577872054) (lf 16577872054))) (node (node (lf 5972893719) (lf 1008913531129298998) (lf 5972893719) (lf 5972893719)) (node (lf 2056371) (lf 94563771990060) (lf 2056371) (lf 2056371)) (node (lf 140752589652184) (lf 2097403) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211529) (lf 1062968266563715120) (lf 3211529) (lf 3211529))) (node (node (lf 15503646887) (lf 138549404860502) (lf 15503646887) (lf 15503646887)) (node (lf 125908377247941) (lf 7822320306140008218676) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 9076870015751124008968) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 17181769832) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 1153055660998295662) (lf 1138821)) (node (lf 127555698196616) (lf 1008885487810838544) (lf 127555698196616) (lf 127555698196616)) (node (lf 48933166964805) (lf 8265006136212335362102) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726059) (lf 1098955282677366796) (lf 15906726059) (lf 15906726059))) (node (node (lf 9740205143287027277828) (lf 3539327) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 62126769446957) (lf 864785690750451736) (lf 62126769446957) (lf 62126769446957)) (node (lf 1089987672217763986) (lf 116554004594766) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 141303419363561) (lf 7969822183543728963604) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 79724123619464) (lf 954870334929666092) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802505339063) (lf 138546787237912) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827037) (lf 1130531060959739942) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 130852890460196) (lf 2056427) (lf 2056427))) (node (node (lf 12751913102) (lf 1080969471201927232) (lf 12751913102) (lf 12751913102)) (node (lf 1135012671898681516) (lf 7379562416274619760686) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990819) (lf 6789068426640514777096) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 9076770962947600744504) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416781) (lf 6715425569931664982032) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147913) (lf 8855446061760190873654) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016824868412175078228012) (lf 9003074034455920082956) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13624270987) (lf 954842291477438480) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 95663283355672) (lf 16308936883) (lf 16308936883)) (node (lf 134705007239381) (lf 1130493675550572552) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852679253) (lf 8707836061681529323540) (lf 7852679253) (lf 7852679253))) (node (node (lf 1677893637) (lf 954858784151855150) (lf 1677893637) (lf 1677893637)) (node (lf 31339772813337) (lf 8855220876281263800364) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820749) (lf 1130522266074546232) (lf 6241820749) (lf 6241820749)) (node (lf 210014640652382) (lf 8560181054193896308774) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1368227) (lf 112155421147203) (lf 1368227) (lf 1368227)) (node (lf 4362592305) (lf 8265060175009817395246) (lf 4362592305) (lf 4362592305)) (node (lf 15638241445) (lf 1153011673687425032) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 134153572876356) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3391851) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763625100) (lf 8264961079325340647440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1053954476615417994) (lf 1080969471202017344) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8855504637150434525356) (lf 118756785979406) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 774698310208405636) (lf 109955995164696) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593222676) (lf 918834384642424856) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151126) (lf 1130504671069667342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1103514964915290292) (lf 10066722838) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10256777027746147745798) (lf 1008905279020490804) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 516147) (lf 864785692227010604) (lf 516147) (lf 516147)) (node (lf 6376054863) (lf 1130522267014070342) (lf 6376054863) (lf 6376054863)) (node (lf 3187075) (lf 1098979471933243440) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 138546787237955) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 9298239972726016966702) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 9076689871766028861448) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 9076870049835984470086) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 9298077826646756917264) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464460) (lf 8855392028460266979400) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131957436268774) (lf 90169885884436) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 11745239183) (lf 131952334995480) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424645268) (lf 109956397858840) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288969) (lf 1130511268676403222) (lf 6510288969) (lf 6510288969)) (node (lf 7986913385) (lf 9076870023447705403414) (lf 7986913385) (lf 7986913385))) (node (node (lf 1677893641) (lf 900825489529700416) (lf 1677893641) (lf 1677893641)) (node (lf 4362575925) (lf 1008900880974135340) (lf 4362575925) (lf 4362575925)) (node (lf 827427) (lf 1130533264412213352) (lf 827427) (lf 827427)) (node (lf 3326217) (lf 1108016358136594480) (lf 3326217) (lf 3326217))) (node (node (lf 8486322024707295297670) (lf 1080987068958376032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 8265060178308352278580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 8559955859918876213260) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293509) (lf 17181802604) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1138823) (lf 1138823)) (node (lf 7181033515) (lf 6641602564839673528336) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964745) (lf 900819986267308086) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 1153029266142167052) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731907717) (lf 774708755769425936) (lf 9731907717) (lf 9731907717)) (node (lf 11216124835161333678124) (lf 954857684640038936) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 48933972254741) (lf 131948912230478) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663541484) (lf 9076626827968315326484) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731948680) (lf 1080971124496269356) (lf 9731948680) (lf 9731948680)) (node (lf 100617327796375) (lf 1135023662652096536) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 138001057775664) (lf 1827027) (lf 1827027)) (node (lf 1711436585662906428) (lf 8707836070477622345764) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 122058542596238) (lf 918844288233209928) (lf 122058542596238) (lf 122058542596238)) (node (lf 532543) (lf 8265006131814288850990) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 8781316786604770230280) (lf 7852597349) (lf 7852597349)) (node (lf 3244321) (lf 9076870042139403075640) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 810727102998806544) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107668906121) (lf 7822320312737077985344) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639757) (lf 81373390077966) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5167521805) (lf 1080971122617221136) (lf 5167521805) (lf 5167521805)) (node (lf 8929043885775664726162) (lf 819754091852234776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 140754333794312) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566517) (lf 8781713109969049321492) (lf 8389566517) (lf 8389566517))) (node (node (lf 5704687637) (lf 1080959579020197934) (lf 5704687637) (lf 5704687637)) (node (lf 4362543157) (lf 7822230229749414133804) (lf 4362543157) (lf 4362543157)) (node (lf 761933) (lf 1130538758749208632) (lf 761933) (lf 761933)) (node (lf 1720439936224313406) (lf 129753513033766) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10773348927599370608674) (lf 1008918473160097859) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 141300197728441) (lf 95663283617838) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 8781397851398063046664) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 118760544075846) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3162479) (lf 1543577607) (lf 1543577607)) (node (lf 26941189316623) (lf 7527136352371890192400) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249052438445024641036) (lf 9298113881832055013440) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1957999) (lf 134149948997646) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 5235040280) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447589) (lf 1008906378532012056) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 1130485979774369812) (lf 1777753) (lf 1777753)) (node (lf 7986896983) (lf 9076626829067826954262) (lf 7986896983) (lf 7986896983))) (node (node (lf 12282159239) (lf 1135014320561684532) (lf 12282159239) (lf 12282159239)) (node (lf 1564861) (lf 900814489246040108) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 1130538759688732742) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 13288128560) (lf 3350935) (lf 3350935))) (node (node (lf 10847144912193109418018) (lf 1080980466318344259) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 46734412161093) (lf 8855256909476329340980) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 130851011411976) (lf 15638257831) (lf 15638257831)) (node (lf 3178809) (lf 130856380121176) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 1134986279256702992) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028197523471) (lf 9298167929425630068808) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436235950) (lf 1153011674492731412) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187857) (lf 138551552344088) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 1080973869248479256) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866671304) (lf 16845668388) (lf 123159866671304) (lf 123159866671304)) (node (lf 7986815033) (lf 972867685371478052) (lf 7986815033) (lf 7986815033))) (node (node (lf 48929945329673) (lf 918839882200670272) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074925) (lf 9298167914032467279916) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 140754334580840) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 7305793459875714990136) (lf 3195149) (lf 3195149))) (node (node (lf 12416508041) (lf 1135039058432458864) (lf 12416508041) (lf 12416508041)) (node (lf 47834058006599) (lf 1080962874132250676) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789388489) (lf 82472767504396) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227975) (lf 135256305746036) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204363) (lf 3473751) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 774698306516647952) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 9298059833138968330294) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 129751768203276) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 900799099506311300) (lf 878300893047848976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 1135001672419213336) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 1008922871206690900) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 108861583835156) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 819750800632234030) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1080987063388209176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 138003205521456) (lf 2056403) (lf 2056403)) (node (lf 141304224653533) (lf 972868784883105830) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 532497) (lf 954873085252239432) (lf 532497) (lf 532497)) (node (lf 12953575607) (lf 900815588220796974) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 675614714117668872) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 8560181070686570725444) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884133) (lf 8855247882485865283600) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874296258696) (lf 9298059838636526469184) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057823917) (lf 7969741115451901263886) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81000834017446539126980612) (lf 94568939094040) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412517) (lf 98961281417240) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 1130504670935449612) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 9076870022348193775636) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 98966046916740) (lf 864790095440904244) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115288719541) (lf 9297969755648862617644) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980386013) (lf 1130522266879852612) (lf 16980386013) (lf 16980386013)) (node (lf 141303419248833) (lf 17181229094) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12148121765) (lf 1135019269370642508) (lf 12148121765) (lf 12148121765)) (node (lf 140750441922748) (lf 954858784286212142) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 1107960283043069960) (lf 7449944167) (lf 7449944167)) (node (lf 3178801) (lf 134153707094086) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617368583) (lf 3408241) (lf 2617368583) (lf 2617368583)) (node (lf 25841409253391) (lf 8265006115321614434320) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 8855446067257749012544) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856700463) (lf 1153049057485979662) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863536651) (lf 116561319460888) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702591025317) (lf 918839882200645656) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288983) (lf 1130504671472320532) (lf 6510288983) (lf 6510288983)) (node (lf 65428660084791) (lf 118757322850326) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 31337759301653) (lf 100066497511478) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 918828887755554860) (lf 1564851) (lf 1564851)) (node (lf 123709958095064) (lf 16846258284) (lf 123709958095064) (lf 123709958095064)) (node (lf 3514795) (lf 15972810800) (lf 3514795) (lf 3514795))) (node (node (lf 12282355879) (lf 1135023667417153620) (lf 12282355879) (lf 12282355879)) (node (lf 97926681115943859833552900) (lf 8265006135112823734324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 8781695088973470040072) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 129757942218856) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 1080943082923016208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339945998) (lf 1080976068271784012) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946225) (lf 9002758786880050085908) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1140973577) (lf 819749701120606252) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407855654) (lf 112155958018072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866671304) (lf 1130538757407031332) (lf 123159866671304) (lf 123159866671304)) (node (lf 7852466233) (lf 8781478931584518651940) (lf 7852466233) (lf 7852466233))) (node (node (lf 5973155865) (lf 954868679756505152) (lf 5973155865) (lf 5973155865)) (node (lf 8389107757) (lf 8264952088618760306734) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 1130538762373087342) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 9076689898154307928120) (lf 3195157) (lf 3195157))) (node (node (lf 15637880997) (lf 810727101253746704) (lf 15637880997) (lf 15637880997)) (node (lf 98531217821732469624815622) (lf 1008905279020646452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461640) (lf 9002749775282748817420) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457353) (lf 1153052360986968152) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p33356 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a342568db50ba2443c7b086f11eb136d625691211eb512b62568581222512b68909135227e16cc1e68dcd095a45146da44ad879a16cc6e684ad0b7a444a6e6c1af0bba1642256c68d05a616cc324846508b611848909141227e44d488e90fd095936d67978dcd00ce36d2797c05900b63cba256cdd3079a12b47f18f350de23f4c2529147224e3b828a3c1ab02c60bf404281db1bdf19dc3b244ad879a00bc0168def024612b42475127824e123a88ec3cd223a176c6ae83cd0a461d0c3a083850ab610fc893867507720864122836b00a20b441f884bd024204fa88ec591035a447289fc6490d1a449c324868d227e1d0a8a2c5db2225450e0348114a27f0e141dc84650d1a44fa8a0d1210d1a420488985d11fc944fe89281fd0489290689f8a410d6a28e289fc6b70d7229ea89ec4a5222944ee04491398f3644de4398766a26b1744889512185a61a34840912122251f0e43387c2a26717bc0ec91318cee210a897c8710f7d44a68789129011144b61e383fd011244ae3f9912990e21d92441c883110a2042893d02b0ce9449610c8674a24311942c28649079a1a3489087430e8219d41c2902b0432091402880f301e215540c98029024a0dac6b191238dde3592890c5dd0c921a3433a902b223f086413a4ce99a6a0b04674511d8e8619c41c290c6a237127c88cc87b102b21bc40a51179ec21bbc7b15115879a10cc02283f0a2271a3433751118b221c343538522a1e30f1c0d587a50fe6076c36e83fe85a716c4346871d0c960b4c23290f10c99443e21885fea21b0cd419d8c08a21722143ed41bd8352423c0de474b89ea1d2a884c3950765441e43d886d8e0a1d6e3ad886ca20b0f141ed510390e21fca880c1a9037143fe0cf819915d143f60848e1ca1f7066c53050f980d6027a87bc10502163812732c16f02c605ec73250f584ea19ca879c5d10bfd0b4e879868d0b621c74326864b0e3a1a343a0855d0ab61d0c1c285b121ea11ac290867520ea40ac831821905a543d62d8845f0d4a1b2436584a70a460d8c80d46a58e1a1a92879c68d0b621c74326864b0e861d041c2853d21e2157c11e851b0cea41d4815906305a71b2c169836aa1e31d0c1c2867520ea40ac83182190d960b7c12246a58d4a148a877c2c10b3600e40dd50ed8d8e1ca2875c11f028143a60c983a90ce9035606a800f01b11b0e36186bd0b21439e36c872ea1cb0dfc3148718a04b14d43119024a1c7143c0ca472b8332067c57343c38a8a1caa0a3c70b0e521cac35185b10b21050e0a18011028d0f061e183570781438602783ec8ea7002c3a98750a1bf184422750a980f242a286ed0211061436e0ac80a7031d1e1e4378786a1b316b41f550d78b3606e286ac31d217d434e2ef86a3062a1ba2159c2b306d543462a0846e9e4b3c9437a8f269e871c0437b8f42a19f0aac19050cda19a3e047c186f51f1543368668fd30df23f92866c7010dee3f6a865c11f02b143262d9846107e5431e10c824490af21c442b50c58b7601441f750c3905e1fba860c8730f3542fe35186e8a17b175485b50bb82420daa3d1c11f009a0b8c0a247578eae1e8a85cc3cf080942de1e78406a1630f3c858503584de0daa406d035101942d6305866ea167202443a50b18bc6101a857c1af03dd42b62c386caa157086413d50a98bbe102e1e7840aa14f0f3c852c5e30815428e0d785e303dd1de64338778a1430e1c1df4809910a20223c0c8590f01214e4338852a13f1a8c364509d8a7a11aa84dc70b0e55426643987ec9033221440c475d8eba203284bc8790f6142568118832a12720644428874904320dc41050918eb62072847c7ef105e1e82846c38520b91e363e6886f0f19422e3f68873108942261cb839d171d421e35b837b0e2d4216305864c90bb217434350838f9a21bc43d50818bb219ba83fc883110a1f2283ec21904ed41ee2e985fea0f316ac36585810bfd41de2ba86e4a0eb16042c3866ea0e715d42bb866ea05b154c81650718ebe21fa837c5d90dc941b632d90650d131a2442ec883110a2172835d0430c4a21f434388618eba2182821c37d208541a68108874a0cf221c811903ca0cb154c32d872ea0c70e141dc503d86f240f2830c1b103660daa82fc1250051417610c824aa0b71e9443887eaa0b3113429150578e160e34324872c8ec71d8c3e78300a07b14e435b871687270e4c81e478b90f21e2a3acc759076541560df83890489414e0798194a0a3049c0c947cb90f21f2a827c3d107a6148a826c2a10599412e26d84870945412624384cea08f01e420350458c4a08da821c5390c4a1c62820c21907120daa3acd0230fc914161bf86250d0e217442f87630eb2202443b87190a02141281fc19b033e281281ec2a1060140ee29c8716a0731e6433bc8710f4919d633a857f0ced1f9e44783b30ec31d843f347bd8ec21ef281bc65d0db61cc241cc65b0aa61b6c397474f8e9e20e42b9503590c6222a819c735206309a4817c88b0f77218c3dd502d8cb61cd2815c3a10e8540a6134885d0f6f22143db5027823e00a2105c1c504154096343871910be408e43c8876a0432214441501f87720d64190501d9106222c3b1875d10ea203438c85058a0a11fa80dc34520330e0c1dc47918712091a3afc75f0f21405e70f8e050cfe388280ac2890cbe1a22809c44b08d1) (ReplayFast.packedGroup 6 0x16c0c091951e1e171c1d8810b011a1dbc3b687e1105e1ff43e283ff1b6a0a6c14a84c308ee19fc1128f131c763c3478a86e904e209bc2c386a90c9a1c841b55197858a04e28cacdad1e12060402d8ef504e638ec080808d0ede1f843fe8dad00b60f1c784919707fe172c8ca51979e12130c8cacf130dca1a8c8c9c6ff1e21464603d90b0a31f1a8c2db8590a31b0f1403284110996460c3fc8150a31716dc2599114a3130bf48bd51878e021bec77d82e11e214526018802d1bf5053e1e383ff029e1fe68a487f8a30b05ac2628af2a307172c26583fea30320bc3b6517f8bbe0c9e0378408864b0c941af8326a2fb00fc086915680bb0174051800aa1df06a4877517b835645ca8bcc1ab04ae076407087a922ef219c3be5175835607646f7808aa2e7171403181daa2cb0f3c2015163835604740af82f503b645660a887ab229321643c250cd80ea101a177c1c5027a0bae177835905d51b4608f813e8d9b14ec27a855e8cab1b442bc86cc8ca319542bb8650a19314fc39c85628f67218c3d94df78d6e1ae462b430d8e860b4a0c6c21304d10366186818d086610d406c8df70e5541ae2dd81cc9c470c7418a82069bef0e1c1c18df720d6388c8b3506b8d361a642d9860b0ca60f8423286d122c937de1c18387076e37da711c1991c45141632d82910a0921de134887710f21ee282fc60b0ce1388e0d08b0b16422a6c32d829120d5382605380ce81b30c34219843505a6036439e83b7070637de8668df70d4616dc36540d9861a0634219809b01b20d5c1ac91470aaa14ec29f914b03260e3c2db85bb21d60baa06cc18d086610a421a809b013a10340fe80d89bdb0d5c3cdc55503290c360c68433085210d404a809b013a1e6c82f81fd22c60c3224cc53f0e850c3e1768346861b103406cc0d90a7a45220dcc30f061a0daa06cc3cd2292036429d914b2192164c2db81b9021245620dcce090372386c6fd8e1f1bda388c116817309322a5a8b1d05f0686451c29e914b01b215e42ba85b70dca45cc8b18e08a2e7042488b505fa0be0ee41cf86e72199417e1e691490a1e145429e914b01b215f42ba85bb21024334103917103260c740f7826f20bd45c61d383a903dd45be1d2831ea0bf03c482f836aa2db15d42bb8670a2d73e0c7c3867d1f0943f6401887910151ec68b587b09bef37dc7f18fd30dfe3e0a86dc5c30b8a3cb26fbcdf71fb21bf47c04df78e021bec7c4479b886610d486d916c8373042487e8dfb1c36386470f85c303520f1c341822d0bde2114421887310e21e6c3f981b9036e000415c83ff028a131408f8df6a2db1cac1d183bf20360ee41a1916d021243f470d86fb0dea388c71285b70d461b2c837871d0e76405c8b3516d8e563d6c7ac91590dea16dc7b186a30d9641bc38e873b2216459a8b4c11f028938267048e070df6383a8b2d1590212458e87e8e1b0df6388a840d0811bd6042472150dba1b60e8c39550db831a025404d809d21b5455e05380d2a1b7436c39551558e161d1286dc3b90686033c00f90da8dd71a8c36746e78dce1604375510b9eba3d7c33e8f5a831b10cc21a8095013602740c69157070a45541d183bf20360ee40fe8343221606640d0867b22c60914127860f043216cc558828b22da45a43255163958a45948b1824707c208640a18b13156204dc1458e82a2db19243a051698e3a4562885c38507460efc8b49165048a084410c91670e7606640d08ab116422b1456b839d070240f41508355221621d28b5c879110d45a634a91678332068458f516588ca458e0688489003e05640c75161835e457e2f081eea2ab455c219809b013a45548aec53d228d45561c29155228d456e1d090aaa2b33d847ad86fb1eb145561e6853b22a9455e21983cd01360274395915706ae0d6c8a4850f0a7614f48a58195219216ec2448248a2af10cc395809b013a455c2879148a2af0f342af853b0a7a45568a590c90b764542126c0f50436029c126418d8866026c0c6857722aa1cac8a4914b879a452a8aac18d0c16184c1c2824703fa453e1d183b8a29714ec29e83f2831b063421982d30e56159e1c2856587460efa169c5670a1e15920c6c433086a025404d809d05a6452c1c2914f06c2406c1dc81fd0319454e44787df86aa1fa43ef512586021f4e44483e390de1f4a0c6c385049e0f348a2836906c245441f0845d07c6118c0c69051a0a2148a0c6c14304320d9428b8129031a19d433c873b0b0217643659124a29f452c1c282d3086610d412381fd070a0ee41d086790bb243328a5c433229645228a6c5750ce1452e1698433086a0f3404a809b013a143c8a5914d07e615e42ba85b70afa16ec8a883890dc6453a8a8c247049e086c068514fa19a0d1c1d39125032605540149145014e09228a6c53d0e55452e29d872aa293451c395c1a10e55420608180fb1c09122605380d0876b122435542d38d1a16cc219843501360274169864b0e3e42040fb81fd076a451e2aa855ea24b445c0818e511c9e1bec72b43b58e421a341da9125228d445e88b8f5aa28f091406880a704ea19d2840d081219945160d8821b00514506895808ca25b016c896513fa03604fa1dac3b50e9144d62e8866ea2430bdc0ed511d87420ee2889c01b0b213cbe2e78db5878e0ff2378c5db0cdd12b61e3806707fd0b4e8a085b305a6)) (q (ReplayFast.packedGroup 6 0x164c8f98f0923ea1dbc3f087fd23763c4c8f2c6a323c947d60be808ca3cb15b42b4876f0eda1f8441787fd0f5a0ffc8e184c523ca3bc28f9c3cd086212cc89683f11cde012c8f8c1851bf51d2e439883b0ae5198e38e874b0d9110260b78e6e84df3c2c13784090cc547863058f0e8813102478991e11df607e477881ab00b217348a0d1410eda20bc3d681d9232a09442ea8ef504b2417c78751ed83560164890c5cd224147863588f090812023e37c8f12811b0234000808e88131ac478485d5079e1024778805922821d9c43987ed23da3bec37591e0a3df109c2ff4409a3c61ac4784818123de000402b808f1d921d9c18e88730fda10228f7c6b11e1245043b388730fda47b62ea85a90dfe3c54788869123d217fc24884271e0647ae1e2803307b946563459194a3a71a2c2e886728cc73c2c331826e84e30604046876f0fc21ff48e981ef04e2479c2ff51d3a3763c4c2eb83c7063a3b2426283ff0b8e3c3c345860b03be19ca896c3cd23a5198e782805b23d63bec0fc8ef10b9e47b430382f10cc6475437391a08cc7173c0d5805b23da076412883c7011244b43b3876510e621c441d90f11e26174c8e185870d3a15cc3318f0f0d1619ca8f6c05b078e1ebc3d287e110e21ff43b283ff011a022427291d51e1147ae02d91c71e124754044876d0eca20bc43887ad23d63bc42e7860721e20bc48dc51eb80b6471c78491d501121db441787c50fb21dbc3f087fd0ece21cc3f683c70b5206bc2eb91eb05e20ccc0f782511dea0a5414d82250cf6443c78183db08a2193c2c3860b1e1e171c1ff86dd0dd23c4a8f5c5d723aa0f1c2d491e7221e3c0c1ee83db092211448f58f130de63c4478a871d2337466c32551eb8bae479c77a91d5078e47b48f5816902ea3b248658e6ea3d70f1c2d4910f1e060f7424891eaa3db47542d485d7221e3c0c1ee84911dea0c74764816923d73c548f48f110d7222428f4c6a30e3a1b228f3c6911e294796374831d1d9109be78591bf04dd465678782591de91bae1e286eaa28317541e7914101111bae01983dd232a125c3758f1105c239ba8f1c1f91df54716110836a881317541e784090dd2109c3518f03238a3c428f0cf0323bf109c2035137a26e1fb28e2c03323291bae01983dd232a124478885ab0dd545062048033228146fe2ea840aa283109c78146df8356173417e81da8d6317541e7842b080d09be7868f0b1e0a0f1c02d914123aa02243b7876d0fc220bc3fe87ad04de0bc43038ef10d623bec18983111e26460c76446b19e16016c8ea80890eda20bc3d6826f05e2181c77886b10b8e3c3c8e28f148d63016c78591d501121dbc3f087fd078e46fc764918302d21db441787ad04de0bc43038ef10fb21d9c43987ed10763c4c78585d705e20f1c0ef8ef51e2a1b7c35891dd9e22476e35186e28d631ac4448c3b106791ac635c82c50d620f7473785731e06476444885ad23a7013c8e951bf80b64754044876d105e1eb413782f10c0e3bc43b787e10ffa0f1c8eb8f130b961b641ff46df8c02180c787868f0ce5181e0d585cf03b509be02d91d501121dbc3f087fd078e01fc1378ec90c0b460c8dc426f8eda20bc3e2876710e61fb43b2887104de3bec30286df237d18163b6882f0f5a1dbc3f087fd0ece21cc3a8883b078e174c8eb8ef10dd205640d585cf1e5e1a7400f811b0ae60ffc0ec8ef50016180c30286070a9e094412b8e3b08fe03d4405811910f202c43b8c771014909be1e386e71e26172c87886f31de23c442d58ef50762175c0d78ef503de094414d82950cf6189c2ff826f07b63c0a8ecc491096a0f7478151d7863a1b9a8eac02b006600bc8ea46df9e26173c0d583c70ece1dbc3b688730fc220bc41d87fd0f5a0ffc0ed81d90dbe09442b986010c063c3c2e88678a3ab39bc78184b5079a16b48e9c43107e1474625a90eaa2833c147868f09238e3bec8a091bf83f23bc28a0cf091e0a016c1e385cf2342450477a91c71df60c542e985cf0356016c0be808d0eda46fc8e7c82f0f5a076412c91cd9e1e472e3478f14a393095c0ec51c780b60f1c0c086f90dfe023478a8f131e221dbc3b685d30d461f8441787fd0f5a470c77886e9063a3b2426283ff0b8e3c3c8e2c68f03be19d28e1c1ab0b9e076c8e0c2f10dd1450676484c502d645041ff51bf8b9e06ac1e387670eda21cc417883b0f5a076412891bea3433c14784805b1e2646ec3f988710eca46828dfc6e90b0e1a7433985730c063c3a8dec04721d546ee1e385cb09860ffa8dcc6e71e250c3e1d3830ea36f003400e85b709660fc28dac4b705c205128d9c82f0f5946c60d58411078a17bc33d867d1e1e46b43d387af10e61f8441d87ed0ffa0f6c8c1861b1e2615cc2ec91af8d3a1b8a8d6c1ab03b646240ec82f11e2609442ec906f2357161c33851a98356173c20b83c71c7605f407f808d0ede1db43f0882f0ffa1eb46da83ff03b211dc26182511e1e3c4c8d3c5d90dda46962c38678800701dc77880791e0a173c0388e3b000600048bc51a380663c0c2188f09081a467c8d0c17d0119467e0858ef4a33b09640ec519b8b0e1b228ccc3c505360a5433f82251e1a3c5438e864d0ca2161c22886c909220f628cac3c50b4612541ee427183c6077c21d843f0b5a17f4137cef51b5a09442068cf7084e10c47828f09078e) (ReplayFast.packedGroup 6 0x16ac1388f028df307e4043449786261b9a043cf05010e01b477885cf1df601ac76483c700a6125c036806900d63b2477d843702ca3bc477d8ec905ea38ec5668ef504ae47d455344979e12131424b40879df63c140298dad010e3c240c091771de21be476480711c7603fc0388f051e1236b4029808d0eda20bc3d6860705e246a237cc4c50df145de6d680731c7603fc7828dad010e3c248e38efa810f3bec029808700ee01c47788e3b23aa05ec2e79206810f475477d80531d9245dc0438ef0a2ef05a48bb40879df63b240b491d5078e014c006801900e638ec07f80870ece478443987ed23b20502904c5a90c161a2c32751d986364762901cf11058a127409c51e19cde04740398e3b0bae3bec1e38053003600743b3876f10e61f843f6877f0ffa460c789920908623c0c901849107ba04e416285690b26167c7888db51e1a1a8c23b91e10b2148262eb91fb0d4607943745207a2ea095c77a46f9878e1be2902c3a3031d480e73791951e22168c24e83dca32b16ac35186cf0d921ba4155838b05c945de0458def07b11be62e78497a2ee0f6617a860684df3c2c1378dad080e0f62217c041013d0f66217826f1b5a3c2c1018f051df61be476480f703f63bd4901809f086e10d42fa8f09092e0f6237fc2f10dcd125e08f8ef100ce3bd40ac82f10c0e1e9443887d702fe0ec419e82b90da10f667848f031cde125c01d8efb1de2465478980671dea0f1c07b86ff1e221a8c08481030dd237ec71d82f10c0e1e9c43987ed07b211442445203807e04246fd46f980ca0f1c07b81fb1de2173c17a86070f4e1ebc43987e10fda1ff41ff84c51e1210dc27d809f092200ac022803f1e0637ec05b83d8885f09bc6d68f0b0df2101e1e785d5085e101a8cac067232948060748028a3ff0e1412251fb9cde3bec78882eb058a2aea37cc26f1b5a3c2c10186f8a3f3056c73751f7a3e239ba815c3cd07e11be6782902b0df1479e3458f0ca0573bec0fd8ef1205610dc0bf8f08a2ef1c8c1ff502b9df645dc04b816520563b240b8817f1cde3c2418d90eaa2ef027c19a833b067201048fb8a44a057019c0b28ec9205637ec0b8817f1cde3c2408f917723c7181c8cfc2f102b145de1e387a710e61fb427d91d9096a00dc781502b821a05c40bf8e6f1e12047c27e81590fdf0e9c3cd46f99e0a1be43f747f7a2ee1fda37cc5931df607ec7788ef5233e17d42fe8437086a02747848f03112a224c2cf85a30df23c347888f151e261c7435185910c16183c787825913fa40ac13b519fa33e3b240fd8ef123c647ea3f7cf0523ce47e43f78ec8a3fb1bcc78847ef9bf63bec1e381fb1de2019c8fd85f5086e10d42fd8f091e061bfc37c8f111e2a3c4c35191fd0fde20bc3d691c2a3fb00dc1ed83dd08a612448f48f0ca3f737ec5028ef5012e47ec71d818b1df63bd41d88add20361b440c28e6ea3f7173c03380a322f147e68cf8f04811f174c04751f794662954155838305c947d68b783a506ca09d28cfc06502923bec1e381fb1de206ac2e782f503b61ebc3f087fd07fe131478484371dea3bec566919f07622b728f9c6f31e25479e0fd91e6a3df076414d912fa25e1e928f3cefb23c617d421b8f090df21bfc8ee8f12a3cb41bc78751db8ba6476a8f1cefb1dea0ec47788a0515ba043471d8257154e0e841dc91df86b609d28d9c5790dc5467e1cf831f06b20ee23c1c8710f0509be8cf826ea3470bd40ed4663879a012c33151a188ee19a218dc4b5096e0c6c781519985c212dc3675195a3761c8c890c1ab22414526301862aa28303dc07a512b8916148a894c25101e9417e1e382fd2306181c391d1b30ff5198e23283ee88c7118c22e85228adb16b48f744278b9e0f1c17883150c0e3b243d784c50fc21ff41ff4271893a3c42137cf0b04e209ba18dc5a31e210c66895808c84e315bc2b491df04e20c6c18c8f1304e21ac478481f90df23bea0f7c25105e207ba18cc56923be09c42b7831906373bc402c91408633478c8ef82710d623c240c0808d23ce1d9c43987ed035e164c8ef82710baa0f3c67b85ff084e3c0c01985a31e221a8c2c8860f0ada1b9418c831b06d515b62c9856d0e461b2c36483890922194422883d884e315a4782805b22523c1413891a100b6477c8ea80890cc63bc482f8ef48cc7477c2c991f51dea016c8ea808903f23bec0d7876d105e1f143b388730fda477c2c985a31e22198c0f7825123ce0ec48cc87d9a16a3c3a331cef500b64754044876d105e1f643b388730fda477c8f381f91df647542c985ff02f60bc42d18f110b2615b478a871d0cc6161c325845107b2124432a83b105720cf2331c71d0d96198c15c83ab067909c678291df0b26465478482711de2479478183cd00b6164c77a905f011200ac8a4846523460fba82fc56f0ad21db441787ad03b2094412c8f0f0d16417a8f2c05b0066168c04491e51e2109c68f181af1e123c1402d807f04e1465602d91df0b2615bc2b491d501121db43b2882f10e21eb43c191f31de207648e186a31e22168c7819195221d47ce8f1859323e63c442d191f59e06479c88751f38b261a8c37482f1063a3b240b4814d023a39bc25b91e91e29477e786859f1e060f348f985d523bd47ce2b48f0500b647cc894c5d70ba63bc478991a123aa44a28f9c05b1e1a167c781859d1e22))) (q (q (ReplayFast.packedGroup 6 0x21a137c22f0b3e114c8a440879dea000c7858dad00b6104c8ea8f0301c639bc04385bd0bae17447788f0f035609640ec87a510e21d94085811382de0212047c05b02ba047404740879b5a3bd40858ef51b5a3c2c001840d08263c0c2d681f91de2173c0d585ff01c639bc8ea805b02de021a072d12f0531023e17e84cb22b2181a043c085239e1db2004cf0500123c2c0018f09081e3c0c2d6840d079a105c6d6804507e23bec0728efb1e123c2c0478efb02263bc47848003081e3c0c78585ad081a3bd42e78067035617fc0438e3b04ae07643d288710f7e15ba043c003081a3c242078f031cde105c0438dac84ab06ac8f741538b9e019c26291631cde039625c91928013002478240e38b5a0952004c1131de2173c03381ab1df60f1c001840d1e163bd40f78dad001203942bd857d0b523c340a98e3b04ae0aa40ec87a70f4a1ea4439887110ce1fb43df877d0ad609bc1388e6f023e010401480a101c611dc316d0731e1d09c62d68f030b2609c401d83de84df0ec414a86270535054e78580e50b523c342d68f030afa15ec08981ef1b5a00247788ef5000610340a9811f008210bc137802901ee04343d380a11bf621cc01b822f08a61ddc05f41539e1603942d58f110aea15e408981ef1b5a3bc477d8ef5000610348f98e6f00ce13f4374855705e2181c3d288710f2a18b41d8817101ee069a072c11303de36b47788efb1dea173c03381ab0006103478581531c76095c0ec87a50f5221c443387bf0efa0aa42b585ff0ba23c3c23b80e4855303dc07e809f007e37ea0a9c11303de36b40048ef11df63bd4001840d1e16054c08f8041085e09bc3d288710f7e0aa42ff85830b0a0cf6073802884df019c8f14153822607bc6d68ef11df63bd40338003081a3c2c737815304de3c4c17b91210f4a21c43df87d70c5a03dc15485ff076205c42c085d1067a3c3c37982b904b23c5478886cb05361c7433f8f0c8c5b027c01f91f084df174c27d84fd0a761b8c35186a7097d054e7378087808a027c08691f08013044c0f78dad1de23bec77a85cf00ce0f1c001840d1e163b2417a83d90f4e1e943d487ab10e621c443388590fda1dfc3eb877d0f0a09bc2c985ad0b5616a47818f111e1a021c737842f01ee18b471d825722f2039400483f702a518b60868dfb02ca0ec401b8453067a1ae41ef40878b563c442d68f0302be09c401d808684df044c77880671df63bd476483d90f5621643c287a510e21efc3d787e10ffa07bc6d685cf078e000c2068f0b04de3c4c19284cb22c610047378041085e03dc3168e3b04ae11dc2b590f31e1d18b617a8003081a3c2c15485ff0b0616142e881651e1e054412c811b24022a8a137c1131de2019c77d8ef51d920f643d288710f7e000c2068f0b0ba617fc1378e3b04ae15be081856b8cf615a61d8829a84df000c2068f0b0ba617fc0898ef100ce3bec77a8ec907b21e9443887d70f7e0bd40f78dad055210bc737815f04de3c0c8c58f11058a2242137cec91df6044c0f78dad000610347858ef11dea019c1ec87a510e21efc2e985ff055210bc13742a98cf603dc0868dfb07620a6c14e8259045e479c787426f9e16174c0898ef100ce3bec76483d90f4e21cc3bf8e6f02be00ec08e826f232a480a137cec9023a3bec0af849102720b148ee41ef80fe0812089cf0b02263c240f7805b0ed5044e0018f0b082e1daa02ece3b1dea3c2c2eb81af1df60f1c001840d00fe104c8ea810102d23c0c04283cd0b5a443c3b388730ea21ddc3bf826f07e24364896804b08a239bc6fd8113023a028c02e80bf115a08bc09b8f0d113618cc8c782ea83df3bd47858efb0ad2475c78981ef04b716ac8fe41ef9e163bec00181fb1b5a104c78181ef02ea39bc12ac4b5225907be1e68f0b000610342eb81fb1b5a47542ff867b035e3bec37583f121b2012c2288dfb020e02143b3876d10e620bc42887770f8e1f141d8829b03de1bcc33d8f150d221a3c7868f0f0c0608bc315862d053202fc14e856b0ade0e0412d82552076002419b887505521f6e44287db06a91bae3758efa8ed707ec6d646f985f2132c001840d1e16104c8ea81691e060f342d686eb07e244b40258e6f1bf604740838151010a1e1442c876a8dd712cc8fe45699dea3c2c0fd8ec91e163bec0018dad082647540b48f03021602143b388730efe09bc001840d09f509be24884b5096639bc7888087823a465a001cf0b04de000c37c80751c7601bc6d680791d9201ec7788053003a3bd488a8f0902d60404043808d05fa1d9c3b68f1310e620bc3f687ad238615a42e486eb1e1e3c0c8e5856ca22b10ac2ea84028df301e4037807b1b5a014c03a8e3b1de23bec764816905ea021c77a456d8baa15b2043c1ab0202095c0468def03a9000e1378f0b010e080c001407d8636445478140039e1609bc6d686f91de23c142e7807d00063bd28e4c38905d9000e0388e3b00a604048e187a510e21d940018088a38f3c3c3018f0ca38706ac8e4407d9b5a3b240b186f91d923c1477885cf078e014c03e8f09098a0ffc3f988710eca3bd46d691a98216023203ecdad23aa014c0458ef50ede1db408587e1105e1ff43d6807ca2ef124427d407d80a63b2478283c723063c4c2e986f91de2173c03e81ab03b2470c77a82510b0e096478786730bfa03ac50242718b5a) (ReplayFast.packedGroup 6 0x462c7818599007615ac1ff87f50ff621cc417883b0fda212c1ee85ef09221a0c78a8f0d04b616c438e869d0d9115ae0d5856b0c0e0bc436e91b88ad70584784918b1e0600ec00185990b861e9c3d783fd10e61f8436b883b0fda213412d8f148997053c249c1f702c1053e0a7831a85f31c04784414f9df6000c7828161029e1044781918b0ed5053e26b8efb1cde000c78285c3029e0be4781859909963bc40d586f71e260ff437f81da87fb00ec1e387a70f5e21cc3f087ed0ffa0f6c1ee83ff07fa126c249854f088a143437c84ce8997053c7648efb07b3000c2b580030bce388c2f0877a85f305848c5843323f5053e77d8e6f1e0a05841ec8ef100da39bc08e81491df6000c78285c307b23bc417c814f09963c4c2f08785835e45c40c742f982c239bc77d83d91de23bd40d7811d0006170c1e3878508660be23c2c161103a04348fb43d98006170c1e3816120be1dfc37e8f130f4e1ebc78888730fc2462c3f6884d1e06166401d91b107ba3c3424887771e290be6781859900761e1417c8f130bc2457c1398f0f0d0217bc42288730fda0f7424e83d885f30be48c647858006166417881e71092053642c87850299212600185c31092100e20185ee903b000c2f382071dea39bc08e8efb02c2027c8fd80451e06166440e8acd05f23c4c2f090be903b281417881df154e0a2c2f78783829a1e0c421481390f2204a3f9c67d0bdd0c6e18d8f088fb31a9489385228faf048c29147c7a3561b8a300c1ab04c6076212dc003078a16641ed85730bde1144300867b0c363c342d8825a8f8b0f141ee47958356076a3bfc1ab0b8a468a3bec6ff22f505860b08ef48ef7000c37e83d88eef16c48f4456f80061bec1ecd0bf1e210c6e3bb800282ef1bd4789416182c20f3c00185e707b208220b0c0031b5a058426b85e71e0a10fc3bd820900b6000c2e184210efa39bc017817701160c6c3b791bb0fc23c4c426856e8efb000c21091851d9201dc18890ca8ef7000c0b087778e023bea3b6c1ab23391dae37e8f108ea3143437cc81d10de209a375c5c523851ac603a840a8d4f16642df86810bdd05860b08f088c5b041c04446059e2216743778f128b3b0c54373456f8bc20c4c20190bf0bde165c788456b8dee3c4a201c0030cf61a0c34087d91e19100600186fd0dee3c4478986a30553178437141618006179c10481611d9201dc85380030bce083c0b08ec9041236b478282a9087a100c1888077080110261f084f888070f34154805b000610642e1831100ee33dc0ac801f0022046c08f8125024e39bc017808b0ece1dbc43987e10efe213420184f90aaa06146fd8f150aba148c22e844f0aee0fca201c00319ee124425983e102723c440c282b90b2e37ec1a385ef01ae0e8c34183851e1a08f41b542a9862201dc154840182b2047c20442a980b6000c20c85c3078e0c4403b8cf706362b3446883ff0dba0aa427e84fb02b23c4c29d8011024e15542f086e9217e148c25f857923ee11741f741619b5a058c00185e7041205841f8c3cf07b301ec85243278b62182c12dc71d0c9505860b0840d1b5a015c00185e7041e082478283c70636460c24b8f1282c336b400185e7041e08240b082f104b6015c00183c708320c6c30242a9855213ea18dc00308321fcc438876523510c6634185ee8553000c20c83c7092212d418d8f0300660f7489b808a82c3058412dd1911e09058602b8003078e106456683130686077c7898add154e460c143831882a304740b0815082a737bc0424113881a42da047c0790d61014e254852280130f3c82340039e1600242ea83cf00a6000a043c541097901761e7832680a71034201400980ba36b400482031e150026782800900ba36b40368ef10b9e01a471d806b1d92014c1e38f0b1df60f643d787e10ffa023c78480870ba2174c7878f1308ee132c200408f801201b4778806b1d92003400e8f0500061034785840f1e0616b40a983f0810f002402e8dad00d63b2477d8ef500d238ec78580871e0602448c580e31e2239bc17582c502be040c4ff4087801201746d6806d1de201ac7648efb1e0a173c0348e3b00a60f1c78583d90f5e1f843fe80871e26132c20084771e1e096c001840d1e16472c2ff40878012014c782805d1b5a01ac764806d1de20f643d787e110b601a471d82570b9e3c2c04385a90bf23c3431684770c0619fc3344087801201746d680531e0a01ac764806d1de20f643d787e110b61e9c439883b00d238ec12b85cf0356006c00e83c70006103478585ff010e1a743518f110b4615cc78a868f0d22471a043c67b0b2218048d091cc80bb00240298f0500063c2c20b84131e123c0c8ea80e31cde01742de85d70ba2174c7788f0f1e2606ac77a8259011e076476487a500e221c471d87650202044a02ecf050006104c78184171e12002478580e31cde4754029805d03f23bd477885cf010e3c4c0478ec900e238ec08091c30f4a21c43b28112810f002402980031e0a105c78484131e063c2c20685ad0bfe017477a81f91de2173c8db8f11078e021c78a41ef90e62142043c1ab0d1e1a447878f0d04b2180c2ce81d90f4e21cc41d91af0ae5017677d80031e0a105c784800900a63bd40f7807700e63b2437c805d1e25002678280031e1600240438f09082e080c6d6427190e21dea043cf0b0406)) (q (ReplayFast.packedGroup 6 0x19dc89481d890e3191434a486f84e61774857433d823e0cf2258c3a70645014e258805290cf178486a423d847a183c42c43bb873e0eea432c2210b21218e36c8b0890b715fc32548598152088a138c27101c1214683a86ec87d714fc1f5430b86160562427c5db0815213627884df1419212629e8468908304ec09446a38d461be241fc045107b16b4127483b8a32158a41bc68f0bfd20d61588128905f14f4235882d8a32157a415c24f07da16dc25e48298aaa0642413c0ab08ba15ba412c4df09e22bca375c05f0dd5208e2e281d88ff716642f747238e46181a2cec7fb0b3920762d9824e900f41cc8794805a0ea1be2401c73f07811ffe577819b18691fee3fe840103b11fe60d18ae88fb3413c3ec47f580b245d2302c5c50c090c662ca83188f8f17643e347f39e863c923f6c37f208909be33f826e8fd30f1c8c147e18352435a3eec70b21d91f562a890e6836f06a40db41bb835206ea1efc3c507bd0e4e196839283bb06ac0ee41d5835607521ffc3c707fd07660d581d883af06ac0eb47cf8752414a052c7e901491f363f487d48f271fa43c94729906e1ca23d7c83710691eae41b88068edf1f843b74725905e1c923d2c82f0ff51e5e43188048f07218c3ff46a190de1a823bfc86f0f99182643c86088e4f21e4393435590f20d523b8c8790ee11df643c88028e5b2214396477b910a1f3a3bbc8670f2d002e438800a8d4321943504609909e18222b9c8410ae51dce41f85728ed720f42b9450d905a14323aac8270a191d36414850c8e5b208c286472990561432393c8250a190d563ee8354814b1dcc052400b8e9a002a392c75500151bee2c3864c8c0f019c30346d7879e4332355c1af22e11a760d6906a876b1c341da461787a6449a2cec0671e5d15be1e890de87871c2c1e144c5879a4382249c3a120c5123e1e690d8889f1c3435542238362088a202c3d1089d07360d681cc87db0f341f643f3879a0fca201c70f0c2d0ff6385872887df1c2c39343eb8e161c9215bc1b3056d0f761e9848e87b71c2c39642f9870240ea127c3cd07dd076e1e683ea82ef177c004407b80f6428a0b0c3cd2189044e2a2905680fb0d941b083208007000c782807d00ce076c778400382c2044c03583cf00063c24216840482a319ec33740038226000c38086f50df63bec78990d31e21044e0b0817700da3b2408980651e0a178c85b800307b63bec0b08ec902260194782842d05f1044e1ed816102ee01b403e81510bc6044a124c24906b6093a1edc16103ee05da1ecc429216d05de7648ef100c601f400185c5035605840bb840d08523c0c2cc83d91dea18148b98f0f0f5e176c3f0840287b33b24778806300fa0f6478482f105fa3c4c2ef856e82ef018c03e83d91e12058403790b70006177c0bb43d980c601f40b08327885a0c6e03790b882a3054418d424384860daa0a8c16100fa000c1ee814d1e2617041938f0f02a23bc43028ef4864f10b4037825b8bb642da0a8c42d00de42c20a6c42d079e45fa03ec16100063c1403e814d082a10447848f0323163c4437e86ef0dae3bea0a6c07d0006053477d81511e121bd436b41519dea01f40a68efb04b639bc1ee80031e0a170c1e3816102a23c4c3778f151e22462c781803b07b23bc430290f11e1e21c43f5884307b60c642f784511e1a19ec19343d9829a124a0a8c14d1df6167403e414d80fa05240a680031e0a170c0b087010dfa1bdc19a8f091e220f748c58f0307b23bc40a8860707fa39ba03ec14d1d9201f48fc430f86be0d5c187407d9dea3c14001807d081a1054208876b1e1101f67648f050006076c778905f1e2613142c985970b3201f47888f031e1212e435191870d9d1316782800320be3c4c0a685c3078e181478785d90d3a1f843d7860702960ffc3fd882f10961312249c4931df5198e2d98662884f0ae40a243dd82c2000c2cb85991e22462c781414d9e0a0584001814d1e12105438086f51df63c4c0fb8ef1084e1b9a0a6c14d1e0a000c1ee840d08221dae78184cb896a13ea1eec14d00fa3c140ed8ef102a23bec12d8ec920be3c4c1ee887110863bd4262c0030b8618142f78f0f0cf617648d6869d08031f843d743dd82a23bec12d8ec920be3c4c3d2877d0005096e0b08041000601ac08f91b51e221bbc78983152195054603e80030b861bf437b8f111e263c5425b86a30eee3c340a88ec90efe1ebc3f0884d0bde19f437c8f0e82a301f40b080030b8601ac08f81510df221c478788430fe5076e0b0840103ee3bea0a8c1ab0f4a467c0ed414f889a11ba03ec1610006164c2cc807c829b000c7828e6f029e053437a8f130dce000c20a85c3078e0bc418a8ec9098a05443fc83fe829b132c778814f1e0a000c784825b08223c0c001816123163c443778f131cde1674764811d0dce0bc48bd814d0f55096e0a78f0909963bc47378f0504b60f7476446f98bb21b8a1eec0030b86417c77a8f1307ba3c442cb86051e1e176434e87e10f5e1df234ec0030b86100e426840287bb417c789811d0006170c0b0918b0d463c0c2cc803b07ba0bc48f2860583561a721eec0030b32417c78985c3078e45ec3c187a7236221cc78687ed0b623c541ee849123d1096e73781490006096c30246d78b3a3c4a34ec2590d0244ca2b5d1310bdd096e0b08ef51e1206ac00185c3078e) (q (ReplayFast.packedGroup 6 0x444a965d105211e44022cec5cf0b393bee2d38efaa59304dc09989fea58f04d40dd52c58482035a961c59922094b06305868d0ce1425684a8718a57f157c3a052bd808e044209cc5a5058e04e295dca17017a28d295cd039220144ee2d3803d2276440295bc5950bdd478629c91e0a56b414c959d29b05314ac60bd8084a55f19fc072c25901ca1db2956c6ff0c0d4aae34089a8925b11dc49651d38c16474a530c2450ca1054e02c81530ed9285650a92a914360a1453052a985020a245114a15942a4aa451650ada15a1932954c28f144d468e2d491a30c9d4a9e81c876ca1e716a487952a5817a2a72951c0670c0942d62ed90b49b9b182c6e6431386261b92950c2f10c0d4a7e2bf8652a53b44e4042485590aa430c882529ba1821f0294cc0590ed94a5e04e85fd087937ee04e82088fbb37ec3f0463d8a860e2c3ee46338c6618f42c8529583c61792949c70f0c22148a948c54d0a5a1c9a947c21f04f54a361e683d108d118ee31d86310b214a2e35f86c50b214a1610980dd25094a262c085750d9d46fe22091bf08754a1e3ae881ea50b0a0c941c39d0cce40ca940c3a702ae063a93fc3a30e9149f60d088a0a4f73ea46e984131f7149e627784e1163149de3068404a4eb121c26e84a2a4e70dc4140927284fb16e40e6427984fa0d8413c50e58a52473c8725273842608da938c0b1022149be369832097a70cdc1998bd2a4db0e94935c1df00fa09da934c6d92479499e40d9023231d31c635b86b918e1496e29f925aa4cb199c8188736a4c714ac8435261870e426a92fc3870e7a0efa92ec0bd046d48e691c887a8f7b09a43de847ea4b71cf484d52598a6a1c6292bc6db0542454c39942c9844e0b221dec3830779495636c9253a20e0be2928c70523061cca3e9c7d30e6d41c692290710311493e0ef8276a49b0a8419882caa4971d7c0c452498e760f02923c213050a08da922c6290a6a1c6a921d0212059490629a90e4a47f111422c523d890e136c267523b872e196c42ec55310b948e640a84a2a46f18fc31a8590a46b0e5c900c551240148ce1cb8732a46316c4325522f868a0f02916c821099d46e642e86870a1246e442f522b86860ee2914c2a1066247ea913c54d2251489636d8704a447121c26d86d90946220c39951d5871a4752910c53d0abd486e063921aa43f175c2ff521d8cba1cd290dc0c1005148660df8204a3cb032c32491e4a42f146423752158b6640aa3acc7590e2d484e0f2831ea1cf14c438290e70e2d484628e846e88ab438422a520f81960462906c44508a947ee1bd91faa3ab14fc8ea520b90ea202423f5207891604a28eac73923a9480e39c82d2a4031b6439951fd90ea421a8fdc2cd0efe47e643d8716a3ef0e0429c91f58c321c628f9c1bf23de47c638e8246a3df06fc17351e9870a45ca60cc6d90db630628f3c44508fd4796416846ea3c714d431191e187021c628eec65d10b9476635a86b717cd475e12982fea3ab190c84d51cf90fe1ebc2ac51cd89da46128e5c645238f032c12551bb8a62421a42ec85d0e6946e63be845890a3176442851758dc20a848ba51b7870e45ca887c3a9221d46d62ef9164a363203423c51af8aa646b6222919ca357186422c51a98cce1cd28d1c57f0bfd420e84182cca343221c8cfd023210d467639a880d08fd465e1768365048d46560588188a32714c435a8716a31f1ad417c518d8db640428c3c8210e6d461638291838eb622228bfc7ab111945ee24387370e531ca44465179902a127a8bad1530e6d45ce1d083bea2e313847e344a7894e148a8b1c3f709a5457e1148354a2b31b8439951338db6052c1805131a04244a2896c55322530e6c36d8732a24f145c25d511586ee14bc05e81370311443e077879aa1e314ec2b0478f88b21e3c0c450ed81de09ea3dec7bd101d439e3ad887a8f1f1e5c3c7482190422232870c7ab10fd1c2643d875b0e11437e2028522a1b3091410e864aa1af12f425d8ecb809e20723c6c78d059d36c60ef82749b4718a47184d9d80f242e202bc0571b46019c0328d9c9b47015c6d880631b45015e02b805900b63b2a86ac5a71e05434e02a81010109409e0389026a19b173c0ec50c59e06041c89d486f814e035a039c07310dd42fe2ed86b0a163041404650a78a4a451a12dc07504b5429602481188e9b11fc3ae874ca1471f6c3e482cca11701e40ac4f258b763c92835c7ad081a4604044505f8b4a0b1c04291390375109e2d38426a0af012c1f650538b363c0a823c5bb00a20fca2b7c0ab0add4116111836aa07700cc0454f438b0e15dc3674f2f8b3616fc3408dfb1e053c96028902a827304e40dd4f15884a42da262c4b509891db62e4876c9e1f0b0c7874f1380f242f2788c5a722093c3e2d281ba88e7112c201413988e604e2786c39f20353c2e882908b0bdd3c260348f05821a027a781c0350456440277dc03b058206ea77ac06305ea1e52778c8150ea93b261c4905c9cdf032c2364e3b8742406a6fdd0c1108a17ba6f7c5170abd36b63f88757037533de03385cf0ed922b620688849137017c12b85c504a920de2e888369123010c12448858b4e440484787c48f3f0e141dc836104951e068a98730880f01bc20344738f021e7a213c03d0f8a06ec248842688db11b4289847290f319dc4398607003e467a439c5cf00ce) (ReplayFast.packedGroup 6 0x150c629540d871a0daa9b2c5f926c9502e00f801901e94386870923ea8130cbc18054078a82148c22e84bea80b1ae465242cb85420b2a246c1df074a41f2227c48d089d1f4e1cd939d0dc2052c892430787361f4c1835403875216142c5866f2745500638682b506d54ffe2a88553192948ae1cf922aa73b15449ce4261854209829fec1ad035e081a2bbc5770cf14fee33a8f70a7f307040668248a7ef196c5dc533b8bce4cea9fac03f01a14fce0a593d2a7e30ac419153ef870a0efa130c6db04c14fb62fe869a84fb081c13e820ca7d70cdc19c8ae6a7d30e8491553e785424f4c58c53e58d5a0b3a9f1c1370d720b329f0c5d50b2109ae356826a8943121c25053df874642829eec2bd04654f6e6d8836522dd4f661a183c0a7af0e6432e855122e921b643d833910d9407e0ef83a3203d09f6021827ca7ab0d4c15d8232a7a70e6c370912522b142b62d890ac862f0c5c13a532fa65e21f29e8c2b106d509ae0da82ca84cf09ac1a88266a79f40f48349200a79b16bc1245131a26240f29e5c125056d4f262d586caa3f714e48fd53c78042004c06853c58fb61d229b7c6db26dd4f0e1d090a0a7830e5c816423586e208d29dfc5fd041d4ef61b88236a77700340a053b985d2013417353b7808208129dac017001a034a9d9c6e71f354ec60118015019d4eb61c586c70a860f6a9aad35527594ebe2068f10a6ab4cb49aa53ada65a303a9d5c38322394ea63148c88899f140c26753a78b5e16ac17553a58b621932374c5e10dd14e8e0d881af04ed3bce7a58ef30462380a9d0c5b50c994e7e0f18278a73b1b8439b51c58e1e47129cdc57f0c994e660ab8155005144c643a855322614c663869318a72f011c02482eaa72b003407a40f99b72390c07c8e04993f13b464f5393a4022c629c8c82109994e3e2bb86c8a71b1544370915909ba121c0a5922ca71741a49ac538990ea464a9c3c3a706411ef61ce80dd0cce154c22287bca4270e9c909530185564c02932c55324c91f6e2a2864107b50bee1ce87b705f51dee443903684c30e64810877b04c21f6a9c2c04b1c1140c632e839d20624872134c39d0cba09a29c1c3a303294e062a08468a6bb4d741195019874640629bfc7490c7946e6145839d0cba46e29bec5f10d2946762a9919ca6bb06d49ae42d586ca0b54123537b8cba3dba9bcd021206f0e6481b5377826649d29bac5830b1219ba9b9c015004e05029b8c3890d8a191c1f7536f8db230a2921c39b24854db62088dcaa6d70aac18f488191021c6a968d2d104894da60c9807103294c4e9898244a6cf21d48109158a6cb17cc2c8478185e61e029b1c36504894d8601f809ea6bf13e4801535d82560b929adc3dd0a454d661ce92008f030e6417b825f0f014d5e0358158a6ab0cd4573535387c60c0a9a8c3a320354586107820700da45829a7c04105d5484e0ab92128c7f154490e41cb8c7e072a824c4dd20914d360a48192a697052c3708302a6930d94176534786ea1c5a130c2610e614d160df8248a687191412451f3871647ca1e1c641078546a62a991a8a68306cc990533fa04647d290bc50f242d4cf6387821d06d50bee17d8264a677195c34a53398d5a47ba99bc4191f0511ee1fb847aa66b02c4868426186a6098417f5041855a4102991c0f32645439e35a84ed21cd4cce92090e126054cc60ca80a726214cbe05b8797247d4cb619d833315ad4cae2a0930aa6530f8423653038a6a18a49815327889a4c42432c36506b62192992c36506b60b9a991c0f1005127be0c9905102b127ae4f589ef0b212d863128b60a6430ab40144409887a102421f531f80961102432d06110ca0daa98ec0491c114c6e0df8208a6330abc1b55317879a0f3c21c50778af241da98ac36b20c208742c8530587124c12989c21b01e94c460c9819500e203d2987c04b07e54c3600f8158a6170f842345309815a088a983c1c904914c1612382d185a20daa981c0b9247d1ed631487b4a6030e9c1b552738f6649ca97fc1bf25d20b9213fc3a904fd465e1c481bf232d4bf628e8468a4b3188c92c52fb838e083a3dac0b9046d1eae3d587b489630aac25841cb8712072c97cc219048d4bde335866d0b21417e01c905ea56f171495b51e58a7e479290ec39d24394b662d292d8a5530a1c954527989e649e2942c553250947be1c491ee910b00f4442430b824a0c2a412c4ef1049470e02f91c2a2b30e6c8ac4f11807a3c42960c5d92581433603390cca48b0dfc92247e980ca1fa297ac3a30f3519a623b867f0b8e0974301866888c316d4230525b870e496a41fc435107d1a76028869ca5e705843318244a2df077c8b751598aa24562978d2f10b221c341579040a5e3078c336907c85f7408439882fb0fb54bbe1b08357048d4bb61449108a1431cec85052eb8aaa1cfc2b14db1874a36c2286c4450a5e1432974c36506b206fc12352e786ea464a972c36106ae191412552e38c920f0a970c4c90e4d4b7e0df820e88c3012412081cc860b116c230852286070c141a783028d571aac0c9482380b2208a213d0992182109a96ec06b21954b6e27984f109ca31ca8cdc5b123354b6616381baa5af003485b456b8ad60762965c5a725954b56065864a8b3b019c2ce52cb807a4b2a969c03d0b4e4402968c64501a14b3e18f86e6a59b17548b25113803a))))) (q (q (q (ReplayFast.packedGroup 6 0x52e41ae851b06c60ee41d88cdb15ba02745018109266232f23f9c1f303fa1fcca5c94bf2959336e0b892dd19b552fe03386f71aad52e669580671a09427e68580671a991fce0f981fd0fe6427a389c6ad0c321c4a3f9c32729721fcaa5ec36303fa0c9c1e782010e1e1c341ae851b0a2a06b42ed866f0b2216d434d83b92977157c8aa54b9864e52e437a8d36a9730c9c17b87011ad9427e0f98cdd0cee427c0eb8d0aa13f07cc0fe8cdd1a061c3c128909f1a2609646bf94b58bb619e284fc1fd064e1bd637b86f51a5d340e33b909f1a054ab668b86f71a4d427e68b86f71a4e1c0468f814d255a346a66ec1fd04021c2c3f594b51a42345c37e8d250b721bdc69387011a3e462c68c909f0b3212443e284b700763372a5ac20103e607f442186f11ab952be38686e2a94b15d437154a38bb219e2673c70f0e1a06b41e685bb0b212e0e1008d5c898f094433c41799a1e0bdc1b483630bb609dc6b88259170610b45c48aa31ad2131c0bc8cf325ba339a214c3cf1a1e34c438783690a421c3428d83630a2a0d9c0d685bb085244442c88d750642176c17b82771ae209645c146f18e1e148428d8515035a528c1e786f10b764444a5246f18e1e52bc6828d290b8a1a9c3fd8d330cf61bc2a57c3cf0e1e1484386851b0a2a06b4a5791110b22176ca5a94b78dee3522a5ac6a70dee35faa59cd790d4e350aa57c5b50b7252bc2e286fd1a2152be18c86fd1af5528ea5194af296234b438694b30dee1be46a454b38ff61bdc33d88051ac952c62e185c51a1152be387870d035a0f342dd85910bb25292a56c6f71a255296a5294ab8e021bd469b54a5a94a34bc69b918b29531bbc69a54a58dfa5294a53c6f71ad952968c586f71b01528ea518d2b1aa61a9c37e87011a7635548c58d4ea94735842e186810d4e17bc2cb8d3d1a5a1c046ad918b1ac5167612c859ca94316642cb8d46a93f173c8e1903925a551ee1c3947a8ad7019c2b55101845a440244dc103113537f61168dfca93b08b4969929ba5360a72355c3110d5529b6a4e8a870c5229b2a4ec6270c4a29baa4dc5d10bba08222b5c5c50ad54af602092bc862f0d9418b54998aaa525e1d18192837b169c0de548da91a3f0a897c06704b21db48978296a91b3f741fa948ca92b019c072549380d2027a316c02d0c59524602c8088895b173c256485588a600dc42a826ea91f3df42078f78a91b3ecc2078fc2a91700f4a3e548985863ebaa43c0031f120b1c7465485a21e19caa41c65b161d4a969528b02837b06f41ef548180063fe41618f8ca77700649dd547f81960922a3ed08f07bd51ee39e83fca8f30a849f95477a20e4d1a9ffc28f07654b661c3873b078518de19b87e688e718dc23952398e924b8a8a9c21322a648728ddd1bb0d7648e292bc6d909a5407e1a1901ea44715349ff51a9873a46a2227c03925b10ad615a844e80f301e442751758062000a43cc07110f13da62a892229e830e6c8ba4f1f8736495a19ec071067939761cd8b809c8b51dc06b4e3f9e3e38fc72e82591c893c7e7a08f691e3d51de00f8140a8eb0d5c1915473802e003406b40fd81f2040407e8d86a8e3005c00680ce8bc7178c2c8546f8096093a987c465261d51b61c583daa8d70d7c1ab82e6a8d3048c0a0545f835a517aa33c07b0419519675181851c3921062458840895f0abc2575463883e3e9aa30c6432759517e0d88246a8bb3c942365397a72e455aa2dc22d0456387aa2cc5992545515e2d6902aa8ab0d143a242d587120b52a29c38b25160f6aa28c54508d14d6e1568367055e4d6aa24c1ad2891513e064802890830ab4420544d8afa162c329529f8aea4a7a257c6c10769129e25784a6a62b0e2498a544b813a045aa24c1af0409511e7db8fd308323742a22c5b303b54c3e2d9930ea8870d7c1ab82ec89cf0ab417642d789e2137c2738b1085a30b5c16854418aae068c395819d140550fe1b2835b05d94c86830932106d550f603781169e83097412b8f409ed3098c7b44ef78b0215d43644e079c0e08c477b543b89e2139c571543986662802a1bc33514854c3600b930c8fcf0e5c3f392008f63491c3d8921c899f133c84354358a861b0c1fe5433a43a41a492c51fb8d6e47eaa18c2a1282950be1b5830904e950b62d490849df7423c77d54218b721b2aa02d421280a3012a10c6b728410ade1a18345056d50ae2da81cca8531a740e685b508d14fae9f5941117bd43de87b8d87021236e2a13c19f130d4e560079394a827154c06e9412a1fb43f48f3541fa83e1caaa12d0210fa9507ea0f91fd870e1592130c26123f946b62a9865b2359507e3958567283d460e8c18706a84740bc13353d784264f5aa0fc3a3283e508c1dec3450779508e0cc8ac4a83f0ae4a119425284e189414886b7283d509e0cc8a9aa84b0664590542383322c7a286c551090e1434626539d87364e72a10c6b517f5507e7b990ad1ed91c563128714a83b098c790541187565042a0dc461041d50661ba8718a1071694880426186f6098238dd0830e3544462ef9110a64f14649935417826a49d22bbc5750aed5056109837706a91c5635b8714a827199c8f3471b86f61c6a8d2c58123494ea633a85e496eb4214305914c96c32d846458b770c4e32b25b0cb750c462d825bad3a916e94b8e1c692e2a8234fac19d8ac4a81f) (ReplayFast.packedGroup 6 0x1c342f0831d0dd91abe38687e905523522302c25303e2181437e8d288c0b094c0f8841900b600cc302884b2302022437e810b1a2d18b638682a88c0b170c3fd86fd0b7719ec5c442df8e1a0b7a129c2531a1512b6230811885ef1c3c33c42538002094c65942df8bbe1b8a129c2f70fe6256c1298677108612b420c82df1a3a2f4c3d6918100b218b42e2870f0e1652842f7867b0b761bbc66486af1af516ee4ad82530cee210c25684190b8a17bc33d805905ee0b7c68e860517a61eb48c0862d0b761dec37385d9068252cc2308cc68ef71c3c3858fed19961abe12093a08b771c3c33794af1afd0b7e68e895b04a61eb48c08677108612b420c80590c5a2f4c2dd895b05ee0d0416f86e7224516ee6af8461198516762cc841f23d512b64ad82f7035a1fcc25683cd0b761672304c6ef1fd9167638785210a3614546a68d632222448a256c2f70fe6094c33b884312b65284256841f1a7912b62e285ef0cf6016468e8d4d0c0a2f4c6b090b51abd094e02c895b04a6103420c8d1d0dd61db4223cd611a9a096c669425385ee1c343858cbd05ee256c2568ccd04a6212c8c0859d00b20bdc4ad84ad199a212c8c0862d10861db437585c50f2a0bc441182511a8a334466080a7088e462467780710c1234ec43980f7219602240178ce08c131c3ca5a44479a8a1c3ca518d4884a7528402c876d0b8a1e54178882304a22f4c2f7867b0c121bbc3578033078a208c145825300b21db42e28795035652443b3918121324b0c22391ea8d5f1c346a4906f1a89182633a8d7c888f1abc3b984470c121dea666c5c500b21e5417887f31a4a1bbc3738d268fe71c343858cbc895b347402c876d1ac2256c673882304a2171402c879505ee1c3438585d9199a12b43168d650fe62f4c37782df19aa1184a108cc899ab1c3438594211af50b7e2dd870f0e160b7c0df8d7b1992119432947f392b60bdc2e280590f2a339c2ec8ccd1aca210c88187f2895b1714386870b0eca4604881884b095a19d433d85ef0dba165c65e8d80999b339c2ec85db0e1a1c2c6ab86ef1aaa32f616f942097a71a0c95b459d806616724adc2f703fe35722cec10b29210bde17b800104190bde17b85f30b3921e636c8d848feb2f4c604833117b1167614b8d6685ef06b42d78cb7197a21e4387870d19ce16446a6836306ce34f40198413295e0c842ce836706c60c8417b87f50bfa24e636d895a8feb0a5c68a42f785ee1b64666459d86d20d8c6938d130b9e1fd42fe937504ee35fc12c859d0cb624e23fac5ff12b60cd43fa8d8504b21a3c6bf4ccd8e4612b265ec001196532de387870d079e4f82658c6fd1ac52e0e2dd870d0e161bfa37ac70b0dde1bd469a84b31ded21e65c18d2919ce21e469885f317130a5c69c4b83800208340008cb1170634ac2098d0506d20d8c0d685af1a2e2e242f985f50ba209dc69982590b3a2e9632d8ba49713345c682870f06d21c341b18591171209dc69982590b3a24a432d85fd12712e269ba868f1a712e0e387870d035a0f3c43c8d310b5e4f8243cc0010bce083237fc4b30d911bc620f903a8ad31b645c444bb9a96104c65b429786ba0d8c385814d87721d0a000c1f303fa0534000836706c64b3a0ebc4b70d9100065c1800103fa12ec0eb85690de20a5c37b8d2a852f104414b46f19aae10446a44569a31615a469b86fd1b0115a637b94a889770004206831a852f352437b8d28829b00042068d9d029905e6a558178829b2e0c00081fd03e6053414b44299a9a104469e42979aca1bdc69641d79a9a10540bcd4a71a5d05360a68179082a356a0bccd2b0e02353a0a6d4b1081a010c87c80f7029a34ac68d8d09295e17646a9868104b21b9c17881d70f521f0c2b4414d881a1c3420886e3008643e407b835d06ce15d42ec84fb1a3a427c6858d611a7a1a048c584b501ca0ba411281cc800307f40f9820106c60d9c66e8677000234c46878d21052e33cc25d8d51085205342168d75064205e400444bb8002080466e867703fa34c40f98d0f1a420a5c67980670b9e4334303876d2386094417886f1234e35c2214c20103e607f40008d2108520f3c66e86771a62343c38783690a42146c1b18515035a52f413b8d710b9209640eb84bb05ee44446ba44bb9ae235046b48d210a2a147c2da85b91ade35cc25d84950cfe1a545e042978e1e018c77a82f50eda16f40ea84c71ae1000666e867703fa07cc3878d0300020a5c2e28cf100c63bd48c481d90eda34cc69b82512945000600085c5052d00060f981fd19ba340c33b8001052e1bac3ca86f10cee1bfc3ca46f185e2337433b876d220607f43788d371a6652f469587f38dc212b2378ccdd0cee1db40fe835d06c6448466a8d7f297a0ee46ab83b125ba33ac0b88879013a2b7214bc1f31a1500063f990a90fe607cc0fe8cdd1a0619dc387800100ce0a5c37882592946354a378c06729720d741b181d705e20ee41d88aa502e24b74671429786d21c341b1825104ee075c2ec91c0800307cc0fe94b90fe6000466e8d030de2211c3e188452132010c387836906c606b46848061199a336c12882770bb2339c68392c308a20ec40a8829b052e0424112917d1979336e66d8d0900c23334a5c806b06ba0d8c1dc83b1295a25cc04f80e7273152b604e83b10a360d8c9988cbd021229741fd8a5899b7)) (q (ReplayFast.packedGroup 6 0x124c1ad81cd04ee081c34787e89a4f23b4098895111da066c9a8898a9a2b066c47643bb867e0eea4dcc383137133b62a184be93bf1d24a0f475986ea1d624a3d2e923dd243e35a894691bf21e448788de93730aac19f82e8921f14ec2a185410a2a0f44029890e936b0aac19f839f063d243e2c4857b002a008c4da890f030a260406b86531c6226e40ce88c10c5223da4dcc9f50c52244a487c9b5002a008c4c0890f01ae067468a8df4936b26e40ce88d291bf237c43c4981930223b40cd8567131526060d1819d0ace233246fc8df004e00540a08eac921f244c00a80231372035c05e8df491bf16242bd8015004626040c28ced093a237c487819d13aa14fc29e865313be26d406b8da299db061400a83cd0046385c06b853d0a8a33b40ce8d2711bd26064c081330ace23340d188ed0a7e349e35a88f69303237c0cd85671301345605e88c09a03265c05e890699db275409988ec90f321e482749478d6e251a43cc8790922009c00a83cd1a9612740a08cec90f300041ae8367004e005443c8d15128e05041764879879a352c0008d01007a168c1ae836707a612fc68f82b905ce12ec2068dad0f4512ee2c1858d09761b8c43c89a489770f3c6ac83cd1a96104425d82031aed269e468819d134d347e0138015027d34560008d01004e005415c82c7028a33b2683c3d107a6360c2914ceb834222524cfd02120c9229e86e8558913f227c45385fd19d5229e8a38cb10a76267c29f89ad0d6a0e04292889f05a61cfc38b88a710ea266c8879021235224a2478c53f0e160f441e98d06913f348465883cf079a227c4d488f1116e027421d48f1913e0664478489fa2ba227c4e8865b079e0f3468f843b0b12160c337857b002a008c32589bf1fd23eb42298e21013a034244fd147079e0f3468f843b05a633ac04e85890af614f4325853b0b1a008c9fa87430d92080c10093730f3e0bac68a91e110fa21fc3cb875f1a4e22a44588899222a227a693c19911b2234c98188c09a3f336c675cd1f19d60c34690c53f228d347e6758cb105a61ce498b8973135a229c8a3910f0a76266c494899f1a3746a483492e6914f32c4453819f12e5346668a89bb0c52245a68ac6230c4a242a675ccb10b1215ec1e7858d079a10e4169873d0e7e26b44d491470a7614f44cf86c9132e192c35a86231fd5338e385874299c30e8488f4cb199d60f3c6588d15081e106c7dc4cb19a3233ac6588ce1081e080c1e683cf291e05fc46683c119c61cfc27788ec99c30f3c1e68f9d079e0f34a4683cd19c21a447d5868f1f5a19ec6588f551a3208040fd80031e5608b48974d1999d6346468a83cd079e32c4101948f07623d5268ccceb081e0f3c68c83b11ead3466675841b081e32c41e78fb904063df268ac3cf079a3e7420a8fa899d70f346758fa69a27080c1e04d03870e0e0c9e44ceb879a340c675840d0b0615ec2ff8d031a263f541e68ceb079e1a44a464d139a0632c41e68ceb03f63ccc2e7806704063e0410080031eb2103400e8023045a343c68487990f3a393c33b87c303b209441d88cdb0cf6450414e4d0f845a4b4a684c22d293d341e2aa852299df08c467749cd88ee2732682c5c91de9340e1e78fb699e708ac7144cef88a6242a675cfa708223f4a658ccb119d506f601e81bc92af277c35c895699d737441e783cd1f4e104c7db4ce787520652672c53d2519338e1e783cd1f3a106c7dc8ce1881a336e2c1857b0bfd32c665883cf079a336a66ec41f26d9336e6e4840f1b9532c620e8cb099af0e240df934920a9335681091a888ab14e422a91e099a321843424ccf8752064a4e4d1a91391333627888f099970f3c1e69296997b15742ad904e99630f3c1e684171f3931a688980f497a712741ef4b89807e4c7a5c1c68101c9256e01d85a71df60f7a315c5750afe193a2b8d1c30ae218aa44dc3b1113521ce2cd85ee90cf0dfc312852b0e31212e11792ae9087169416183b1253606da3fec5a122011fce29d855e8fd30f041dc83870e811e96305914d0c951e8e01e87c48ef714fca3d476f9aa635fc2618d6a8e03346c69384c31a3d1bd66bf86f71a651bc628d851529751bb638791348bbb1c3c1b483630cde19d42ee82748d5f177433c4605890e3bc493a45e38986344a23ac4750e590c4e38685e1062516ee333865d18d1167665984131a7900be6728d0b1ac23474017816f0216054a230ccb3082e356a18ec72b2882283c0cd8a5e863332cc20c8d4c84a710a46ae41dd83561a7c17e857308020772045c25d165d00060008d4d035a094c04585b903e207d46ae8cb11a5905d657c8aed0c522a42045c70f0e1a0f3c2f14001800232cc12981f51aba094c0458ce70bc205d437e87010dee35b45c18d8082eb094c0458ce70bc207c437a8d36811710642e1805b04a607c4302808b1a2e34a469a8319038a06fc0ba85bb0ff505d60198845109642648c092c30112114407b8107020232fc8ab8cce81171814129808b02ea1bdc3168d8082eb016c129870d0e1616e418c82e302ea1bc43b390990d9212442ce417582ea05a466b88670dee33aa18cc70d0e165082045c6051a8e022c0c0817502d234fc6708cef096e1e8a045c6051a8e346420c85c300b60c743fe87a50ede212c04590b1063200bc6608d4319c20b8c230431d84a610643578cef296e) (ReplayFast.packedGroup 6 0x26c43278899087a230400181f3013a034c48688b70cfa3ea470e88551eb522de14d8e211ebe08bc485467d8b2a005401180d3079e19f44dd8917116e02e470c8e0525463802486c29b079e0f347dd8fe91f563f7c79b94591eb9230644c89b1053623044d68fe113a2245c32d890c93a308b47ad49ad918226c414d89ad139a3d7a485c29b079a3eb400a80231216114c04e80d31c4127361168683122d26b646083cf079a226421e89b10cfa245c118822d1c0a3d5c8be89cd1c85230644c85890af626c43278fdf05363fa4206801500463d7406b8f2f1c3d22664d8801d11da22641e683cf0876080400185890af6193c206829b002a008c04e80d313a2333480b88c1115308c41158f5c913326b421b89b1002a008c06985890af6193c14d90f71152226445b80bd202d274614d83cd1f4e3f547ac8fd710aa386a460c4f1118126c62fe88d290ab167c42a49ad886e350408c48d3853616242bd86990d2a1cec32945c79362007447688d313a232c41ae851b06c6145438583d1079a11a430c8d2f120e26b44cd837f0a561c6443a9021235224a4699829b003a23b446989d119620d8c1ae8515079a0f442348d2f0e16266c4d6852b0c32241c1bf871910ea40848d4892906d2171c13d4d2fa62e1a441df48d38a2a1c2c2c4857b0c9a4a344694d27873a199c06e919c9a33265c4838629135927d628d83630329274626b85150e160074476829b079e0f441e689b108d218646b08d4d13ea334c23b89d1121a1534295837f212a15624fac3cf1a9a1c2c2c4857b0a2a0f341e889b108d2193423585c7021a16744fa45c7879e353414d8d610b8e0f3469e800100061c2c2c4857b0a2a0f44234864d0cf611441ae85830b1a008c63491730d2235741298d3893eb0f341e8851508d611a41ae8363003a0efc34889f499df170c69c49f58a360d8c1e783cd032a043421e89a693631c2c2c4857b0ca626c46af80150046034c00083cd000634f46778cc293631624385857b0ca6357c4d889f5121633960008003045a34724fac0f700020a6c1e783cd0006358469e8d4d1a3a11dc229822d19a6330c086859d1966016c89d49b193a226c4314890c91a71624385857b0ca627e46af401d8b1215ec44f88d30e7e1cf42ae855b003a193467289f91abe413a00ec9f50536227c469855b0aba1cfc013801d0046413c1b1829729324c4483e831102b127d61c2889f11a6156c2ae873d0e7e16242bd89f50196192c65e8d0786d2349a469c567117a14fc2bd829b0a7a162432986971a3123362ce8d4c917b15542b141d7913e15ec2c681d6916341a49204879874e064a263c8791a0d0a6e14d88ed26ea0f441e684c70a7a339423586451a5e4ec2263c8cd098e4dd414d88ed0e7e16242c18015004622c445e8d4301ad22f69ba829b11da1cfc2c4857b1a96159c32948b1916222a40cc88d291634dd414d88ed119a1cfc2c485831a860a6c4768d450a76131c46685890af6005401180d70ca6352c9ba829b11da1cfc2bd858d07821a6c10186c921ee22f444c88b1017a18a435a8e2e9a974dd414d88ed0e7e04641e08d4984061a6a6a2d375053623b497588cc9a8747a433c44c7a6ea0a6c47688cd0e7e16242c18387098d23364668d2f1a6123364668d2f853623b42c48583221e19e24fad04f06ba0da40008244919b067c44ac19b11290a6e4668d2f0b12160c33c83a3119a0a6c9ba85890af64f0c4fa868d27de194a4fac023002a0344846819d13e9233614d85890b06005401181a3119a19e40778115022e345406b48cd833a23326a0c0150046035a69fc1d705c934ee7c18f7908223df269ac3cf079a3d6c7aa84111ead347e970847887770e0c1dd47fb833a068c46644c7a2e619e214dc1a103460a6c946819d034234d444a429ba6ea19ec2c48583079e0f34346868b1f663f0c7b28fe71a3e170c3fd88470f86131c14d4d398b3200f47854d358a1e16242c1867919cf03bc6734d3381de06524abc35b062209d2487c90f12ad34662c4857b0c9a14f47f789f99a3227e448d8627137d34c64528199119934be0d081a3114934ae14886869a4f00041234d1f879e0f347d98fc308223f9a68acce103ee124a676c00106d20d7412349f5912a23dc46988d9266623024f5c37524b127261e783cd139249ec20889e3883237224e4c3cf079a3e7466e8fb893170fdc23c49678ab2467c41945298a5614a44df43d3879a0f4c4a8c541097d24d618a83c091cb13c426f88e491db3454476898a922714cc35c904a87df0e3432183ee91db16342bd85830b12244c4f588ed0656278c49a935112a20de46938d1f13920d0c4b382a1059a4de43e4491391da4d444a8834312ce0a8448949818e76190c930491392262604476832b26a22544693873b23f627d2489c8ed0656278c49a935112a20de46938027002a244c1098343027e259c15083991392428a4eac22b031127261e683d30d5a1adc35c89f519da2752476c9c913ea49242c6857b0b0616244f589e3126a4d444a88d27004e0054338865d11da04fc19c8e9293934d444a8853913c624d48438875204227224f1c9e326a22544693857b004e00542c68d2b13ea1b2c35b813f1d8934ae4f191b69a53190c97c49e3a6a234a49a8895112ce0a8419888ed27e6278a694c3a10af600541a181df0772))) (q (q (ReplayFast.packedGroup 6 0x107c3468001000600f4387870b25961f8422887990f4a192c33b82510b62208c6b183138dde0c4a230c46100020da4290835d0a2a1c2c2358a6088c311842ee803f1e09118603485dc888f000410443299a7a357c22383290b821714189cd650626342a223c02f1ab90ca62cf85150a4211a4000836906ba091c34183290822107c0018ce5196600f43f087990f3a19dc429844708a6330c8be8cd3238607dc685444799ca45240fb84472386342a194c00100061a0c2cf803d045a1f72017c1f9005d0b7e1178cba805f359c387836906c600bc19482de81cb08b407243298baa096c34790f485bf0b7c000836906ba146c1b185150e16226413b82471a3a358400080031a16357c11682590cfe2cbc47c846085bf0da41b182df04ee34741b38363011e0ca42ce8d0b0cb2178c6b24659811e33c22f1c1a91ac2173403182fd0f2a100412c8921123e32dc36a85930bf215cc32c8b8c8b3b000400144618bf232da017cd6708c200546a680010e1e0da4386835d06c6080c2f1868f0d2217cc2fc8277048e1644659802f133224144938667113e348a017c59d01c600ba2f1c2031a9a1bb42f1859d01c600bc65945e386d20d8c13b85bb1ac111866b3870f112a359c4258d4d04061c2c28a851b06d222643b7836304ee0cac23087430b761c041a183450bc51dbe000836906ba091c6918cb51ad61dbc44f841716ad1c0638086670cb62f1a380cbb70cba325a2f1c70107ee229412c85e31a1922965558b8528f22dea2ddc5bb174a2e7a230c0150e1e1c342f985f908c216444d08999124e199c3b7489f800233ec1168d7891331a4495f48958d1e44d2425c70d1095215636d8b42898f096408484c69097174c371458d80021c341ae870b06ce16ac69f93c88b1331c48ec8bec8af70e0405e90708a4f0d941ad82e4898f08ac95a44bb8ca216cc2354475802a030ca2743d79cca363c0ad8da0879b50ec1e643d1802a16d46e643cf9faa386c2298fa6879b314c62c84dd15cd0a6e2a884870a4e1564418902110321cbc23a84cc803b1ad42988f68802b0a6c00e8015033e34c214dc01d002a225445241d781de0ea48554023875243b200ec01d11da23c41eb801d11da227c27d801d11da0f5c01180150e86155429d857b0b1a131c82786cb03ae0d9c1ae800109760b92011c02307ae227c42a83cd0536226465e43cd802a25cc0cd88d085371ce444f855d053603dc2c4857b07a20f3465e836306ba0da4000879b021a091423586530d2a07ec14d83cf1986357c68e8d61213e212c6854899879e0f344664855913e0f5c2aa85630ff714ec27d43d79996008c1eb801511e21d0a1ebc3d7113d13de28a851b0ac50f5e2bd858d09ea155447886c911be3fe2011c8ed003b1fec00ac015003a23b42a683d6802b008c00a829b01de456a1ebc3d7003a23b427b888d0f5e23942ac46938702062233ec4df0ab1171e145839d23b9160e19f90ce8a53391ca0e8f708a4b0e8483e43d7803a14b447643d3914e489a15bc65b0fa909561a187e881a70e748a94027a10e137c8e74015802a008e00e88ed19d600740ce88ec802b095400a80ef2895005606982550a4a171c2c480230446007447683cf09ee221c81183a3004e00542c683cd013a406c21e813f0fd20adc1b5836d070e340c1eb83d30a56243c38b45259996095227bc19d11b246a4462425584aa13dc4d4829b0b0616344cd865b0dc6269436c8ff289ef32c400e84fc84ab0954658801d01a60f441e68525270213da292c61904aa32c426b801d11da034c96c85c70a4a119c827854707ae14ac8e791e08a4b095465884d7003a23b406992d907a20f3423585250a9a1564419902323c20f5e0ce88f684ab00744d340d3879a034c1eb8fab079e3eec12a867d0b061634294820306863754372841312723fb2294c3cd01a60f5c7d58529000600f42d383cf1f76095400a80230d2607ec6ea8f5d0826016c86280d71c3d1a4e06983d7079a3eac29480030b4e0a6c7f483cf1f763cdc03386931eba09643b687a721823c0c70f917d1ca609e44964693840a14a614d80d307ae3fa41e78fbb079a3eac12a867d0af600540e681ff03ea08047ae83831e6e375412c8413223a24a21ebc01d0b1215ec32782550d2219f41eb84fd19610f5e00a802301ae340471342558b1215ec12a88d30c9d0956069867d05360f3c1e68fbb1fd23eac7ef841111a64aac7ae40d38a52215430c829b01a61a0c88540d38a5219f414d8619116e1a4c44c89c910aa0eac2bd83cf002a0f3401189bb122e34d44e6822f000607340f993ad21b627641eb8fad1f3a3cac70a806704b2034c07b82548d271cec34948b78a52234c4fc45298c3219f400e88ed053622dc34b873b0a52346465884d71182246c2a68559106220cc81090232252421c4808f0d11f9230600e88ed116e186414d86970e7619f468c8cb109ae14a446089bf0a9a156441888332042408c894908712ba3c344a148c18af619f445b861905361a5c314873b003a23b468c8cb109ae14a42a6855910624084913896b002a008c78681cd01ae000c05e822d1c0922de33e8cda90ab19f4469829b1fc20f347d488551eb5226648389970c4e26a242ac9f90c3215ec00a867f137626a448b83d7045a276400193ad039919f62c4857b079e00541e68023081a) (ReplayFast.packedGroup 6 0x33c2c5857d00360424487864d289a19ec228908121ee24343458e1d112a09440a6859b881a027a0a6c1af1c0217140d680030b36161469c856b1c2a053470c489581ee2252486c1af021238040d882771c4209640d08932920f004c01080f7019e2434483890f8212387a486c58b0afa1934a26890b8a7a4baa483c57d0b1e1b2c009802101ee033c7058f6b016a2292482c1b103660e141b5490192a61adc4fb48fd929a1adc4f848f791721adc44e48f18c920e34a2f48ed874623961c3906091bf04dc46348d9833a066c4c3417391b205cc0be817f1b1d236646c8dc502e2364a46cc17b02de3a3a469c8d311b2058c0b78e6891b3234c6c9815b1b4d234e0b9817d02ce362a468c385002606c40d6802125a2517a466c19b114103d62aa801b004220a40c983a901e923160cc819f1195041e37081069183364474f84131d3522de4aa862512a5229647d86b71231227e46386b711e5226647d8131117d225600d802101e921ce477862511e521964aa86b913b5215635a8944820f0a84a0440fd83be433a07cc0f901fa36240838dea909729b450e8a230c462892421c27b098e09d2415c27b2746164200bc017001a0342411c3a324bd1fd61fb91708fc3155431947dd87521e6a3d2c54f07ee1202239c22108e51e8e1d480ef031d18de1b786368f2b0a04884476f816246aa37fc6b91ed11bd69ab801121f11bc6a4c864b25e90f4610c83d08ddb086485583d184ea41741e882448dab15543e746c38aaa1e6c00a81928d4f1adc19b9476847f00c402c92b90f2908ee11d823f06d5015602a80ff2561196611780be8c97029c0238014828f176484d860b028d18ee03a90b88c6714f42b1462d80964c3c1f985b707b5178e30680ab0809005600a90268bbb005498a45c3802a514a2e0c015268116fe00a93208b630054a1a459d802a4e622c8c0152645163600a88648a3f005497844c7802a3732214c015246d109e00a92f687b3005431d4367802a18ca19ec01525150c6600a921a8627005419e4253802a45120f1c0150d85051e00a814682f300542c84029802a00a20a8c741283d053603783d8805f00bc189406da07e2b740cc8a54805f054403681e3005e05340bc851b06c6064c1b3862d255a27d421486f50d02094c422859d21820c647978cbf21de32e4020842723a2330218cc03f1e11094e000887319ea1bdc67f406d83c6359c017814d02f20c642f3919104a6462c68e82970cf601b426380f7021a330c0008d2d0006358c1158842898f011428d836321f2064a036c04500da0d9c34a8663022a027a1b3c70f0d5d0c660a691910631078e0f18151829a179c017815083c7359c0178179029a00041ae836306ce01b426383b922aa443c21782e500da00041b4870d06ba027c0f181df007e1b943fa824519ea34dc68b8cbf04562152263c0150bce46441298297035e1c3c38684c704e61a542d981e30b21131e8c883630bce094c8c58d1d052e19ec000836904f6334c34681031a5a000c6b18447108511a629891ba88c301141f644298b8216fc6bf42a999aa21d20bcc313029a00bc38682a902f1109e08f8041084d0c4e0178001029a179c10342e785ce0c4c599862316790c4e314862517e10b9e5f98b3f0c4e301a0a6cd5d05ce1c2c6b3802f06ba0d8c18985f902990c4e00a80010e1e1c34a2485910bae0812173cd5d005e359c000835d06c60d9c1dc831305ce163437843139aba359c1b1802f06ba0ee46718313002a1a44386870f26ca00041b4835d048e111c47d431386c60d741dc870d0e160ae49e48ce3002a0ae418980410e1e1c342f985f90b220ca6012813e862700041898cf519fa0b1466c431399d20b0c1638cde85ef16a416fc6910c990546000820e81171c3438585b70dfd00be68e802f1ace1c3c3858313065210a404585b30cc6193433d868d03ee330c0008d61000635742638d0a811710a428d8363011601ac0348196811700bc6ae8d67005e0c4c19484290b3a07dc28f8045013e342c045851b06c6166c0ca80f72316011438785210a2a043423782df049e0fb42ba84b508c21e743e182f704a2054414c44619e0606dc66482c71971022e1b483630d2a09dc6ae808b08d20434230451f808a027c290851b0a2a1bc41a185b12196147c9c1810d08dd16c628d83630325147e28a851f1055022e34a8469088e35840458cd288d31a0c6af446185be2cbc12c8d6088530c4c0178d67000210a423084690006357418c85b1108a43043f08031196516c66af8d4d0d06170c439446988c20ca4387870b0b66198c32686530d1a357400a859d0cf600043868319120a2d5431982090b7a078c4398b27108a199c8609053198d118600084470cc6000c1158cc2885300bc214444799ca357a214d191088d0b7e000842905be33e2214c22d04563312194c00106d20d7412286631a0d0c4e0178d5d0652359c000870f0e16000c69e803d0b4e0c4c6b085bf0d02118421486a71a72211422890992182194c3d181bb0b6212446388d62885334f4214841f063632ca230c6810002000c69e803d06d20d7411282450fc21e7486087c3108a1a9c214841f196600fc03781f7013e342c07b825905310c4e69e800100061c3c385868d08c232cc20f8469044a19445ba93a508a209446b18f110fd619dc411831288d3)) (q (ReplayFast.packedGroup 6 0x229444988650a7e426c30c82c50b1616142c78673117e26344918979074e197c372918d12b122fe0cd88ef11860a2445f486590ca236446548cd8b0a15f49fe9449013a17fa464c9050299224e06888a5034b233444940f58c86517a068c0f501a2509c07b81a524f9231e1c68d28917f23bc91d88d485c30b841a348bd87164c0245cc6d9130522de29986ff826e1bfa07ac53f01ea1ce445e40d181a206c40d68387048a053207ac0d101ee1c2c0d881b301ea22dc1b5818b210122de07b855500420d5ca019310914b1c2c47640d181ee004c01080cf11e2034244fc32b064121de109865f10ee410a07ec34101f922762aa8192912f225c2c785850dc606bc0d9889d06564e1a44ec89d033623ca44ec89d0336238244ec39706e606c40d6819b0fce4804443902323c20be430c819f113e224c3c8910f117e0a044614897912e066c19988c8912f0e5c44b920112c244b44e148998db6232244bc373072e223c3b083b30aaa221c811819b112e064c1ab83a911e6230c8f082810c32517c45f4897803600940ac48958dc60c82440c19b117d21ce3f9853b224d219646c81a311d1215627286dd0e091c6e81192628b8b098c12e8f1c858b06bc0d883a905891486109865d05f5111e2c2857d035e004c00d81ad013e17fc1044435886a237c46d4435826604c44a24329865223e4491828f126d0ca6194890305122452194c281050a263215ec6570a52097412c8e40829b0e8c0a64227894a118a0a6d01b029a1c2c113895506ba0ee4195834311e6279ca3c8968844f053480d857d0b1e1c2c365822706ba0efc15e87410cf610d435b83b9065214ac1bf854d088e1adc1bf870b030e00bc29085150b8a18a498589408b8b1adc38c8875204244a41a1893c888f06bc0d886190d1a1c6413b8875123a40849ac8948886b00bc206870b0b1606bc0d68cfd1a223494115822d199235eca2682f708a211946b98d470b8a34e2194c57d0b1e1c2c365858511fa0d0c37289630db6360215ec14d06ba0efc113857d029a1c2c2c5873f0c9a111a113d01b0afa163c0a6870b0d9622946b1414d91ca15f42c7814d057a089c21a906107060edc36583290e36080c30c869b10e63b1409888b68e37186444f81870e3618946a489008e371c6c29d88bc8fbf0684a0f4435836206cc21a838306d510d611382bd029a06c40d9836b0c320edc6a484348653004c1944435876e24542be858f0d9622947b9868304064022113c2bd029a18642c2857d002600841dc822712324ff43ef89150c4610d448447df870623ec48c93fd035e06c40d983c110061a3c488903d04ee21d42a688f920420e74913873324de23fa113c22707711c6e0ce89f0844f0af40a6836d07060f0438d86250b1e4ff49e482270b0a15f400981ad004224042ff82df013a033a113c58f27fa4f240d781b110061a3c13b87df044e25323efc013004a04fc3ef88fd11d20ce40988e948fbf06742a681af0366227c46182f904260e7443a8f1f2042232493787328e374ff438d880313e20674479471b8c3216142be8013004227dc31389bd086b17fc04e8435019e11b216fc2df046208bc77c42df9bfe08b470742bd829a0af438d83830afa004c012858f035a44fc36582df114a227c3ef8e77045a3a223efc7df045a05bc6d747df82de370216fc1ad1ee63c6c16f8ec48e370af41df42df845a226215ec1b103660b7c1b5418790ca1adc42a414da0c205340c382bd05bf0edca2442bd857a0f041a1802500360564a4c42bd835e06b415e8208858b03bc13a42bd87820cac1c1836d0afa163c3658343058a0af40ce858b0afa06bc0d68de91ee6403478d8f470062054c326868b201d0b164a688e911fa27c44b181310a720a8438d42bd833a227a0c3d061029a0e0c1b682c50406061a113c19d118d061e8308383029a0db416283b705be0cac2c585850afa004c0128343227e061c47d88c7033a253497a87e1021a194c4a0869b017a254ca429016830f15f42c786cb20c20db42c581ad057a061c3ef889f044e04c43298e708fbf06b478d42bd9232226447f853905421adc38d41878b1615f40098021030e227c1638e890456089c32980d71be1089e0ce87e111f9061e2be858f0d9641841b68f610afa163c36581af0362089c1158e33021a09d476282bd026223cc46488c3030e0e643ef888085bf15f400980250b1e06b401080cf113a225c89f88930d9623dc0988df31ce608ac74342c5802600841e082c5019e22e48f0887f0ebe14e444b889d0b1615f42c781ad27fa0b7c9e4890711ee2252483cefd1e9608ac70942c58782162c2be8013004a163c0d682c527fa0b7c9e4813f1f2a3bf47a58e9111320b1c11588c71c26067408692f512990b1616293fc912b3dac78c82c113a90b161e0858b0afa163c16f93c90b0a15f40098025035a04fc162859b112a231c21b819d0bfe200c4a642c5835a05c446382c1058a3c6244ac1ad1d5e166c0bf88c68b373a4475c82c31ce105360a68f5d0026008407b80cf0b1615f400d864d112a43dc2cd8f5501b2027a2cdd44d08a2162c2be864d0cf6166c16f8d128b3706b400185a7006a06bc78e80f70026006c7ad85c50b363c2a44ac0f70b1616142be81af0362163c0109081112a09dc63448958d1a38420a6d0610706241c009802101ee) (q (ReplayFast.packedGroup 6 0x24ac1cb86e58aa61b9222ac4550f7a155436684550eaa227a440c8ab0aa6220244fc3970f55219626b83970f561ef60cd88e28f570f2c1e386d9240215449c8475589ca1ef222bc72710c911563aa882308aa115c45d85550d9a22bc45484db1165115e22b85530aa2271222bc75510464bd406d855519ce115c26b922105a61cfc44f83810f55227e1e4889e88af15543aa86cd19ce52640a4882308ad227e49d89cf0cce1ed61ce919c8f571b3444f83cb07921cb43d588750f69115e44f83cb0792115c454892f138222868d485530e51115e1e583c70792115a44fc5390a6627723aac45511461554366897f221e24941e583c90a661d544c98939131e26142a887290c7d1d562aa86cd12fe14cc1e283cb0d6a463c43d8815093e136c4c2445793d215443a8890488ab227c22b8455033223d222ac3810aaa228445a82d324421cfc3aa85510aa6279422a89ae916b135c454c539078a0f2c8c786b5223522862aa86cd03322372281c73f27dd115e44f899312f6154c1e283cb079214e439688010a06115c4bb45038a72155429e855f0d9a135c281897e88ab0f141e48454913f208c44f897a88af02dc22b489f90460f1c1e485531272263c32d84790eba222c83286d91309226640c8810912f0f2c1e386d909a9225632d919c91030f1c1e488ab114622d49e0865b2361219644392008f7b238c26d88dc8f6b1d5492c89d68f5726cc1c0875587960f2429886f18e5a4e22376c0db022d1b96394902c88ab188c22a46df878a0f2c35a853122364b9a17ec72705f9140e1e283cb07921ad48bc875485fb206c36f423f85fa08fa11cc23905a1140628185010dbf1b6426646c386660cd41988ab88d1314fc1ed4673a8b622a2325c5550b870d9c0c945b186e24ffa2cec52b2342489a2c8c3a5068649aa2c7c21305061ef22c5c28304264c0c3d587b48b0b1e8c2dd457d81de09e228fccd110f913be344902c88f711ec098813715e111ee55d813317cd11d612b805f03a9004e00986ec88cf004c32541478026051a223c0130d8510d600986f08853004c23a401580260052213c0130b850f6600985b086cf004c2ce433d80261642194c0130a3d0c6600984288627004c21342c580260f6213fc01306cd078e009833c8363004c18c41af80260c4a0d6c01303c505e600981788053004c01441a580c61b7a0c3c44508f505360c28e0281eb00e448940d18a5613bc2a58966804b0e7481940218bfa37ea00dc05309f5004e0d2801301a203d40a688a11206162c2c28865221e155449c8923065226340108213032a52144bc80db04fe40bc1344013834a15f400981b1003600942c781ad035e23140a68937070a23441128247278e119c2288465058a0d0c1a28447027e1b2c2068187097e145c0ac9496830f15f42c786cb0026009409f81ad086a061c73992cb1d390b160d281af118a05340d9c385229d06be0d781ad0366053449b83a311920e142b3851b19da19cc9c18691117106ce0d289910702219416281b31196256419a85551322161400d80250b1e1b9436d90e712fa260c0ac86cd029625bc85b897907ee3b720d9c585035e163c0d983a706822252162c8cb058a248c4c8858b0b0a15f40d78013004a163c49f86cb027e1adc0988e7f1d0e096433c8ebc834b0eac0d2889710c919c636c8f6e834b03d41b981a5033619c416283a71102230c140889e8ce30694162819b075603d42c585850b1e1b9449e8939065219c446688ef11324dea49ec3ab10c906960cf83ab0349231646288a0927315548644937836206b48ff814c84ff46a449181af036203bc13f48e1842609a244fc8e10b0a06bc2c781b30dc6227c3f34933a5ce24b643a9021246924a619b8758924f0ea445241c383864be2490c54507b5182e34c860b0d35170636c920109ca460a0e4c1c90b81247e1068043040d12260248488923b0124962491b8e3a466a48cc5870c9d245e2ba824e922b1ff411692b29227047409c49118a6604dc251490f8a561adc8839086921b12d49874909802200340ac46ed874a086413a81eb0e160e3437693d106311bb61c6870b074a086415986ec915322a470249058aa2495a11dc001047515ee29b857a920304dc489403b80762f4a18bc35f062d23fe19794788d171a2ca164583873e160a2c6c3610b19178e22f85e291fb0004657478184c61e0247dd36913dd147e0e5851e91f30e94a1748f786ee4f5a479c5511e811c561bb871491e30cd489948ed86964f5223dc54f08f51ed61bf87b491d30e7493242d180020b422c6c3690b1923961cf90a091ab0e3432491c681eb03d446a48df8e7e159a07ac38d01e92366065934291ab06c40d98021114922fe154903c9173043410442bd857a398412b8f44914b1c2ca06489385424f4a339c58b0afa06c40d6824525aa517a010c357114a06c40d680210ce6224c194892311e20914a2f89750162186429b88d5110e25e43be923e91270b144494673914a00841d3898d0b1616142c786e5117219bc4bc865b1edd008646c867306ae2294449870b0b16004c01281b3035a008445f82c5074e49fc194855511e2517c202871d068e0bb40a080530fe5236e32d8ff291b3224c16288cd06e622fc19591090fc6408446ad1a9139646a41d3903712bd23360cd88c2917f2334449467386ae) (ReplayFast.packedGroup 6 0x1a1a2c7c58f15c125f636d8aca92f729d432e8a2885070a0c5cc829116490a0e145828316a525e632e8c4e92ef0ccc551497585264aa41468b2e92e7081c1068043013d25c61c2922a8a5305849798246857b0af4294496f84a609124b5c5f902f10ace1cf82b28cdf40e43fe4309a2b63384184866e92d308641c2915b19c21a340f88246891308641c284888e3f1c7c31c90de8cdf0e8410c88a50cde19b43a0466f874208641c291c506d619bc3468cec83d707ac670496785a209124b2c65b155505a60b48ede92c716a49e649618202395a216c24b0d2a0874a5144038a8622ec1ed8403035910ae215842d28cd257e33f8fd692bb10ec21f804b0bf60fca4acc41d110912268468489048d216e2ba885a92ab442c340c9551fbe1a047f449558cfe1a0c7f04953a1b2092200bc01726c1253e34c860b0cf12536210841b1b91252628892fc928b0e2497f44278a8a109a4a1c361262125061d4907c924f0864493493f808a207249ed2c9141604c451c493ba3223cca49bd439140524c619d9436925f092c124804d04a508fe2e685a7047d0a1e143829315651846308892b815e1012361c92b0d8524a699e84048d871b0c494492b8d860cec19b8ab692532b2c19c8bd0924b37dc5f186b517b9248e32d91e692331ad42514913a4f633744f18f9c92230e5c1ce8e5c92070ac418f48f586c24da412948efa44e1b6c198918491d71d5c2b948e38db6449491348dd8cce508c8d446d38da6407a3afc8cb0cca1cf43af48d78a4e47c417548d1837e4154124871d2649233e2bc89188243007c0909044919b0b5c64f8b1891970b3c0cf819915c923261898696878b0f1413a48c584224ef2461d09706de0e5410993dd282908de05c8627046d22ee323863902f122e636d8c0c916b1b6c61543d38a9a0f4a459d35311111bee2bc86fa915f0e0429c8623265e4962455c33325d91d4e1f2846c8e4b1c943a947b78db62d122b4c6db0ad11e4605b80b516bd19963c8866516391e46167819f04cd0ace38682b28ee706fc3c8476b90a61daa17ed1a9192d077617e81dc80170bf4005476b85fa1daa3a9c2fd0ee51d2e17e874a8ae70bf42b9474f85fa1d3a392c2fd0e49162e17e87528b071b6c611450381b6052441442678ebe0b3c3328ae504ce140c4858b1b0b062a6405a9043052221d443e90210f661fb41a8902d1611160e10c8385044a11441d092f5293203cc249830b06d600040178ced048a10342328003259634f2281c2670cca2b943af82cf15fe160c1d0850316124ccc54c45838cca2bfc29a82cf1636188c05b91e110fa1e5c91f8b0884cf1994572875f04ce242c1678aaf15fe0e8c2818a990b162c22133c665059e1d7c5728aaf163622ac145855525ea036c1ce865d115e19741ce92210d9a135c588918f0d6a21d443d90210f6e205490e90370e62099c2838ad50da6073c4888583158522be57985ed09de2c22455caaf059e2bfc97a80db114122a62f68706914704c40998bf891431974311828b204a1a1c1a68349205120ae1d48645071208640e58ec9263233b40668313208220aa44fc389232e06fc09e91508ccb0664167449f87aa127a2e5c6650e5e172c23c463587120ca40df863525f11d7e3af889e8f071e0ca09489f859e066458c48978a962c22440d02323ed021e27e80868ebf068416745f78d6e24a2167c2cf14ba066c506434f874e192c053879a859f17dc4118a81070214e42fb8a0d069e287c9a88a3b02620ce481e86b723f621ec43f857b05421dfc3af8a6b149a0b3c0c4890b036a02c4118822b0686241c8568f4e869f17dc50683a30a060e1453f83b906564d4451d8131207a47ec43a834f204240b453847298cce46ba2fbca7d033a28321e2c12500ee056217ec2fd078a067447142fd878a14b426f82fc879317dc34d43c7843e0d9a1e2c3c5078e26240cd88ea878f0f1447583c513c20f141e389b70a6e139417e43c7878a271c1e389e1079227cc96c89ed0db2139483282fd104214021e4c539079221d41e28729207a253a394c3c51e1a1ca44b243c9878a0f244f048658ac2065240fc0db09051ef6098833920991eae10980248f071d7444591a88ea3152c87246e5901a120a2b0c0eb01ce00a222ac0eb2501108e3248113097239ba1e5c6d908450f261e583c90aa21cb2211c3390e090f16211845507960f1c2b085510db20f144b8875109c214e426689932122222449c898f20ca25ea1e2c5610aa21154a4c81490dca225c29c881f21221e0c44490a709ae208c4d588f50f560f1445d47aba21e4d6449d456188462614471882313d214e40cc856111651d560a494988ea3108c22a8971130a138417e46e587960f242a88751112d0bf61e583c70792154417e4561a21e24c42b089c489d3112c0bc442388460e5c27487bc8847115421189950aaa488426b889f13451b7e8b290b90aea003412744e989c21eaa211c555084621943f944238aaa219437284e913ae108c4ee8535033e22bc887892f138215861e583c91141108e29f842289d3219469084e90dbe227c4f444e98ac21154274456188aa267427089d289d313a427688ce88471ce42b043c5878a0f1c04184228dcb067c33d83ab1102066c29b910f0eaa0e5437288d68e530f2c1e485510e524562372c3cb07921b923aac3cb0792)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f418b431984261ee484b925c81ff2a240f680fe862f0dc414789e7248e425c3f2885f0b6225fc4f243098a5e115a0f6c1ed13222ba20f6c289050a2a3a07fca9d151e48ec54a408d9602023407f83a3075e2c8429a83ef070a159c1dc8317141e27e45588219161611140f68ad7225a221c3be9023210e2b1443b876f133507b610c838506120acc244868d03da0c6218bc53512d22c2c558831723510fbe1d78b2116022a6c50e80ff15360ebc5908b0107de2ac458c92230db2490443a902113aa1cbc32b89c087df03fc5858a9b075e2c8458083ef15ae22c489643ef9e1a2c6456286b7271649121d7c0ff27be0232194c3610ee50c5e4439023210e2b14181c1bf068a406c977871328d503fe18e8b0101fe2c8429a8ae7011a0c0c18b83b1075e0fbc56b8b2115ce1d1436d848315620ea40eb86e70cd63e6c194834689070dd450688870f16408ca0c9347210e18643568ac5232e4d14095919487df14d41f78b1887f7153c222898a87df4804443902328324d1c84386190d5a2b141a08946862f03fc18b8ae716420dd49aa87e716310e4e33088ea862f03fc5908b010a6a0c0c58c8ae7072e0dd43f392010bee0cac4438ac520460aac99c934686072b9c07f8b2106ea2c0429a8a9b0c520c0c1d7871910ea40849c943038c522b9c1ba853506062ac46738547072e1c6443a887d20421ecc39a8657004602f446243038c522b9c29a83750e32285443a40ff811a2c0407f831d06062b9a16ac3ef0c861c2c9b882d50d7e1dcc1b085dd0be61a6a181c303156208641d480ef118e09d40f9811686070e5c18183b10a6e2c2c58c9223088a199c8d486d908ae221c444888b16261c9c3ad875d0a862654356870524f2130457a8483013a1bb2181c39706e614dc5858b19244611143f38457066e2c4ca308ac481ff03fc18e422186d60c5c98640ff811a2c0407f830304a22b9c1108ad7265a1e8c0a48b192446275437386db11123e6c8488347247a27da110cae7072e03bc5858b192446111429b8457162636c42f8835b04420f62181c08d01fe2b9c585855307f62b5c99686db246622241f190910f46052458c8393060648f456281cf16264eb4346857c87f703fc07789cb1b6103fe5808a9b15622c2c573828104260dc48d48887111e1e2c84b876122120cac19b9355158a0e2c1558537017a4d740c4408d96020fec400808d161611145078b1f0f06196c558876915ae0e6c8ce80db020603fc68a8db88ed30fec4b8880081f714d431188a101f646e2046c3fb1002131c1fd880116022c2c2228b1f15622c2c1c286750aa60e7432f80f707561cd4445875d034e11e43bb8b190ed21b641fb8af5011a027491586e71bcd26f636d833113ea0a848eb4801963e2c0454d86270a6e02f4585923f1002408432d87d516310fee4f98a6113c608645738b1f16020ea407787a304ea2c2c03b8397205a221c81183fb137a049445249e395ce2c7c55882890e92278a530cae7163e2c0454d8627051e48ec5854a5d95461b845574a4d8686200a51dc6d9155d28a636c8b1c8bb7176c8b24a23a88a123c34d4457890e115a50fc783152928765079333161528568108a0da3522c2a4fcc783161527de31e8b1293eb0de478f43c5878a2292250c4db094127ce4ef8a0e93e30a3c14989fa93df0e3432385ab07b527b67d48fd3083a374a4f5d0b70dae50f22edc63b0bb527a657181371571176e2ed919104f1279e552923b15552796568833315c1278e33a865d1ee125de4bb8aa493c32a940cf89fc93bb2774552828713f92776144828b1405276e05b80bd13f5259632e896493b340dc5684923a5ea2aac06d855312451ed622287b4937726ec56f49d593ae45644ea8ad693af2c648878aae93ab443c5514725a9062c8a1fdcb1f164227ac57343f987f20fec39249d38cb61b644d1490fa2b2052c48749d1808e39124e7c14b0dc241224e6c6670fa5272e10f89ae85070a0c50a49c986824daa135c24704d60f6a4e3c6b9282d0f1e1e39300938b0e7c47c87e8921f1b8491645258db2243a0f6c1ed0a49270e222865b1a3e4192263c0ef070a124c8ad8ce120ea41cc26381f125f127063d180230afa0d6c188911c937f4c64189496981de159c4b48492937b42ac0d8838d20ea0f424ddcae114064ccc57549b78c4e318a4d9cb4110722d324d8c09d023117c6336939e81db19b42f840e981d203b401449af822a045c01f80d68e131c2484349ada07a406c55e49ab90ea40848d48afa93531d042b349a7834227fa4d2c1a11425268e2a688a70e5d26862b081b111c5253e4a7869a933b0e74a18494fa53e253a4bacf0d16f5238e04b81188b8b238c2e28e4304b238f22f8c5f10d31238e7af8f3904ae3952394c39d0e5108de1cd88e283bb0a4411b406380c60772141c28301ee25d23dec3790f79238614288e08c970e9c32541078736041a07ec3a501f900ee2d1803a92cf0d1432a4877892608641d0838512cd136614288768537136414d41dd8b9a07724cdcced2609041e0a5810690ab0cd442a4139807204e24ccc6832939265e06d8024932b0e3432183da9327086c10e840493230a0454e498f817a286a4bfc65f12fd26360998bdc92ff189c4bf479586e21e524c4c1b10229261e92c8985a166479a4c1c39d0cce229c39a497f850a) (ReplayFast.packedGroup 6 0x19741448f7084d70de49f1423586de425c1aa82bb046902e61c6826a815b02f45a8408d811a02e40c380ac8633220444342618516009207fc33104c102b605680ff0a764baa07fc0ad01fe2bfc57e949911be208c0a48a93160a0dfc0ee40ff815a0eac07f826711be09345058b0726662a5a126c381293205240eec5510db248f4849919281ff208c3328b172932052429784870aa228a491e881b0e4e111458740fb888a199c18c40ad9046199407d8b03140e2c141c083a30aaa4bd4a4c936901b6154436c8afb0cb61414832901d1526221c30c838520461224126903d2622000455e80ad26024c3207dc82301f628445918535070202dc97a80ff161a1e0c55984890c32438438c40fb9046140c332857d01f6163c1c088af23c621d443e90210f66456456885510db21ccc39783510cae07742468a948b1f22bc555457d8db2478c43a899f1411140e332855125ea036c5148b0f0e4a1286832880d23cd120e2a886d924ce48f222cc54f0e99061e05c8187011a1cfc16988df221e24e4975894f0a7617f427d4375a3ee1a6a18cc52f0db245ea184c53f0e7a158a0c3c0b9011a0e8c2aa92f5221e208c06d818716062c6c5918b0d156614d41ce8667235220342414187862e25940c38aff160a1f5444390231359061e0c3838106110c5e2a8855316110c2692c943310ea202449142338db20c5a0c3c965161e1ed455a413d890e246205cc08d017204f411983090aaa2b7c8ea8aeb0a6a232c2a88a0315c211143c18aa507521f740c980db0702052418c8ae30d9a2b7427083f7030e4a1c4824319890e1bc2184ca8f127226ea119c13d011a02e456f893915d62b94184910f154a14dc572839d07024804443878b204647848c9903d05f218645718ab90d5a08cc8cb4309a21e2a9456f839d151e0bee458920084670e24095813b031202c408c9143125d04f605c808d027a0bec119830911960e5c29a9201110e408c9209087268e506435686190632067c44f89fe8633067c4fd430984660ebc49988ca846724e41b8413d8172023409e910f15520e542aa823315fa1b343f98aff15da135c2a886d92402222444590910eba2bec154c3f70cce241426681490a16207c414423392722c148878aa913564b9a0bac21305024a0a09ec08d017205d48ea8233055214d41ba8397027a275c58484452352199c8ce888701b6408c3cd8719210e0d8430c8773158504f62aa86cd0fe6135c1cb853506ea443c36c92010d4e221c444888b20461d6c3ae87190e2e18643568309027a2aac4bb8aa70e0e4cec1fd413d8aaa1b3409e866707f62aec9a281bf232e031c06092ef088d04f655f81bf0ee6465c977821b027a111a184c555074e11543cd819301ce05541b381b111220462154c5550d9a443c55a8b1d15f20e54900888b0eba2c3c33383fa8467023405c817504660aa44eb8b111a362c22154c3970a6a0dd48879201110e222c811875d25ce1c6438b9087155a2c1c30c86ad1582199c1fd8af1037e1dcc4d8919725de086c06384468467443c8ea8ab5162e0e545878b1d088a153c18441758172023449c910f02ea2a2455a862923c221d481083972402275a0bac9390aaa08cc18c82a90cce46a4443888b20461d748f092e7152e1b3454c83fb02e90aa6154924086330e541b98a9f0aa6199c8d4821305020094445888f01b61eec3b0879b04ca1e541d3878115b508ce54a8233161d0c5e36d8ad4846718a492080bd24e621f205cc08d017208cc56f82fb16060dcc8878aa9072a0a242aa8afb0cbe09a49e08acf111e0e9c22a83170ec2064c10892ed02aa0cdc0d89055157908ce04682330632280c5748ae10f06196c2a98aa50fba036c8f3875d11161f544654319846602348878aa515d219741ce8ae10cea46bc06d879b074e25f40c64233811a1164119850306320ea44f04319872e128432d83188a070a241ca865d04d212841d38a010f062b42250c79b01b646bc18c4269866640dc447876111161eec44483e30db64bb41a6834b04d2140c1804459811a15548878459156614dc1cb8b0d0cce46a4445875d1636120e2a9844508ae0fec58a86cd15ed116605c808d221e19d41f7845913ae19d4144865d06e6120c445888f10c21d84976832b13ca1b0c80a81bf0bce1bdc8b08f6e89074f044ec44598dce11645558a5d11b51166144865d0ce10fbe1d3879b08aa15540c9815513410ebe0cf8a0a86e3067c50942e5a402220c25040ff94222a749998b0c8173023405c8ae901fe08ce0cf8a1081ff443c54e8ab304262ba41ca81ed06e22c0c9528537161a46a42a98667110e223c012878b212e0d543b080db031208cc14f87951bda04ac46181b506560b9456340b981fe02e456f82fb833e281a05cc0ff05f62a3c501862701720ebc2c78aa4875f1f7457080db088a154c32d853721fa116217dc2fb0fba036c1cb91ad0633067c50442fb85f627ec50f8a8885f727c4313867513ce03544ed865d1c1903fe88780ff15be2a4c5548371051e0e54109865d062e2b3c17d87e3066616c218bd10f15520e9c57f879b0aa2265a07fc0ff221e2a9432e839d03da2a3c313885d15c103fe88780ff0c4e2a241ce865d152a19d4222919d01b61e6c1d38a8d0db606363738ff281ff443c07f8371051e279c1ca865d0632063406d879b074e)) (q (ReplayFast.packedGroup 6 0x22241f1867517ea46b43738bff1ede095c9a5425f828e01441518051028e4dbc12f8b8b11fe2f1212fd223073a1ccc443888911161e2c1f1875d04d630a46428c950e02097c8f3426b82620de447f85c11842309461785ed0a6e46b460d818901b60274938418392121b420a3c02501760e3491540bb828e02ec0288bdf0306303c47f8c58830700940778012828f060c05d8b97028e2f7c6078379004a190c150839900a20cbc36d8c4d0aa6199c39b88870f9602e4135940e857b365c0be8eb0828f014405d8bdf03062e5c0988c5f181e0cbc012838d068e1d2474c86db0cba050c7cd8f990a86051a0c3c9930a45060e01281870c8601449f580bb172e2f7c6218c4d06f204c429b839d0aa6199c0c181890162092462c81b50db203ec39b8c53110e150c3e593e51329060e3338553073a1e248108182830f4fac3a480bb18be2e5c621839d0cba313433a91ad1f32036c15e831103ca079c3c240bb8336014601280bb0c86061c0659345017600940c388d90c8639bc02880cb242e0e348e5821b06c2044c0da86ad25b22b9c5859411158a154c16585c315ad0b2e1b786db059641fc91940bb8176061c012837d8c92032c124879f03fa046205dc02524720232012c025079a4b6424680bb03362d4205dc48d004a02ec1c583cd0fb61ab432093ad0a8a4b6424f8c5318b20df409985330aa249d4302881708861e4c8ca846e893f066c246c025079a4b64573839701760e2c1e680250fb61ab432093ad162614cc58c855109b6121c9008457110e110c409849f28a10f3601293df079a12345a845038aa2273a1e6c025079a02ec39d922e879b12346218187079a02ec31e8c5306fa04cc28187930a1a31621e6c48d004a02ec0c38521076b303c36d839b26aa1b9c62c855109ca4fcc0a591590b820f3414f88890bce1b1c9d683b507c6424434682c52696134c0e783f50bc9148624680bb0e160e2c9808c4318b231342908b9701de272a290c55101760094128839d01f6314c9d68631047a4c2408a448d8336061a164c377042612320c1c7370db23162083c397116d02ee01293df020e02ec5a84107820e17c45ef41078a422b9c0988183068e303c36d839b05420cbc3738c591ea2041c16487d08a43060c0cd93550a421e8c0a4862085930ddc3e582c906a919869b78f8e8307009447281828be3066c56241838306140607784550f4636c40aa821f0052025c08b4183a7d6009422a83a72446060c5a88bdf15ce2e5c6268c5906ee0e7409886670db2139439b888711121e2c40990911202314c2a18503188619042c781550326146490b932b016230ec0c483f70a01163e214858e8afb0e9c22a85f1031d140e05683018a6e06220c1c37303362a6c5588b1905021f9a088c69d08d900960c18111004a4d4462f41838222300c58f802518be0e1c9158c2f11fe32a2088c11126a204442be8387223a0cac0778ce70f46151c0a481830dce512c27e85db26de140c1cd8733111e1f3418082a117ea2ffc3fa8be88c434f9c56b41838afa1e8c077818308aa17c60aa8429022915f6088857d15362cec11a82a5168e0a8419787d316dd15f62be8675046a17c45bf8bd5050a1b6c3738f6e8be317c429045f78192238a2f8c2350dce4dbc9118f6f0e5e0a144448bc517160f8c083452195622b5c1fc8b0a85470cbc15143f984260fe20c1c18301de1e8c29085dda61a26ba290c18301de04441c3870b0a4115f615281108a43272c4e24183822220041c3922b03062cec5a388ff16dd060e08883872456060c5dc8b8b175e14dc05e88390c4e45fc91f4183830640dc443888b133a21845f7897f17e9060e5ea8c21184a0ddc05e862703050d2e2709162822300945738111181e0e6c1a58bdf0bba339c3d1854718b2052462686e10cb61cdc444909120924dfc62942e1a6aa1d241fe8f9905c23b021a5c0250222303c573832f05420d2a0c1c5530f6104460128ae718b2313432d81110716060c673850f0e92148436c84e50c7a051c9af418382220094626865b0cea1482088c025189a196c62c845515ce2f7c2be8c430262177407787a302920554214833909ca1f544448787030601fc08845dd804a313433a8b9716a20a1432d87491ee115f65a88bdf06ee31345738627088a02b409885370f1d0f366298ae718b20f34243890e8a433164573874909ca18f427c8ffe88e3154c3d543f98aa627d21a5cc4d18b2196c3e942bb89ca14ba152c38724550a8e19c8bd4846b19749fb40df86961d8a069c4e511990096012819b163d009601280bb83362a6a012c19b051e00943d1814919ce151c1d5837316322c2c1cb902d1112223c8488761076608d42be4025804a0dcc1478ab115ae14843f188aa804b0eac0468545051e0dcc55883a708aa0e5410992230cba19d45858b1901a64874012829f110e2224445888f01b6037c84887bb0ec206540c78265076614640a48155039e0cac2148321215202ec11ac7490c7a49a458940bba12e239c1478ac5054a0a8c4768235057602ec30c861d0c4211c41fc869d1e0d16c627088a88b1f11b423783e9089a00a22bec337158914d60cd808c87f720341fd40b98f960d5410880b88a5f1b648c293588a0b03bc08b4503984a306c3fa8c28891b199c47942ffa35a313212fc6db13ea0a8412f82fe8913) (ReplayFast.packedGroup 6 0x472c08a8119242e4b944d8918b1e4a12e425583650ac208040f38825085a055436c86c31f1d02a60d18aea804f02a401381cb0aae075c3d180ef07421d043f491e922e6255c2ee41d78f4603bc1d083c50bba1e8c1d085570fd203bc1e2838719ce146c4e588f88397009c0548ce70a8e067429681cb0441009e24680a903ae009c296819d070e0e3c2f886f716121ca406d9205029208dc9158ad4871f06745598aaf06fb2aac51d871a83af06740eb8220860f068c547422183462b920f1c3470d861b649d941d78a9214b40e5c1e30cf902a61be80a912d21e8c077854c81530df4673851b0f4603bc1d48559039603b41c78115135e02a411041cb8f460524673854701de0ea40ce82190396075c13a8657039e01dc4c48155102e06740d186a715961b841508306902f068c55c4559875203bc3d183c50a9b14042ee43c58432004c1e244c183462a92035c0eb240a01ac08b437d89824f7c24680278a5a06741be80270a9a2c2445f8b1c8a9b137c1ce819d06fa156441890211306218c3994027833a2ad40138aae898314b40ce81a315be1a9c2a68aa515c2199c4c191a9110e222c3ae84c090034cfc44347838dc21e0a2c7c5410b1d0d2e2a7834a827b14c409e47e38aa2243a3edc67b13b91f4e29993768fa31544934409389ae024a3e6c48d16fd1ee615c848c885b4174216471f8e161c7a201c38d0805172e2a985ca89df196c27746738ce6000a3dac65706b6493a3d8c7b11c0e08bc6fe47b19e2e33cc7b347af822e119c08c46298c5226da13ec1df04f91e4e7ef8fa908a638723c7c0bd14310cb6150832d27a51e1e26f89d28f0b3e141168f48846f0cc415082368983152426047818c4e48fa3a8c6c526b11c6e26f82e08d8b1c6c44342618cba0982278c97b0cce196c51643c9a48621d2170c65b13450a6e32d9043284a21d2076c52d0f025104076819d06fa1e040d186a715be2b8454784df017a111436c85590ea20a6c4198aeb15c61df48d593ac83c706741be88311066408440481a30d4e2ba456f89c315c103b615c848d0f02155c07782e10afa1b9c0f186c5095e03b427e88250f0e400a170c2b9091a03bc1e485570f0215343a486c505c2068c3c2855909e2137c57246c58dce1b143c3c1a30a191e1641888332042408c3c28787033a127a3c3cc5d10ce316a3c2c9b316a51e0e45991588f030ae471d848c8edf1b6c14d4769916244a23b1c3330e091d4e155916e8e9b129418247358a224842392c27904ea17442c641c5838a4d3a0e5c3a90432072c1c489bf03ad1b162ab84f905ae400a1e4c6c50e4903b6076827f079223220f1c0ef03c61d12392c34127b517d62fa85fb02f11b160ef8db102ae0d040aa821f0d8a00a2293d2dd0a4d1b160e293b70a4d11ce8c8897283c70e2c32087db0d8a1afc189847304f21a542eb81e287a303bc1d482190712075c065931907a11c4e2fe843e8def067457f46f18cf2174434d46a7833a2b92338c0cb268919861478a8887870e2c1e1448d891a068c33893510cc119c60ce8aa08cc306745524643967a2fc49208c068c63153429686308c4323640fe920e891b123431085490a5a067455f863189be260a310c19d1585181621488e28be3152429684df114e4d622b9c0b7016a2cca200c4010ae5170e9ca94928a9706744d345218cce25e2286c6d91171140e214811889d30cd491244c1888a1302246c48d034613a2260d291098211e2274c19d0a9614b49a891a9111a1ebc33e8ae4899f04ec2b0449fa2b22b2a246c1a3033a4d44570442381961914a2e88d887cf06fc46c43cd87560cec4f243b58db222d21ccc0eb0ac210a43a9437d8a92225a1b7c15510810bfe01f8e0885c30e2c36393c50c790b563a293b285974af436842af95ae1b8458c42a38d6e1c14434886b1032408c267414d829a3a0210ec619266907a61d385c283c311b486883e709d106b60498dd08177371c0b78e90812725344f6407d9ba6511c20a8dca80a302640498028804b009403e837d00fa009432480cb268a009403e88d5043608741b0836501961924124838d20ba1514971811300a21d249f58e6f242e11bc9fc851d01764ca40d68423096617cc0f3842d25b60d9c1a3866081774a2479286790bfa21c203ec025071a1c2c05d807d0432008c07783a926320f4413a904103c206c203ec0bb004a01f40f4856684d7140c12fc8212739079e0948561032d051e063930680fb009405d814705aa02ec0a3863d004a014403e935504be09ac0f3835f06c2415406382a30d5a066c62f8c530db6473481b42a3804a02ec028839d0c7a06fc1c683fd05da143c875819101b6066c62182ff18bd079e0288025017618f4135839d071a19d40cd8c4318be314c6268235026646b417080db21c501f60df838d0e160aac1d3930106824cf48f781e303ce01f48ed8206828f009405d8051028e1d240cd83b484d7066c5cb425f8336303a0a3c1470e9107a61c681bf068a234446b80c704be0ab40f4425f868a47cc1b0901a83d305049d686c711a247bc0d882af012222ec0f49218828f190c3b9821d06c251843219345037e0d040638945264a43ac0f181e7139102ee01280bb028e4f0c10c802301de249c3d1907500264f2a0a3c0bb27be051c028825f17de2dfc5ea8c03073a1b6c32e9037066a))) (q (q (ReplayFast.packedGroup 6 0x774603848d10462f820eec38118021bdc2468be12932052422b81dd17f9115e60086d908ae22ec60087111036424481188890c860e14915915917ad22ee60086d91176424422b48bb8dee526445d815525ea01c4563887b23c218642c78199147d22ee37b85550d9a2faca4c814918022f5c36e8bf706960abe848888922b1008e01182ae846b008c11a402580460092046c023011902b601180ac82a3008c0a848b98046501245bc02316c122d601193549167008c54d48b18046293a457c023145522ae0118b2c9153008c55848a780462f32450c0231505227e0118cac912f008c645488d8046297a441c02317a922060118c1a90ef008c6074871804630c2433c02314f1218e0118b1290bf008c629485d80463292426c023192921060118c729067008c62c4831804632a2412c0231955069e01181a6903f008c5734817804631823fcc02318851ee60118c3a8f6b008c62f47878046252a3b7c02316751d460118bee8e5f008c51e472980462b1238dc02317f51c3e0118bfe8e1b008c5ef46f78046300a365c02318091b1601188e68d4f008c58c467d80462b5a31bc023163d18c60118b208c43008c57a45f1804628822eec02316ed16760118b508ab3008c64d4557804630922a6c02314e5152e0118a0e8a93008c542454780462f1229ac023179514b60118b968a57008c64445258046328a290c023185d146e0118b0a8a2f008c5fa450f804631da26fc02318cd13360118a648983008c5f444b980462e8a255c02316b112360cd8ac688af008c6018c010aaa5264366814917ee0d2c5f5442d8cb60fdc27082e481e303c41b343d3887e0cf421e437d94820df21c7ce9b1d46104474f437d927a3b1219ec4f5208d0c4e053810d27e90b86011853484d309a462e42a987ee3ef2134c02318c2443c5cd82e109ae09a461f85510db24d64444888b18a242443ae82a8860f3edc6ce8ede85cb153c39b8889111642443ae81e709990b8662e8269187e31441fb84e10db23edc8da8fda84d32bac0118c5118c2155488786cd1736315c299813318ba199c2a8839d08ae09a4172826b0886311c1ea8c13213a03241a74269804611442a88c610aaa443c5cd808d073a199c1358c13074e064c0a486d9230e48f20bcc70d0e1e05e20f8c21928024be40e1831303e209da117c907045a08bc6fc4267a21e2ea211bc92d207908860d88118835b008c49c8024812706b4049946313d9072e14482688347136c88c813c83434d9c38b419d919e0f72076c02313bd0346011936e815318943118b4a810f19743338c9c804f3134011c1a3033a021c06880270342072c07680a901de2b0c2be859d0045072e068819d044106860ce848d0342021c1c78aae8343067405480d1810e099c0ce81a10a5a137c06883d314010346068944103420e8c0438f0d0a9640f421688750656408488e87b50fa903460ce81a113fa1234043875104cd021e0e58027010e03440ce82e125b22c72043c1cb004e06741be80870f46052419e8237060e008a1bec1cb033a02a4170837d24560e1c58e437d86fa06740548ad5033a02a42469227110e2abc4ce8a9886fb0e8c01385570ace0df43a042e1833a072c110c0a90441072e0ce89a528820e8c850819d0342284429682cf109a1b641708a0881db009c0e580ec885b1c44332884d0a490f1629083c4810f021c3dc433d81522b0a062cced0189008e0118ad483d7032c84640c5874a08641c2908d06d6033406282b1067a07ac01443d1a0b60f7a1e2cb990cb62e421c7c6c523522c221bec3870196192408c83b903fa51fa0a2c12302890a364f88a11051a2a721bdc0b716950d961ac9474858b1af416242c993d204c44c6418fa172367403a818e83cf142c23c41e38c9239ba054c0d1004612340438ac70a5a1e1c55f4087804e0f44076402381521c442ab80d10e82078c15c80270346079c16480ef19ce1e8c8b9851705960d6c011907320ea1b2ca258086859302a429580d10592075c1be42c983ae2aca054c0a90a5a079c26f80d10db20b2459182e1161d0b2606880270db20a9416482e115a208dc47781490d5a1e8c0898aab11ee2a52164cb0d15b208dc47781490d5a1e8c0898ab305922a72183c0ef0af9079e29680d10ff2137c36c82e115c102a60688027075602a41d587f90aae1d2431b92e3051e0c1a068c19d01a1072e065887681a3009c06881cb25b214b4035848d12d2339c07787a301da2a2c2878519022a15f4484815915922afc1bf942901622adc08d800322b21dbc443878b2046062409c82f88397009c24680ef022a205c06580ec81a3072c0f380d1004e0ae416b852d19ce03bc3d1850f0a3204542be8149121250a405886d900060dec2a484df24c60a8c43f82c1249503460f3926310ea40849ac926310f61d6c43a90210d6e137c15c8549155628ec92a872f01a21c0c1958657154e179c34a89b1013a506a16bc0cb0c8a18843cf41e78396009c96c81e7156a03bc3d1857d029208dc56d41e7804e4b643188b0e83c70ae42ab865505ae13e435b90008397072c05482b9004e155c3a281d7098203bc2be81e283af0e749e741cb8572009c320854503960c1c2f884c101de339c08b81150a3215f401f94290dce1b64361834700063fb41168f50839719041c680cb11b24fe431081131cde) (ReplayFast.packedGroup 6 0x99c61a8553235a1eac61983e516910aa614d85550322036c0c9839106c2060c133867b05120aa461a91ad18660f963f088d50e850f268d68c3285ef0b4c24c855e857b0fbc14dc67b057a12e414d84ab0c42131c0cd87b88537009428788410536137a173c3c920850af6012850f0cf60af426f91a9110e408c82189a909550af63dc8289004a19ec3a3865d04a24fea154c289050a2d220c1d10f0cf619d40c185ed026a0e8c80d92f501ce036c411949904ce155415e810d013a025c96e85bb05521584248853b024a00bc25188fb044a0e1499e83b9080a07f4124845b000622147d642bda21e19ec33a8183026a0e8c80d882304ce1b9c15e86550cba3fc43778ff28553195433a85bb0b120aa215ed49925ea03ac09a8159024a060c2f683a32036039c06d882304ce155429d88d7005e128c47d8385241e24a2154c47b1d79060e887867b0cea099c1ce865d026a0e8c80d92f501b6208c37382e703060aa425187311ede2224445828507c61d7423587a50aa62d144de8b388307443c33a83a320364bd407380eb2932159c1c283b903060c2c99e82bd021a080c71581851d690af61958183005e443c33a8555241e023420285c111f614ec2ae88a305790b9e09a86e7221e19ec33a82670cba0e8c80d92f501ce03ac06d88232932235c04e8119028619544848159056a04941738385241e4cf404685f51bbe05bc75a42e78dce19742aa80d70a7a0aa46bf900511f6112c2fa42a9873a1b6436d87b707ca136461641358746406c97a80e701b6208ca4c8267221e19ec0aa864b068648ac04b83850cea0aa446b82f70232050c0468651009202ec10782e70bce19741ce83fb067204d42e08c8e855348ac1c292f50746406c06d882304ce0aa42f684a2855348ac1c283a320364bd406d882304ce0aa4251c39d094646a444587bb11c22d5c5ad93cf1661128e6358c65279e2f92154c26710460e8c80d922b070a0d0c32e818f221e19ec33a836d25ea039c32580972932055407580db073a0aa423582851b7a3d343d5817b062d11ae5b38b6b279e2cd2154c39d055246a48d688871116408c3dd886111c21a145af865316e6464c5b643e58db2160a09ac65101760b9c19c81351d250bde97a80e700a203ac411853d0fc20e6421483e5118a11ac358844b05ee10f21fdc39d235a46a4443888b20461eec4708b5d231e2d8a18cd1bf0607012c08c4267885a0c6446b910f0cf619d4411949904ce457426b83fb06062f245d087010ad217b47868fe116fa41e435b8ff086071b644729065174e221c29c9023208640f4593830316f10fee5de8bb7173e14e42f683fb208640f4594830316f50fee36c870284cf10b418c88d710464bd406d9499221e02341fd84a304ce2edc5cf86d923c613942f6870390ea21ec810875b22b21c0c5c286b712e9128e33d84a3175a1c048f184450aa6482a251c67b0a9e23945ce85bb0c460e0480e87d487f72ef45d38bc90db20fec5d9431991da443c21692f501b61f8c25188d10632196c2a98bad130a463a468d10f11cd128e47684a3085a1f8ca4c8149221e04cc46848eda21e0c645df44a3a21e128c473c319176d23462418aae8947196c3f1853122ba135c21692f501b6463c35a887510f6202440a84a30a16141c23f47e3885a208c8878bc906330c6421688232932052488785f1063210b44689498863310b4411855125ea036ca4c910f176a2f0c1c0865b0fc60e6c5c381550632261c5d54319a21e208c5e192f522ba13ec1cc83190fa91f8e887842d10462f0c5da92f501b640b48d688871756408c8ae904323c213ec5958619019611b42198118885b443c3f1842d155a066c5c9442d91ce235c887839703362abc555842d154d0fee32d83fb20c9239e88788d7171e2e5433d8675078a2e44154842d0722063a472c67b0cb619d46ce82a891af155436647e38fc6235c887819b155d235e46b87e3221e236e0cd8aaa91af1f8c2aa88d711a2064a46bc19b074e443c33d86750cb629740c647e38fc615541d38193221e2e545c888d18292233e36c87d11042419206fc33501bd1f8e8878b81154a13b45ca84870fc515a637385691fe517c62418bbc89d3177401285f08547154436c84e50545037e36d839b0d6a13a487380df10d1232641087d0885b1b64216475386821d4a1e5c4e50795231e30b81790a4523162ba939a82bf3b847c1815f1d45230e742816f1b7504160828e1e911b22a428d9285116521fe26d88629023152c45888ff0e5d0eb66f3817b1f2d02ee05d817b02e23652056c8b5015a207c19b8729063a009431883ad0a72115435380250c6202349008933110e218c811836f2832194e30c858e815b0cec056872b111902b645a80250e8a0cac19d83390e1a0aac909802504d205940b8817f004e488c4198653102221d409e885f06de0be48f086ad0c3247bc056858f0ff1194e36c80252042206483286530f6902b62ce8539070202b4920887f02e2492a329d23d0696134c42f87b907ea02742fe860b25be4bec34d843d07c2194a2dfc5ad0b661a6a0e4c38906d616fc0e480c711770d649b147d9819611b4792947e8def032c322846c8c872bdc39c86208c2b1c2ca3693ad0fb11236385838b26020e9c2aa853f0556161c2bf860f0c2a1b8ca3693ad0fb20d0419141dd8dee)) (q (ReplayFast.packedGroup 6 0xba416786d9079616c42e086ad099a179c1ed8343067e0484026809b041d048609f86d1056242ec19182110c1e4b041aa8121057e08ec77f433f9d261f1c74b42e98282219c10688b11e1a1cbc13d832f243a221c811903d0a92150c1c388890eb60ff4356829f87960b3a0a0c20d11620cbc13d8141110e21ac90e88af053e3c34397429f89da0ce435c86d30e09050609985331026408c8c7854902821cbc4e382ce828314cc24881410d5a412c1674141867e0aac1c3870b074626e49dc90eb028226d425885e10dc6161c0ef91ef02410836167832f07361b6c39988890eb60f8c17886e707361b6c178854b10220cd4478934b10aa052c1c185c1053e073c35685e7068a083476b92dd05d10d662dd81dc864314e422d42bb84f60aec1908359011a4b640cf881e86430c841acc2bb0c610c86012854b05770aec190802506390cbe2a9854c86430a1415dc27b05761cec4389351098e1b2a15dd1fd10e248bc36583a309b2159c2a485dd0aca15641e0835b07f2229c07786ba84f709ec8b3823484f70aec290863706420cbc150827b026247ea190c637064207748b38235004a0af215dc2bb06b20e7c3f44535867207721d2c367120600a215dc2bb06b318dc190c19b0f690aee31b833f03ba0cac0cc82350bb209ec29a86b7057620c2103c20706b248aa103c1df06860e9419084931e1a0f04915835b070e081c13b474790ee23fc4194731874e4c040c9815511e91c9604b90a48e373fb4381cff30cfe3d8a374c20f243e0812181c09706051aee13a81f7022d194e0b18d948c03050c02990f08beb15e4a5245d98b1a407c1d083430772200c2db45bb8d6e1ae465345b786b62014927459d8ede49043a8458da7b20d0c0ef8025203e3c341d083b909260d6c92782078bb21634103891f236607322c6c68f0e81162629f8024845f08bc77945858b9218022c1c19b144d0dee05a837a8ad33d240b88e828abf04c40ee452da6c22242295c5f312d5149e750816f1b9d14967e08fe508223ec228fc20303f63c8a289cf791efa104c6e14511872e0e74296450589821adc28744df82661c6a26cc1990c6100b60cc867c8047008c01644c791fe209212ac3a304a9008e077944b004512e628f91e089573b546e1816b1f0101f603e94470842105c7dc44a38a2237ba24cd18b022512260cd850c867b0cf40b0446b8aea102a22dc62321c2478a165c2cb19410fee2db868887df158441443e58a2620ea1e4c5131059037e27680de85470a8c170935118890a8e1708c450a561d540ee82e1188a023429583c90e7a323419c82a3190d0f260ee82e1188a023429585550262208c64683bf046a443c2b18c7f0cea2ec429d86671906050c35d86551d790efe0cc808c87672264824434d91924802165c2cb069a066c58a434d8336155488783ab011a2acc8ae839509f61b649008889212202743e8920f02922a740f6819104262c3406d88e8859700942928933113d0a6e410890484f7009444f42359142284411a8a87104643ea11aca1121f608d40ee86b714220ce4167827189ca495211acf0d14a20b3c50888a1066a0bc41c183810a72526497a807103424fcc0ac86ad053e047c1a282e883970e0429c86b70341063619c82a2814706c44b1407986ce4fc4014402380460e8c012867b005a03bc03c87410fd20efc0fb91de80f31414016c67b004a1d0433d802c8047009433d8747004600b611a86751fe9008e33d80250e8e09441d480ef039641cc83a8023043209d442191911eca00b433d8747050a3fbc17086230ff100b6112817501ee1144065947f03e607d414d8e5f1f9638b46f08061014600b413880be804701e4012867b0e8e072c0c68025050a19ec839908501de1d1c3d182cb0afa19ec428827b0c4a3db47f68ebb051e008c098870c839700941a6867b039509ee2ce819b116501e633d8079046a09ec1a6418d8cf606321a6c65b069909ee1d4802504f501e6012867b00f20af61d1827b8e820ef203cc0250cf61d1c03c8675057a09ea142c817033618c213dcf7104f60a1215ec67b0cea00943a38f71037e0af21a6c02705eb066c28d42bd8cf600943a3867504f60a1415e8817004e14b429c83812352154ca1988870ff2408c8fa947e857b0a240cd88a8850b22ac244859c84f70a14147852c80f301e40778279075209ec3d1811703e6077c0fb852684e309c43ba429b8d063f3434184191bc901e633d81750a0a1e8c03c907520e603bc1d48025005e1d1c04b84fd05360af413a8db103ee1ba445a80d11f350af61ad858d078e176406882a99fa2400c20a900a853707ec39241cb8e8e3fd20c6c8b70ca23fba0bac29b04ce06340ba819b072a072c5664175831a0a6c0c187ff05360e9c3cd80db04ce154c0ba82bd03362a420c6c2a90536060c133839d031a0e9c0aa879b186a036c1e4829b074e1e6c2b084550c09063614d826703061974887867b181219d461c86e103190aa61f282a9053615540c880db03260e9c1c8826707de46b49e08553111e40c43b0834d07660bd41998c1485eb0a6c133855503260e441d383e507de0aa40c883610cf6161487481830fc20bd43a143ef8396305a17ac0db2782154c46e888f02ea40c43b0834d07663b4c46a82f516850f96154829b0aaa064406d819307220d8433d85850306) (q (ReplayFast.packedGroup 6 0xac60b78e82853f122c25f427f80da0cfc85e88c082db37440b68da484eb20741fd824e843f009415b41f18b1214fc15b419787ee01b2079c2b1114d031632280c481b304c40998b36812b03cc85c402d8db20b3a013c6e7012a03bc33d82bb027e009c036829f027e1c44332802d22b2221c81180d923ee11b204ac0950c82065c0f885550e8a03443738ffa83e3025432280ef0752063c0c94197812a11943228641004e114448580ef0cf60ea406886e7032e07c401f82ff019e087c94782750d1607dc0f982d51f223dec0018cef1efd07c637380d101de083409f41978dce0344a38813f07e2213c13c82ff04190256013806d01de02541f8819701e601d46709470832f0d2c04a802700da1b54079c84f26fa102a04ac09501e61f74013806d012a03cc29e92eb0aaa19ec2fe869b0d2a03bc3af86e704a209cc0cb86c30db23fb47c88f270b2a15ac7bf41979056065a079c6e705aa03447c54095812a009c03685fd0d2a19b4335869b01e60d1c415842728aa15540cbc0ef0752063c0cb827305fe4c74104418fa61a242406740f38dce242c96c834512ce03440a188b9026e3b0a04ac02700da17f434d867b01de0ea499583e10a32113421c83e309ea025404d82bb00521c443a29383076e07c417f402781de0ea4206832301e6063c013853d25d60d1c31a843f21721b9c27d84af08ae09fc0f093611c12012c1f190130a55115e33685f3252910fe8ae8027881a176c3738026869703bc18e40278cf60aec388818f01de0d2c09f80270cc90d2e1a287110cca034422b843e831f063c07783a905aa155429e92eb0326158c0a483f903320fe44f2834b033e2b2a1a5d12d0db62224848834b0ebd0b56077813f015a4eac0168331066a1ca20c7c0ef031e0c8c079840d013e4d84022846d05aa34ec3488f8c85ab42f4239418f864603cc206867b08b20b5428990bd031d0b5615d87110962124c16a44598aaa14f422c8562896303bc09f938521ed116619180f3081a19ec077818f217a144c22c813f057643dc388874509264e1222cc73901de199437386d91f15063e20683a9031e116223dc711057511666e193371ef9009e06886e70e8a3f441fb819f004d0b5606882d4887f155c0e5851686471034077843f25ea04fc96c86650bb60344373832308af103427e87f4887f03bc1d4843f0f3604fa21fc3a90f361caa1fcc931126d01f621f807d00d90cb6182881c855316fc81540efa21e0aa42c680ef0dce034408b809d00da13f493c8fda85530aa4280910f0f4605241fc8729103e19f419686a687f3066c3a3870c855303bc08b87a3221e009404e850100da36741fc9455040613f406886e705510fe63a288b501a24eca1f1c43d122601b215bc711027e0adc15d867b26a203b2191c1990a350ade786831c854f134c28384d083a7154436c84e524a105d6279806c828f121c22c40ff894a2522036c2b700da0adc07f8c39028e0c8c1cd80f712da1ee40ba910f07c62e3c49c8c3f070214e456e86e7221a052c90093d3034217043c18887054e1ab435985e703a6408c2f791e1108a211c3a587c30c3e0a7488b414781ee03fc15b87b90aaa443c1f183a708aa06540c99089219230e4073814902aa192c15b80ff187e480424193cf110e30dc5ec902323c218640a3858f16920bec61942b7856e18840cc84cd004a143c42092db26a21304282833924a90ade1d194991046052415b817507f21cfc23d8af718f2120c0c68c6f2036115a1fcc5550ac61fec16942b790460adc0cc8a6729320524332935107f10ade41183a315f20adc43a903d20362aea15bcaef2042208c046890b15ee0adc332447b8cca05d463a445b8e2a1adc43640ff8336116c2aa83ab00da02340ba92210fc2190c57c84fb01fe2bca1b7c3ab01d903fe1cb9201110e408c388819b23c24f3c0468619157640fc07f832306de11542c743f9940a063451940ffa07e0e5c22d910f07f2066c57c8539279e03fc5d0445b833618821fcc19b15760dcc8878333011a2be4553853915de44b4443888f20461d8438c87950c3219c454843e3987a05d452a43cb8ae64aea19fcd911d36107c75140b7816e02d45ae432f91a6023209bc32f0e5204dc431432f8262137a191c3231812066c566432391020c8c4118c1e86472204191873f065e30541d192eb0ace0ef429d8b4323b211ec2bd4323864605d460e432f864622040c1890b18390c8e522819915990ba6011831c857f0fc40fc8311039e052419582bf03ee10fc174832303f207dc21f82bf062201dc0ba82d3228e145419792f507460edc0ac830b206a502a197c5550cf60bda191c1f903ee10fc15f8311039e05241958c190dce0ba41918fda85d30ba4420432383f207dc21f82bf0622073c0a4832b064631d457984ed18da14ec0cd92eb18710c8e272878315990ba63c18880857f07e40fb807c85631adc81e887b0eb622a41e58546853f0344106cddb02163d8a0a0c883117e155a09fc31d02434d4439781210a72421c35b887b0eb60a7c2a54121827e04849248548827f4d443978121074642842a48539210e1adc43d877f068622c43de854a8243152c09088af041a081c4584121841a22c40a088671e1a1cbc19c813106f20cbc13d83a304a20e7432e921d110e2224811875b207a152438583870a86) (ReplayFast.packedGroup 6 0x99410f8729070e1fa49f4832b112619f2089c1e3004604fc44681e3004604fc45480dd05161b142a7808d08a20894132871102261ab431f85c704c20e7469384ef0db222241a982170a1617ac2f486a10ed618ba132c7410243023409081e2849b233c505412183061f84090420b882e065c6ce8149060e13f40f1882325ea036c32d8fbd06962014403880b1eae3f047dc902314521a0c8f041218fbe04820f1c20b046a43fc13d824d15b22c6c2aa88231646078c58a86cd082e1b64a4c814925ea2c3431d8197054e206c81182f91f820c542fa907b1efa1bf47dc424d85e209ec1058823164614e41c083a30aaa4da4a4c92f5046a023458d8909261a05640f181a1088e049c58a86ad0d9a00bca49940721ed082e13d8555041609ec046922109ae09940ee8f0d15b21b6c1438b150d9a093458d8889212209eca4c814909122c32143c20b04f6023413281dd1e1a2b6436d83832442135c1848b230d6a494c195914e84cb09ec1058309164640f443a9021049b09ec8878b1b26b22aca105c08d049a2a74065820a849b2ba40778ab304f615541b9824d072e084c58691a90cce11c4443888b111e036c1aa87bb0ec206541329109074e0bcc56c420b81de2acc13d808d0fc2093408a80db161a11c4105424d84f602343f080ef156610fc0f6420b887e2a720f1c24d04f5077e0f681e3154903f63ed8235050e2ba2078c2ef01e1026e15580fd03be0f1c9dc809b23b6082a266c49319da0c2c09e44c7833204fa146c58710b24c620dcc1b9051a280c1488a8e8207040c6c444c19f623f042078dda89631aa437140f381e61f32257cdb900da3d52255c72307fd12a6006902a89330c6c246c63b022d12260cb82a6890304cc0d1447d83362d4a238c66708e111ee7dd84031f5511ce01182ba8347068c8c9445980fa12cc1f14457a5b6105c3534441804a0a140cd84550a7222a428d808d235220042c7443f80261d0a21cc555027d10b632d82e4869348041a48716881b0c8c11a4089881a0222213c40d0f891086206910487ff10341ff441d881a36d2036c41d00d9107e20f806c8837106c0364081810201b220cc4e300d9105e270806c882b10640364413882e01b2208c41500d9103e209806c881710440364403881e01b21d2c42100d903ee1ce80fa803b136c00e4369874e0e920c3c369030d0ff6246821e80f30e9c03c434d872e0d321fdc0c711c50bfe08682fe80bf017c2c24135826a008a1fbc42d00450f66901802487af09a453141838306008a133c267004507c60f8946c81f7153c07d409386364b34049438da85608221a5c4810a1211f2094c12909550cfe275806c84eb1d7c46592610cc904461128111045d091e3a487450cf611ea0f7c22d0b42095c14c87c10f7e07bc33b8570827b08641c283a106d5020e041806c803b007409e86b50a620d2440a91f884831e94036421ba6360d1a0f1c1ed0cc106e61468ae883630904327417388ce05ca014c097012200a20b6c7ef26ad05ae0b9808c821f066c5cc40c18cea0f142868ffc815f178c20280af021d004e0128589228e03bc0f181b900260e34012816d0182025c04e8275012247542c4867502d615542b1871d07ae0a7c0d88561022905ae01281e302da02340b580c1071a1a24123820122d605c40c041b98182024404b816d0b1200943858253091615540c34013871a00940b680c1012e027413a831b00da0cfc04682030026086c325834a802703040fb809d012207f401291d50406078c18d833f02da16241c6870b048e091431c85e3062606c424585230ab618f41ec8347002606e49d4433f804a078c06091d5221e1cf43bd833f24be19d416983e50d7a080c1b0839f09ea100c373831b03ee17920f1c0250b12078c8a3434b8dce122429243238bda01b20b5c32302d6078e060809d09f505ae0b680c1004a16241c6816b107e078c1ed83fd10e60f5c100829f012e02440d8896e83c703040b6816b080e16244f7808d004a475407b82250d8e0c8c27a84b7040617fc0fd85d10abe14d473c8e931d025254745416d818200948f2849903c505ae01280c123aa16241c6870b011a05b41a583db0c8e0c8c27a855b00da0c6c1eb83f7227a122c0b580c119ae02440d843f7830e14a425f43d7804a156c38584a900a61c7c2f1838f815e04521a5c0250b121b1c2af9147030313d48c584b700da0c6c1c7416d804a03048ea8589071a0ff4169863d231612dc27a806d063605ae2af838e82d305ac4ac8ed8825305b40c0816881830c8c06081168247144c03640c18182078c01291d50b121c2c09184f50c760f8c4f785ff0afe04a4038855501ce062c08c840520a206c2094c58901820f8c4f78025024613d48ea85ff0afe078c38580eb0aaa039c0c98119080a0d7c0d88053240d048e06081e3004a16241c6870b1046155407380eb0232158c0d880c70c960d2c1fb835f031604a41ed82410e3e048c176834705c7023436183d6825316241c6871d048e16e409486a5037e1b3a094c51d080a04a41718f4287ef0094452812511390d2e1b0899320a10cfe012873d0781030619f83230b120e341ed83fd022600942ad8119018218b4252871e867f16241c683230966483c3168118864700942c491468127024c220806c85970b2c62a42d59bae05bc75342b79b72))))) (q (q (q (ReplayFast.packedGroup 6 0x9448668fbb1f3a51f43fe4307a13243041ef87fd1f550bf62c98dc907a2070a042c1f9047e080c02b85a90b5a16bc1358003034a17e42fd808505fa375433781c285fb015c04182e705fa0e64207822d255e201c7de42fd82c63b62173cf2b081e3cb216cc579253241bc0f6c2e71f59070e6e48dcb1b6609dc86680cf84a245b2042c5ad0b5211b42fd84ff109202ac11f85af040609ac00181a503f217e42c980cf01ee1f640a182b9068a06ec0f687990f4219dc8c080851b9643346d940cf808e06942d485f9019e050c1a282d9038603f211fc5fb259906960fc82030b5e16b42d485ab0bf217ec2c980031eaa3d842578f591e3a36e4159808f1d9e058c0478ecf1eba3d540d481e3236a3d8c34f85cd047e069430e840081eb12740ae80f4850f367c0ad8d8c850737640368fd88207020c0818db881f3028c0fc82030b5e17e42fd800301f2089496987990cee0a0c966880704ed0a0e6dc840f259a3d5a13bc2771b9636cc67b8dd684ef103c17392991e5903e622885a90b5615d4143845301f2496c34480d506ae0d6c8398e0504ee0a0a07cc45308a2212c07c80d507290ace6dc840f1ead03e636b90b7276a03e2143d2cd0731094e16a867f056d028e05181f9040616a42fc85fb0aea0a1c129820313d60e62129c5750af21b8c00984510b5a114c313861b04a6130471294732179094e2d585af0b5a0acc33f8253000617342ba859303524b4c3cc8677034a1d3c34f8ee700120a92129c57522ca41cc12942b3800606a496987991e3a164c2e6874f0d3e3d82143c0a303f216bc2d685a90b5617e42fd85750af2164c17e87430dc60a1c313861b0566000c7b98f751e4206a4969869f0b9a23aa159c0f70c460f5c2fc87430bf619fc14482b30db20c1a159c5e7100e0aca143c203259a0a1a1cccfbb081e37521cacd87081e386217ec1830145094e6db840f1e61028e10185ad0bf217ec1ca83a1072a028c1cc410f82ea1adc38440a38bf2078c1a081dd04f60cac2fd85750af203bc371810f08aa0e9c44e81550a6e0de409880a308fa02f40c487890f1640843f282fd0f2a1b641294399872a17e42fd82030b5a41dc1cc43a186861b9c1ccc3b509810e562fd857513d50dde1708b4a86d7157c1ac8eb886a33bac0b18ddc86971a6485f83e2866302749df430781de2f22179cf791b86107c7c142e7881e3ef2166c40f1db50ace8039011055717d483d42a59f7e37642078fae8523107c6ea428b8e3a435a143cde51f9a103c7da427d8b42169c7d5426b800645d401e8dc884d30b240a189251d2909961a082ea84c330441e28c5504d6316a129c675078a313c0cb8fce848309042aa9221074e11540c984fb02aa163a125d30d1212035a0d1cc7d18f6068c64042418aaa0e9c3cd819302aa0e6210ccde702c605bc7778ebf2776432a108cde302f6058c0b78f931dda3adc9dd81430682432a054c269015208445a94217842e05bc0ad8da8842f194c73542118c4a18a4151420b9f76002477142078baa27aa0f5d05708c204620b9c10d02e5075e012813e8397207c419848110bd055e0cb8419054d04de7c18f7908163df2090c0ed027d037609080dd004a131a090c13704f619f4431872906f20a8435c8331059a1f2481088390a35037606e867d024218c206ec27b033203720a8c655026e050c759413d88163f9a09acddd081e3f0a090c8630d6a14e439481372451044e43186b5011a0eac1ca80ad0eb20a0445980cb1362108a06ec023027d031604680c51216009a062c027016a5262013c1130cfa037431880c51166146c01382e703c5009e089867d018a22cc353851b0a9e009c45482130746406c4fa8728804f009c04641139e1a1ca406e86310a36419c8d482071151037606288b30a361a9c046821f0a8a009496c83870e5204fc0f18291111a1b6432d906520da221c44585e710c21a1c30c83db0d5a03741a1827c81bb1f2c1bb867d07360a848af924c818b146c353808d018a18c410f85451302192439481e30cb61f54443837901ba19f41cd82a101730cc405c40dd854a18c2062c51b0d4e031406e867d0bb222a41ce8f0d279e1ca206ec08d0702032c1c29159110e408c8f0861903d6092c45482110cce23cc9a28728818b0e8c80d86a7027e1c443948151018a072c33e40c5811a03140eb88a8819b199c06e939d101a090205ac0b50d4e044c28d40b583c602d40c188230cc902d609a80cd0292078c50483a30aaa208c9b480b5152a055c43a90210416124c185813d005e1b34090420ba6b22aaa0abc823161e0e1429c83a30aaa4da497a9087231e478455f8b070c321b34266802f031e4e5439840b590462c3c0f19043016a078c1488823161e21d443e90210f661fb41a89200826b060c0f14121961e120c58340cd83c6082c08980cd0cea063c0908135070a063c1cf865b011a14f42aa92f502aa055c99386cd272a094c15986171ac2148a090c0cd011a078c105811302421cf40c7839f0a7a060c2aa86cd264e4cc423784bb0df62314463418fa61a0e8c0c18555262103360f181130416052406681830aaa1b3412682170466063c3738e2502123d8a10bc3a127d216dc80f40cd84320e1408983a103c6196c04685550f9e124c266830b04760dac1228d61019a0d3c40282331ac9044e0a483a30226) (ReplayFast.packedGroup 6 0xdb483180ef004a3c34079845501ee209427485590d960ce49ac839d0426199c0988887111617043c587bb0bce07142be8897017a0c020e2c0db01ce09b40e7891f06d106f6174827b063a06b41428539070203bc090819b05ea110404688a92352007c008848b02aa221c0f488350f16408c28c812b031208748f04121838a06f413d80230241071612a81bd838a06f438880d2838b06f429c8f0d063a03bc089c31d0702072c0cd8113115106f60de84d901ee0c7496c83be837b04fc0d680ef10ba229c1ce8533037a3c3441286ff0d9506f60d6828483631ce40d883d8820f13d426b80c5020e06f40e2808d03b22b8c91a888f0ec203bc0db8aad15a60ccc3ca89b101962a5a0ecc08d01de06dc4889201110e2224447902321221d848c787d115d62ad456d8149066622743ca835706c2472c54f41c5811a03145888ae5163a1ad48c7887b036e1d6c56a82330ec506f60d68106836f0e9c22a857d113a039c0aa80510a05041e27a80c5119606dc04687390786041a0dbc1b7018a232c36c85510aaa06f4575918f10ea408440c87330fa2070e1c8934c837b0314465893306e106de06283af15c5041e04684f509ae041c39c81b18c820f9442484310d35041e062810715c62c5c11b8ac0820f0314243810715722bac1648468820f24cc0838ac882a346a428b40d3917213e40a880d310fe23320d2c015106d05a61f1890d00f905762da81b0829f14f40a74135821a11b4308411d88f63f5207ac0150bfd016602c906b2531033e018808881433eac7ef840b1f75017e33f810080bb257c7ac405588a608c41bb403b84ae245200ac03b0b5e16b42d485ab0bf217ec00180cf002a07ec8c88101054a075409182c3100e00dc33f81dd03e251ac80d8742806f07b46eb40158b5e000c01d85ad0b5216ac2fc85fb0aea00547c28fab1fd63cdc01e8f0f0f3219dc01b805d0dae394c839805e806f00ec2d480151f0a16ac7f585af000616b47d5803d1e1e1e6433b8f370bf23eec03390cd006e1db408e40158bf241cc00a85af000600ec2d685ab0bf615d42c980f500ba1b5c789826b00aa028402f8e491caa341471c40a19e463cec8da80a080bf017c6eb8f8723da46d47f940639e563eb402f8e4a80ab1e9c86081bb0f5a460402a8f891e463e1c7248ed50c06098c03191b51f1501561618dd900aa395a07ac5af000600ec2d685a90b5604d43d390c101ea3d5209ac03b006d040e1738db2806f3d2478e8f5700ce181c89082f120ee3d8a00ac5af000600ec2d685a90b5617e42fd85750b26081402e801501ee41cc01b822d026a1e6433b81031e4643347be410381ee08b409a879d10a61e6442b8677020643347ce8fbf1f7a0b0c02f867f04de452472681dd1c3211444a39396820703dc79d8f2d1e720b0c334867f1c7a07740e2949281431bcc79e40158b2616ac2d485ad007616bc001822d026a1e743e187990cee15d42fd820500ba17e400a907302ba00de12885c30b8900562c985ab0b5216b401d85af000608b409a879d0f861de43cc86770aea17ec102805d0bf2025c839815d0b8a0434236808d002a040c28f401587620a740b281710cfe405c7728ea71f5a00dc2298659014200520aec2990cfe3ef48668f38826b03d40db94891ef10476128916d1fd1040e12c8f86819f16b42fd80cf03f6464407c410185663d5207cc1351f65033e01d85f90bf6033a07ac03d25a61e147878f61045a3faa067c5af000616b42d585931f663cfca40803d03761e6433b85ab1ff216a47f785af000606a42ba8593100e3fd42e4860300be1d3c72d869f0dae3fec7e192a120ed028ea458d0e810700f41ef408180624a743fe403b834a07e410185af0b5a16a42fc85fb000609ac07a81d50ffa1e6433b81c30bf617e42d6820303f206942d780030206020407a85ab054a09ac2d481d50ffa1e6433b80cf0f42430c2078e9f0076114405180830119033e6e48f2b1f3a4a6486680cf1f5903d608180810b5e000c10185ad0b5617ec04780f51b923ebc74d8ed9023a05748bb813881eb040c04783f5010216bc00185a90b5617ec2ba816901f23fac10580f51d4903e6081808f02d202042d782030b5a09ac00181a50b5617ec2c987fd0f42430c08080a322ee0f7a051c0a301f204fa080c5750b26020c080808d08a20f7c36b8e37093a25820b4c103010216bc1018003034a16a42d58dd51bb236446d2822d058e127408e81bd0272028c07c84c6820716bc10185ad04d6000c0d281f90b5216ac2fc85fb0af2164c0428169050607646ea8dd10ffa12543d090c307be114405180f904f604fc33f8dd7011a096c08141d982d202140368f331faa1ff43cc867725323f5c12d8e4f08ea470c17885cd20de3f6a0b4c0851f4e3eac6e48f2b0ffa08b43cc87a10cee460494c8fad04b6392c8e190d30b9a0cfc7d8817702d102160428fa71b92104c7ce4085810a01b42078fb6810b372c2018dd0810308fc04285af0006069410185ad04d617ec2d481d50ffa1e6433b8081011907561cc8faa810306940fc82030b5a17e42fd81c30bf617e410185ad034a07e404082e7253207b48b6825103b207542e682f105b21302042c23f0b5e080c2d6826b000606940fc85a90bf217ec23682fd237a021217ec4510b26124417e82e7060e1e9c94c81ed22da)) (q (ReplayFast.packedGroup 6 0xc6c96686d901a50d3e31d821284370d642af8ea881270d3c04980f510b605040f640938436024c09c434f84361a441a7813885b306640d0428b893204e210dc1610b66198c49f836906c2086c0e183b712a6194210dc93f06c251140e9821b05b20a2a1b0c69106c10da6765893f02d50d9e0cc858286c30d3c03e43579d3e102c74d4355860620721a9c691025e03d20edc48f03b611841f6857525ae01f219ec1c520f504e619e8138863b0c747ac434f8dbe024a19fc33f1f3e168c7e4433f8b32165c7d140b3849202ca19ec33d1f52100c7dc433d8272104420d8f9c867304fc82c4321a4ee148a05bc0b70d720f2a18ecf5708063d52186c12f13d504e67d38fb708163f4a005c1390015053e0a7800a84830904005430987d6002a0dbc1b70015041e083800a836306c4005418f831e002a0b6c16d00150c1e424800a8303060400543018c02002a17ec82300150bde19e800a85eb0fbc00542e9905e002a173c3e500150b66251800a85af0f2400542d391ae002a163c2f700150af644e800a85770f4c00542b3a2ba002a150ca4d00150a76184800a8533237c00542859216002a141c34f001509ee325800a84e34884005426f886a002a136c6d50015098e3f0800a84c318cc005425f8fba002a12dc4f7001509563f9800a848f5264005423f8ef6002a11bd2f5001508c6975800a8453496c005421fa3aa002a10ec79b0015086e186800a842720a4005420b9006002a102d14b001507b68a3800a83d31b3400541dfa13a002a0ecc55b0015075e27a800a83a714ec00541d18e72002a0e5c5550015071639f800a83871cf400541bd85a6002a0a8c563001505162ae800a828314fc005413f8a7a002a076c0ed03c504be315801310b502be30680ae81f70c9c85f811681e74ebc89b80ce81db19ec0778675018a03cc08c80ed01f503ce04e832301e504b63a6921481e704b430c812f00160314046853d0cf6451c07780ed03be11b4a3f80f304025192097c00b011a19ec7ad87e10556069412082330e3504b60968f5d1eb603bc8e980fa825b031433d80ef04ce077c144801315c22bac32f84b88227394c7ef8fbb08ee06947f4410f9c863d5c7ad8477034a3d7a07dc9651ebd03ce21984ca81db19ec04680cb03bd034e7d88ddb083e3f92068c4151bb502f618183e28173002c05e88d718b6078c36c855101de2e641ce8c4f078a02e439b8c1111120e9c848889d0292055a060c6e7018102f60f18c5b0016313c07783c50cea31545cc84dd04c211541d3889d0f3605540738561017a065c85c84fb1f8902f662780510232032407d82a281731b840a58c4f078a097c0ab40ad8a46014c0a240959db23b6c2058ee080e700f44564027895a0822012c6f10d2d008e2b786110229002e01286e701a2002c123802309fa115c80140238172075c00580ad004a1b9c06882471f36034c09f802304f603bc2fe809d0d321a6c3058117069601cc33c83e104364a7a005c0250dce034405c813f004611cc07781d707560e8c80d802701e6043c0a080ed013a26c404a81170162036c0e280bd044a05bc098815b025e04b46df87870a2e1c3c3a88151053a27343c18445110e1efc1a981d10ee2002a076c025004e1b9c06884fd25b63f6a04ac0b9027e008c13d83a320360b5c03581d9004a03bc2fe809d081201ec1c6809481a702e409f802508e614e4011827b01de075c089935101a5037618194568173066439583a320361ca428d80b9004a19ec15d91310cf902e60cc81bd0572009406e808d0a820de433e851b0fbe09ec1cd8839110e03b445987410542023432480b881db066428d80250cfa09ec41c888b10c206f4150839b01da0de4443835520461f2c32d808d208634ac318861904520e1c49086ad249906f61b78199103e06f40e187110579070e0de821f09b106f60cc8728831b05946e1410f86720cd444140b38f620f3c1bb402d821e02cc11a813f0e7e068401686e7031a237c06a878f1c6906361678551027e1da446f8078821f02cc11a8a4d027d038619c810e81670684030838124b221d4810813f29320524167915914923c3451b818d011901861c0925910fa21843cb8875101240843118537088a196c2a9832120ca172c8d491e7241a1cb434284790166102c264806101c21fdc1ff41a1859e068451a808d027e0b8452b94990292208c0c68a6e83430b8452b813f1e1a291c1c1808d104629bc29c838125ea5264038814901be29a4167853b03420564356848b0276139c25e833d097d04e649a9498800f417c003813882530ce435b843903a6070c0c64079859e01e450d83a30252406c50b412993f604fc0948823144904a6094833904e104a609f86ad0d6e1dec5124079833627ea012c025027e01e4090c199018901e618e802581de01e428880250e8a0484011827b0252066c4194129815a00940cd92010b82205c44385e720460dd2090c079037a207a03cc0c5068601e205ec5390d26072c3c44079804609ec01281211e1a03bc07983a720c602f40e2857d01ce14e41dc836d08aa01e42fa81d903d20d9c0e68519066213f4094810d21a2186438c8875039740840e541d98022181203cc57d01ce11541b2807902aa18120e2c5390396221c81181c483970e7491191a90e661b6442641c5a10e167205ec3a70772) (q (ReplayFast.packedGroup 6 0x692018c0310ffa44e406741b18bfa1a5407d83e2814f05bc0bd8e8c80df0aec907869c80570754036809d023201bc053802b013a1d0c082cde502de3aea037c0a703ae01ba053c0a7013a045c05d8217068e0c442fe80210d2a42fc1f182bb01961a72053c1c527d900ae04e81d701ee08a4009811900da04140ea80bb042e0d1c18880a70056012401080ef0cea03641088d9500b239f2053c09d022e01b40ea822903ae046408280a70026035c0d880d91d4907560eb8142820b36ec0b188c3020a3b4206cc2c90abe0a3c06c4105808e45a2037c2290caa09bc0c1836a80db041c076404f84fe01bc0ea806d28ae012c0278e1f030a3a92036cdd504fe01bc0ea82d70826357c7ea806d1fde0764148810480db0b5c0e9806d1baa104c7ea8275032e01bc0ea827f01c63a940b78a0885af01bc7dd406d84fe01b403781d51abe0a2c049429581260372148c04b107a515c07f84628517076406e811906061294231883c84ff01bc6ea8fdf082a3eea037d2cd00de0a447ef406f80de4b347ef406f9baa3eac1d28fd500de12cc7f591b50c1101be85c91650aea12a202fc06f008a017a0bac27702ea3f1c7d280e31d42149c0b882031efd09de1bb81751fb609dc27d42798d0607ba13bcfe5096a3aac122815b02e2462c0228f8b1fee3ba40fb81fd21f23cf40018f63089e1e6433b86eb1cb206140868e24848b3f94068c0d11f8108ee0ec8092840f3e1c8798f8480af015c7ad41fb817203b20e7c57501ea073a0edc4151b21073e7e18ddd082a3f9a02ec05d0566076c0e981ec837b4f6ca5181bc83830cec19a8c0a837b4f6c357832480db017403682b3107d06a60e281bc823b004c9d6869c8167122c231406d823201740f681d3027e415a02ec0b3051607040de81a9051602cc036810d05d200341e782a3039e0474403805c839f081c145406d835201b472741c182ba0212036c6ed035201b40e780db01663e9c7ac8257051607042bf85d50ba2174c7db82791fae3f6c23b8bbb00ba3f747ea82010406000c7c086f3293e3f64112871d274907060e0828a835302cc0d441c1816603d2036c0db038207ec0368f2b0836100c79a84071e5901b6795806d1b6507ee08b81fb232204e20e0c93b027202cc0e08f3281670a2c16b81bd0d220c1c04681750166081c04240b385ae0c1c0de81c50cf61a3c203823b040202ca11dc201021a0c7408e80f703f638fc0018915007a3e9a0e0c5d701e906a60ba80ec834b072c104820f0d5642ba0aec5d501e9024e0de81d7039606f40a881d309f5023e08c8117014e004c06b9473217202f202fc9171e29010e01b805f03a9006e24584fa801b00bc049814503b2006c0d3800d103a010c097835300120da41f1404d8a46049c1af404380363674006801b21f2069c40e83e3034a468c07a85d7006e08942bf885b02061c74152810104b2003c3d387a921821f0c1ba815d03fe43dc09183b10529003e081803704ee4a646e4400d834e006c049800d0386194442d838501ea0024007804307c60bdc2d9866312a5010e4b886f4801f069c00681c307f61942006c1a70036010c006812f06a6002405e400d808602340d3801b001a3b2c0268047000606a46ce83e30b5241ec0d291a301ea130401b82250b7a216c38e8721054a431c2d2869f06ea0e4c1b3400d8086023400681a70036024c04781c1001e0bcc0b8827e801f00bc049814503b2003ca2284a5064107060e0800d00220bdc1f18009211618ac18583a70475070648483110411023e0d38043011a006c04981a5234603d42eb808f05aa070442d8721048a198c081810104b225041b34245a1ee431c11a865d06cd04260b88d908087003c0d3809303b200fc021810906a6468c07a885b11761c8449389430489042600d8d9d02110b8e75181711f05042601f8041127e069c04b81088173066c05c41a7834e1a4400d809303b2051401782e307c60c6c04b836986be049c1b0852286bf15840b64357a5ba01040aac3a702aa219218dc01b0d22069c17183e30ebe1bd487c80431c461b641bb42e3812613ec0ec8145005e0c6a0d3cd9d003504a61eb81291461006e17181a700361a441ab849907c50d5e017809303b213ec17181910326039c1b0835f00a6481c0144313812a056c187c3571d450c367bb8f9f1f423d4c0fe81f71e023ca41158b8285c7006c34881a701260764109819307520d3c2e183e2834f006c0e2809303b2131417b9445127e12cc0c981a7074e510c17141a7861e064a034cf5b1f52000c1f180f706da07dc7c192d302ca0ec43ce8777034d015e7ab840b1ea9006e186809303b20514017801b06e201a41b485a920f606948d180f50bae089442d80570e3a1c8418984c1006e040c15286f3024607fc08092a706eb09ac841800286270bdc40e8663218e4e52034c371062624fc186801b06ea01a42178109a8ca0e0c2058f57021238621c1ce151eaa0426084840c86ef3f047f2840b1f610dd603491a301ea080442d83130e42431c9894371812607640c8436f9e5a102c795436d9f523ee47ad8f35293e39421b4c3e3288a0c6e40e84a5001e0c8200dc09306c20764017801b06350d862f1838f24ed0c6e1a9830d01260d541f181450636194438e821301ce13ec14f80288637004c1238742861b0c348da875f0dbe) (ReplayFast.packedGroup 6 0x116416b8491047603dc20a8d5d008e000c0398006808f05842318118806f043c176805d03a603dc1fa80150222040401b805b038e1a4408c804f008e0a0404680810dee03fc809895101920392023c10f038e1a440278119022e044401b805b07ea0404176801501ee011c233827302c6023404086f70006133c0e640378222043c1fa80f705da040401b823101260a061fa867b0d1e1a4416a8075009e07fc0fc8003020608b4a4a4231806e043c0888dc907ea0404176805d002a17cc0bc81d3092208ec04684510dee071c3488119009e03fc80994070192167c05180e58a561b040e68002806f043c1fa8111020200dc04680c50dee002c0cb8ae515320a040778aae806f043c08881c707ea040407b867b0d1e1a4408b8119006e013c2338273031a01940ff81f9000603940814111802a0444181824e82230bb402e80150be605e411d82270232043e176805d0476025c08784a5096612d411880150be620fc101820102f2501c10582eb11b20cb40058197053204440d686c285830bac08882c105860b7c2cd423185da017408784a5012e08ec118802f065908c6176805d021e12d425984a5012e074c11d869b0d2a071432b802f0a46110c11894070016045406d81ad01de24448ce423185da074c02e823b021e129434d802f0462148a141c283104e0452087c10f001509fe04b8165034709fc04a410f838e025c0d686e7038a0fd40878377022714340cd8232821f043c08681c7038a065c3488201049219cc14c410f85da074c02e823b05ee071c01780970346122c29181c5032e0fd408a821d0bc61a542f382010226043c00192ef045a0a6217bc19707ea071c165c2ed00ba025c0e9823b038a1a3c346802f00ae02840d1801f09164a4c2918135080a084c37b8357061e0a64116800303fa04dc0b883b115c90a665a7819b15310a1e0cb800a8507069c41f86110d2908c60d3883f00461a520e3c09305d906de6ed8dd10986372a0d6c1cb02a906960d2828683470d7c17a417d91964b6433240d58abe078a045c1c70115021621d8084816f072c16340878606158200ec01d0cb6199c5e08483179d007600e85f117690076043865d0595002e00e817d03460a1417e829904620e8c33281d3077a1b6405b800b0dcd02de32a80d51fee389405b8a40834706dc179801d82fa098c0d6828302fa0bdc00e8c49192631ec0778bb5073a323c17d856716c900760db813305ee06b4141830707021ad400e81a3189615ec14c8b66860f06dc0be8c5119321b649c682e704b6309c0e5800b07760c0476342f7833606da141c17d012506de0be8263011905f60be81c505ee06dc141813300390a0e0e2817d05ee06dc179828303363122179c19b03322962141c1c502fa0bdc0db81cb03d21b640778499060e069c1418397067617042f3869505e609da141c0ef039607a401781d3172231041ce82fb279e2d345ed83fb037e1dcc9a292ef13260a0c47d4307838a05f417b81b7039607a424c80ef0db2066c5c8839d26b2221c81191e10c3209040e086e70b82179c13b41b7811a2b841cb819f279e282455f81b707ce2a5217bcb09038a066c625417d83a20714587819b18a105b60be8eb28033072ca49809f032200640b642ed89f601720b5c09d02d502a60cd80a8838f058c0ad8d9a811736ac0b78e6c80ef4c3c0eb8662809713ec084807700960fcc102845d000343ac0e5824126b6045c0c588fb06ba000404582ec80ef15d40e392fb04120d0403b80ef215d09a60cd826885e7469437c4107811a041c13842e99c3638642098d8685af3f8c7df84151bb109ee0a081d103c906de0db819b161106de170826305ae15f412081b701ce18ec348827b012e02f216bd235111e1d8407783cd0f2a236a166c02d14ed0b2e2418c908423076c0ad82111b490aee93686f4856f067c570427f84fe047c1af42a9864e059409b428f839621e213fc171061d08461088eda829f09ec141814e82ab0e9c0aa819284e73b641668da484a73a6c6c8840f1d3d076e0ed8ea280eb029c03a41db83b63a7a0e7c04b205615e430b905704a600bc23181d900960aa40e74253801215d40c442178aa21c1c434902110321ccc91983910396064c57081490911084620a8ee083cb072c0a841d58506143202fc1d700be12320c4c3032055051e7c386f31fe1042604e802a819f00c4001407382de3a8a037c65506b23662015c1d70286075c01580cf00de042408b80db01da07546dc800304a6364403a81890cfe168401c822d217e10c40fc87fd1b9637246d987990f42173c03980672206430c24d841d07fe1084222814683ab0754076410981da050c0848db9031207562af8d9083131a0c6e9410983fe01d60848dc280df033c07681d70312050c03781ff014d01be0eb81890e4a050c08b80cf00ea01bc1f1407581da075c03a90bf12aa0794009846b0399062606780ed0312075415b41a582c605bc7314189834a075408c80b1019e03b401581d702de08440ee82170452004c16585350a660de423e8189045a1e3210bc0ed03ae079632a821a834b033c076802b03ae050c0d2816f01da08441ac822903c9084608b80f70006094c01890bf00b63a7a0f2c1dd0d720b2a0d2c0cf056e03b2067c11703621094218869b0d2a071403783310042526c1a381e504e6)))) (q (q (ReplayFast.packedGroup 6 0x3e742cf8f5701ee00f4051891508a2097412c808d1c9a3cb4086805e80ab011434880071f7600ec7ce81c5023211b470c820100ca092402a40658402000a02fc1f900af048c023c16502e209cc2338252808b00ec020c03501f100ee023804500ba0104046803b060607ac12785f500be09da023c047008200ec1818355049e41cc4aa40458082058401d8045041e011c0f5808f01261d0c029c343076901160238045035a0ed2023c04100ba00ec01f8047006a118449f8145094a1a5401782830a45011e020803b007e01740238145034e00bc0f581170d2a12943088522808f01040498a228083010402e8047007e00bc181812d0e6a006c0618028808f017427d803f005e0c1424c803b008e1a544aa80ed04821b9c1da8276808f00fc0178339008200a4059813f0a46110c1828499007603bc08a80db007e098412086570cea1b9c0e2810f00162444023811304ed011e11983170dca1cca020c03f005e0464231803b0232198c02080ed0d2a045c181805d094a006c0c480e90aed010608c803f005e126401d830300ba089c23181cf28d2084201fc05d04760bb201dc03b01ba00fc3488092807f00ec2d6803f00820464065946e808320fc10088d8807f16b401d805d01ba17cc0bc84a504760c0c41e8339007e045c08a80b3005100fe01d829500ba0c0c41e80dd0b5a17cc0bc84a504760ce4259803f00520bfc0f082b5035a1b9a01fc05d0b5a00ec2f98179051500ee06e805d01ea15b407183d504761294259803f005e0c0c01d883d08c60aac0768119040608040c1824120321e7c0ee83b502ea01041178171058239d2020cb69032e2dc201fc03f060620f201fc05d01ea08ec252802f007612cc40382ab01da038c01f8013061207c408e82910516080c12086c3045e11f40a6871b04ce0a24286403f8e86071a01dc305025d00d604e81c6805b03144654023827e00b4529401987661f4a00bc6d9042d003600283e3003200141f18041008d0016072802f0272076427d81d307c603dc02b8097000a0034050803b026e07dc0fe801706ae0d7c187829f094e000c116803500723e747d48f2b0d06019c95789151f5a095c3088e4a802f005c09c80ed01ca0c4c04a83e3007604dc0fe81f7000a0034050805701ee00bc0ec84fb000608b401a8f9d1f523cac02980651706008c7d6403b802e03b413f83e2806b04e407280f700ae001400680a107c613ec0ec802f002e00d4086803b081603b40da822d06da01a40fb809506ae0b8a01dce4d07c63ee4341803f0006266401d83b103ee04da01fc3e303fa07cc09b889b06dd00d6050805702720f8c01a8e1908a60a8c3418fb8806b04542cf80ed012e074c248840b0f260a8c0518681000618440fe8053009a057a002c13907c6024402b80e5005e076427d849108a203440fe8003000a169c051803d07be02843f880730eae4354023400587c604e406881fd000607dc048845100ae03dc072802f03b213ec7d4836f000a1e9c86090531c2a04340398e4b04f20282002c0051f520f8c06881f706de019c00b8057219a1db412886751f5900161f180d103fa000c1f1813909f603940ec802f012200fc0398e19022a03441958451002e025c02b80f7092208ac01a80ff0f3a1e843bc90c3017e0614002830f030206bc19f90e907be0c3201fc13909f6124401f80a081ff43548298f9e81a3005c09c80ed07c6025c09b82a9034501ce0e9842908be44aa01fcf9d1f721664228805707c6186434180a308da000c08681fd03e6393409b889b1e59005e1f1801700e600fa00bc0e5006e0f8c046800d0142034400b82d91c32114c7ce40d181ca0034050808d006e19ec1f180f700ae09fc06881371c9a07dc0fe800300773e74796803d007503967e1813d1f65011e0238e1880e700dc0398e4d07c60244228813909f608ec02b80f703a6124433d8093005e04540e284290916148c22585e301421a5407f84b702760d5c19f80e5037a07dc0fe800303de028c79440ff827213ec04983e300e604540e98091047600bc214848b0a46178c34a81c5012e015c01b829f0d463f040ea83b1027213ec0e983e3012201cc08a8429053e1ab41878093047600bc24585230bc61a5416580a100ae03dc26b867b026e07f400180390a5e2452039c13909f60f8c01b810d1c3201cc1f1810d03be11340148093038a025c08840d187c6034409c84fb005e00dc7e1809701fe04340ef844d005238640e28185061e044609d81ad01c903fe1f1813903b2074c046800d0d2a04d4029804d062503461f1803f81a2006601f801881cb1b0c1a3813681a300dc70c804180320104039c185061d00de003803701020a1c3af8665059e005c10f87911c4d011e70e840b1c2900de0038073006e001c1fa80d1010a13ec2f9828703a6199413a82c5008d034606880370b5a51bc00383f505d20a1c33282cf043e1e42068c037091e001c2598287008f232c11f8664806f0fd403e84fb07c612d40238dd3006e02060038072808f0fd41f18007008e0584039c28702f9011e03e84fb07c612cc16b820f0102082201bc0730119001e176805d021e0fd401b83e3094a08ec00380d111fa011c00140d187ea00dc08782ed08b20b5c0da8209041e001c6e980818dde125c068400787ea00dc08782ed00ba0f8c25a81db094a) (ReplayFast.packedGroup 6 0x3bc1258159024a007c08481c9005619d4373810502261c0c05c402b8d2e184c012401f847a090a009c011000e051401a83510119004600282d30396007c00882c7001e010408c832f07e2050c4e8801324310046008801f800a11540d680990631006e08b81730231004e0028347013a17f44d8931b022e2e24437401183960b1c00282d3121243ac008930d121200141a382bf013a17f44d8931b01ad00460b58004800f07b40028007021200c4002800705a607940468011035a004c0e281d1068e1b0c32a8268802707b40028011035a001c08483610dce0b4c0a181e5011a246c00d8013038600ac1a386c301b2044c74b401b8dce001416981430e86060c06a8359076a3b0a003c1e50396001c00f8011055a003c08c80d700260e2400d80330e860e8c80c826f20a24cf411c91c9246233b2019c01b000e004400f800f0232035c0f2800505a600cc987891d0d220f8c1f880208067072c676832920a1006e0038011003e003c08c80d7015e264c3b94007800e001401881ed0036084c17a8087013206c200dc01b12124d5c2b081168037001c002803103da06b404c83030361001e0188033000e24ac2bf86b1003500ce002803903ca0b4c0e587430e1607c429186bf07b900c601980308073091c786806b02b100ce002800701ce03ac028822080630d840f2800505a6072c01881d10d224a7c00380e70d62158402880bc80631944385819d0a4500ae0e5870b0a4600141698143024e02740d2401b801e00ac00d8033006200e200dc0310036003c03e401b800a027401980310056374400d81671b49006e01880850b5a006c484820503d9006e00d802b00620afc6d980670b9e00141788315036e12aa01ccdd102fe370a019c03105660232018c029005600c40078da5007200cc6e1800503ae056c6c88341028500e6195818d005100ce0148dc3000a075c6d2815b1b221b9c6ed8143068a044a018c0050062027401487af00e900c6015801b0062001421b8119000a17f40ff843703f236cc0768005086e10c4135800300ce37246dc811708ce364401987a7219a1db412886751bad00ce2d3909921824b1c2134031800a075c04e83e300660462015c01b000a01fc01e80390086075c08c802b00620f8c019c077009500c60fc81ff00fe046408b8467007e173c0d580710162036c02d800501ee45d404480330ece1d9417886772206056486683ff083a046c2a7858b08920854052880f08fe0164158402b808600f401d801b00b60014015843103fe000c8ba81f9006100ae01d8039008605bc7338ecf00fe046401e801b00b6001407b816900563b8c16e80ce808701fc020c00503da074c09f895d023100ce02d800501ee00ca01fc16f1cf500c600280f701121d9c8608ecf1db23b3401880f325a601647718451044a4824772403d807a01fc01f802900f900fe01e80ed0bfa001201ec17b00763b5403f81170232119c053403b82c600e601480ed000a01fc3894033a0d6181a014c06d0009006e0078dcb000a045c08c801b00da1c4c076401b82c605bc76d84671d3d003e04e8004800f512c002c4990076001c002880701ea003c097801b008600a411481fa803700a40a0870b00ba001c00280f5001e15fc01f80970066045449585610036148a019c097001e00a400981410e16043406b8033042500a6003800501ea003c0978807007600a4101804300721d0c155820300a6130201cc03b000e001440380f5001e04bc01482030086160400a80ed012607ec36483450286086a014c05d000e001407a800f0afe00fc01780290782051401c8097007a0454495804d048d00f60148039021a08da01cc00701da00ec01e81188053001c01d87430081003e003800501ea15fc00a803b007e003c23682610232080c0228743000e001401d800f08da00e408c803f100e080c014826105561c7432d81471fe500e601f8007000a005407a857f0076003c23681190406011401480970c32175c07680391e92081c791825907ed011614e81b30c9900e601f8155038100a60028007001e0464101803f04c200ec23680f501da00a446281c3017100a600981b30e85003e02e8007000a201c0618039008e011401780c9027e03d42eb8581002a00ec01f800300521ba4135800f04a646643d382a5218216943fe81bb009e0ae422f80ac805301740228003000e00140618039008e00bc09f80f50bae00ec01f810d0052006c291845f00aa047c74f8e9b1cf63a946848e3680ab00fc0c84047800a001c076803b0202080c0148f490ad2059408f8ece8073001400380ed007600e4080817104063d22022c005000e03b401d820103fe00f602b8116807304ac002800701da00e410081ff00e900e62288005000e03d42eb880701da00ec0018039026604c401e827d03761e643d086772186003c041810d00c500f601780c3027e001c076803b007e017430c845f007a148c00d816f0052372201ec003007204ac2288005000e03d42eb8807007600fc2d3803d0106256c3f587f10cee1d5c00781bb006a080c04882b9290e0a5c7c28073251100f68bb805c800b00ec0024033812e00fc02680e701560452003c03b000a0bb42488007008a1a44347867b007603dc7ce8f571f763ef402a803d000601940ff81f5022e372c09181030066011c0a9403d8076)) (q (ReplayFast.packedGroup 6 0x2347f380231eb600c4017801904da19240078dd28003006c013808d027e0794011800b001200cc19184d70002005c36c800d1fe6196c00a40278036031200fc6d9004900761c5870b02820e9c147801f003a0874013802b07fa1924984401d803a1d4a000c0010059002e00588068067002c0f140318002002c07e402f8002002c0dc4005841a0012015c1cb0c2900a600580b6804f000499340258002232a00dc19900090066085800480230a4c0024007856e00160e58007053a000416780010db215440038005046e036c01282cc800f000446581cb0002002c002808d0022068411a85510db2139400c83d7028214dc0138a59088a196c8328025110e222c06d877d0e4e1d7400d8485090e001c0c38a5b032e007c0eb825f0181009e00081cb000a004404686d90aa228c447f8a43074e065406d8a59004b002c0008005034208d432d84a08033002c0008011000a068400c82348037002c00080050342004429b82351436006c3c0401980c22962009c00b1009004600282e08013002c1554005839609c4002801100020eac465800b039600041d582350336282412681490012333c3ed40118016000426b8005075608d40eb8011059e0bcc36c865b032e0e5c172401180020b3c0eb80051412065c005800109ae08d436c839708590026000837307560a3c1fc87e6800b002c0008235004e001416780090566075c52d828f0292233c52c4009801600040138005059e1b642a8823514b2196c8328889111642443ae8009051d00360e584fb0e160e9c147819500560044005800d02ba0c9c069400d8016000400684c1100e080c15d85c28023002c1558177001900260a48024800b072c13881cb0002001414e81d7018a0b3c4b8800100f200247868a408013000436c8551001229ec147814900310026005800109ca1b6411a837f08b612047868a38800b000416786d9068600bc0048011000a072c0058001027e054411a8323018a004c00684cb02bd00461cf9191063e00441924009801613ec0158029064e057400485df01a500a60058001046e031400682ab0052407c2e1402b83960fa42528305029d00a6000800b06860aac403859109e20eb2013c0270002002c123814907460bf411a802914a62804524853900560c8c070901b145d00ae00581cb000208d40f482cf119e292a014c1cb001600041238235005207a40c782cf016a23fc9c68e3b147100a600581cb00020e6c11b80db0746091c09f8235005e063c16780b511f623fc22188951c7628da013c0011486280c4658001004e1b848ac814b111242440ab82f2804f072c00081e914060b3c9c68a5a804b065c0f384d48047002c3a14021a11e4eba00fc70b117900761a0809a802b07044f24013802a0cf2005c013024200040e580230016004c00e801f051e052401084d704f61994012810715d600dc27d89051036408c81e82f923c22ae4356861906820bbc0a740258332004a011c3bf002500860e5801304e20efa00fc199159500760cf80138002002c009801d1486066c500401d83960004005801304f6071401181508027072c000827b05420e9c0c981490cca087400e8013140604a427283410a72120c52d81e9006e241440d9091204622241a493590d5a03c451340138396000413d82a1074e064c0a48665003e0d34009401f8396000413d8665074e064c0a4825503d2135c01b829b24690076000827b0016294c15083d70336284a005c1cb0002002c0e2820b04f605440e9896704b60d14173830106fa072c00581c502a204fc1df400b83960004005833305e209ec00e808d020e09c426b86db0cca02043739235042e22242f39091054e05246678213069e170c122401d8336002e000827b0016280c33284e502961b7400f80010396002c501827b03d20072005c00103960bc413d8199011a041c13886db09ae1994040849f111242441538149199e2a94066800a803f00dc15782a6803b000452d80df07ad006e000837b131e0682007c001001d004e0008a5b0336282a008c5df0961003e296809e800f111423c4005873e0d941dc4001800e0004159819b0051000600382b3000a17dc0d686e704c603bc00786750d1e1a3407d81c50a1a027400385f7056600a4002813f0396045c08c843d0ac2117400082bd01160d8c3eb400185660014084813f05a60002007c00704c6001407782d30022003c0e18285048e1c040a4801c801f004400382b3000a17dc0d686e7005203bc1e2850d001e045c08c85fd0d2a119411e843d00f610ac010802705ba0b440c5808a8023001c15980050bee06b4373802905a6004c28680108027001c15980050bee06b4373802905a60a140c183b50023027410c4007800a02740088183048e001c0a0808d000a0b4c08c826f002606a400d8967068a03541ac816d00dd004e0088247000e05141e085670686092a008c007028200140088145006a045c08c801f035a0c0c06380130ca217f41a54013800e00440a280350232007c0d68049022e004c23380050212099400880050212007c003851505a603bc0a08145006a046408b80e70026062c23381ad0092031c01593010606023477b82db0d6202ec1f193a70d92161c01280a880570d6c111943f051a4e3a00fc0070022051401a81170232004c233818b01d6039c0028515011a) (q (ReplayFast.packedGroup 2 0x1b9c1d38013027e00940eb8033000e079415e865b0046052418a88cf003a3e1c57183371581000e0048003004e006c0178f628007006c01382250066000422882b305a600147d8800b000606fc0a18f631d560044164400b80424b4a002c00108660012004c027003d00060138029004e006c00080330646) (ReplayFast.packedGroup 0 0x2006c0464001804e006c00082b30006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33356 : (runProg 6 (evenMask 217) (s33356,get4 s33356 0) p33356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h63 h64 h76 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33356 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3671,(R Z7831 u64 64),(R u1 Z3 1)⟩,⟨(R u84 Z1031 84),(R Z4739 u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1791,(R Z5639 u107 107),Z1791,Z1791⟩,⟨Z2681,(R (R Z6963 u40 40) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z150,Z3879,Z150,Z150⟩,⟨Z1203,(R Z4892 u107 107),Z1203,Z1203⟩,⟨(R Z2002 u40 40),(R Z5794 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2847,(R Z7227 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z359,Z4324,Z359,Z359⟩,⟨Z1383,(R Z5024 u76 76),Z1383,Z1383⟩,⟨(R u45 Z2297 45),(R Z6400 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3072 60),Z7522,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z585,Z4528,Z585,Z585⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5521,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2512 113),Z6704,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3417,(R (R Z7705 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),Z4808,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,Z5675,Z1838,Z1838⟩,⟨Z2747,(R (R Z7012 u40 40) u104 104),Z2747,Z2747⟩⟩,⟨⟨Z194,Z4006,Z194,Z194⟩,⟨(R u29 Z1255 29),(R Z4966 u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2158,(R Z5839 u107 107),Z2158,Z2158⟩,⟨(R Z2916 u61 61),Z7263,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u65 Z440 65),Z4375,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,(R Z5049 u76 76),Z1408,Z1408⟩,⟨(R u109 Z2325 109),(R Z6472 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3199,(R (R Z7577 u64 64) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4566 u107 107),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u93 Z1581 93),(R Z5545 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),Z6768,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3495,Z7737,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,Z4836,Z1140,Z1140⟩,⟨(R Z1870 u104 104),(R Z5717 u103 103),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2774,(R Z7106 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z276,(R Z4064 u76 76),Z276,Z276⟩,⟨Z1321,(R Z4984 u76 76),Z1321,Z1321⟩,⟨Z2191,Z6064,Z2191,Z2191⟩,⟨Z2982,(R Z7289 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4434,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u84 Z1441 84),Z5443,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2360 109),Z6548,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7614,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4623 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5568,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3546,(R (R Z7774 u40 40) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1161,Z4855,Z1161,Z1161⟩,⟨Z1967,Z5745,Z1967,Z1967⟩,⟨(R u63 Z2802 63),(R Z7169 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4098 u76 76) u107 107),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1349,(R (R Z5004 u76 76) u103 103),Z1349,Z1349⟩,⟨(R u60 Z2250 60),Z6196,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u63 Z3018 63),(R (R Z7371 u40 40) u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z569,(R Z4490 u107 107),Z569,Z569⟩,⟨(R u93 Z1490 93),Z5476,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2484 u80 80),(R (R Z6616 u40 40) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3339,(R (R (R Z7664 u40 40) u88 88) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u84 Z968 84),(R Z4675 u107 107),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1749,Z5604,Z1749,Z1749⟩,⟨(R u113 Z2616 113),(R Z6873 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,(R (R Z7804 u40 40) u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3680,(R Z7841 u64 64),(R u1 Z12 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z4743 u76 76) u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z1815 u107 107),Z5653,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2705 u61 61),(R Z6976 u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R Z164 u20 20),Z3883,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1210,(R Z4952 u76 76),Z1210,Z1210⟩,⟨(R u109 Z2115 109),Z5807,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7237 u64 64) u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z367 16),Z4334,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1388,(R (R (R Z5030 u76 76) u103 103) u107 107),Z1388,Z1388⟩,⟨(R u45 Z2303 45),Z6416,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7539 u40 40) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4535,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1531 93),(R Z5526 u107 107),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),(R (R Z6740 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3451,(R (R Z7709 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1102,(R Z4818 u103 103),Z1102,Z1102⟩,⟨Z1848,(R Z5693 u107 107),Z1848,Z1848⟩,⟨Z2754,Z7017,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z226 65),Z4016,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1278,(R Z4970 u76 76),Z1278,Z1278⟩,⟨Z2166,(R Z5853 u107 107),Z2166,Z2166⟩,⟨(R u113 Z2934 113),(R (R Z7269 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4384,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1412,(R Z5423 u103 103),Z1412,Z1412⟩,⟨(R u45 Z2331 45),Z6496,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3207,Z7588,Z3207,Z3207⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4576,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5551 u103 103),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2549 113),Z6774,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3501,(R (R Z7742 u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3797,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),(R Z4841 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1886 45),(R Z5725 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2780,(R (R Z7120 u40 40) u104 104),Z2780,Z2780⟩⟩,⟨⟨Z286,(R Z4074 u76 76),Z286,Z286⟩,⟨Z1328,(R Z4989 u76 76),Z1328,Z1328⟩,⟨Z2203,Z6092,Z2203,Z2203⟩,⟨(R Z2993 u124 124),(R (R Z7312 u40 40) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z512,(R Z4446 u107 107),Z512,Z512⟩,⟨(R u29 Z1468 29),Z5454,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),Z6564,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R (R Z7635 u40 40) u88 88) u104 104),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z926,(R Z4632 u103 103),Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5575 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z6840 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3563,Z7784,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1172,Z4869,Z1172,Z1172⟩,⟨(R Z1971 u104 104),(R Z5764 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2810,Z7181,Z2810,Z2810⟩⟩,⟨⟨Z329,(R Z4102 u76 76),Z329,Z329⟩,⟨Z1356,(R Z5008 u76 76),Z1356,Z1356⟩,⟨(R u60 Z2256 60),Z6224,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3049 u107 107) u124 124),(R (R Z7375 u40 40) u104 104),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z573,Z4506,Z573,Z573⟩,⟨(R u93 Z1497 93),(R Z5484 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),Z6632,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3353,(R Z7669 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u84 Z972 84),(R Z4687 u107 107),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1756,Z5612,Z1756,Z1756⟩,⟨(R u60 Z2633 60),(R Z6882 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3620,(R (R Z7808 u40 40) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R Z7851 u64 64),(R u65 Z21 65)⟩,⟨Z1042,(R Z4747 u76 76),Z1042,Z1042⟩,⟨Z1821,Z5659,Z1821,Z1821⟩,⟨(R u113 Z2719 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3946,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1217,(R Z4956 u76 76),Z1217,Z1217⟩,⟨Z2136,(R Z5819 u103 103),Z2136,Z2136⟩,⟨Z2877,Z7243,Z2877,Z2877⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4350,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1394,(R (R Z5036 u76 76) u107 107),Z1394,Z1394⟩,⟨(R u109 Z2314 109),Z6440,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,(R (R Z7543 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4546,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1553,(R Z5534 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2521 113),(R (R Z6756 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3456,Z7721,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z4827,Z1114,Z1114⟩,⟨Z1858,Z5700,Z1858,Z1858⟩,⟨Z2762,(R Z7030 u64 64),Z2762,Z2762⟩⟩,⟨⟨Z247,Z4024,Z247,Z247⟩,⟨(R u93 Z1292 93),(R Z4974 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,Z5988,Z2175,Z2175⟩,⟨(R u60 Z2950 60),Z7274,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4399 u107 107),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u60 Z1417 60),Z5433,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2335 45),Z6512,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7601,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4592 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1623 16),Z5555,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2553 113),Z6809,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3528,(R (R Z7746 u40 40) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,Z4845,Z1148,Z1148⟩,⟨Z1924,(R Z5730 u103 103),Z1924,Z1924⟩,⟨Z2784,(R (R Z7146 u40 40) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R Z295 u78 78),(R Z4084 u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1335,(R (R Z4994 u76 76) u103 103),Z1335,Z1335⟩,⟨Z2213,Z6132,Z2213,Z2213⟩,⟨(R Z2998 u124 124),(R Z7338 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z536,Z4452,Z536,Z536⟩,⟨(R u29 Z1474 29),Z5459,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6580,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3319,(R Z7641 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z953,(R Z4644 u103 103),Z953,Z953⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5587,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3574,(R Z7796 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1191,(R (R Z4877 u103 103) u107 107),Z1191,Z1191⟩,⟨Z1975,Z5772,Z1975,Z1975⟩,⟨(R Z2835 u127 127),Z7210,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4108 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1360,(R Z5014 u76 76),Z1360,Z1360⟩,⟨(R u60 Z2261 60),(R (R Z6264 u40 40) u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3055 60),(R (R Z7493 u40 40) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4515,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1502 29),(R Z5495 u107 107),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2495 49),Z6660,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3363,(R (R Z7684 u64 64) u88 88),Z3363,Z3363⟩⟩,⟨⟨(R u84 Z1017 84),Z4702,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1762,Z5621,Z1762,Z1762⟩,⟨Z2660,Z6912,Z2660,Z2660⟩,⟨Z3641,(R (R Z7812 u40 40) u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z4801,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,(R Z5666 u107 107),Z1828,Z1828⟩,⟨Z2734,(R (R Z7001 u40 40) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z180,Z3992,Z180,Z180⟩,⟨(R Z1224 u20 20),(R (R Z4960 u76 76) u107 107),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2152,(R (R Z5826 u103 103) u107 107),Z2152,Z2152⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7247 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4362,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1401,(R (R Z5042 u76 76) u107 107),Z1401,Z1401⟩,⟨(R u109 Z2319 109),(R Z6456 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7558,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4558 u103 103),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u29 Z1564 29),Z5538,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),Z6761,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,(R Z7729 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,Z4831,Z1127,Z1127⟩,⟨(R Z1865 u104 104),(R Z5711 u107 107),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2769,(R (R Z7060 u40 40) u104 104),Z2769,Z2769⟩⟩,⟨⟨Z263,Z4042,Z263,Z263⟩,⟨Z1307,(R Z4980 u76 76),Z1307,Z1307⟩,⟨Z2182,Z6036,Z2182,Z2182⟩,⟨(R u60 Z2962 60),Z7284,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z483,Z4408,Z483,Z483⟩,⟨(R u60 Z1429 60),(R Z5437 u107 107),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6532 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3304,(R (R Z7608 u40 40) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R Z906 u20 20),Z4604,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5561 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R (R (R Z6821 u40 40) u88 88) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3538,(R (R Z7770 u40 40) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1155,(R Z4851 u103 103),Z1155,Z1155⟩,⟨(R Z1948 u40 40),(R Z5738 u107 107),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2789 63),(R (R Z7150 u40 40) u104 104),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4092 u76 76) u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1345,(R Z4998 u76 76),Z1345,Z1345⟩,⟨Z2243,Z6180,Z2243,Z2243⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7354 u40 40) u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4470,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u93 Z1485 93),Z5468,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6600 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3331,(R (R (R Z7660 u40 40) u88 88) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R Z959 u20 20),Z4660,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1734,Z5598,Z1734,Z1734⟩,⟨(R u113 Z2612 113),(R (R Z6860 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3586,(R (R Z7800 u40 40) u104 104),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1197 u88 88),Z4884,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1998 u40 40),Z5784,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7216,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z354,Z4314,Z354,Z354⟩,⟨Z1370,(R Z5019 u76 76),Z1370,Z1370⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z6384,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨(R u60 Z3062 60),(R Z7509 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z581,(R Z4522 u103 103),Z581,Z581⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5511,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2508 113),Z6676,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R (R Z7689 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u84 Z1024 84),Z4716,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1782,(R Z5632 u107 107),Z1782,Z1782⟩,⟨(R u84 Z2667 84),Z6948,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3647,(R (R (R Z7816 u40 40) u64 64) u104 104),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R Z7832 u64 64),(R u1 Z4 1)⟩,⟨(R u84 Z1035 84),(R Z4740 u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R (R Z1812 u103 103) u107 107),Z5643,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u49 Z2682 49),(R Z6971 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z159,Z3880,Z159,Z159⟩,⟨Z1204,Z4894,Z1204,Z1204⟩,⟨Z2003,Z5798,Z2003,Z2003⟩,⟨Z2853,(R (R (R Z7230 u40 40) u88 88) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u16 Z361 16),Z4326,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1384,(R Z5025 u76 76),Z1384,Z1384⟩,⟨(R u45 Z2298 45),(R Z6404 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7523 u40 40) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z589,(R Z4530 u107 107),Z589,Z589⟩,⟨(R u93 Z1527 93),Z5522,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),(R Z6708 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3422,(R (R Z7706 u40 40) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1091,Z4809,Z1091,Z1091⟩,⟨(R Z1840 u40 40),(R (R Z5681 u103 103) u107 107),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2748,(R (R Z7013 u40 40) u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z195 1),Z4007,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1260 29),(R Z4967 u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2159,Z5843,Z2159,Z2159⟩,⟨(R u113 Z2921 113),(R (R Z7266 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4378,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R Z5052 u76 76),Z1409,Z1409⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6480 u88 88),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3202,(R (R Z7580 u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4567 u107 107),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5546,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2530 49),Z6770,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3496,Z7738,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1141,Z4838,Z1141,Z1141⟩,⟨Z1871,Z5720,Z1871,Z1871⟩,⟨Z2775,(R (R (R Z7110 u40 40) u88 88) u104 104),Z2775,Z2775⟩⟩,⟨⟨Z277,(R Z4066 u76 76),Z277,Z277⟩,⟨Z1322,(R (R Z4985 u76 76) u107 107),Z1322,Z1322⟩,⟨Z2197,(R (R Z6072 u40 40) u104 104),Z2197,Z2197⟩,⟨Z2989,Z7290,Z2989,Z2989⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4436,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u84 Z1444 84),Z5444,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2361 109),Z6552,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7616,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4626 u103 103) u107 107),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5570,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R (R Z6831 u40 40) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3547,(R (R (R Z7775 u40 40) u64 64) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,Z4857,Z1167,Z1167⟩,⟨Z1968,Z5748,Z1968,Z1968⟩,⟨Z2803,(R Z7176 u88 88),Z2803,Z2803⟩⟩,⟨⟨Z323,(R (R Z4099 u76 76) u107 107),Z323,Z323⟩,⟨Z1353,(R Z5005 u76 76),Z1353,Z1353⟩,⟨Z2251,Z6200,Z2251,Z2251⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R Z7372 u40 40) u104 104),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z570 16),Z4494,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1492 93),Z5479,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6620 u40 40) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3341,(R (R (R Z7665 u40 40) u88 88) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u84 Z969 84),(R Z4676 u107 107),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1750,Z5606,Z1750,Z1750⟩,⟨(R u113 Z2617 113),Z6874,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3614,(R (R Z7805 u40 40) u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R Z7842 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z1039 84),(R Z4744 u76 76),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5655 u103 103),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2708 113),(R Z6977 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3884,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1211,(R Z4953 u76 76),Z1211,Z1211⟩,⟨(R u109 Z2116 109),Z5809,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,Z7239,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z370 16),Z4336,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1389,(R (R Z5031 u76 76) u103 103),Z1389,Z1389⟩,⟨(R u45 Z2306 45),(R (R Z6420 u40 40) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7540 u40 40) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u79 Z767 79),Z4536,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1533 93),Z5527,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2517 113),Z6748,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3452,(R (R Z7710 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z1107,Z4821,Z1107,Z1107⟩,⟨Z1852,(R Z5694 u107 107),Z1852,Z1852⟩,⟨Z2757,Z7023,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z227 65),(R Z4019 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),(R (R Z4971 u76 76) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,(R Z5855 u107 107),Z2170,Z2170⟩,⟨Z2942,(R (R Z7270 u40 40) u104 104),Z2942,Z2942⟩⟩,⟨⟨Z459,(R Z4391 u103 103),Z459,Z459⟩,⟨Z1413,Z5424,Z1413,Z1413⟩,⟨(R u45 Z2332 45),Z6500,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3208,(R (R Z7589 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4583,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z5552,Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z6777,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3503,(R (R Z7743 u40 40) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),Z4842,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5726 u103 103) u107 107),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2781,(R (R Z7129 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨Z289,(R Z4078 u76 76),Z289,Z289⟩,⟨Z1329,(R Z4991 u76 76),Z1329,Z1329⟩,⟨Z2209,Z6096,Z2209,Z2209⟩,⟨(R Z2994 u124 124),Z7323,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z522,Z4449,Z522,Z522⟩,⟨(R u29 Z1469 29),Z5455,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2384 45),(R Z6568 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3316 u124 124),(R Z7638 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z927,(R Z4634 u103 103),Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5577,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z6848 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3564,(R Z7786 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1173,(R Z4870 u107 107),Z1173,Z1173⟩,⟨(R Z1972 u104 104),(R Z5766 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2817,Z7183,Z2817,Z2817⟩⟩,⟨⟨(R u79 Z331 79),(R Z4103 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1357,(R Z5010 u76 76),Z1357,Z1357⟩,⟨Z2257,Z6228,Z2257,Z2257⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z7376 u40 40) u64 64) u104 104),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z574,Z4508,Z574,Z574⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5486 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2492 49),Z6640,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3355,(R Z7679 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z979,Z4694,Z979,Z979⟩,⟨Z1759,Z5613,Z1759,Z1759⟩,⟨(R u60 Z2639 60),(R (R Z6893 u40 40) u104 104),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3632,(R (R Z7809 u40 40) u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R Z4749 u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,Z5661,Z1822,Z1822⟩,⟨(R u113 Z2720 113),Z6987,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z174,(R Z3974 u76 76),Z174,Z174⟩,⟨Z1221,(R Z4957 u76 76),Z1221,Z1221⟩,⟨Z2145,(R Z5821 u103 103),Z2145,Z2145⟩,⟨(R Z2887 u104 104),Z7244,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4352,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1395,(R Z5037 u76 76),Z1395,Z1395⟩,⟨(R u109 Z2315 109),Z6444,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7544 u40 40) u104 104),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4547,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1554 29),Z5535,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,Z6757,Z2522,Z2522⟩,⟨Z3458,Z7723,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1116,Z4828,Z1116,Z1116⟩,⟨Z1859,Z5708,Z1859,Z1859⟩,⟨Z2763,(R Z7035 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u14 Z256 14),(R Z4027 u107 107),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1293 93),(R Z4975 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,(R (R Z6000 u40 40) u104 104),Z2176,Z2176⟩,⟨(R u60 Z2957 60),Z7275,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u14 Z472 14),Z4402,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u60 Z1420 60),Z5434,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6520,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7605 u40 40) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4595,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1628 u64 64),Z5557,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z6810 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3531,(R (R (R Z7747 u40 40) u64 64) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨Z1149,Z4847,Z1149,Z1149⟩,⟨Z1943,Z5733,Z1943,Z1943⟩,⟨Z2785,(R (R Z7147 u40 40) u104 104),Z2785,Z2785⟩⟩,⟨⟨Z296,(R Z4088 u76 76),Z296,Z296⟩,⟨Z1337,(R Z4995 u76 76),Z1337,Z1337⟩,⟨Z2214,(R (R Z6140 u40 40) u104 104),Z2214,Z2214⟩,⟨Z2999,(R Z7339 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z538 u15 15),Z4454,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1477 29),Z5460,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6588,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3320,(R Z7643 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z954,(R Z4651 u107 107),Z954,Z954⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5588,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z6857 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3575,(R (R Z7797 u40 40) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R Z4878 u103 103),Z1193,Z1193⟩,⟨(R Z1976 u104 104),(R Z5774 u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2836 u103 103),Z7212,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4114 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1362,(R (R Z5015 u76 76) u107 107),Z1362,Z1362⟩,⟨(R u60 Z2262 60),Z6272,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3056 60),(R Z7501 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z578 16),Z4516,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5497 u107 107),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2505 49),Z6664,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3370,(R (R Z7686 u64 64) u88 88),Z3370,Z3370⟩⟩,⟨⟨(R u84 Z1018 84),Z4703,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1763,Z5623,Z1763,Z1763⟩,⟨(R u84 Z2661 84),Z6914,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3642,(R (R Z7813 u40 40) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),Z4802,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,Z5667,Z1832,Z1832⟩,⟨Z2737,(R (R Z7009 u40 40) u104 104),Z2737,Z2737⟩⟩,⟨⟨(R u84 Z183 84),Z3997,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1226 u20 20),(R Z4961 u76 76),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2154,(R Z5830 u103 103),Z2154,Z2154⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7249 u40 40) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z406,Z4364,Z406,Z406⟩,⟨Z1404,(R (R Z5043 u76 76) u107 107),Z1404,Z1404⟩,⟨(R u109 Z2320 109),(R Z6460 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3183 u61 61),(R Z7565 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4560 u103 103),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5540,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2526 49),Z6762,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3489,(R Z7732 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R Z4832 u107 107),Z1128,Z1128⟩,⟨(R Z1866 u104 104),Z5712,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2771,(R (R Z7087 u40 40) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u14 Z264 14),Z4043,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1309,(R Z4981 u76 76),Z1309,Z1309⟩,⟨Z2183,Z6048,Z2183,Z2183⟩,⟨Z2965,(R Z7286 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z495,Z4415,Z495,Z495⟩,⟨(R u60 Z1432 60),Z5438,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2356 109),Z6536,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3305,(R (R Z7609 u40 40) u104 104),Z3305,Z3305⟩⟩,⟨⟨(R Z907 u20 20),Z4608,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1654 u88 88),(R Z5562 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2558 113),(R Z6824 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3540,(R (R Z7771 u40 40) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1157,Z4852,Z1157,Z1157⟩,⟨Z1956,(R Z5739 u107 107),Z1956,Z1956⟩,⟨(R u63 Z2795 63),(R (R (R Z7151 u40 40) u64 64) u104 104),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z300,(R Z4094 u76 76),Z300,Z300⟩,⟨Z1346,(R Z5000 u76 76),Z1346,Z1346⟩,⟨(R u60 Z2245 60),Z6184,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7362 u40 40) u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u16 Z566 16),Z4476,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1486 93),Z5471,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2467,(R (R Z6604 u40 40) u104 104),Z2467,Z2467⟩,⟨Z3333,(R (R (R Z7661 u40 40) u88 88) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z960 u20 20),Z4666,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1735,(R Z5600 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2613 113),(R (R Z6861 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3589,(R (R Z7801 u40 40) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1198 u88 88),Z4887,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1999 u40 40),(R Z5789 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2840,(R (R Z7219 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z355 16),Z4318,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1375,(R (R Z5021 u76 76) u103 103),Z1375,Z1375⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),Z6388,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,⟨(R u60 Z3066 60),(R (R Z7514 u40 40) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4523 u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1507 29),(R Z5513 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),Z6680,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,Z7695,Z3382,Z3382⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4736 u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1783,Z5633,Z1783,Z1783⟩,⟨(R u84 Z2670 84),(R (R Z6951 u40 40) u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3649,(R (R (R Z7817 u40 40) u64 64) u104 104),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,Z7838,(R u1 Z8 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4741 u76 76),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5645,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u49 Z2687 49),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3881,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1205,Z4896,Z1205,Z1205⟩,⟨Z2083,(R Z5802 u107 107),Z2083,Z2083⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7233 u88 88),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z364 16),Z4330,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1385,(R Z5027 u76 76),Z1385,Z1385⟩,⟨(R u45 Z2299 45),Z6408,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7531 u40 40) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4531 u107 107),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1528 93),(R Z5524 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),(R Z6712 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3427,(R (R Z7707 u40 40) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z4811,Z1095,Z1095⟩,⟨Z1846,(R Z5682 u103 103),Z1846,Z1846⟩,⟨Z2749,(R (R Z7014 u40 40) u104 104),Z2749,Z2749⟩⟩,⟨⟨(R Z218 u13 13),Z4008,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u29 Z1261 29),(R Z4968 u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2164,Z5845,Z2164,Z2164⟩,⟨(R u113 Z2927 113),(R (R Z7267 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4379,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z5420,Z1410,Z1410⟩,⟨Z2329,(R Z6484 u88 88),Z2329,Z2329⟩,⟨Z3205,Z7581,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z797 16),(R Z4568 u107 107),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1590 93),Z5547,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),(R (R Z6771 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3498,Z7739,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1142 u88 88),Z4839,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1873 45),Z5721,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2776,(R Z7111 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z283,(R Z4068 u76 76),Z283,Z283⟩,⟨Z1323,(R Z4986 u76 76),Z1323,Z1323⟩,⟨Z2198,Z6084,Z2198,Z2198⟩,⟨Z2990,(R Z7291 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z509 u76 76),Z4442,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u84 Z1450 84),(R Z5448 u107 107),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2363 109),Z6556,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7629 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4627 u103 103) u107 107),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5572 u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),Z6832,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3550,Z7778,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3837,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1170,Z4863,Z1170,Z1170⟩,⟨Z1969,(R (R Z5762 u103 103) u107 107),Z1969,Z1969⟩,⟨(R u63 Z2804 63),Z7177,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z325 u15 15),(R (R Z4100 u76 76) u107 107),(R Z325 u15 15),(R Z325 u15 15)⟩,⟨Z1354,(R (R Z5006 u76 76) u107 107),Z1354,Z1354⟩,⟨(R u60 Z2252 60),(R (R Z6204 u40 40) u104 104),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7373 u40 40) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z571 16),Z4495,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1493 93),(R Z5481 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6624 u40 40) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3351,(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u84 Z970 84),(R Z4679 u107 107),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1751,(R Z5609 u103 103),Z1751,Z1751⟩,⟨Z2626,(R Z6877 u64 64),Z2626,Z2626⟩,⟨Z3615,(R (R Z7806 u40 40) u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R Z7847 u64 64),(R u65 Z19 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4745 u76 76) u107 107),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1818,(R Z5657 u107 107),Z1818,Z1818⟩,⟨(R u113 Z2713 113),(R Z6978 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3885,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1215,(R Z4954 u76 76),Z1215,Z1215⟩,⟨(R u109 Z2128 109),Z5812,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2868,(R (R Z7240 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z380,(R Z4340 u103 103),Z380,Z380⟩,⟨Z1390,(R (R Z5032 u76 76) u103 103),Z1390,Z1390⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6424,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7541 u40 40) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u79 Z768 79),Z4538,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 Z1535 93),Z5528,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2518 113),(R Z6752 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3454,(R (R (R Z7711 u40 40) u64 64) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,Z4822,Z1108,Z1108⟩,⟨Z1853,(R Z5696 u107 107),Z1853,Z1853⟩,⟨Z2758,(R Z7026 u64 64),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z232 65),Z4021,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),(R Z4972 u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,Z5864,Z2171,Z2171⟩,⟨Z2946,(R (R (R Z7271 u40 40) u64 64) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z460 14),(R Z4392 u103 103),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1414,Z5426,Z1414,Z1414⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6504 u40 40) u104 104),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3209,(R (R Z7597 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4584,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1612 16),(R Z5553 u107 107),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2551 113),(R (R Z6798 u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3505,(R (R Z7744 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1146,(R Z4843 u107 107),Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R Z5727 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2782,(R (R Z7137 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨Z292,(R Z4080 u76 76),Z292,Z292⟩,⟨Z1330,(R Z4992 u76 76),Z1330,Z1330⟩,⟨Z2210,Z6120,Z2210,Z2210⟩,⟨(R Z2995 u124 124),(R (R Z7324 u40 40) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z533 u15 15),Z4450,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u29 Z1470 29),(R Z5456 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6572 u40 40) u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3317,(R Z7639 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z934,(R Z4636 u103 103),Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5579,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),Z6850,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3566,(R Z7790 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1174,Z4872,Z1174,Z1174⟩,⟨(R Z1973 u104 104),(R Z5768 u107 107),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2820,Z7186,Z2820,Z2820⟩⟩,⟨⟨Z332,(R Z4104 u76 76),Z332,Z332⟩,⟨Z1358,(R Z5012 u76 76),Z1358,Z1358⟩,⟨(R u60 Z2258 60),(R Z6232 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3051 u107 107) u127 127),Z7388,(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨Z575,Z4513,Z575,Z575⟩,⟨Z1500,(R Z5488 u107 107),Z1500,Z1500⟩,⟨(R u49 Z2493 49),Z6648,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3357,(R (R Z7681 u64 64) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z980,Z4695,Z980,Z980⟩,⟨Z1760,Z5615,Z1760,Z1760⟩,⟨(R u60 Z2645 60),(R (R Z6909 u40 40) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3633,(R (R Z7810 u40 40) u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1056 29),Z4799,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1826,Z5663,Z1826,Z1826⟩,⟨(R u113 Z2726 113),(R (R Z6993 u40 40) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u84 Z177 84),(R Z3976 u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1222 u20 20),(R (R Z4958 u76 76) u103 103),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2150,(R (R Z5823 u103 103) u107 107),Z2150,Z2150⟩,⟨(R (R Z2889 u88 88) u104 104),Z7245,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4354,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1396,(R Z5038 u76 76),Z1396,Z1396⟩,⟨(R u109 Z2316 109),(R Z6448 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z7545 u40 40) u64 64) u104 104),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4555,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1555 29),(R Z5536 u107 107),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),Z6759,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3469,Z7724,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1117,Z4829,Z1117,Z1117⟩,⟨Z1860,(R Z5709 u103 103),Z1860,Z1860⟩,⟨Z2764,(R Z7036 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u14 Z261 14),Z4035,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1299 93),(R Z4977 u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2177,Z6016,Z2177,Z2177⟩,⟨(R u60 Z2958 60),Z7279,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z475,Z4404,Z475,Z475⟩,⟨(R u60 Z1423 60),(R Z5435 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2337 45),Z6524,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7606 u40 40) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z883,Z4596,Z883,Z883⟩,⟨Z1639,(R Z5559 u103 103),Z1639,Z1639⟩,⟨(R u113 Z2555 113),Z6812,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3533,(R Z7762 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3816,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1152,Z4849,Z1152,Z1152⟩,⟨(R Z1945 u40 40),Z5734,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2786,(R (R Z7148 u40 40) u104 104),Z2786,Z2786⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4090 u76 76) u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1342,(R (R Z4996 u76 76) u107 107),Z1342,Z1342⟩,⟨Z2215,Z6164,Z2215,Z2215⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7345 u40 40) u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4462,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5465 u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6592,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3325,(R (R (R Z7644 u40 40) u88 88) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z957 u20 20),Z4656,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1712,Z5593,Z1712,Z1712⟩,⟨(R u113 Z2604 113),(R (R Z6858 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3579,(R (R Z7798 u40 40) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1195 u88 88),(R Z4879 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1989,(R Z5775 u107 107),Z1989,Z1989⟩,⟨(R (R Z2837 u103 103) u127 127),Z7213,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4115 u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1368,(R Z5016 u76 76),Z1368,Z1368⟩,⟨Z2279,Z6360,Z2279,Z2279⟩,⟨(R u60 Z3060 60),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z579,Z4518,Z579,Z579⟩,⟨(R u29 Z1504 29),Z5499,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),Z6668,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3372,(R (R Z7687 u64 64) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u84 Z1019 84),Z4704,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1765,(R Z5627 u103 103),Z1765,Z1765⟩,⟨(R u84 Z2664 84),(R Z6916 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3644,(R (R (R Z7814 u40 40) u64 64) u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),Z4804,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z5668,Z1833,Z1833⟩,⟨Z2738,(R (R Z7010 u40 40) u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u84 Z186 84),Z3998,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1227 u20 20),(R Z4962 u76 76),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2156,(R Z5833 u103 103),Z2156,Z2156⟩,⟨Z2893,Z7254,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z408 1),Z4370,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,(R (R Z5045 u76 76) u107 107),Z1406,Z1406⟩,⟨(R u109 Z2322 109),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3195,(R (R (R Z7570 u40 40) u88 88) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4563,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5542,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2527 49),Z6766,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3491,(R (R Z7733 u40 40) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,Z4833,Z1131,Z1131⟩,⟨(R Z1867 u104 104),Z5713,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2772,(R (R Z7099 u40 40) u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u14 Z267 14),Z4044,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1315,(R Z4982 u76 76),Z1315,Z1315⟩,⟨Z2185,Z6052,Z2185,Z2185⟩,⟨Z2978,Z7287,Z2978,Z2978⟩⟩,⟨⟨Z505,Z4422,Z505,Z505⟩,⟨(R Z1434 u20 20),Z5439,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2357 109),(R (R Z6540 u40 40) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3306,(R (R Z7610 u40 40) u104 104),Z3306,Z3306⟩⟩,⟨⟨Z908,Z4614,Z908,Z908⟩,⟨(R Z1655 u80 80),(R Z5564 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2575,(R Z6825 u88 88),Z2575,Z2575⟩,⟨Z3543,(R (R Z7772 u40 40) u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3826,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1158,(R Z4853 u107 107),Z1158,Z1158⟩,⟨Z1957,(R Z5741 u107 107),Z1957,Z1957⟩,⟨(R u63 Z2796 63),Z7154,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z310,(R Z4095 u76 76),Z310,Z310⟩,⟨Z1347,(R Z5002 u76 76),Z1347,Z1347⟩,⟨Z2246,(R Z6188 u88 88),Z2246,Z2246⟩,⟨(R u60 Z3009 60),Z7368,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z567,Z4480,Z567,Z567⟩,⟨(R u93 Z1488 93),Z5474,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2473,(R (R Z6608 u40 40) u104 104),Z2473,Z2473⟩,⟨Z3335,(R (R (R Z7662 u40 40) u88 88) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z962,Z4667,Z962,Z962⟩,⟨Z1736,Z5601,Z1736,Z1736⟩,⟨(R u113 Z2614 113),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3591,(R (R (R Z7802 u40 40) u64 64) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,Z3877,Z139,Z139⟩,⟨(R Z1199 u88 88),(R Z4889 u107 107),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2000 u40 40),(R (R Z5790 u103 103) u107 107),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2841,Z7222,Z2841,Z2841⟩⟩,⟨⟨Z356,Z4320,Z356,Z356⟩,⟨Z1380,(R Z5022 u76 76),Z1380,Z1380⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),Z6392,(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨(R u60 Z3067 60),Z7517,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z583 16),Z4526,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5515 u107 107),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2510 113),Z6692,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3385,(R (R Z7697 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4737 u76 76),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1788,Z5634,Z1788,Z1788⟩,⟨(R u84 Z2673 84),Z6952,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3651,Z7828,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R Z7839 u64 64),(R u1 Z9 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4742 u76 76),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1814 u103 103),Z5648,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2688 49),(R Z6975 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z163,Z3882,Z163,Z163⟩,⟨Z1209,Z4899,Z1209,Z1209⟩,⟨(R u45 Z2084 45),(R Z5803 u107 107),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7235 u88 88),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z365,Z4332,Z365,Z365⟩,⟨Z1386,(R (R Z5029 u76 76) u103 103),Z1386,Z1386⟩,⟨(R u45 Z2302 45),Z6412,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7535,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4534,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u93 Z1530 93),Z5525,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),(R (R Z6723 u40 40) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3434,(R (R Z7708 u40 40) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1096,Z4815,Z1096,Z1096⟩,⟨Z1847,(R Z5685 u103 103),Z1847,Z1847⟩,⟨Z2750,(R (R (R Z7015 u40 40) u64 64) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z4012,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1267 29),(R Z4969 u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2165,Z5848,Z2165,Z2165⟩,⟨(R u113 Z2933 113),(R (R Z7268 u40 40) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4382,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,Z5421,Z1411,Z1411⟩,⟨(R u45 Z2330 45),(R Z6488 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3206,Z7586,Z3206,Z3206⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),Z4572,(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5549,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2532 49),Z6772,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3500,(R (R Z7741 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z4840,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1879 45),Z5723,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2778,(R (R Z7117 u64 64) u88 88),Z2778,Z2778⟩⟩,⟨⟨Z285,(R Z4070 u76 76),Z285,Z285⟩,⟨Z1327,(R Z4987 u76 76),Z1327,Z1327⟩,⟨Z2199,Z6088,Z2199,Z2199⟩,⟨Z2991,(R Z7292 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4444,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5449,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2382,Z6560,Z2382,Z2382⟩,⟨(R Z3314 u127 127),(R Z7631 u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4631 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5573 u107 107),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),Z6834,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3555,Z7780,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1171,Z4866,Z1171,Z1171⟩,⟨Z1970,(R Z5763 u103 103),Z1970,Z1970⟩,⟨(R u63 Z2807 63),(R (R Z7180 u40 40) u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4101 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1355,(R Z5007 u76 76),Z1355,Z1355⟩,⟨(R u60 Z2254 60),Z6212,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R Z7374 u40 40) u104 104),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z572 16),Z4496,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1495 93),(R (R Z5482 u103 103) u107 107),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z6628 u40 40) u64 64) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3352,(R Z7668 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u84 Z971 84),(R Z4686 u107 107),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1755,Z5610,Z1755,Z1755⟩,⟨Z2628,Z6879,Z2628,Z2628⟩,⟨Z3619,(R (R (R Z7807 u40 40) u64 64) u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R Z7850 u64 64),(R u65 Z20 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4746 u76 76),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1820,Z5658,Z1820,Z1820⟩,⟨(R u113 Z2714 113),(R Z6979 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3886,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1216,(R Z4955 u76 76),Z1216,Z1216⟩,⟨(R Z2133 u107 107),(R (R Z5817 u103 103) u107 107),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2871,Z7241,Z2871,Z2871⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4344,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1393,(R (R Z5034 u76 76) u103 103),Z1393,Z1393⟩,⟨(R u109 Z2313 109),Z6428,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7542 u40 40) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4539,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R Z1552 u78 78),Z5532,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2519 113),Z6753,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3455,Z7716,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1111,Z4826,Z1111,Z1111⟩,⟨Z1854,Z5698,Z1854,Z1854⟩,⟨Z2759,Z7028,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z233 65),Z4023,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),(R (R Z4973 u76 76) u107 107),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2174,Z5976,Z2174,Z2174⟩,⟨(R u60 Z2949 60),Z7273,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u14 Z470 14),Z4395,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1416,Z5427,Z1416,Z1416⟩,⟨(R u45 Z2334 45),Z6508,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7599,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4591 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1614 16),Z5554,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u113 Z2552 113),(R Z6805 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3506,(R (R Z7745 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),Z4844,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1920 u103 103),(R Z5728 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2783,(R (R Z7145 u40 40) u104 104),Z2783,Z2783⟩⟩,⟨⟨(R Z294 u78 78),(R Z4083 u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1333,(R Z4993 u76 76),Z1333,Z1333⟩,⟨Z2212,Z6128,Z2212,Z2212⟩,⟨(R Z2996 u124 124),(R (R (R Z7335 u40 40) u88 88) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z534 u15 15),Z4451,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u29 Z1473 29),(R Z5458 u107 107),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2393 45),Z6576,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3318,(R Z7640 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z936,(R Z4643 u103 103),Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5582,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z6854,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3572,Z7792,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1186,Z4874,Z1186,Z1186⟩,⟨(R Z1974 u104 104),Z5770,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7207 u40 40) u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4106 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1359,(R (R Z5013 u76 76) u103 103),Z1359,Z1359⟩,⟨(R u60 Z2259 60),Z6256,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3054 60),Z7393,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4514,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1501 29),(R Z5494 u107 107),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2494 49),Z6656,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3359,(R Z7683 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z988,Z4696,Z988,Z988⟩,⟨Z1761,Z5620,Z1761,Z1761⟩,⟨(R Z2651 u20 20),Z6911,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3639,(R (R (R Z7811 u40 40) u64 64) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1057 29),Z4800,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1827,(R Z5664 u103 103),Z1827,Z1827⟩,⟨Z2731,(R Z7000 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u84 Z179 84),Z3990,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1223 u20 20),(R Z4959 u76 76),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2151,(R (R Z5824 u103 103) u107 107),Z2151,Z2151⟩,⟨(R (R Z2890 u88 88) u104 104),Z7246,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4356,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1400,(R Z5040 u76 76),Z1400,Z1400⟩,⟨(R u109 Z2318 109),(R Z6452 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7547,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4556,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5537,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2524 49),Z6760,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3471,Z7728,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,(R Z4830 u103 103),Z1119,Z1119⟩,⟨Z1864,Z5710,Z1864,Z1864⟩,⟨Z2768,(R (R Z7045 u40 40) u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u14 Z262 14),Z4036,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1304,(R Z4979 u76 76),Z1304,Z1304⟩,⟨Z2178,(R Z6028 u64 64),Z2178,Z2178⟩,⟨(R u60 Z2959 60),Z7283,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u14 Z478 14),Z4406,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u60 Z1426 60),Z5436,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6528,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7607 u40 40) u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z905 u20 20),Z4603,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1645,(R (R Z5560 u103 103) u107 107),Z1645,Z1645⟩,⟨(R u113 Z2556 113),Z6814,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3536,(R (R Z7769 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3818,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1154,Z4850,Z1154,Z1154⟩,⟨(R Z1946 u40 40),Z5736,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2787,(R (R Z7149 u40 40) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4091 u76 76) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1344,(R Z4997 u76 76),Z1344,Z1344⟩,⟨Z2242,Z6172,Z2242,Z2242⟩,⟨(R u60 Z3002 60),Z7351,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u79 Z555 79),Z4464,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1484 93),(R Z5467 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z6596,Z2435,Z2435⟩,⟨Z3328,(R (R (R Z7652 u40 40) u88 88) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z958 u20 20),Z4659,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1723,Z5594,Z1723,Z1723⟩,⟨(R u113 Z2605 113),(R (R Z6859 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3581,(R (R Z7799 u40 40) u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),(R Z4881 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1996,Z5781,Z1996,Z1996⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7214 u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z353,(R Z4116 u76 76),Z353,Z353⟩,⟨Z1369,(R Z5017 u76 76),Z1369,Z1369⟩,⟨(R (R Z2289 u107 107) u124 124),(R (R Z6372 u40 40) u104 104),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨(R u60 Z3061 60),(R Z7505 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z580,Z4519,Z580,Z580⟩,⟨(R u29 Z1505 29),Z5501,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),(R Z6672 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,Z7688,Z3373,Z3373⟩⟩,⟨⟨(R u84 Z1023 84),Z4714,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1770,(R Z5628 u103 103),Z1770,Z1770⟩,⟨Z2666,(R (R Z6924 u40 40) u104 104),Z2666,Z2666⟩,⟨Z3645,(R (R Z7815 u40 40) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3721,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R Z4807 u107 107),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z5670,Z1834,Z1834⟩,⟨Z2743,(R (R Z7011 u40 40) u104 104),Z2743,Z2743⟩⟩,⟨⟨(R Z189 u76 76),Z4000,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1254,(R Z4964 u76 76),Z1254,Z1254⟩,⟨Z2157,(R Z5838 u107 107),Z2157,Z2157⟩,⟨(R u49 Z2895 49),(R (R Z7257 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4374,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5047 u76 76),Z1407,Z1407⟩,⟨(R u109 Z2323 109),(R Z6468 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3198,(R Z7571 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4564,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u93 Z1580 93),(R Z5543 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),(R Z6767 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3493,Z7735,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1139,Z4834,Z1139,Z1139⟩,⟨(R Z1869 u104 104),Z5715,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2773,Z7100,Z2773,Z2773⟩⟩,⟨⟨Z270,(R Z4062 u76 76),Z270,Z270⟩,⟨Z1316,(R (R Z4983 u76 76) u103 103),Z1316,Z1316⟩,⟨Z2187,Z6060,Z2187,Z2187⟩,⟨Z2979,Z7288,Z2979,Z2979⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4426,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1440,Z5441,Z1440,Z1440⟩,⟨(R u109 Z2358 109),Z6544,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3310,(R (R (R Z7611 u40 40) u64 64) u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u84 Z920 84),Z4616,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5566 u107 107),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R Z6827 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3545,(R (R Z7773 u40 40) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3827,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1160,Z4854,Z1160,Z1160⟩,⟨Z1960,Z5743,Z1960,Z1960⟩,⟨Z2797,(R Z7162 u64 64),Z2797,Z2797⟩⟩,⟨⟨Z316,(R Z4096 u76 76),Z316,Z316⟩,⟨Z1348,(R Z5003 u76 76),Z1348,Z1348⟩,⟨(R u60 Z2248 60),Z6192,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3015,(R (R Z7370 u40 40) u104 104),Z3015,Z3015⟩⟩,⟨⟨Z568,(R Z4482 u103 103),Z568,Z568⟩,⟨(R u93 Z1489 93),(R Z5475 u107 107),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6612 u40 40) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3337,(R (R (R Z7663 u40 40) u88 88) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u84 Z967 84),Z4668,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1737,Z5603,Z1737,Z1737⟩,⟨(R u113 Z2615 113),Z6870,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3596,(R (R Z7803 u40 40) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨Z1200,(R Z4890 u107 107),Z1200,Z1200⟩,⟨(R Z2001 u40 40),(R Z5792 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2844,Z7224,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z358 16),Z4322,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1382,(R (R Z5023 u76 76) u107 107),Z1382,Z1382⟩,⟨(R (R Z2294 u76 76) u124 124),Z6396,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z3068 60),Z7518,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z584 16),Z4527,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1509 29),Z5516,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z6696,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3413,Z7703,Z3413,Z3413⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4738 u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1789,(R Z5638 u107 107),Z1789,Z1789⟩,⟨(R Z2675 u124 124),Z6956,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3656,(R Z7829 u64 64),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33356 ok33356)
