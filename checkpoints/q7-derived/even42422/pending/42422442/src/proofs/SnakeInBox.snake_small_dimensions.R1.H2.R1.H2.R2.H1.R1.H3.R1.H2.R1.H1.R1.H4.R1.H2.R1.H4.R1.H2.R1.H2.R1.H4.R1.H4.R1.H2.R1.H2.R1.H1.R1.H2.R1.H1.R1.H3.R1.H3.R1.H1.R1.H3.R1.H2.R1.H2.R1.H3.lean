import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s24169 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 5637734424) (lf 90117) (lf 90117)) (node (lf 35737953542169) (lf 131948912214088) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990887) (lf 127550328799264) (lf 1990887) (lf 1990887)) (lf 3490133)) (node (node (lf 46732801155093) (lf 1080950779504295966) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115624304824) (lf 1130512369127571492) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906726059) (lf 9076897053841562697766) (lf 15906726059) (lf 15906726059)) (lf 105564055535640)) (node (node (lf 12148121765) (lf 8265105209906579554348) (lf 12148121765) (lf 12148121765)) (node (lf 1062962225558880396) (lf 140754334580840) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7852433461) (lf 9003074066341757288518) (lf 7852433461) (lf 7852433461)) (lf 95663149309998)) (node (node (lf 7583834159) (lf 98961684283444) (lf 7583834159) (lf 7583834159)) (node (lf 1777878) (lf 1044913185855504398) (lf 1777878) (lf 1777878)) (lf 3424537) (lf 117653516222531))) (node (node (node (lf 2617368583) (lf 1008923970718318616) (lf 2617368583) (lf 2617368583)) (node (lf 11584834534455200006170) (lf 1080981565829988436) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7315693605) (lf 140753998102560) (lf 7315693605) (lf 7315693605)) (lf 3162467)) (node (node (lf 118209782145171) (lf 7084333445201925619756) (lf 118209782145171) (lf 118209782145171)) (node (lf 42336097181701) (lf 1130533259983028262) (lf 42336097181701) (lf 42336097181701)) (node (lf 8855504637150434525356) (lf 1062950674377605176) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 774708756708950046)) (node (node (lf 1368229) (lf 7527136368864564609070) (lf 1368229) (lf 1368229)) (node (lf 62127843434573) (lf 1107962482066194444) (lf 62127843434573) (lf 62127843434573)) (node (lf 135805928259798) (lf 1108016358136594512) (lf 135805928259798) (lf 135805928259798)) (lf 864791194952532022)) (node (node (lf 29140480991253) (lf 100060793208886) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728715) (lf 9003074038853966594068) (lf 1728715) (lf 1728715)) (lf 3326247) (lf 1080950779503951896))) (node (node (node (lf 1207006484530044938) (lf 783713201815928862) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 4094074925) (lf 1130512367651176462) (lf 4094074925) (lf 4094074925)) (node (lf 7449944167) (lf 9002902910864219226148) (lf 7449944167) (lf 7449944167)) (lf 3252619)) (node (node (lf 14765162636) (lf 8855247897879028072492) (lf 14765162636) (lf 14765162636)) (node (lf 15436669122) (lf 138001863278660) (lf 15436669122) (lf 15436669122)) (node (lf 1080995317913796782) (lf 118760409792580) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 86867056287774)) (node (node (lf 15772016811) (lf 95663149400110) (lf 15772016811) (lf 15772016811)) (node (lf 1089988771729391762) (lf 1044912086343876620) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 208914994790460) (lf 9076861061328427384936) (lf 208914994790460) (lf 208914994790460)) (lf 105564055699520)) (node (node (lf 9002857885867424759972) (lf 1080963973643927606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510338127) (lf 1153052356557783062) (lf 6510338127) (lf 6510338127)) (lf 3375425) (lf 918829986595848216))) (node (node (node (lf 10671480971) (lf 819741998834958366) (lf 10671480971) (lf 10671480971)) (node (lf 516151) (lf 1130534358420930582) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 828753596270444582) (lf 16040911015) (lf 16040911015)) (lf 3383707)) (node (node (lf 53330676293663) (lf 94563235069996) (lf 53330676293663) (lf 53330676293663)) (node (lf 59928551710789) (lf 1130538759688732742) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192107241) (lf 1153051260133146692) (lf 132507192107241) (lf 132507192107241)) (lf 918841537910636588)) (node (node (lf 1433647) (lf 864790089333997620) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672326) (lf 972867688995258382) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195139) (lf 112155421147171)) (node (node (lf 135802102669479) (lf 1008911876090347584) (lf 135802102669479) (lf 135802102669479)) (node (lf 12986944728738600452128) (lf 107757508788256) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3408201) (lf 100060390408216)))) (node (node (node (node (lf 1335435) (lf 112155421147160) (lf 1335435) (lf 1335435)) (node (lf 11511056563710617616408) (lf 1008918473160114252) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1925315) (lf 135247849717792) (lf 1925315) (lf 1925315)) (lf 3490135)) (node (node (lf 1237015) (lf 8265060166213724373022) (lf 1237015) (lf 1237015)) (node (lf 140750441922744) (lf 1130531060825522212) (lf 140750441922744) (lf 140750441922744)) (node (lf 62129722712141) (lf 972885284000137272) (lf 62129722712141) (lf 62129722712141)) (lf 13086818328)) (node (node (lf 1368103) (lf 7527082325669036064814) (lf 1368103) (lf 1368103)) (node (lf 61028331806791) (lf 1130537662861443182) (lf 61028331806791) (lf 61028331806791)) (node (lf 134706416615604) (lf 129756868477008) (lf 134706416615604) (lf 134706416615604)) (lf 819754099167117364)) (node (node (lf 167133284139054) (lf 1080962874132299828) (lf 167133284139054) (lf 167133284139054)) (node (lf 761939) (lf 1071975468100337678) (lf 761939) (lf 761939)) (lf 3473695) (lf 1008923970718318659))) (node (node (node (lf 4765048839) (lf 7084324430306089467934) (lf 4765048839) (lf 4765048839)) (node (lf 2056381) (lf 1130493675819008012) (lf 2056381) (lf 2056381)) (node (lf 15906709733) (lf 828752496758816804) (lf 15906709733) (lf 15906709733)) (lf 3178857)) (node (node (lf 117659959222418) (lf 783720898799976492) (lf 117659959222418) (lf 117659959222418)) (node (lf 97926681115941660810297348) (lf 140754334040102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 8707908139066776682552) (lf 1957999) (lf 1957999)) (lf 810737553727979550)) (node (node (lf 1908903) (lf 8265006131814288850990) (lf 1908903) (lf 1908903)) (node (lf 53331750395977) (lf 738667310071709708) (lf 53331750395977) (lf 53331750395977)) (node (lf 135805122822326) (lf 1071984269159415912) (lf 135805122822326) (lf 135805122822326)) (lf 963877534855512118)) (node (node (lf 64324987297813) (lf 1080963973643829302) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810525) (lf 9076626829067826954262) (lf 1810525) (lf 1810525)) (lf 3244337) (lf 864785690750451736))) (node (node (node (lf 13758472331) (lf 6715425577628246376478) (lf 13758472331) (lf 13758472331)) (node (lf 12953559213) (lf 1130534357884059662) (lf 12953559213) (lf 12953559213)) (node (lf 7986864231) (lf 1071946878650286116) (lf 7986864231) (lf 7986864231)) (lf 3449251)) (node (node (lf 1302559) (lf 819749695416352812) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 1130533261996294212) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407344877742) (lf 1098986069003206724) (lf 131407344877742) (lf 131407344877742)) (lf 1008893184392585246)) (node (node (lf 3020201997) (lf 1008901980485746734) (lf 3020201997) (lf 3020201997)) (node (lf 64327135043605) (lf 1062968268711362572) (lf 64327135043605) (lf 64327135043605)) (node (lf 210014640652382) (lf 1153052362329145452) (lf 210014640652382) (lf 210014640652382)) (lf 1008911880586788928)) (node (node (lf 1499191) (lf 918839882200711232) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 1062939679260966944) (lf 778327) (lf 778327)) (lf 3547567) (lf 1008901980485435416))) (node (node (node (lf 95668115988618) (lf 8855256897381701435422) (lf 95668115988618) (lf 95668115988618)) (node (lf 12953575607) (lf 138001863180320) (lf 12953575607) (lf 12953575607)) (node (lf 1908841) (lf 8707745999584586399782) (lf 1908841) (lf 1908841)) (lf 3506559)) (node (node (lf 352291) (lf 1080958476085690412) (lf 352291) (lf 352291)) (node (lf 59928551661581) (lf 138004547862608) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507124990184) (lf 1044943972181082182) (lf 132507124990184) (lf 132507124990184)) (lf 963864889196724268)) (node (node (lf 61026049810471) (lf 7896071253637961613364) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804250415315) (lf 972868788506902542) (lf 135804250415315) (lf 135804250415315)) (lf 3416479) (lf 963882476215304259)) (node (node (lf 9076653869361651925158) (lf 1080969471202066496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345474265) (lf 1071964470836232224) (lf 141302345474265) (lf 141302345474265)) (lf 3391821) (lf 963870381587218456)))) (node (node (node (node (lf 106663500726410) (lf 1080976068271767576) (lf 106663500726410) (lf 106663500726410)) (node (lf 12953526453) (lf 8265105227498765598796) (lf 12953526453) (lf 12953526453)) (node (lf 8929278100447367282850) (lf 17181638688) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490139)) (node (node (lf 47832447000599) (lf 1008893184392675358) (lf 47832447000599) (lf 47832447000599)) (node (lf 614467) (lf 1130538757407031332) (lf 614467) (lf 614467)) (node (lf 62129722466349) (lf 1153029269094957112) (lf 62129722466349) (lf 62129722466349)) (lf 5235040280)) (node (node (lf 10847144912192639614982) (lf 7084369475098456277038) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028197556239) (lf 140754334679156) (lf 61028197556239) (lf 61028197556239)) (node (lf 974963) (lf 17181638736) (lf 974963) (lf 974963)) (lf 918833290969448500)) (node (node (lf 7717953587) (lf 864791188845625398) (lf 7717953587) (lf 7717953587)) (node (lf 680011) (lf 9002758786880050085908) (lf 680011) (lf 680011)) (lf 3227941) (lf 819741997224149016))) (node (node (node (lf 9597722763) (lf 774706002963824670) (lf 9597722763) (lf 9597722763)) (node (lf 1466539) (lf 1130533258238197772) (lf 1466539) (lf 1466539)) (node (lf 16443613413) (lf 882795692287361060) (lf 16443613413) (lf 16443613413)) (lf 3457387)) (node (node (lf 31338296188949) (lf 6715425585324827770924) (lf 31338296188949) (lf 31338296188949)) (node (lf 125358017388738) (lf 138003206307896) (lf 125358017388738) (lf 125358017388738)) (node (lf 7449960527) (lf 9076897063737167347768) (lf 7449960527) (lf 7449960527)) (lf 878307491057238046)) (node (node (lf 127555698213028) (lf 95663149350958) (lf 127555698213028) (lf 127555698213028)) (node (lf 12396716465226540220488) (lf 8707691942095406694412) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7986815033) (lf 140753327816812) (lf 7986815033) (lf 7986815033)) (lf 105557948629027)) (node (node (lf 101716973740197) (lf 8265060179407863906358) (lf 101716973740197) (lf 101716973740197)) (node (lf 6241820749) (lf 891795194960723990) (lf 6241820749) (lf 6241820749)) (lf 3359031) (lf 94563637493784))) (node (node (node (lf 13758734477) (lf 810734799580200990) (lf 13758734477) (lf 13758734477)) (node (lf 1548461) (lf 1130531059751780372) (lf 1548461) (lf 1548461)) (node (lf 7986798631) (lf 1062968270321975332) (lf 7986798631) (lf 7986798631)) (lf 3375485)) (node (node (lf 86441664369572064459407374) (lf 864785691287486508) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1477237857751474244) (lf 140754334285892) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 62129856913489) (lf 1071975471724216388) (lf 62129856913489) (lf 62129856913489)) (lf 878300894926897196)) (node (node (lf 130303739125925) (lf 8855446057362144362542) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544308434414017740820) (lf 9076861010750892507148) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720439936224313406) (lf 1153056760912593012) (lf 1720439936224313406) (lf 1720439936224313406)) (lf 112155286896707)) (node (node (lf 30239992635415) (lf 1080969471201968192) (lf 30239992635415) (lf 30239992635415)) (node (lf 778271) (lf 882796790993436704) (lf 778271) (lf 778271)) (lf 3293509) (lf 98960878764056))) (node (node (node (lf 1543675923) (lf 864777995511398430) (lf 1543675923) (lf 1543675923)) (node (lf 12819292319) (lf 138004547862560) (lf 12819292319) (lf 12819292319)) (node (lf 16175145191) (lf 118758396526630) (lf 16175145191) (lf 16175145191)) (lf 107212987154456)) (node (node (lf 1400995) (lf 8265060173910305767468) (lf 1400995) (lf 1400995)) (node (lf 100344827939107644646129676) (lf 17181925456) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1990771) (lf 1044953874094161990) (lf 1990771) (lf 1990771)) (lf 1080958476085649452)) (node (node (lf 855780147877691534) (lf 98961684234292) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 8781478919489890746382) (lf 119311441649815) (lf 119311441649815)) (lf 3383707) (lf 1080976068271767619)) (node (node (lf 9076653868811560468630) (lf 112155823800392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589652184) (lf 108857020432416) (lf 140752589652184) (lf 140752589652184)) (lf 3457359) (lf 918839882200645656)))) (node (node (node (node (lf 2483200005) (lf 131948912164888) (lf 2483200005) (lf 2483200005)) (node (lf 499739) (lf 131948912214094) (lf 499739) (lf 499739)) (node (lf 7047258181) (lf 140753326932000) (lf 7047258181) (lf 7047258181)) (lf 3440993)) (node (node (lf 84023517546404981246148614) (lf 8855401012569777553438) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1663171) (lf 1130512369261789222) (lf 1663171) (lf 1663171)) (node (lf 132507057823917) (lf 8707755016679445807160) (lf 132507057823917) (lf 132507057823917)) (lf 117660831105048)) (node (node (lf 15503646887) (lf 7896026214343152943150) (lf 15503646887) (lf 15503646887)) (node (lf 100949364644900102929465358) (lf 76971182915596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974935) (lf 1071986461069115472) (lf 974935) (lf 974935)) (lf 98966985932852)) (node (node (lf 12282388627) (lf 7896071254737473241142) (lf 12282388627) (lf 12282388627)) (node (lf 1810635) (lf 891794095449096212) (lf 1810635) (lf 1810635)) (lf 3211559) (lf 86866653331480))) (node (node (node (lf 909820592747806859) (lf 6715398556030482104350) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1548349) (lf 137998239006734) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 891802891542118436) (lf 16443547813) (lf 16443547813)) (lf 3285391)) (node (node (lf 253979) (lf 810742496161595436) (lf 253979) (lf 253979)) (node (lf 98531217785703672605851654) (lf 1130538758749208632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110620845065368920025317422) (lf 972886384317087812) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 918841536971112478)) (node (node (lf 11745468587) (lf 918829987132964910) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 9002893890470824935436) (lf 5839167571) (lf 5839167571)) (node (lf 206715971502136) (lf 140753864687732) (lf 206715971502136) (lf 206715971502136)) (lf 918839882200670272)) (node (node (lf 101716973625493) (lf 1008906378532208694) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843421) (lf 1071939182068891670) (lf 1843421) (lf 1843421)) (lf 3359035) (lf 810743593928343576))) (node (node (node (lf 43433863667727) (lf 8855247890182446678046) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362592287) (lf 1130504671606538262) (lf 4362592287) (lf 4362592287)) (node (lf 15638257863) (lf 9076861023945032040484) (lf 15638257863) (lf 15638257863)) (lf 3473789)) (node (node (lf 122058542669974) (lf 7896071249239915102252) (lf 122058542669974) (lf 122058542669974)) (node (lf 1053954476615417994) (lf 1130531063107223622) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584194665) (lf 8707908145663846449220) (lf 7584194665) (lf 7584194665)) (lf 864785690951942188)) (node (node (lf 1062952877763674276) (lf 819754093865517108) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426781003847) (lf 78070694543374) (lf 65426781003847) (lf 65426781003847)) (lf 17248813248) (lf 117660831105096)) (node (node (lf 93696104730989123407855654) (lf 8265060184905422045248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843297) (lf 1071957873766367264) (lf 1843297) (lf 1843297)) (lf 3227975) (lf 963869282075574296))) (node (node (node (lf 14161191059) (lf 918821190503039006) (lf 14161191059) (lf 14161191059)) (node (lf 4362575905) (lf 17181925408) (lf 4362575905) (lf 4362575905)) (node (lf 7449976939) (lf 1044953871946678310) (lf 7449976939) (lf 7449976939)) (lf 95668450738200)) (node (node (lf 55528894341157) (lf 1080958476085739564) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306960629957) (lf 1130533264412213352) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007157) (lf 140751985492038) (lf 2007157) (lf 2007157)) (lf 819750800632234030)) (node (node (lf 1071961176664227982) (lf 918833285667848244) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191327264458147414166) (lf 9002893891570336563214) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195157) (lf 117653516173379)) (node (node (lf 3825655861) (lf 123151745400904) (lf 3825655861) (lf 3825655861)) (node (lf 1990885) (lf 1071965570347876384) (lf 1990885) (lf 1990885)) (lf 3375445) (lf 1008911876090232856))))) (node (node (node (node (node (lf 155659) (lf 117653516124184) (lf 155659) (lf 155659)) (node (lf 4362543157) (lf 1008923970718318664) (lf 4362543157) (lf 4362543157)) (node (lf 1892547) (lf 129749620490272) (lf 1892547) (lf 1892547)) (lf 3359063)) (node (node (lf 10182836929063844724740) (lf 918821190637289502) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1153027620231151800) (lf 90165322481691) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943819) (lf 1153055656166457382) (lf 16040943819) (lf 16040943819)) (lf 107215269134360)) (node (node (lf 15369412773) (lf 8855401020266358947884) (lf 15369412773) (lf 15369412773)) (node (lf 1062970472097464460) (lf 1130534364192292972) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443654372) (lf 9076861042636729712710) (lf 16443654372) (lf 16443654372)) (lf 1008901984982138926)) (node (node (lf 7583834157) (lf 1008905279020580916) (lf 7583834157) (lf 7583834157)) (node (lf 15034163414) (lf 1062927584633421838) (lf 15034163414) (lf 15034163414)) (lf 3490073) (lf 123151745450051))) (node (node (node (lf 4764852231) (lf 1080981565829988376) (lf 4764852231) (lf 4764852231)) (node (lf 1564861) (lf 1080987063388209236) (lf 1564861) (lf 1564861)) (node (lf 7852564549) (lf 7231871364596804927524) (lf 7852564549) (lf 7852564549)) (lf 3195235)) (node (node (lf 118209782210711) (lf 783720897994670124) (lf 118209782210711) (lf 118209782210711)) (node (lf 55531042086981) (lf 1130534359494672422) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080994218401956012) (lf 1071957873766563896) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 774706001822973982)) (node (node (lf 15637733541) (lf 864786791201767470) (lf 15637733541) (lf 15637733541)) (node (lf 53331750412361) (lf 6789140486433576091660) (lf 53331750412361) (lf 53331750412361)) (node (lf 135805928259766) (lf 140753863868496) (lf 135805928259766) (lf 135805928259766)) (lf 918841538581725238)) (node (node (lf 31339638464533) (lf 100061195862070) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056403) (lf 1107967979624333334) (lf 2056403) (lf 2056403)) (lf 3457327) (lf 783720896249823256))) (node (node (node (lf 1207006484530044932) (lf 783713202218582046) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 499765) (lf 137998239399950) (lf 499765) (lf 499765)) (node (lf 7986815079) (lf 118758262308900) (lf 7986815079) (lf 7986815079)) (lf 3375481)) (node (node (lf 14765490324) (lf 7084369473998944649260) (lf 14765490324) (lf 14765490324)) (node (lf 126458200121538) (lf 118760409694235) (lf 126458200121538) (lf 126458200121538)) (node (lf 1080995317913796782) (lf 1044942872669454404) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 963857187447791646)) (node (node (lf 8633859947400709554314) (lf 1008901980485697582) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135158341) (lf 1062926485121794060) (lf 64327135158341) (lf 64327135158341)) (node (lf 208914994659388) (lf 1153051262549065832) (lf 208914994659388) (lf 208914994659388)) (lf 105558753960000)) (node (node (lf 9002857885867424759956) (lf 8265105215404137693238) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794719) (lf 1153056754604359702) (lf 794719) (lf 794719)) (lf 3408193) (lf 95662746484760))) (node (node (node (lf 11745222795) (lf 819741999237611550) (lf 11745222795) (lf 11745222795)) (node (lf 4228243487) (lf 1130538756467507222) (lf 4228243487) (lf 4228243487)) (node (lf 16577781959) (lf 972878685722312742) (lf 16577781959) (lf 16577781959)) (lf 3408255)) (node (node (lf 53330676293657) (lf 94563637723180) (lf 53330676293657) (lf 53330676293657)) (node (lf 59928820162629) (lf 140754334302278) (lf 59928820162629) (lf 59928820162629)) (node (lf 141303419363565) (lf 1153055658179723332) (lf 141303419363565) (lf 141303419363565)) (lf 94568939372588)) (node (node (lf 3154436111) (lf 7527136372163099492404) (lf 3154436111) (lf 3154436111)) (node (lf 12617996332616565440534) (lf 8781388847497343172622) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3293443) (lf 112163272900684)) (node (node (lf 135802102669463) (lf 1080969471202017344) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457250336) (lf 118760409694240) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424585) (lf 918834384642424856)))) (node (node (node (node (lf 1597579) (lf 112155823800344) (lf 1597579) (lf 1597579)) (node (lf 106115288719541) (lf 963882476215369804) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925283) (lf 17180524576) (lf 1925283) (lf 1925283)) (lf 3359067)) (node (node (lf 17044108140551) (lf 8855355976573503766558) (lf 17044108140551) (lf 17044108140551)) (node (lf 140750441906360) (lf 1130533259848810532) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315742765) (lf 8560172056890246201400) (lf 7315742765) (lf 7315742765)) (lf 112161125400600)) (node (node (lf 10846928735012479320070) (lf 810743595673223214) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535523106831) (lf 1130538762373087342) (lf 44535523106831) (lf 44535523106831)) (node (lf 134706416615604) (lf 130856380121168) (lf 134706416615604) (lf 134706416615604)) (lf 864790095440904244)) (node (node (lf 167133284139052) (lf 8265105214304626065460) (lf 167133284139052) (lf 167133284139052)) (node (lf 778323) (lf 9003074035555431710734) (lf 778323) (lf 778323)) (lf 3490079) (lf 774706000279355416))) (node (node (node (lf 1138699) (lf 774706002158518302) (lf 1138699) (lf 1138699)) (node (lf 1564851) (lf 1130511268005314572) (lf 1564851) (lf 1564851)) (node (lf 16443580645) (lf 8707691955289546227748) (lf 16443580645) (lf 16443580645)) (lf 3211625)) (node (node (lf 117659959279767) (lf 7895990184446622285868) (lf 117659959279767) (lf 117659959279767)) (node (lf 97926681115943859833552900) (lf 1130511270958104632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584211023) (lf 8781713129760258621496) (lf 7584211023) (lf 7584211023)) (lf 819744752982736926)) (node (node (lf 1515685) (lf 8855301942174068244526) (lf 1515685) (lf 1515685)) (node (lf 62127843418185) (lf 972867688861040652) (lf 62127843418185) (lf 62127843418185)) (node (lf 1112522164304265398) (lf 1099005866923688040) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 1008906378532012067)) (node (node (lf 93091568025198314593337380) (lf 918834384776822838) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510321749) (lf 7305793441184017317910) (lf 6510321749) (lf 6510321749)) (lf 3391797) (lf 94562832187416))) (node (node (node (lf 13758472331) (lf 7084360459103108497438) (lf 13758472331) (lf 13758472331)) (node (lf 1581245) (lf 1130493676355878932) (lf 1581245) (lf 1581245)) (node (lf 7449927751) (lf 1098968476817162276) (lf 7449927751) (lf 7449927751)) (lf 3539321)) (node (node (lf 18144022421519) (lf 7896026213243641315372) (lf 18144022421519) (lf 18144022421519)) (node (lf 57729796874311) (lf 1130534361507938372) (lf 57729796874311) (lf 57729796874311)) (node (lf 1974385) (lf 1107993268392165444) (lf 1974385) (lf 1974385)) (lf 1080950779504255006)) (node (node (lf 7315234853) (lf 1080959575597416494) (lf 7315234853) (lf 7315234853)) (node (lf 12544308438262509879364) (lf 1098997065730392076) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 210014640652350) (lf 9076897092324469669996) (lf 210014640652350) (lf 210014640652350)) (lf 1008911876090257472)) (node (node (lf 31339772698647) (lf 105558351347776) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376054815) (lf 1098968476816801824) (lf 6376054815) (lf 6376054815)) (lf 3178821) (lf 1080959575597105176))) (node (node (node (lf 1171597) (lf 864777994706092062) (lf 1171597) (lf 1171597)) (node (lf 12953575599) (lf 138001997414432) (lf 12953575599) (lf 12953575599)) (node (lf 7047258185) (lf 9002893904764476096550) (lf 7047258185) (lf 7047258185)) (lf 3539327)) (node (node (lf 417827) (lf 918828887218683948) (lf 417827) (lf 417827)) (node (lf 100344827939109294114947140) (lf 138004682096720) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140753663541484) (lf 1062958370958999622) (lf 140753663541484) (lf 140753663541484)) (lf 1008900885470511148)) (node (node (lf 61026049777679) (lf 8265006135112823734324) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441748119) (lf 7231952417295469838350) (lf 119311441748119) (lf 119311441748119)) (lf 3449251) (lf 1008918477656555596)) (node (node (lf 9076653869361651925142) (lf 8265105220901695832128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709958095064) (lf 1098986069003108384) (lf 123709958095064) (lf 123709958095064)) (lf 3440973) (lf 1008906378532012056)))) (node (node (node (node (lf 1409392645) (lf 5637783576) (lf 1409392645) (lf 1409392645)) (node (lf 105565532897460) (lf 8855401037858544992332) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876069) (lf 1108013059601661984) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 47832447049751) (lf 963857187447930910) (lf 47832447049751) (lf 47832447049751)) (node (lf 680003) (lf 140754334023716) (lf 680003) (lf 680003)) (node (lf 7315497005) (lf 891813886658396216) (lf 7315497005) (lf 7315497005)) (lf 13086867480)) (node (node (lf 88859811120685952352403462) (lf 819750794525327406) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 61028197523471) (lf 140754334695542) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986896983) (lf 1062977062656868432) (lf 7986896983) (lf 7986896983)) (lf 918841538447507508)) (node (node (lf 12282405043) (lf 7527136373262611120182) (lf 12282405043) (lf 12282405043)) (node (lf 12765570287955020955674) (lf 7305793440084505690132) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3309861) (lf 864777994168942616))) (node (node (node (lf 11476770955) (lf 7895981169550786134046) (lf 11476770955) (lf 11476770955)) (node (lf 2056371) (lf 1130534357749841932) (lf 2056371) (lf 2056371)) (node (lf 15906676933) (lf 972885282657959972) (lf 15906676933) (lf 15906676933)) (lf 3195245)) (node (node (lf 10330428900450345598996) (lf 7084360466799689891884) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 15302435010) (lf 1130531062167699512) (lf 15302435010) (lf 15302435010)) (node (lf 61030076637231) (lf 1153055657374416952) (lf 61030076637231) (lf 61030076637231)) (lf 107212987498526)) (node (node (lf 1400875) (lf 1008901980485648430) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771784) (lf 1153022669072302092) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7852597305) (lf 1099009165458571374) (lf 7852597305) (lf 7852597305)) (lf 105557948653632)) (node (node (lf 101716973740181) (lf 8855355989767643299894) (lf 101716973740181) (lf 101716973740181)) (node (lf 761941) (lf 8560181045397803286550) (lf 761941) (lf 761941)) (lf 3424567) (lf 963864884028997656))) (node (node (node (lf 13758734477) (lf 810734799982854174) (lf 13758734477) (lf 13758734477)) (node (lf 1564735) (lf 1130537656821645332) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 1071975469576732708) (lf 6912794663) (lf 6912794663)) (lf 3391869)) (node (node (lf 105014031999119) (lf 7527136367765052981292) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663051) (lf 138001997496390) (lf 1663051) (lf 1663051)) (node (lf 7584211049) (lf 1098997069488488516) (lf 7584211049) (lf 7584211049)) (lf 819749701120606252)) (node (node (lf 130303739125901) (lf 7084369478396991160372) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726246480931749908) (lf 1153055654421626892) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 141303419248833) (lf 112163272884296)) (node (node (lf 65424633258007) (lf 918839882334961728) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101321431) (lf 91264834125856) (lf 15101321431) (lf 15101321431)) (lf 3342661) (lf 918833285130780696))) (node (node (node (lf 5570224147) (lf 7896071241543333707806) (lf 5570224147) (lf 5570224147)) (node (lf 12819226783) (lf 138004682096672) (lf 12819226783) (lf 12819226783)) (node (lf 16175145189) (lf 1044926379995037734) (lf 16175145189) (lf 16175145189)) (lf 94568939094040)) (node (node (lf 1466531) (lf 8855355984270085161004) (lf 1466531) (lf 1466531)) (node (lf 130305886871749) (lf 138004280311912) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986913395) (lf 1062968272603676742) (lf 7986913395) (lf 7986913395)) (lf 1080971124496269356)) (node (node (lf 1071961176664260774) (lf 1008905279020531764) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415255) (lf 972885281181564942) (lf 135804250415255) (lf 135804250415255)) (lf 3522827) (lf 1080976073842098252)) (node (node (lf 1515577) (lf 1008918473160097864) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 118760543928352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178833) (lf 105558351282200)))) (node (node (node (node (lf 4630683653) (lf 117653516222488) (lf 4630683653) (lf 4630683653)) (node (lf 516147) (lf 1008923970718318670) (lf 516147) (lf 516147)) (node (lf 7047258149) (lf 1108016358136594464) (lf 7047258149) (lf 7047258149)) (lf 3490145)) (node (node (lf 84023517546408279781031942) (lf 8855446048566051340318) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1728707) (lf 137999850012710) (lf 1728707) (lf 1728707)) (node (lf 132507057627309) (lf 8781541992974418231352) (lf 132507057627309) (lf 132507057627309)) (lf 123156241842200)) (node (node (lf 127005875364007) (lf 8264961095818015064110) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644899552838074382) (lf 118756651302924) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974903) (lf 1099008059235991632) (lf 974903) (lf 974903)) (lf 963869282075697204)) (node (node (lf 16308953267) (lf 8265006136212335362102) (lf 16308953267) (lf 16308953267)) (node (lf 2056413) (lf 8560181044298291658772) (lf 2056413) (lf 2056413)) (lf 3227943) (lf 86867055984664))) (node (node (node (lf 1155085) (lf 7084333437505344225310) (lf 1155085) (lf 1155085)) (node (lf 4362575925) (lf 1130493675953225742) (lf 4362575925) (lf 4362575925)) (node (lf 15369543845) (lf 972886382169604132) (lf 15369543845) (lf 15369543845)) (lf 3342703)) (node (node (lf 12684796045) (lf 810742496564248620) (lf 12684796045) (lf 12684796045)) (node (lf 98531217821732469624815622) (lf 140754334187576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507192090799) (lf 8707755023276515573828) (lf 132507192090799) (lf 132507192090799)) (lf 86866653634590)) (node (node (lf 11611234443) (lf 7896125293534955274286) (lf 11611234443) (lf 11611234443)) (node (lf 5704933395) (lf 8707754992490189996044) (lf 5704933395) (lf 5704933395)) (node (lf 2056435) (lf 140753998905462) (lf 2056435) (lf 2056435)) (lf 918841539252813888)) (node (node (lf 134702591025301) (lf 1080963973643878454) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810637) (lf 1108004265656238102) (lf 1810637) (lf 1810637)) (lf 3391803) (lf 819750793317302296))) (node (node (node (lf 9961448981879698046982) (lf 7084369466302363254814) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 532543) (lf 1130512368188047382) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 1153055656032239652) (lf 15638257831) (lf 15638257831)) (lf 3506557)) (node (node (lf 122058542669966) (lf 8265006130714777223212) (lf 122058542669966) (lf 122058542669966)) (node (lf 1679437) (lf 1130533262130511942) (lf 1679437) (lf 1679437)) (node (lf 7584194641) (lf 9003056050843736145988) (lf 7584194641) (lf 7584194641)) (lf 878307491996762156)) (node (node (lf 1062944631225090188) (lf 7896026217641687826484) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 47834326425623) (lf 1107963581577822222) (lf 47834326425623) (lf 47834326425623)) (lf 141303352131776) (lf 123158389325896)) (node (node (lf 93696104730989123407855638) (lf 8855355995265201438784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332689952801) (lf 1107986671322202144) (lf 53332689952801) (lf 53332689952801)) (lf 3260743) (lf 1008905279020367896))) (node (node (node (lf 12013723795) (lf 86866653675550) (lf 12013723795) (lf 12013723795)) (node (lf 4362543137) (lf 1130494776941264932) (lf 4362543137) (lf 4362543137)) (node (lf 13355938164705535279146) (lf 1071975469710950438) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 95662008287256)) (node (node (lf 10773348927599370608674) (lf 963864884029325356) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 130305886822541) (lf 1130534363923857512) (lf 130305886822541) (lf 130305886822541)) (node (lf 958549) (lf 8707908146763358076998) (lf 958549) (lf 958549)) (lf 864786796906020910)) (node (node (lf 8781505959233624260750) (lf 7896125296833490157620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 972886380693209102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162391) (lf 123151745400899)) (node (node (lf 35737953558553) (lf 131948912164936) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 1107994367903711264) (lf 1876163) (lf 1876163)) (lf 3391829) (lf 1080969471201902616))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123151745351704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825639449) (lf 1080987063388209224) (lf 3825639449) (lf 3825639449)) (node (lf 1892515) (lf 130849266335776) (lf 1892515) (lf 1892515)) (lf 3408215)) (node (node (lf 12147925139) (lf 918821191039942686) (lf 12147925139) (lf 12147925139)) (node (lf 1153027620231151800) (lf 137999715794980) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943787) (lf 7305793459875714990136) (lf 16040943787) (lf 16040943787)) (lf 4832124952)) (node (node (lf 125906229502117) (lf 8855446056262632734764) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707854107422429315212) (lf 1130537662727225452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 134706416615604) (lf 1153056757825585222) (lf 134706416615604) (lf 134706416615604)) (lf 1008901980485607470)) (node (node (lf 1369155863667130412) (lf 963869282075836468) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1835225) (lf 1071934784022380558) (lf 1835225) (lf 1835225)) (lf 3359007) (lf 123158389325908))) (node (node (node (lf 2617434119) (lf 1080987063388209176) (lf 2617434119) (lf 2617434119)) (node (lf 1548467) (lf 8855446079352376918102) (lf 1548467) (lf 1548467)) (node (lf 7852564517) (lf 747687703466000420) (lf 7852564517) (lf 7852564517)) (lf 3309923)) (node (node (lf 100066162565266) (lf 7527055302971760164908) (lf 100066162565266) (lf 100066162565266)) (node (lf 46734412128261) (lf 1130537658029604902) (lf 46734412128261) (lf 46734412128261)) (node (lf 1067481769849749676) (lf 140749837041720) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 878296495940796446)) (node (node (lf 1515687) (lf 864786791604420654) (lf 1515687) (lf 1515687)) (node (lf 62127843434569) (lf 7231862344203410636812) (lf 62127843434569) (lf 62127843434569)) (node (lf 135805928128694) (lf 140753998102608) (lf 135805928128694) (lf 135805928128694)) (lf 100066497560630)) (node (node (lf 64325255864357) (lf 963870381587365942) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056395) (lf 738672807629848598) (lf 2056395) (lf 2056395)) (lf 3178801) (lf 810742494416699416))) (node (node (node (lf 1155211) (lf 7895990176750040891422) (lf 1155211) (lf 1155211)) (node (lf 499757) (lf 1130531059349127182) (lf 499757) (lf 499757)) (node (lf 7047274567) (lf 1044925280483409956) (lf 7047274567) (lf 7047274567)) (lf 3408249)) (node (node (lf 14765490316) (lf 819749695013699628) (lf 14765490316) (lf 14765490316)) (node (lf 126458200121538) (lf 138003206406212) (lf 126458200121538) (lf 126458200121538)) (node (lf 131957436268718) (lf 1062957271447371844) (lf 131957436268718) (lf 131957436268718)) (lf 963877533244899358)) (node (node (lf 1417261) (lf 1080959575597367342) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 1071933684510752780) (lf 46734814781461) (lf 46734814781461)) (node (lf 208914457788476) (lf 9003083094431732973676) (lf 208914457788476) (lf 208914457788476)) (lf 963875879145463872)) (node (node (lf 9002839869819446395028) (lf 8855401025763917086774) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510338079) (lf 882795691481792544) (lf 6510338079) (lf 6510338079)) (lf 3506497) (lf 95663149137944))) (node (node (node (lf 11745353871) (lf 7896026205547059920926) (lf 11745353871) (lf 11745353871)) (node (lf 516143) (lf 137999715434528) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 882796791798988838) (lf 16577781927) (lf 16577781927)) (lf 3441023)) (node (node (lf 303139) (lf 963864884029227052) (lf 303139) (lf 303139)) (node (lf 44535388872717) (lf 16846094416) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363561) (lf 1153056757691367492) (lf 141303419363561) (lf 141303419363561)) (lf 94568939421740)) (node (node (lf 7449468967) (lf 864790089736650804) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856248672278) (lf 7231871352502177021966) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326211) (lf 112155823800387)) (node (node (lf 135801968320663) (lf 963875879145603136) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401323032608) (lf 1044942872669356064) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3457353) (lf 100060793061400)))) (node (node (node (node (lf 1335443) (lf 963882476215304216) (lf 1335443) (lf 1335443)) (node (lf 12416639157) (lf 1008918473160163404) (lf 12416639157) (lf 12416639157)) (node (lf 1990851) (lf 127557845188640) (lf 1990851) (lf 1990851)) (lf 3391835)) (node (node (lf 30238650343447) (lf 86867056377886) (lf 30238650343447) (lf 30238650343447)) (node (lf 565315) (lf 1130534359360454692) (lf 565315) (lf 565315)) (node (lf 7584194637) (lf 8707746009480191049784) (lf 7584194637) (lf 7584194637)) (lf 112155286855704)) (node (node (lf 10847144912193109418018) (lf 7896017207143898185774) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 61028331806735) (lf 140754334629998) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443539636) (lf 134154915053648) (lf 16443539636) (lf 16443539636)) (lf 864790088998453300)) (node (node (lf 1466419) (lf 8855401024664405458996) (lf 1466419) (lf 1466419)) (node (lf 778315) (lf 9076861011850404134926) (lf 778315) (lf 778315)) (lf 3178789) (lf 783713199668314136))) (node (node (node (lf 1006739467) (lf 7527046288075924013086) (lf 1006739467) (lf 1006739467)) (node (lf 1564843) (lf 137998105182220) (lf 1564843) (lf 1564843)) (node (lf 15638241477) (lf 9002839860469435924516) (lf 15638241477) (lf 15638241477)) (lf 3309929)) (node (node (lf 18143619768341) (lf 8264925065921484406828) (lf 18143619768341) (lf 18143619768341)) (node (lf 125358017388738) (lf 1130512370469748792) (lf 125358017388738) (lf 125358017388738)) (node (lf 7584210991) (lf 9003074058645175894072) (lf 7584210991) (lf 7584210991)) (lf 864780749256523806)) (node (node (lf 1908901) (lf 918829986596061230) (lf 1908901) (lf 1908901)) (node (lf 62128917192781) (lf 7231952416195958210572) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986913385) (lf 1071986468182671468) (lf 7986913385) (lf 7986913385)) (lf 1008906378532118582)) (node (node (lf 93091568025198314593337364) (lf 918834385179476022) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321741) (lf 882787995705966614) (lf 6510321741) (lf 6510321741)) (lf 3424565) (lf 918828887084204056))) (node (node (node (lf 1417357) (lf 810734799177547806) (lf 1417357) (lf 1417357)) (node (lf 12685058221) (lf 1130494775867523092) (lf 12685058221) (lf 12685058221)) (node (lf 7449927719) (lf 1107975676206120996) (lf 7449927719) (lf 7449927719)) (lf 3187075)) (node (node (lf 86441664369572614550798358) (lf 8264961094718503436332) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 57729796874309) (lf 1130537660042870852) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856946281) (lf 1044953873959944260) (lf 62129856946281) (lf 62129856946281)) (lf 783720904101576748)) (node (node (lf 7315234829) (lf 8265105211006091182126) (lf 7315234829) (lf 7315234829)) (node (lf 12544200348022960848916) (lf 9003056020057410568204) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 210014640521278) (lf 1153056760375722092) (lf 210014640521278) (lf 210014640521278)) (lf 1008913531800387648)) (node (node (lf 65424767508519) (lf 105558754000960) (lf 65424767508519) (lf 65424767508519)) (node (lf 778319) (lf 1107975676205760544) (lf 778319) (lf 778319)) (lf 3195205) (lf 819754091852234776))) (node (node (node (lf 1163404) (lf 7527136360068471586846) (lf 1163404) (lf 1163404)) (node (lf 12953575583) (lf 16844980256) (lf 12953575583) (lf 12953575583)) (node (lf 7584161865) (lf 972886382303821862) (lf 7584161865) (lf 7584161865)) (lf 89620801110040)) (node (node (lf 1351843) (lf 918828887621337132) (lf 1351843) (lf 1351843)) (node (lf 100344237589254090412032012) (lf 138005084799056) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140753663541480) (lf 1071965570347958342) (lf 140753663541480) (lf 140753663541480)) (lf 1008900880973979692)) (node (node (lf 91277957943849737030778894) (lf 8855301945472603127860) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610110881943) (lf 7305739393590442262542) (lf 122610110881943) (lf 122610110881943)) (lf 3482023) (lf 1008918473160097859)) (node (node (lf 9076626847213796245654) (lf 8855401031261475225664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140752589668572) (lf 1107993268392067104) (lf 140752589668572) (lf 140752589668572)) (lf 3457357) (lf 1080963973643681816)))) (node (node (node (node (lf 2483134469) (lf 117653516173336) (lf 2483134469) (lf 2483134469)) (node (lf 516157) (lf 8855446073854818779212) (lf 516157) (lf 516157)) (node (lf 7315726437) (lf 1099008059235991584) (lf 7315726437) (lf 7315726437)) (lf 3375457)) (node (node (lf 84022336846697872777953286) (lf 1008893184392724510) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1614019) (lf 1130504672680280102) (lf 1614019) (lf 1614019)) (node (lf 110016382146554406048989228) (lf 972886383511781432) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 5637693464)) (node (node (lf 12282355879) (lf 7527091332868290822190) (lf 12282355879) (lf 12282355879)) (node (lf 100949364644900102929465414) (lf 738667307118886924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986896951) (lf 1071984262045827152) (lf 7986896951) (lf 7986896951)) (lf 98966985883700)) (node (node (lf 12148170899) (lf 864791189248278582) (lf 12148170899) (lf 12148170899)) (node (lf 1827037) (lf 882786896194338836) (lf 1827037) (lf 1827037)) (lf 3326245) (lf 86866250678296))) (node (node (node (lf 13624254603) (lf 8264916051025648255006) (lf 13624254603) (lf 13624254603)) (node (lf 2056363) (lf 1130537656284774412) (lf 2056363) (lf 2056363)) (node (lf 15906676901) (lf 8707745998485074772004) (lf 15906676901) (lf 15906676901)) (lf 3244397)) (node (node (lf 1261038683667218452) (lf 810742495758942252) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1630279) (lf 1130534360702631992) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 1153056756886061112) (lf 7449927759) (lf 7449927759)) (lf 918823944785068062)) (node (node (lf 3154485291) (lf 1080959575597318190) (lf 3154485291) (lf 3154485291)) (node (lf 12396716473473078755400) (lf 972885281047347212) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 206716105818168) (lf 1108016364713328750) (lf 206716105818168) (lf 206716105818168)) (lf 107215269199936)) (node (node (lf 99517816152213) (lf 100061195911222) (lf 99517816152213) (lf 99517816152213)) (node (lf 761933) (lf 8707754997987748134934) (lf 761933) (lf 761933)) (lf 3178809) (lf 1008900880973791256))) (node (node (node (lf 1171471) (lf 7896017198347805163550) (lf 1171471) (lf 1171471)) (node (lf 4362592311) (lf 140754333892628) (lf 4362592311) (lf 4362592311)) (node (lf 16040927463) (lf 9003056033251550101540) (lf 16040927463) (lf 16040927463)) (lf 3416479)) (node (node (lf 104464276177038) (lf 864785691690139692) (lf 104464276177038) (lf 104464276177038)) (node (lf 5302231115) (lf 118760543928347) (lf 5302231115) (lf 5302231115)) (node (lf 7584211025) (lf 1108004268743245892) (lf 7584211025) (lf 7584211025)) (lf 878301994438541356)) (node (node (lf 130304812884133) (lf 819754093060210740) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308438262509764628) (lf 882783596853854222) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 17248944352) (lf 13086867528)) (node (node (lf 65424633159703) (lf 918839882737614912) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321375) (lf 1107976775717404704) (lf 15101321375) (lf 15101321375)) (lf 3162439) (lf 98961281417240))) (node (node (node (lf 10134659219) (lf 8265006123018195828766) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 138005084799008) (lf 1581121) (lf 1581121)) (node (lf 131957033582820) (lf 1062940778772955174) (lf 131957033582820) (lf 131957033582820)) (lf 94562496643096)) (node (node (lf 1351717) (lf 94563637772332) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 138005219836022) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 1071975471858434118) (lf 16577896691) (lf 16577896691)) (lf 810743601377476654)) (node (node (lf 1071952929991475342) (lf 1080962874132201524) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116066455) (lf 8707745986390446866446) (lf 135804116066455) (lf 135804116066455)) (lf 3244301) (lf 5637783619)) (node (node (lf 35737953558581) (lf 1080976068271767624) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892581) (lf 1044943972181000224) (lf 1892581) (lf 1892581)) (lf 3244369) (lf 105558753935384)))) (node (node (node (node (lf 4630814725) (lf 123151745450008) (lf 4630814725) (lf 4630814725)) (node (lf 516123) (lf 1080981565829988430) (lf 516123) (lf 516123)) (node (lf 7852630117) (lf 140753461166112) (lf 7852630117) (lf 7852630117)) (lf 3514795)) (node (node (lf 100615985488019) (lf 6641611587432091074604) (lf 100615985488019) (lf 100615985488019)) (node (lf 1613893) (lf 138003206160422) (lf 1613893) (lf 1613893)) (node (lf 1080994218402152652) (lf 118759604486200) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 123151745310744)) (node (node (lf 1035927981531652258) (lf 8855256906177794457646) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535523156041) (lf 1062926485121400844) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986667575) (lf 1108015258624950352) (lf 7986667575) (lf 7986667575)) (lf 1008905279020490804)) (node (node (lf 16308920467) (lf 8855301946572114755638) (lf 16308920467) (lf 16308920467)) (node (lf 1827019) (lf 1044916484390387732) (lf 1827019) (lf 1827019)) (lf 3260711) (lf 963857187447488536))) (node (node (node (lf 42334217674763) (lf 783713201413275678) (lf 42334217674763) (lf 42334217674763)) (node (lf 4362575917) (lf 1130494775464869902) (lf 4362575917) (lf 4362575917)) (node (lf 9003074085041038983332) (lf 8707755005684329529380) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457393)) (node (node (lf 14832279693) (lf 7896017206044386557996) (lf 14832279693) (lf 14832279693)) (node (lf 98531217821735768159698950) (lf 1130512371275055172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192058031) (lf 8781541999571487998020) (lf 132507192058031) (lf 132507192058031)) (lf 107212987547678)) (node (node (lf 15772000427) (lf 8265060175009817395246) (lf 15772000427) (lf 15772000427)) (node (lf 102158438002440724053245970) (lf 9002902897670079692812) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2056427) (lf 8781713156148537688168) (lf 2056427) (lf 2056427)) (lf 105564055650368)) (node (node (lf 103915996881045) (lf 963870381587464246) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826911) (lf 8781713111068560949270) (lf 1826911) (lf 1826911)) (lf 3522875) (lf 864786790262095896))) (node (node (node (lf 9961593105863866925062) (lf 819741998432305182) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4228309039) (lf 138003206029334) (lf 4228309039) (lf 4228309039)) (node (lf 16577847527) (lf 1153056755543883812) (lf 16577847527) (lf 16577847527)) (lf 3539325)) (node (node (lf 35736342749209) (lf 8855301941074556616748) (lf 35736342749209) (lf 35736342749209)) (node (lf 44535388921925) (lf 1130534361642156102) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161873) (lf 9003074065242245660740) (lf 7584161873) (lf 7584161873)) (lf 94568939323436)) (node (node (lf 1062952877763674252) (lf 8264961099116549947444) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426781003799) (lf 7305649321597894688782) (lf 65426781003799) (lf 65426781003799)) (lf 141303352131776) (lf 131952334995528)) (node (node (lf 93696104730989123407757334) (lf 105558754050112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585320401457348688) (lf 140749836845088) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293511) (lf 1080962874132037656))) (node (node (node (lf 945853788350218387) (lf 86867056328734) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11806208975238779568160) (lf 1130504672546062372) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040960235) (lf 1108004266729979942) (lf 16040960235) (lf 16040960235)) (lf 98966985670680)) (node (node (lf 10773348923200854310916) (lf 1008900880974118956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1062970472097464516) (lf 1130537662458789992) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 958517) (lf 9003056051943247773766) (lf 958517) (lf 958517)) (lf 107214061289518)) (node (node (lf 4362461229) (lf 8265060178308352278580) (lf 4362461229) (lf 4362461229)) (node (lf 15034163414) (lf 8707754993589701623822) (lf 15034163414) (lf 15034163414)) (lf 3277079) (lf 123158389325902)) (node (node (lf 4362543159) (lf 117653516222536) (lf 4362543159) (lf 4362543159)) (node (lf 1876131) (lf 140750776483872) (lf 1876131) (lf 1876131)) (lf 3424597) (lf 112155286896664))))) (node (node (node (node (node (lf 1204363) (lf 131948912115736) (lf 1204363) (lf 1204363)) (node (lf 4362543129) (lf 963882476215320652) (lf 4362543129) (lf 4362543129)) (node (lf 1990891) (lf 134148203872288) (lf 1990891) (lf 1990891)) (lf 3424599)) (node (node (lf 12080816274) (lf 7896125284738862252062) (lf 12080816274) (lf 12080816274)) (node (lf 140750441922748) (lf 138003206144036) (lf 140750441922748) (lf 140750441922748)) (node (lf 1941613) (lf 882806687403638840) (lf 1941613) (lf 1941613)) (lf 4832387096)) (node (node (lf 1026919682631049378) (lf 7084360467899201519662) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1062970472097415308) (lf 140754334613612) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443654324) (lf 127557845188688) (lf 16443654324) (lf 16443654324)) (lf 1080959579020197934)) (node (node (lf 167133283991596) (lf 1008905279020630068) (lf 167133283991596) (lf 167133283991596)) (node (lf 778333) (lf 1044953870336065550) (lf 778333) (lf 778333)) (lf 3408159) (lf 131948912214083))) (node (node (node (lf 4764917767) (lf 6715389548831227346974) (lf 4764917767) (lf 4764917767)) (node (lf 1548459) (lf 137998104789004) (lf 1548459) (lf 1548459)) (node (lf 6778560549) (lf 972868789983297572) (lf 6778560549) (lf 6778560549)) (lf 3342691)) (node (node (lf 117658348609682) (lf 783720898397323308) (lf 117658348609682) (lf 117658348609682)) (node (lf 97926681079912863791333380) (lf 1130538757541249062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080994217999302828) (lf 1098997068683182136) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 783715955963707422)) (node (node (lf 15637880999) (lf 7896071250339426730030) (lf 15637880999) (lf 15637880999)) (node (lf 62128917192783) (lf 7305649320498383061004) (lf 62128917192783) (lf 62128917192783)) (node (lf 1112522164304265398) (lf 1062977069904658536) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 100061195821110)) (node (node (lf 64325255864341) (lf 1008906378532159542) (lf 64325255864341) (lf 64325255864341)) (node (lf 1126021967398977738) (lf 9002839852772854530070) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3211569) (lf 819749693805658136))) (node (node (node (lf 11610988683) (lf 8264925058224903012382) (lf 11610988683) (lf 11610988683)) (node (lf 12953559221) (lf 1130533258372415502) (lf 12953559221) (lf 12953559221)) (node (lf 7047274535) (lf 1062939679261327396) (lf 7047274535) (lf 7047274535)) (lf 3424633)) (node (node (lf 120958896734348) (lf 7527091331768779194412) (lf 120958896734348) (lf 120958896734348)) (node (lf 44535120453701) (lf 1130531062973005892) (lf 44535120453701) (lf 44535120453701)) (node (lf 131957436235950) (lf 1071964470836330564) (lf 131957436235950) (lf 131957436235950)) (lf 1008895937332641822)) (node (node (lf 3020251173) (lf 963865983540953134) (lf 3020251173) (lf 3020251173)) (node (lf 51132995510293) (lf 1098955282677628940) (lf 51132995510293) (lf 51132995510293)) (node (lf 1711431637323710524) (lf 9076870070726705397868) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 963877535526600768)) (node (node (lf 9002857885867424645268) (lf 8855446061760190873654) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6376054863) (lf 90165322481696) (lf 6376054863) (lf 6376054863)) (lf 3522881) (lf 963865983540641816))) (node (node (node (lf 96217938911371) (lf 8264961087021922041886) (lf 96217938911371) (lf 96217938911371)) (node (lf 516127) (lf 137999849668640) (lf 516127) (lf 516127)) (node (lf 15503777959) (lf 972885282792177702) (lf 15503777959) (lf 15503777959)) (lf 3473791)) (node (node (lf 319523) (lf 1008900880974020652) (lf 319523) (lf 319523)) (node (lf 59928820162573) (lf 138004279394384) (lf 59928820162573) (lf 59928820162573)) (node (lf 141303419347177) (lf 118760544010310) (lf 141303419347177) (lf 141303419347177)) (lf 94563637682220)) (node (node (lf 7449468943) (lf 864790090139303988) (lf 7449468943) (lf 7449468943)) (node (lf 119311441748167) (lf 747675608838094862) (lf 119311441748167) (lf 119311441748167)) (lf 3350935) (lf 112163272949836)) (node (node (lf 7010591510958326464662) (lf 1008911876090396736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345490649) (lf 1062957271447273504) (lf 141302345490649) (lf 141302345490649)) (lf 3375437) (lf 100061195714584)))) (node (node (node (node (lf 1597587) (lf 1008918473160097816) (lf 1597587) (lf 1597587)) (node (lf 12953526455) (lf 1080976068271833164) (lf 12953526455) (lf 12953526455)) (node (lf 1990819) (lf 135254426697760) (lf 1990819) (lf 1990819)) (lf 3440987)) (node (node (lf 47830836387863) (lf 963857187447881758) (lf 47830836387863) (lf 47830836387863)) (node (lf 581699) (lf 1130537657895387172) (lf 581699) (lf 581699)) (node (lf 7584194605) (lf 9002893914660080746552) (lf 7584194605) (lf 7584194605)) (lf 112163272884248)) (node (node (lf 10847144907794593103878) (lf 8264952088618760306734) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 61028197556295) (lf 1130538762775740532) (lf 61028197556295) (lf 61028197556295)) (node (lf 2023543) (lf 135254426697808) (lf 2023543) (lf 2023543)) (lf 98966985834548)) (node (node (lf 3691421747) (lf 8855446060660679245876) (lf 3691421747) (lf 3691421747)) (node (lf 778267) (lf 738671708118220820) (lf 778267) (lf 778267)) (lf 3195173) (lf 810734797835190296))) (node (node (node (lf 80396297311661228071944203) (lf 774706002561171486) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 2056383) (lf 1130531059214909452) (lf 2056383) (lf 2056383)) (node (lf 15638241445) (lf 7305793448880598712356) (lf 15638241445) (lf 15638241445)) (lf 3342697)) (node (node (lf 31338296188951) (lf 8855220876281263800364) (lf 31338296188951) (lf 31338296188951)) (node (lf 13691822274) (lf 138001057972280) (lf 13691822274) (lf 13691822274)) (node (lf 62129856700463) (lf 9076861034940148318264) (lf 62129856700463) (lf 62129856700463)) (lf 864777994370547742)) (node (node (lf 1908921) (lf 95662746697774) (lf 1908921) (lf 1908921)) (node (lf 12396644407632502292552) (lf 828739302619283468) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7986913337) (lf 1108015265201700972) (lf 7986913337) (lf 7986913337)) (lf 1080963977066709046)) (node (node (lf 93091568025198314593222676) (lf 7896125297933001785398) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 794717) (lf 8560172038198548529174) (lf 794717) (lf 794717)) (lf 3522869) (lf 94563234840600))) (node (node (node (lf 1679501) (lf 7527082316872943042590) (lf 1679501) (lf 1679501)) (node (lf 1548469) (lf 1130504671472320532) (lf 1548469) (lf 1548469)) (node (lf 7986798663) (lf 140748494864420) (lf 7986798663) (lf 7986798663)) (lf 3219847)) (node (node (lf 86441664369572614550798350) (lf 8855256905078282829868) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12101532530700077023300) (lf 1130538759554515012) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7584211053) (lf 1062968272469459012) (lf 7584211053) (lf 7584211053)) (lf 810742501865848876)) (node (node (lf 59926403915789) (lf 8855401021365870575662) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879316) (lf 9003074034455920082956) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 210014103650366) (lf 9076897093423981297774) (lf 210014103650366) (lf 210014103650366)) (lf 112161125400648)) (node (node (lf 65424767508503) (lf 1008911876090298432) (lf 65424767508503) (lf 65424767508503)) (node (lf 6375989279) (lf 828753594659684384) (lf 6375989279) (lf 6375989279)) (lf 3227973) (lf 864790088797028376))) (node (node (node (lf 1204243) (lf 864777995108745246) (lf 1204243) (lf 1204243)) (node (lf 12819292335) (lf 138004279394336) (lf 12819292335) (lf 12819292335)) (node (lf 13282160193960349040712) (lf 8707755006783841157158) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 86865915133976)) (node (node (lf 1368227) (lf 7896125292435443646508) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947084) (lf 138005219033168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140753663525096) (lf 1098987168514834502) (lf 140753663525096) (lf 140753663525096)) (lf 1008913530458210348)) (node (node (lf 131403384938639) (lf 98961281581108) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415303) (lf 828740402130911246) (lf 135804250415303) (lf 135804250415303)) (lf 3547567) (lf 1008918479804039244)) (node (node (lf 9076653869361651826838) (lf 8855446067257749012544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589668568) (lf 140750642249760) (lf 140752589668568) (lf 140752589668568)) (lf 3359055) (lf 105557948629016)))) (node (node (node (node (lf 4630618117) (lf 123151745400856) (lf 4630618117) (lf 4630618117)) (node (lf 499763) (lf 123151745450062) (lf 499763) (lf 499763)) (node (lf 7852597349) (lf 1108015258624950304) (lf 7852597349) (lf 7852597349)) (lf 3408225)) (node (node (lf 84023517438318590189256710) (lf 1080950779504394270) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1630403) (lf 1130511269750145062) (lf 1630403) (lf 1630403)) (node (lf 132507057873069) (lf 8560181064089500958776) (lf 132507057873069) (lf 132507057873069)) (lf 117653516083224)) (node (node (lf 15503581351) (lf 819750794927980590) (lf 15503581351) (lf 15503581351)) (node (lf 100948774286038799349235726) (lf 882782497342226444) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 974951) (lf 1099005860212703312) (lf 974951) (lf 974951)) (lf 98961281540148)) (node (node (lf 16308936883) (lf 864791189650931766) (lf 16308936883) (lf 16308936883)) (node (lf 1810643) (lf 8560172037099036901396) (lf 1810643) (lf 1810643)) (lf 3162407) (lf 918821190502694936))) (node (node (node (lf 13624270987) (lf 6641611579735509680158) (lf 13624270987) (lf 13624270987)) (node (lf 1126004373065187498) (lf 140754333827084) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16443547845) (lf 1153029267752779812) (lf 16443547845) (lf 16443547845)) (lf 3211631)) (node (node (lf 1261038684137005076) (lf 7527082324569524437036) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 47834058006599) (lf 1130537659237564472) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449731119) (lf 891820483728162884) (lf 7449731119) (lf 7449731119)) (lf 918821190502998046)) (node (node (lf 3020251147) (lf 918829986730311726) (lf 3020251147) (lf 3020251147)) (node (lf 1728595) (lf 8707745985290935238668) (lf 1728595) (lf 1728595)) (node (lf 206716105719864) (lf 1108019663248212084) (lf 206716105719864) (lf 206716105719864)) (lf 918839888039215168)) (node (node (lf 103916265447589) (lf 963870381587415094) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101305037) (lf 1044917583902015510) (lf 15101305037) (lf 15101305037)) (lf 3277113) (lf 1080958476085461016))) (node (node (node (lf 43432789794827) (lf 8264952079822667284510) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362592303) (lf 137998775877654) (lf 4362592303) (lf 4362592303)) (node (lf 16577798375) (lf 9003074047650059616292) (lf 16577798375) (lf 16577798375)) (lf 3441021)) (node (node (lf 122056462221454) (lf 864785692092792876) (lf 122056462221454) (lf 122056462221454)) (node (lf 13758980235) (lf 138003206422598) (lf 13758980235) (lf 13758980235)) (node (lf 62129722695761) (lf 140751985475652) (lf 62129722695761) (lf 62129722695761)) (lf 864785697394393132)) (node (node (lf 846771849111306380) (lf 7527091336166825705524) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 891790796242812942) (lf 1761367) (lf 1761367)) (lf 17248944320) (lf 5637734467)) (node (node (lf 93694038668630720082395158) (lf 7896125303430559924288) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14967038111) (lf 882806686598234144) (lf 14967038111) (lf 14967038111)) (lf 3211591) (lf 98961684070424))) (node (node (node (lf 12013707411) (lf 8855301933377975222302) (lf 12013707411) (lf 12013707411)) (node (lf 4362592289) (lf 138005219033120) (lf 4362592289) (lf 4362592289)) (node (lf 1925227) (lf 1071947978161913894) (lf 1925227) (lf 1925227)) (lf 107213926793240)) (node (node (lf 29140078338053) (lf 963864884029276204) (lf 29140078338053) (lf 29140078338053)) (node (lf 130305886871693) (lf 17181925592) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880275) (lf 1108004268877463622) (lf 16577880275) (lf 16577880275)) (lf 810743594935025710)) (node (node (lf 1071961176664260750) (lf 918833285265195060) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571270) (lf 8781532962685419290638) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244303) (lf 13086916686)) (node (node (lf 31339772813337) (lf 5637783624) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925349) (lf 1062958370958917664) (lf 1925349) (lf 1925349)) (lf 3293523) (lf 963875879145439256)))) (node (node (node (node (lf 1543626759) (lf 131948912214040) (lf 1543626759) (lf 1543626759)) (node (lf 417835) (lf 1080987063388209230) (lf 417835) (lf 417835)) (node (lf 7315693637) (lf 1108019656671526944) (lf 7315693637) (lf 7315693637)) (lf 3539297)) (node (node (lf 118208171532435) (lf 6715398563727063498796) (lf 118208171532435) (lf 118208171532435)) (node (lf 46734412161093) (lf 1130531060959739942) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080994218402152620) (lf 1044936275599687736) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 123158389325848)) (node (node (lf 12416508069) (lf 864786790799114286) (lf 12416508069) (lf 12416508069)) (node (lf 53331750412365) (lf 1098955282677235724) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986667575) (lf 1099009158747635792) (lf 7986667575) (lf 7986667575)) (lf 1008913530995081268)) (node (node (lf 1482805) (lf 918834384642572342) (lf 1482805) (lf 1482805)) (node (lf 2056415) (lf 1071938082557263892) (lf 2056415) (lf 2056415)) (lf 3309863) (lf 1008893184392282136))) (node (node (node (lf 9887797121270128132100) (lf 7527055295275178770462) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 532541) (lf 1130511268139532302) (lf 532541) (lf 532541)) (node (lf 1892455) (lf 8781541981979301953572) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 12617678988) (lf 8264952087519248678956) (lf 12617678988) (lf 12617678988)) (node (lf 14362927298) (lf 107757508788251) (lf 14362927298) (lf 14362927298)) (node (lf 131957436268774) (lf 9002902928456405270596) (lf 131957436268774) (lf 131957436268774)) (lf 89620801552414)) (node (node (lf 11745452171) (lf 8855355985369596788782) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 118756651696140) (lf 14430134419) (lf 14430134419)) (node (lf 208914994790492) (lf 9003074085033454960744) (lf 208914994790492) (lf 208914994790492)) (lf 107215269249088)) (node (node (lf 6936804533563976614036) (lf 1008906378532257846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510338135) (lf 9076861016248450646038) (lf 6510338135) (lf 6510338135)) (lf 3350935) (lf 95662343831576))) (node (node (node (lf 9961593105864873598982) (lf 7527091324072197799966) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4228309023) (lf 1130531059885998102) (lf 4228309023) (lf 4228309023)) (node (lf 16040911047) (lf 7231952430489609371686) (lf 16040911047) (lf 16040911047)) (lf 3359103)) (node (node (lf 53328528793625) (lf 918828887084433452) (lf 53328528793625) (lf 53328528793625)) (node (lf 59928820162635) (lf 1130537660177088582) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577312605488510992464) (lf 9076861041537218084932) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 918828892922937388)) (node (node (lf 1062952877763625100) (lf 8855256909476329340980) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426780905495) (lf 738668409583337486) (lf 65426780905495) (lf 65426780905495)) (lf 3187075) (lf 131954482479176)) (node (node (lf 101717107859607) (lf 963875879145553984) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348640) (lf 891820483057057824) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3342663) (lf 864791188308672536))) (node (node (node (lf 1220629) (lf 1008893184392626206) (lf 1220629) (lf 1220629)) (node (lf 141300197744825) (lf 1130511269615927332) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906726091) (lf 9076861025044543668262) (lf 15906726091) (lf 15906726091)) (lf 100066497314840)) (node (node (lf 10773348927598900822020) (lf 1080958476085788716) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 990904631520952460) (lf 1130538761970434152) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852433461) (lf 8781713137456840015942) (lf 7852433461) (lf 7852433461)) (lf 95668451049518)) (node (node (lf 7583686701) (lf 8855355988668131672116) (lf 7583686701) (lf 7583686701)) (node (lf 15034163414) (lf 118756785913870) (lf 15034163414) (lf 15034163414)) (lf 3408153) (lf 131954482479182)) (node (node (lf 3825655833) (lf 123151745450056) (lf 3825655833) (lf 3825655833)) (node (lf 1925351) (lf 14496170016) (lf 1925351) (lf 1925351)) (lf 3473749) (lf 5235081240))))))
set_option maxRecDepth 524288 in
private def p24169 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9b406a4e898396397a743c4f50a4500b66228dcd00593a160318010838b2e3c6148c4b038a069c3e84e57815a2f1a016cc45025e00b22b2c0050576395c2b24e8387ae3a0613680da9cff1494626444f81820ee41c2402d9872113c0164e7589c2311a227c129184a30a4014844f174a2f1c0588b8f188601d473a8e6b9cbe387c0e48e6b189939d62298029051e16842df85df057639ce1ab8380805b30e473a8e73174a04a4612802d1651034e12580be805b30a40168b5f178e09ec3f78e7f0456088c06982690fc202940fc81bf0fa139fe6148bc704f636a43f7402d88a600a4073828f02c600b4087805b0b321684064864f0b7e15842ef82bb06ae38bc0538b8f00de004c0024e7d9bfa0aea739c089185204a461281cb18521f845e38e7304f61fba73dc52f189939d60948e749cf3043c0c48e0d9c1a165a73bcd9b189139d66148bc704f630943f7806b16be058c3df826b0502089c0b84e7384d2079c11282809ce3072c08842b1852a0ac2737c37303c602aa70fc0e71c3d39b623c84949ca71164161c297058507be14781d503de397c17dce530bb90ac617d82b09cd70dcc0544dc99b923122734c64f0c460fca70fc4511c3d130e27084550985399e2ed849c9ccb032c5e34e6384f60822730c4f50a41397e07384530221025613d8bc680af025400280c90056015c0348b5e9cbb0dcc2924e5b82c6043a203c45301ce0a3c6cd8525080e0d5c26082bb02c21774729810e9cb30d5c2924e578b7e177a72ac1bb010d394e309859e9ca3039c164828d08de132c2668c491c9e16642d0864f0b7e188c2e685df054e0aec0f7848906ae31341f9845d09e21482727c0e70222071c08781c9189a058422e8d9b080e1302726c45d0a560db620384c886d70db41b583a69c9737f43144e4982ca043a2edc4070a050ace14b82b2889f02bc5e34437852a10da0e3c1d51c85025e14782bb012e071c2ed41ef889e0d7c15d41ed83da08ac0f74e4381ce390a02dc0e702c6043c02d8e478b363916320857685870dc41614e43888e009408841c78c7215f20e2c1c7044a0712720c3d307d5143611f82451165141e28683f90a0d129e003804b1ae5128e25383f7094538fe06080751ae538f62ab83ee9c7710ec08341e583ca078c0984e39899213a271bc2231c6b0f5406d4e338772388a08ec27104e60472718c26f03cd38be03a80a69c5b0fd41fb84c081fb039400a814f01f914a603a80868a4b1494200852887e30ee41f543ef87e20e541f74e2b8cd616f611085c90b7938a60ed86650b6719242d94e2787ea13021bcc5230a4207941bc4e2584d61302711c3d507d53886078813b0021387e0e681109c3b09ac1404e1b88a6386614782b89c2f117c25f4e15851e00a415d4e1381de118420845a98c8216a2708c46f021e383e26386289c1b19342d245f39bfa17ca32fc65f0cc217e2529cab70346294a705c34b1c13195c2fec6490bf9381e14a82b289ef104429d84f7074d381614780e70b2e1754088851d0575194e0ff8207132115a632985690c2e0f7a323c6570a6a15ae2b586469c0708fc2a04e01875e14fa6ffc28d054d37f632685d49bf7274444080dd100d37e607280fc9bef090c2a04df588aa11d26f9c28d08320b341534df18172097c04680cc9bdf02e41318059019d37b628c85489bd7091424985449bd3186c30e85c485170eac1ee42898516088c1444de789060b626f2c3e11bc7153c6f0cd5b0c29160632485809bbf0a5c1ba82c588c60b126eec41b01f9376e0cd82369bb314c463e4dd7832607a26eacc9d1a0e14c46874dd380ea02a22dbc6390b6d374609c81569b9f29241d345d18c2617422c7c64f0b1d373622c82c08b2b01dc11b45678ace16526e5c297057d0b0614b82c09b8f117c23381729b870a5c6e345859b8616126b6c4a902ed16262b685888be335b42f84dc988fa12fa6e3c46705813716077811c814b01d40524dc38cc218526e0c13902ed36fe14b82c49b7b36dc1f04dbb84960a1a2bac6410ae917be33085ee8c6b190431a45af89ea140a2b7c56f0b5d36e632785cc8c071984301456d8ada17c26dbcd630c2d182630e86089b6b15ac3034db3877636c612580c49b5f174430985929aa70eec6a94dad8b9a193c3154dab89fa090c2a14da984960a026d3c13902e5369622b84749b470fd42914da18802101c25f4d9f87ea0fdc25f4d9d879a359a6cdc45d0a4515c62b8865f0a9d18f62b6863c9b33356c3284d97879a12ac2a44d9584920a020bdc1f1046205ea6c9c0f101e608da6c8c203079a096c2558d8d9b1a09f26c7c13902b936366aa854e9b170b5c1d34d898ae216c40ed4d879aee09f26c2c101049a055a2d5c6550b55360e14c829b074d36060c781ac9aff0ce41a74d7d86720d926bdc1931af304e412682369aef358c2e14d75840e080c3e84d73818a030412780869ae310ac23a4437886e0aca6b7c58d098f19342cb44c5898a0ffc26345c78ade171a310c4ab079a146c2a4455f8abe18841f94d6d8c7e199a2d1c63f0b4535ae2568d6987a2153a6b3c4ab0a9d359603a80109ac719543294d618b82357e33085849abb19a42c5c61d0b15356e330865e9ab30a0411281e89aaf084412382809aab197c33085c09aa7014c5a2c25101890f965a184cf16890f8e1f2838707c5) (q (ReplayFast.packedGroup 6 0x16fc2d08e5f01220aec2ee86130c5a11da158c433056107961378d7a810716a40c440139886004c61c8003150a015c0f282c908da30c414a84371c0e0abc6258381070a0ff41fa83f708660b6c04183b70a6614b41ab83d3188e2e946148c4d05eb0da41d382f5165204946128003088a0a3c0a6844f0b3216842cb864f0b7e193431985df0b4a125415e8187096605842648c48889f000c72181c9089d079600980571872044461280971852044c5d281ef189a0794326862908ef000c222834508de3124265845d1c9e0d7c1b6c5bf0b41079600180971852044c5d281ef189a111414785970baa0aec1ab8e790005044e00180751caa312c2968c4d03c60dcc6e9409780ae000c222828f0a6614c46258c4d09ea3a6c6238097174a39c42d085bf0bbe18bc15d846f06ae13341e38c48812f015c001844500ea0dcc04b83c70c9a31243148ea0822304440928c288223015c0018c39088a14cc2988c4b189a39ac2ee86130c5a3a6c6228c46812f039c14785970baa044415d81c906ae02a2041c0750022013c1dd82d70605015e001841308323a3a009c1e5184a025c61c80031886015c1648c3108da000c21b8c4b0a5a31345c78e7b174a01c400981c91c86167431c857d1ce60262009cb8f00e2000c2228113089e16642d085970b36193c2df864d0c8215e42ef85a50aee0db45c78071000611140c482750426067c23b8c4909e22d7c0358b290026020a278c28f062616d415e44779b360fe4703444f81ce043c1b6c16102ca312422e836d1b35044e721859d0c7215f472c809880af025c0f28c25171e30e4089805717490f1e22e852080af000c222828f03de313402b8c4b082e0d14624845d06be16fc2d08e431c9e0724265852508de0d5c73e862886bf000c222862f1b91015e0f78c4d00e2000c222843709ea30c420c801b00ae072473b834581ce0d1202bc003083207bc626844500ae3942089cb8f0112310c00181131d090d1e73d8c4c868b05942698e108573383c237411381ce000c222828f086e30c420c801b02260aec2eb85dd0c9e184c31185cd0c5a11bc26c8c4708ee10c427885028227039c1ab81131cbe072428e8e7e822710dc618801b000610642228a830b321684154864f0b7e144c31185cd0c5e11da02bc0e700061114147862b0c52193c32685610af6165c2ea81130572058402b41e5824a025e04b8c42823b0f0c6f240979852000c61c8097059230c421b8e98812f30a45c78003187211145418097174a0474618841903ca30940738531189a0aa408881c91cb90aa600d828f0b32168432785bf0b9a177c15382a905760ae41a38345078e0b541c9860706c9079604b8ba51852000c0e2ce75000611a41b981e508ca149a08ec4370389025e5c78071011230a40018c39088a3a946128bc7089e2d7c065809706be3134232879501de047406a4e4b9c9611ba227c06b089d3a96001844503de39c42998c4d0b42312c2df84370c5e30c420c801b1ca3394474d8c469b93372423744a78776129a751c6170bf719542fd4ea1899a11ba244c0e702d6043a23bc003051a106415383f308de0b6c23b84cb0912311c218849c9d3f0a341544e9d81ce0442738c0e7088e39c273cce791c85149e00185330a4e13d46254e9b886216ba724c0e71c913a662998c4a8c0f181c324860e9d2f06ec2834e958a5a312a749c4471cb53a4620c844109a611ba742cc4b1cf614b46264e7b83c6397273cc1c90a4939ae0018445051e0aec1ab8e6a9ceb14c46264dc98006132c26c84d31b92311a735c0030a6614c46258c4d09ea39962328520989f10c423e849c988b13642374003988a373400146278b420fcc2df86268c7712e41f986370c9e188a2dac09300bd0aae32786328007000c0978c44813738340c340038006310a04ac0e71cf1000e0018c3880b712e42d085bf0c7500b62168e068007311402d842b1896000c614802d1cf5016e7488003184a30a4229802901ce0a3c622805b16be058c08785a10b2e166c2df864d0c82177c2d28577012a11d422a845718920c4c15e805f06ae032405580a700f607a45e3826904de09ec3de8e2f01622e3a02dce91000630946148c45150a016c03a809b0b2e19342d28e7508ea100c2028011006e0184717836b189e08261f48384813700a4735405b9d22000c6128c29005231145c7802d189a073470f85970c9a16942da8e75178e11d413d80b108020824297819f0a0a312a016c3730701000e7488c251852114c014828f005a31145d281cb1d1216642cb859b0b3a193c32686410c7217342da85770afa3a14209842d085610a46188c4b188e0aac5af81631cca016c02f8003056e026a155c06b178e2ca4057827b002e0ba410484ff05553a167488c25005230a45d28e890b3a18e42be85970c9a16942d085bf0bbe114c1478c451d2631340f6835f057a3a145af8163062602546fa8c489d0b072c6228e7508ea2f1c201840508aa02bc624809902ca01bc74287ba9d273a44612802918522e9474485970c9a1694622845708ea3a4c5af8163012b132c04a4e93988a115c23a8e91184a00a46148ba51d12165c32685a51ceb132c0358bc7165209ec0c4818b02ca053473a8c48812b02540c445b98cc216e41104e9182523112747ce071861396e0738e5a9d1b112c1898e189d17) (ReplayFast.packedGroup 6 0x4f424e4c17896e34ca5e3c26701a215345dfc0890a1e07aa5d2c11502e12e3e1dc8db0971b0ee40624b63884e2a0a307c453021d0d4e1b485f906a50d261a4860e85f70d5c0e482fa96bb132c2624b5190320c7c412464f88362a0a153c035054d192621d8e0689a31104268830916b919062128a828c63113472445d3834a174a2fbc4271bfd174e21280fe85b3064c0f5401f85b217dc681806b1a3a2e343188d2f05b217dc68185d3195e04bc6a0812518fe01ac5c685e50b3639140b18c17003e193a2fbc5d3195e17dc0978d408bef0b642e98caf024a01ac63f8d1d171a0b2c2e442d98ba632bc0928c7f05b22efc012812f1a82111c0958c5916a200540a485770b1a131c08781651a8e163c3158649012e340c68e85f589ba0b2c23742d996a2174c6578d2f025604bc0928c591a8231fc20d8149088e2a0c2c8858f0b5218ac68e84dd08de061c16581651a06351c1b882d88ba73474320812d0252316463f85f5171a01ac5a8806f182e052413d85f719be0c042e982e511a607fc10288b7118e19861348d568bef00b432045f59a3a34bc32085f70bea00840b185df182e09ec0658095177e1984729842d1a06337c16385c896bf032c42d4b5d9c963862594cdff1b5a11ba320cd411a3a2ca462c8641024231fa320c5331a9610dc66f85f7059a13742408b51060e1902594c5f70a66352c21b8cdf059a13742f1862b0b1e192400e8a8581fe067c28345f7950a350422084450bed2a160948c7f08a611342fbc5f71a052a0e00a81491bf1198626a8d470c1a353232ac02503963a72327cbbf0c9b0dc46e546498832105c66f84371a9519060358b8c8c7f17f41c9463984d6355a319c58f0c5611ba2fac30b0be918c618685f686670c2c19945d399be03d45a8806f0602052417287ac8acf174c2b380fe8c1b1154306462f84920a04316c22d02b917de04b8d468beb373468145d9849e11ae1dd80c2860f111c2fa430186020e64183436d88a600a40b2830906d90cc622282cb1c3217646fe846b0c520cc2038c07500e238ba240c5f70bb9054e13881ea8067054c2408032850709a4141462587be0d0430b46238a322052242c3ff0939017e24280338066050a00fc01f00bd17ce13d85b480bf032c02f432f85c637ca156c2ad0be60cba30ec2270189172601085c88beb179426e85f48bbb005c2ee460f88463a7a17dce9d05f60aea198c33108de0b6c307461b81c621fa309c22303e101760b1805c8c23092c061460f8826026203ec19500f9183627284748c170e741f545cf88d6173a16bc2d70071181e54083a682f709bc0bd4601846207c22fbcdad0bc517d670785e28bdb089c06145e9888a38622f2c0211d25178e20c846e8667111426e8e190be60cca2efc02102c6043c723805e8bbb0b946f9436d86da0ab22ebc433013117561358da88b4316845ae830d187d173602280108b930bd4229816306d916fe6cf8df48b7736841e345b582c602522d8c553051116b61dc80c08b430c2c1848b6280bb0174723810e86db177c1b6810e8b2f30ec1638c328b0711e402d446788ce36fa203c45d080d0de62328378868b111c1a2457d882a31122bdcdd918c507be01481ee8af300a4744457781ca37722b9c3c91bd9033e05c80ce81f7039407d40ff81ca03fa068c0b901a1033605c80cc8217039c08542bb851e0aea087c0e7021d0436073810c857b0a3c15e402f8b9200ba1a3c61d068d158e30e861a8ac3187430045278c3a160a19ec6130679001630980048a27184c2ee444f8c7e113a278c63f0bd9133631f85e4896719242f144958c9216b21a0c6550681088632a822088f719542f443698cc20da223bc6610b6111ae32085f4889f18c423d43f38c4a0fca1c9c60f07250da63058392868f18441c943418c1a0e4a19ec5f7067908862dd8220805f15cc01740058ac6001217ac45300520c2c70c42d988be36fa162c0231d190afe0148e5e855f03b471d40fd884203f2156c0291c350a9e14c8de683ab0f3c6f741c584d636520a1c0f10285057e14c82d8820f03b4083415b852a0aba089c29b0681026614a82ac802708c411681e88007026461c8013005230940018125038a30a204cc003052e02646214111899612fa04cc371057d01c6030801080df056c113815e800701bc0018ba5004e370c61c406f8006370c0094003974a30940888c43004a004c0018057189a01bc2968c4b1cae3a5c5c7406f804a004c02b8c4d03aa000c721859d0c7215f4089809900de01c45c78e551d29044e14b8357057d04466218ba5184a30a400180250026015c73a409788be0b0202bc29706de0b12009c00318720bd400982c9188630c421b8c4b0a6614b41a38c288027310c17a80131852044c5c78057000630e4222828f012e31342968c4b086e30c400d8111184a0d147028c490c9a172c31482a7188a11bc16d8c470996313a1afc40105530fd42814097802630a473d82f480270bd40448013000630e42228a830a6614c40ff8c431896015c21b8c31038a309404b8e5f05522e3a0e2c003038a310a17acba51872000c542835f059211ac2368c4318620a5421b8c4b1c0e0abc1c283810a6614b41fa83f708660b6c1e983b706ae30a462682f5188d0d7e5d28111184a015c61c800303de31340098445051e0d14624845d06be))) (q (ReplayFast.packedGroup 6 0x30c6d9807f007601dc25688a3125a09141da85450cae19642fe84f1126213ec1a7839109aa0bba03bc61b0ade05b44ba80df1a62092c1dc8b8f018636cc6a484cb09460f44133854f0cc6358c5de805f00ee3ae46548ca080ef132c13f8e25098214f411b81b300ee021a712c4cb0946117473d801e9953132c14084dd1952115430683f71c493ae60ff828104d238aa5dec16d0c3615bc4ba80df04ce0f442a786650ad6198c6b1824b1a620ee40618db30996128c68c8eb9195602bc5de80a51d7709a41404eb983e6137429b8e7b841e146c715c8c5133e09146ecc3b50a8936066d9861b02da132c1258d490946360469684d51a1136062658d9f0c1a349c26e8d089a93132c6318dd9098a128c6a44d318996239c6d989f30922155425183851a61281628d818f1c5615324bac7ab1b661ff41da83d11b011d7628c864b8a6a337c2a645a3812615440e8cd5d01a105b630d856f1cf6092c1dc80c300fe1d743d588070aa6318c3ff87bf079e016413384b7026a25d433186670cd216ac2d1858b02da03442d8828703e609a410887e10fa20744120864a92eb154c3ff8c631a961efa3aec61b0ade39ec5c780451b66281447489f50946124c1da82450eba1d7c12583b901860f442a286511ab6312c4d489751d6f02140084975940213ec4ba8507040a083c6564a058772154c5024ead8a362f0a73dce7b11ce092c6d989f307a2091424983b50a8a19446ad8c4b1ada269a73dc3c501be1eac6d987fd075a36062498245049615143288d5b18961f846b6c2691cf521ee02a8d6c909b00ec758456f90f621ac6c088810ade07cc4264da19b3234ba2b7c56f0f2932be1348da88adf3604440887b10d615bc426c84d0b6221fa426c61b1056091443d886b075e3ab443c824b09260a0413483c30a8a32bc42e456f90f621ac2b7820f10b915be43d886b0c3620ac122851b109a3adc27e818f0add360630d882b10f621ac6d08d81109b08444264d8183e6123c12284fd0a82195c24a820f0f2a21746c08eb7810221f275ac24b1d6301fc05f4da18c3620ac247824510f621ac75a828104d609a442e8da10cc6358c75885449b43146c6d04eb590f6092c4354da1907a3684256854a9d6704540b941ab831e07e40d54eb187520ed4062804f10f13abe27e8df69d5b21ec4358db3809e36ca2a3c493076a151a755c3b51bd53aa62b1835505c60f72753c21f028e06aa752c21b03593a8616a82ee9d3713ec29a4e89870234ce1e983ec940b0fb41f783d3070121ee3ca80e310fe0ee430d882b04b605f413d883d140a21f46998b8d0b5a0894111824f00fe213471f887b0a0239fc6f383cd0ca2063c6ad885d0a9a045428781f09a6720ac43e8a05009e21e46f586510cae356c2b584fb0a6a146c42e826f022a34cc2548e890a9d34ce0358178940b0ecc43e464b89fa06b230dca051a661e545a5861a8adf06b429a856f0c953a662fe834e892f126424b84109d2b096c749c3c91c9d3a3e28c8e8d84b61532744c3cd10f53a1627e8e4a9a6728144358d5310f234cc1d483b910fe21f443583c31d123a344268e7f0cb6158c74283dc9d1b1984625885c9d0b3a1443f4e89878619a42b183dd1d0b0c7c43d4e7f848614042a14e7d8c120d9273dc20f050139e630a8d5b1cef0f0c6254e758a3614d2739c3390cbf14641a7865f0a9939c61338e4e9cd70edc1f54e5f9ab6359e1e782671acd3976256854e808f011c0084e598326070a16ec2dd069510ce2198e069caf063c2808de69cab19446ad8e5387a2312a622c3b30a6a31142a143a187420c0a728c2d505d5386e1288e1a9c97063c6f34e49821207626f3c2431c912d2e1288de6940b09445028b4b1bce392a727c5190a99392e3f780e1100939260d684950cae150a723c101038139161248c629c8715ac29b4e3b89fe14d270dc04d017d269628c851b134937d616a83189be7182c1814dd9895a12ac4974c2989f613f44b84b4b940a2d2c40382491bb220141e28c291aa60ea43fe8801065a123427d8e110a7d2d2e5028b4b0492154c14382690fc216c41e8880103e637ca5a5c24907a220146a98c29009a1ff41d4880102b637d414081f3070a13ec70787e10cc2141c3e88b4b19a636ac1728e118cb6158c1ee4e0f8a36340c6254df5849208b4134815d0fc2121c6f7cc4b09f637763318d631c01281606e80df04a237745028def13fe0f446fa828104d2269c702c1ff1be537d610789a707a207cc4ff8df38a36312c27d8d029bdf154c2d88287045a013409581569bdb0ecc6d54a059bb228126f3c3b91851379627d853e940b013405f89ff140a15541c284fb1d2e34e2502ca0507a2099c14081c504d224cc4d384ad011a153c334858b01a201644fc4ddd9b920ee44e74dd9809a2e3a6e4c251185136861328267107931261398c489b2b099c2a68d7b9aba033a6a6c3cd05aa17c26a5c4b70a9d351e3318d419ac636aa699c249185117c62a785f1063134be1d984fb0a8534766cc85429a0714d466fc56b0cc932be6cc8c4a98ff17f41a54c6384d60a1a62cc3b90c21313e28f854c989b0f34625c2610a361532624c0651c69311e0328176988b15ac32b46098c1219a2621c463058130fe32b856b0a7130e61348dba9867057c1d34c318cb213c41774c29809a0312612c157027b) (q (ReplayFast.packedGroup 6 0x140c0e04f0f88e21042786c23102ad3c2e1bf8d3a9e13115c2914eed8796099c62780931dd93c1e1328e929e0b12dc50f41b5836a08da781c1ff0ff13c0609c81711b4e01542548f011b9d15fe2fd857e9e0335742034ef79dee0792768c4991da1076e04681da9dff02240f84efd87a237c277dc25503f609f277cc23f0a853bde2ac8a7882d305a42a54ef58a1e12a42a84ef3820201ba778c49b00dd352e1e68d4a8cd73b6c3354eef9d863bb66ae80cc977f3b0c5df80cc9dd703cc76f411b8236369a760c25b1d8121ee203887b1b9d3ba61748c869d83194432e821f9d823b6a0b4c21f02d207626bccd630a8906560ca8d78988b13ec6224ee7840e07f43f54ee59ac2033a771c35b01b13b8603380108a4f149c2e248f1891e23c276fc1950021065e0cb8236820b04140374daf9b5e37c20d8c1b1046d3b760dc806e9db7171c13e4ed984b2033a76bc271046d3b562468dd882a7064c0a94ed3849e030a768c24d020a12f609c8158862f12ec25e841085d70c5c1754ecf87560d3a753c2411d4d37be1e18dee89a30b2c26845f5888a17d2240c2cd09010c1e16683069cbb099472e4ecd877e35f26cac3d11b29391e1268e469cb7008472d433d85260cf2761c3d11d85313e1308c4e8bef00742fb4deb88ba37aa307c0290c1d0d2600d83488a8f09142a34ecb84da38d2764c3ad065a0f82763c3d10ca2357c6ad80cf1d8b059c2034ec384ce1532718c1151c61313e1e48c4e9d830f446af8d5b019a073c2a64ebf87860f7a75ec117082214ec0cb8d78822f045c25e8da69d73093402681e50736031a754c22d0446056274cc3cb011e033273fc55307d939ee1ef8e719bc215325d2c26f174939be06d80049ccf08c4112810102b1397e11f8d2e9c9f0eec06242f986b20d02179c2f305f20e9a71dc36f0a4938ae2188e6685730ae40874dfb803a109c6fc4deb88fa138c2604dbd9b7a15126e7c3d1019d36be6b0827c86670b2c1994c3187a2394c6ae8df08c9f193c5b1c61b030d026e0b2809b0c611ff6269875e8f57007421387ab16c51bf618986fc80bb008402e47ab9b5e37fa319c64f083618ca261c47d09851cce0ab84a28e6335bc318468780520d12342c47d1c2507860f085228cbf0ffc252461b8b1e169a2e5c3c500ed15be0b28dce8ac3096413e45098c6615da227c0f101de05c2200c22901890d6e04f8010867704fc0bb42a5852a0a6417e42a3878639dc6f083de832309c41eb80a301b104de20080f787ea142203bc0cf007b16141ef402f81c219c2002c0050c3615bc06e87ab047a096403b831705d60ee4400802f0b5a030c027824f0ffa124c3e885010a8e19446ad87ff007a0f44727402f8ade001406e807701ee1ff4027880107660c5c1758b8d049e1f4473f8657092a140403f861b0f5608f40178d75029606ba017c56f000a037403b80f70ffa013c017880107660c5c1758b8d049e1f4473f8657092a1404113822300fe186c3d5823d0a0e35d40c18de7035e05f46fd818f02921efc3f08b4f022a138c0b940f780fe15bc00280dd100209641d880f707960ce427d865e81ef03dc2b7800501ba200401e87fe81f304540ba40f78c3615bc00280dd09261eaa01ec2d50ade0f3c03b831705d6001406e880307a60ec416d861b0f5608f4343868504b202e40c18dfb09f634bc3288d5f1ab60da42a68407066e143c254803d061a0344044837b058237341fa83ff01171294274403d85aa0ec42b0803d00760154036402f8ade001406e8077062e0bac1dc802f0ffa022c6998802811715bc00280dd0ffe0b541e788010c361eac05c833907620d1c32d8dea805f0ee402783ed073a022a002c0770ade0c5c175861b11a20014017408b860610cc17f402f9392013c5c6824f12c216b403f82390fde1cc439984fd040a27341d98d2f1bce195c32c821f032212542fe856b035e0d541a785350a7203dc07c829d1bfe0e44221835b0b96272c2af84b1089d00162b7807707a2099c3f7861b11a20c5c17583b51bd6194432c865d1ab613c4625854d080e26442888517139a13ec4e584a91abe0ed41e882670e621ccc05c82d5096e12c41b4891f067609bc002803b171a089c759400585aa124c1da824501721584178830d054a0a8c06883f30116001409b802e8acb11fc0af4561876a30c42a341d184ce074218bc0df01c21fba175c9cf01ba201201ec2d5079e02e432886591abe17bc1b484f105d60bbc152803d062d0d6e243830086330eb42b08ea882f30c7c4e5417582f208b40ba431781a20c5c18c807306b6009c22585649c4b0eb47088dea9b030f2c7384d6b822a3526009817299bf153466f8d489ad3358c6974d49840638ea698c5191af932a672f85e6977b013c04c4bb5807601fc2d640c1809e03024bac4a9021209ac0b94955875e36aa2d1c3d104ce147c2d1492d9d32195a203c2671ad107762aa828882db098c6b540778c3605b403b8db30367123c24688de80ef092c30d856f02da25d41e88267099636cc2518d8100ee09ac14081f3036624b42a78bbd0cca19a42d9858b041e38ac28d808d03ba007c0688021080e1494737836f176924b626a84cb0946134c0978d12836707cc32886571ab615ac2a7854d0a36134c29c820f042213f44aa40778c3615bc0b6897501be34c412583b9171e) (ReplayFast.packedGroup 6 0x2a7c27b8ad908a600a457f8b5d021e167c2898e1506ae385c6f5c45d1bd5385e54f8afb06da2b9a6f5c53b0a412d760968aff02422a7c29e816102ca2bec55bc45d099110ee29e853b01da0a5421d841089ef04b427b85bb95fe015c57944f7825a04840958297156614f429d822f046603b428781e9078e104421c852f15f9105e0b084c8878f2a7c0e68235045e117c0b98afb02ca244a088c53d074a0e7c1cd80ed02220a5c1e3843b09ee2ada1e3c53d078e2a5455584471d22178c55a84cb1c2d0f1e14b853d074a14ec1cf839b01da0f1c27b841108be105c2988ace882f3a442988b0a878f10d421c83c7088e14cc55243c78afa14cc58241118a7a105c7cc8f9b16ba05846f583c7152e2c242f1845d02210f1e1e38abd0bc6137456943c78a76183c2cf85131c2a0d5c2dd8531078e2b3a2ddc4190bc617d429884cb0b762bba6f5caad155610642fa8aae96bb3e6c6f58aab16ba178a7cdc445088e2a626f5c53d0afa3e6c22e84c10996178c5648deb15a13e6e2988acf15c210642fa8aee9f3314f429d80ed052a10ec208845d156d3e5e54a8b098a622a9a55bcb09157210dc2968ab6961314cc5844b0f8a622bd2584c4370a622c3a20bc417155a2b747488533157a10dc56f4417882e2ad42998b091f2e10dc5654f97883217d45754417888a134c748846f082e3e5c54b836d15813e5e7cb836d086e2bb27cbc437154935be2298e5b1ade37ea7cac02905713e4e0a58df89f2300840b182b89657052c595461b8c36062a7c7c32d091a36f215cc44705713afe12d83af1d7d3e36256811c9f1709142478dbc9f1303640024e6383fa3d12706c3d504da0362688c0af1cc5335e66b8cf8830b00a40b286311c1a061266bccd7058e34427c3c04f060138562298e149f0b06940a580fa8abf112c2af4f83834a33227c0c3c507c237847614e71878639c27bfc05100dd38c61368e309efb023412f803c9e9f063c7a74ebf847e3afc73d86170c3e358c2e38ef90a5e09f2170c6471df1086627d83b506720efc14586150c2e17ec6b1834b0a8614fc10c82e106d124b66f6850112593dee13380d09e37099473d4d59841e3562199c02306653a6606e8e9894370f0c50d4d4b84ca352a5e3c3d1178d39ce1e48e729b7b0ebc6de4cdf84b6337a0d8c1b91e3606c27bcc26112213b1e12b8ec69bc70f0c6f183de98f7037c3584b6998f62da40b28b889eef09142a14f7581c619b27b1c0e11ec535e611f8d7883db14840f64e9984b23a62066c0cd07c13dce1fa8dbe9ce339c41f0422b8456088c0e04b1985d22c627b8c25b02390dde14d840d0806148c1bb4f6f9d6e030a7b6c52306f53dae32483009ed3052c0a48b428bb710c42ed84a49dd714745dd4767875a0eac3b34e7b878639ea0e1c24f1dd6070c0e080ed1d6d3ba61dd82fc8cbf0ff420584a48b0b0fd432f41b79dd23282066c585019900f61e2803d019906c60db81b09ecf0efc1ef4edf849e364c76f823698f7059c0b18c7a9ecb03b40798f109c9f013c7274f11881e0ff47884f6381be1a026c3ce5f047e361a7b0cd631d55033e1f08585019d3d7e35c8eab0d4901de1e2825900ed3d6e1d78f5a9ebb08fc6224f5b847e397c2a287b10926202a43dcd5b1abe04e4137887a9ac303746b042d785ae36aa7acce5d1b323b52771cd990a893a1e21c8504930f13f44c34107886a041a718c3d71dc52efe1378bbe930f13ec4c34627891e38c20d6c23b0359039e0738627021913d611f854482d3356c0b4838f189503de65a8cb31d0e13d407b44f788c613da790c24314093bbe1da8daa9c6313f42a041db831e07dc0ed490584ce3c8474948f184de045413383d11c623bbc0f4436586ca1234478436586ca2412787c4731e1d3d5e07a848700dd35861338d609eab04541378f009b1b096c6c6419d8a76067411b4f538a020ecc0408de694370f241e68a1a9c8b15547224f5184763d2a0b4c18f02d13c1607680ef0261254678289510956250a782c4ad1e093d3e0488e289e9b06640f541698a3605a27a5c25b1e9539262e08d959ab63a4a502c51b04c207e40c780b907a23b0c6ca8a050cca015409985b31c9205c20bdc11502f53d2e101827c9ab304541368d589c53098428f8e29189d2efe6af8d5b177e08c443d4f499b323a4a7a3c42f00dd3d1612a827c90f7099c43d4f439a8e394a7a0c42b0a093cfe1ce82fe9e33146c78c4f3d84b63672781c3d104ce03326e7c2671b9d3b9e79e8ee71e053cf6773899a9ac309f46b08efc9e77091c70e43658926285216bc38906c9012e09f804b05ad3ce612d83cd04fa35546254f37895201540ba41d383a6194279ac431093d3cce07880ef02e535ee203826707a235ea0e9cd5b03a63cc6254840683a7097c05c8d5f1ab6373c0e980550b7204cc0bb4f2f813a00420e9c26107a23b0c0e980cc832f14ec0cb4f2d8c120d82795c33f074d1dae3b5876f002139f61e4851f189e0ce40488e7c9e5336647834bbf87a2099c5df4f278a3631125dfcd5f1ab62efa792c27103d13b5e0c98ed69e4709146974f218cd2162c74c416984ba356c23b81690b713c7e1c88364869f0e2c2fd834e8be30f342f84f1d8806102425f4eef8a1e02247774f1b87363b4a78cc51913853c061338f009e2f064c0f34f158ca23c4e6ad8c4e9e23)))) (q (q (ReplayFast.packedGroup 6 0x12fc3aa84ab17f11ace110875f05320a6c3598731074d0cbe1dc875918160a5c5fe832f04420a6414d83a70d670f543aa86b306160c246bd4759865e1d62152c3b705491d66531822105320a6c1dc83a707a61d645338519181d0cbe11083fb052e103414a80a514d229e45358a6514da0cbc53983090eee140c27d8a74865f007427284e314de0cbc53847318eaa102420184bf095629ca110ca9504420a5c53582c9058e1cc4537422184422a5414c829b149a0f9c1f483a6949b0a5c55a8731149908861108aab18212a5614a8a6917de298c5f14731852e2fc46058a9508060fec23a860d09ce3014601812d0252107c0018bd3003a00a43988f92956b0b1c5f9405b8052059402d863084430a5c14a8bef058e2ff2075c40307f611d2074c0e901d60882558cd5b1a952aae5368a6318152a9613980d8952b0a545f04a67880610342904a6387d20f9c6c14a61848e0a1a52ec2e717cd296e20d846e94b3092c63147ab848a123c1d785448c370b943d54425884a069413d861b01f529366068bff05962fca524c4211f2527ee20d85f48eff11f4713849c8e53007474f465586160c2452441cb83962c0231fc0e31d7d17a61868a408b6f14b4577834915c9118629e8235045e12fc262846102e1167e23084c88b3b13543bf457980460c2c2f444d78a062b32197c32f1b5a111426b85e288cb0ce431f8d7e861f0c3c1b441e18a7611940f04513960214b458844f7896e12b44fd44018736100221ccad9158e0b1c573409b89a6008404d441782ce22ba1e3c3730a7639921a4c53b06910dd62968aa48693118c1b7852085f72bac04b8ad28587117c56c42bf8ca61f840fe87ee83a30f440e842bd86e6148215dc453005214ec29082fb0a450aa62558934839b146448c41c78a321ca2086c229045e0a042ab41038a763c22052c1210256029408181c7021a310c0e641ef958a0b3457241cd8c9208cc11781e7039a0b24555853b0a66148c1548acc839b08cc11781e70a762ab4299852305522b7a086c103014a04ac08682cd0c922b3c2988aaa83972aec2988b12838f071c326812b038e377c0858102838f040c05286490223044416582cd1579044656982c9158104365778531155d042e5878ab0820704ac090812d15662a7c0818ad90052114c086810b0392073457f811108ba2bec318859f0a2614941ab82bd06122b9a088c53b038e14aa085cab30a7604440858d9b15fe14bc57e84390a05042e54f8235045e05cc57d81650215044654f8ad908a600a4117823303d2072c22e8afb156608a4117828114de09ec08841cb8a7614840e3c37315e504460b280950996155c580410d825a048454f810315b204ac5598a5f0af2072c2ce85b7156614ec5378d11033e13f47438afc820704b40908a9f0256040c0868165012e2bea086ca9f1566297c0e58233045e079c11a809702e6042e5598229045e042a081c103025a048454f812b1566377c57f81cd046608bc0f4823504522bd40b9810b850229bc13d8910820704b40908a9f02ca2bd457d40a582560484096822f046607bc26380a515662a7c0818a5f021a2b64085805715fe07a41e382c2821b029409681ef098e04ac5598121153e040c52f8dfd0052183c15f8e150c6205840e484f706ae393457d410b825a029457941038a7a009432a81cb0c6210fc085841715f502960f78dfd098e04ac090853d045e08cc05281e70206111c086811114b9043622381c714b20aec53181cd057e043452d8165012e298215dc05714b600a43078e150c6205841ab8e4d14c1071e223853d0223009432a81c7021e18c455a8ab902c22ada081c0a502420e7c1178f8914cd0296090812b022218ac6dc80a5087e111c0818f9a814b07bc263853b014a0d2474e81c909ee0aec23183750a550aee6fe84c70c623a740e4810f02c2149429e83570576385a27bc1c903de131c3188dfd025613dc55c8ab515ea2ab428f8e1489ef07bc26386311bfa08a41cd8e1f16162bd45708e1506ae10ee6e980c28693029409081ef1bfa0d2454c82bb1c320d5c27b8deb087513de54c8aa306122a6a21dc12102563e5a1a4c12102562a5427b8b088207048414b853d0a7603b421d8411152e10e40818aa5069214a452644f780ae2a72052c4f71bbe13dc090812b03de131c29e80a500522b5c5ae81651c2f2adc56e4b5d96ba08a411782811c2e09ec48f4ad7846a14ec117816102e6043422e81c90a560dcc56b40a5824204ac07680a51532008c51e8b5d045208bc1408e1704f6001439a80611e5d029654c8023147a2d74114822f0502385c13d80a50fdd13de090812b09ee2d747cc8b08814b02c45268dd3014a1cd4030835a9f3300a42988ae09c2f29ac0148a6696bb2ab40148a9489ef048409584f716b915ee27c84870a7d13de32684f70af52bd6117812b0c9a0a5c096853d0a7608a41cf839b01da117c25f8411086a13bc14083eb0ab113de3268af509ee2ae257ac64d039a2bd25aec12103de131c70b810d16b9385e090853d02c2385c55381651616117c2644e178256193427b4b5d8c9a2a7227bc531156107be314812b024204b4117823302222acc54f84f715b200a45ae850f03de073470f81e914be167c2898e1506ae374c5288ab3045208bc1408a6f04f602c43ef4b5d825a048409586290222) (q (ReplayFast.packedGroup 6 0x14e3798e76805f00bc005808b08060a5c2068053009a36c45348661072a148c3388377038e1d1c6874671805e0e1216cc20b05b119566f0828a8b3b38443d5408b9b66022a250c31316b10a562b48544811700bc0058747011604a42ce84a1052a331432a8003084e003c68c829719d631d401481650c6216642c78a83168601ac5c181750df91956096808a894310241fd84a4811710241fd86550116128232ac59d001e0a5c14a8ceb1a32331468982c901161ff22cec02f00161d9c2ce83c307ba185430b8d5b1ac6312c6d586d50cc21b422cec02f00161d9c24983c307ba185430b8d5b1ac6312c6d587230cc21c4a1f4c20f195d022e007840907f6022a152c0a50296000a017c00f08120fec14b8597005e154c1f483e70caa127c15286b31b062b6c5818ae90612167232ac2490b2e00bc1f383e90aa610241fd86551aa6127232acd830bd308d4562402f877200ba182c30d17f10a6e14d865515d60c4c521429b801e0a5c56e85e915a5078e370849c805f00bc6d98b4b08120fec25086b3080610346dd822f04d2360c1e9852b038e007a017c00f08120fec5a58a95094a13aa007c40908063c74017800b001e154c5ae400f805e002c18283b9001e360c052823504523c74254829b09c6078c0ac82a50d621b6c39d84070ae33664755429b805e002c1dc800f05350c160f1830485372adc14d4305860a00bc00583b9001e360c78e84a908120fec12d857101ba2d2c54a83ed0d4a129435c8f5f09ca124c3288ab715f22c146ad852d0a9515c6017822100150c162548671080e198c6b1802f00162d2c54a86771d561a3a007c02f0016165c2018297081a0a541e983e7060a148400785191a4a339468282c70d11003e017800b0b2e0f9c1ea83d3001e029c1828403081a14843418221077a12a434c865104b615c2341c6b10d06023c28c8bc28d3300bc00583d501ba2d2c54a8f5e860b00bc00583d507a61a6411042f987660ce4040892c85370c1414d41e3805e002c204840318921322017c753152a12a43b381e3171600bc13982f9161100be0178f71023a099c35841e38812100c2648f1d152a1d4c1e184a904d629642718ae10eaa01940f147558ece1e141ee41e384963874135800f01aa3a0c05481e31ab10be63a983c3152a12a41ee861505f2356c1eb802f15711d4e54a87478e8e1d8c19487548e8f0c7c191875285f312a430a86171ab617bc2a78549043a096c39d87470e7e0b5417c83148507091c1414b8b8812100c2644b5d94b2132258cc14b08492c3e20c801d16510cbe032832e9613019406d4afd848a2bd6771840695cb0b941718b1c95c30134037812b1b512b5e5f08b191805071e28d81c6958b02940ac4ab99bc6101c12d86b086870d0c1a047858c2a185c6ad8d63080e3d7a3b5c0a5046a08a40ac475b847e3b52017c75b005e1a0a3adc0e318f51d361bf8c108e3f37a413e4567863e0f82235cd410c2d0a667088daa850b082c142400b85321d34125800f00161e141d984fb1c9e1dac2358dab0a7e1c7c2438567009a18bc05f446b801e002c14c874d0496393c3b5878509f60ecc23586570bfa1d6c1aa4ab787f610342814a4d8a36007a14cca4d05321c7c13a83fb001e103414a800b0ab2093c72787850a061dac671875b853e1d6a55ac06515570134036450b809a363a05ac08901690a660cf846b08120fec007840d00161e142858501010e29a406084a50ed6159c5d0405b870a016a029c299052a126c029421b840613f411f8dab1bce197410d8eda94d3003c1288a68952b0a6414a83bb009e0bfa534c04d14cf021c05f462f9dba18ba52ac3211d41293627d87848efb3664203476f8aaa0a1a34fcd770ac111ae03f869f0f0a020438f824f08d61dbc20483fb017e013403584a50ace1df43c283fb052e103428184fb1716346c1858d008eef0844144477384b61dca141c20b050503061dd80c08ee708ec7248f4a8ebf399c72346ef847e3bea2b3c4930ddd108e18f8e24860b360c27d829515a2108c182875f052a2b440528a93003a159c394475f852e2b8c14a8ad1058e2bc2182c0a51526003c0cf81a9010e295214dc29905362c441d340538776014c18247319ac637b2379cde107b9165e02d83b91c46165a370cd53093d1b166a58d991cbd1ace359877309261bca359c48d091e1b822cbc005044103ae265847480b70a5c14a875f0e6204a42cb8c6701d6335c2658cc10e62139427386b3199e0c2423c805a81d71d7c14a80eb0e61165e14a875f0e62100c1fd84750ebe0b1c2cb8d09052a1cc414b84e719ad165e3af82950e620b1c09786c5025a165c0a5844b0b2216a45ff827b01d6132c0c546c599120b1c64e444b829637ea02dc44b00b51a6634c874701ba1b123afc297052a32e43bb8c6d02521d7a3bbc297052a32e43bb8c95025e1d7a3bbca4d0eee07cc14b8c3b021204c414b82951972109c00e8cf9099613942738cf519e605940a58b631f25293614b82951972100c1fd8ce7059a11d46784777852e0a5465c812d0ebf33c41668ce68b2f0a5c14a859700051d660a48b488e631cc466082c91a0d1cc616582c719991ace68582c719a103361e2825f019912fe27d8c14865f09cc06d4221865e088420484030ebe0ee439886b3097e1d542558c048e631d7c2048403052e) (ReplayFast.packedGroup 6 0xa9627482a505860bd445789450a26052c1868a4685eb0e941cf839b0746058c2b742c383962bac20b8a42857b08d4117809709d205cc0f7c06b03de0a9626e84d915d107be1d2839b060603fc47988af02ca2c0c57582e71465078604d80a5074a0e7c1cd83a3151207843038a87069210dc548852d151d0786052800305962a2c20a85f50c5237f42bc8a3b03c201ac07f41e1814a2a2c00183a5073601ac1818a2905ce237a0e5c2a515d103fe05280ff09ee2a2a07fc14b029228c204dc0a5046a08a40ab82b10bd1006e097809b15ce2b1c00d8235045202940ab81451512109c00e8125153e37e42c684c7039603fc56c41cb9bfa0b1c17a806b148903fe0358a451cb611442dd401b825e026c5638ae7003603fc1638ad904520b04727858481ff04bc04d8ac715ce08bc1cf8a6f1cde0294544861b00d628ba04dc01b0206029429e809b00062b0400e842703962bac22084d303c207bc7488b0f0c560b6c2c784a501fe10c427e8aec83df044429d85b703de2bb20f0c4d3014a000c560801d028a15dc2c885a9024a2a6c0b281868397138c0f080a5046a0e94114839b0579026e00d8103014a08d41d282290736026c0e584e303c20af617f873283c301ac23041cb859a07840e5839f045e0af453941e183c2110416684dd014a120451480a5073e08bc53282bd80d639ba0f7c4310a05078622082cd0832137429e839f045e186c5878a5b05b618ac2c78dfb028a129421881e100d639bc15e8a7483c3106400e858f01fe36e439484ff1469072e0528a8d0c3628ca04dc4dd014a29fc04d81491456049454b80a514fe106c0e58f9100d628fa0e5c11103de0d24567852d159a0d7c160409b846a08a405281cb02ae13740f08acb024a2a5c035809b147d078627184c5024a2a5c0528a7f0836058404b8abd02223e520e5c4dd0396044404b8dc31596029453f8a9702ca026c3278a3f00d628aa0e5c235045e23a4271812515962a5c0b981651145006e09780a5046a0e94114839b02b20bf400d8ac114fe2b1c56484dd0842052c0e588df05ce28ac09281e08397072c1fa8ac7058204420e5cac70a760b0c0e584d68587002c56380a514fe2b240a58421158213741cd83a505fa08d411481590a7a14ec46f88e905ce13a45158e1303c301ac54b8f91147d072e08881ef069214b4567401b87360e9417e812f014a072c00d843d03c20b0c17d800315da14242db811085f7002c16184d9014a14f429d82e3059a27d4284874f09d22a3c208845d0a5a2a42161c00b014a08d411481590a7a14ec5448ae702960b8c26d88df11e61b7c16384e9058610420f0c00b07360e9417e80a5046a08a40ac853d0a7610fc20881e115122b9c0a582e30dbd07860778443088e107c54d82e30e9d006e09781cb07360e9417e80a5046a08a40ac82fb0036110c223841f0afa0b8c46f814b1522078453d457d95de078454d441f859a04440f7834915dd0bee0528235045205640978a8915ce052c17184db11be23cc16384e9012e2b6200dc41f014a136400d82c9059a000c152801d0aee16342c884c70c6a0bec1748a2d00d6290c72d812515350bee1528e6d05f5006e26c841f014a142400182e3014a2ca400d8e971495142626c841f003a052c28441cb814a2ba45458af909ba007421382cd039615f42f1862b0b1e2a122bec443088e007c0f08aa08397002c57c80a50a7a14ec21e8b05039610fc223841101de2a820e5c0a51516109c00e85e3039618aa27bc14d14510aa627b82a9125d144e0528a8d02962c0a15ec01d039736e42c787290a0203fa081c103057a2c02081c1cb15c615f408142bb82ca22ba081c1030a26078455480a51526106c0e58ae3057611743438b0c8a272c4c28985d10b25144e0e58ae308d20b242898ad08afb0b2c57841cb8afa072c0168b00839715f40e58b130ba311a4289c4370a2515f62be859395a22bc40528a93073e08bc30d8a3700d639bc53c457d95a20af458082cd15e10af6097810283970d2457b410395ee072c08181290a7608bc11981e903ce115c15e446f8a7611ba081c1cb0a76040c237c42b0a05040e0818b13157614bc58841cb9576072c0528a93033e06942838b1083972c0457b81cb00ae2b8c22280a51526106c347843715a2007416480ff0b26163c2e8862b1bfe11bc2be82db099638ac583468f96022aec2998b10837f08c411381be8c9f052432740498016012400845cd80161732342c00b086a1a12344c52f1a351a0e3418689167e0b8c59a468985ce0ba466046839a122d241728cce8cef352c6ae81d48c5b07cc5df45978a32337a250c6171ac6397a187c3c906720eac1ee86151ab6180c2a6854906c20874187449d89f60ecc73943fb980a12845f8429b80ca09cc6e042218476080413e4077896e378a02dc273188d00be03b81671bc5003e1eb832e801700bc007800b00b61cd431f868880b7016c007c3fb0b2e0f9c0078a63045e08a41108b8d00d6036c14d43fb8b2e0ee4744429b85360fea204c08701850fee017873f0d26037435e408b87aa0ee41f6402f811600bc124840907f601346d9849d0c5a022c017840907f601346d98da914d2034c24e8edc8ce30ea46e442d984d20b62206c3c31cb9100e1328f8c86ef09ac6d342979a9e059464041c7809a055a066c08d0199))) (q (ReplayFast.packedGroup 6 0x13f438842fd80360bf2213c14b18b5100627e8400884b01940b840a99856052459840a781de003407980a71e4a02a220fc3b71be5106e12d8ded1aee088220bc41703ee07d434044178cfa07ec38541e982ca15420f3c22303d20dcc0f341ed880a03bc20781ec882b13f43674411829a05245e4440189f61c6217ec24b1b25066e137813902ee094411b81990336011c17e43c7864237d21d2c1151bad0e8e1ec83a316a220421d1c327065a20220e7c1771e66073a1bcc3b306810b0e1768391069902de3f689c1016e267416189c701c626ec1e084a105490dd6047803c86e31bcc6a5436f84e6019406a435b9ec2185a1a4c29f07620d52161c2c3077202dc2ab8e88858702dc4ce83b90fda2d2c46782c31c822712161c2c310d205f4624891c85f737b46db828a85c310ac2d740b7816e0ee42aa8348816f1fb417d88690496030c03f82e1138e037c6d989b3075a02dc48e82630b9601644dd40b79c3a07cc1d680df078a0f7c30c8581016d0b8612580c300fe36cc5a589b3119e0ed475586570bfa270427d82e106a90d2617d886904960d243f680df138e318c1dc83ed123a13141e989bb138a02ac25b808f17810d2617d88690496318c4dd867712390cc6122849300450c5e14f8cc485f736cc4d9872f0606271c136824b05f6185c6b1872f1d56233c6e4804d072a02fc06d80d900c2002a181c24b07722e3418b80c285f72704181833107560bec1ee4333800e070a198c3c113750c5e70682bd1d950c0e6d989b285ff0f0c1d585691bd90bf609c81711b1e1a140ab42fb863e26ea17ac0b70a4e09f2170c29f13510b161ea800b01b10b0e04780c906ae02ac1ab85250a322eea0aac4fd04060b820a8c15102aa08da01fc14d007d0af6018800a8577036c15cc22301890aa618082af00050a961d583de852b08fc6978d770ddd08d61db83ec846711fc01a815e8017002c6b2422f801638c2114c00b1edd070e00581c283df002c76f41eb80163ada0f0c00b1e5d073e0058ee08397002c75e41a38016125a088c00b062d0436005835a808f002c0234071801601c2085c00b1c41040e0058e128023002c008409b851e157a013c02717120c2c67a402786120c345bd401b80360442011c3af07860a5200dc0230396006c04d810b1b860e7c11781031f1204340528a6b14ca29cc5368a570836009c268410d83960782081c1e1078e370c081806b0801040e0d1839f045e39bc539839f045e39bc2698103021a29aa081c0a514b6040a086c39f045e39bc3148dfd058a28e2081ca7d0a622a42011c1cb0206006c04d84691b86008c08681cf03c314f42cf41cb8206006c04d810d0996370c114822f03960a042ac83d902c20294624800514d62994536864f0666289c0358a38839711a46e18023021a072c0b781cf886613a20e5cdc3039e08bc2348023086e043426580a5046a05dc27181e105962abc0018aed039610920f0c0a5155a2a0456f8b1915b5073e53582cb14d906a619c81a7876624b20d1c44308822c2a0c2cab10ca1042e088809b0036061429d839f07460de408541859b86044600d80a5013611a409840cb819622dc24688c08197124c247897e8137026c00d80a5045208cc065846f0381032e04d802d020608bc00d82290502155c065811082b307ec6b041118016139c1cd83a505fa14ec29e8f0f014a08d411481590e1e1c443678715063a072a065c22f04520a0429d819f1e82155c005819f019614f429d847108e610440068086819702940658a7d151e069c52540cb94a606940d48a4e8137006c06580a50262026c5638ab314de09ec1178229050202945448235074a0e6c573811100d628bc0ab82ff02920b94469411194de2acc1cf822f0466291473780db0046119c579836f06e22bfc0f58a5f039e2d7a04dcab314de09ec1178229050202945448233013610dc0e081111165032e5598f05045208bc1408a6f04f6029454481a314a20e7c117840100d6291406d85cd00ea297c05780cb0f2504460a58149145e0ac457c40ff9ec2170a011c1110871006e00d802305621002011c01b030a03fc092802281ff0e7c11780db0016026c29e83a50a760e7c117839b00ca01ac030830301fe036404c86dd1146238479783f506b612dc46284c911ca14ac28f8b0a80470614097801b03c2026c11a822f000a008c0b0817302e212a402a809703de072c0a58af915b62a8420d84dd1f2907be6bd882a804704bc00d81e1030a026c15d82b903de0a9401181630b92228c0a58ada80472a7c54c84dd00460c2c19842a585820bd422f84e9054a0aa455142b9948a28f416182b8857700141d2839b00d60c0c07f88df14e229b41738a26857300145228a3d1486291c520841b09ba052c01482b9105619dc47041ef95ce2ba454d841b09b23e420c2c103025e006c04d81e10576049417d81850a7a08d411781ef02e20af403641ef874a0e6c035830302b5061611a822f09d205cc2ab8275030a07bc152418595ce2be456c8afb0296136c0c242fb953e2a641658a9a857b13241fa8bbc8577078404d8235045e049415e8ae715f22a7c0a584db012e13a457d817305750bd65738af909b6052c54f8235045e29140b88163115e025c27442bd824a0af454e8349086e0dd455342bd83c2049404d8235045e0af40b882c3812e) (q (ReplayFast.packedGroup 6 0x1c8473b851b0cc631746b18438801b029c0f4800d01e203b40e382fd028d003605383b9001a030c2d6806b1c6d00360f483b908160034004801b0176057c0278d7281770ee407682fd04f20f541fe800d081e03cc1d38d730a06044c04380bb032207040f9817102fa08fc37f8f270df105c61228530828f10fc3a4410f8df6038c33c40ef87020fba053c29503d205c420a80a7082a2d2c1dc846f07fa00342078503021e10046b981a104fe013c2238146814f0ee407780f3014e0f4c0d081e707d5068600680c31eca021a053c405081e148405381ec82e30a540f483fd01de03c4006840f082a11bc1dc8b4b0812088c1278505080235cc0278147034201ac0b841a183421a840be86a683430374220817d0cf1051e35680b9049e1c2c36b823908160ff407684a50e6e14cc7558c570ca205240a385b9169e068405d8ba0881307a420a8b4b03e6102c20283fd081e393c25284090a46111c39086d70a3614cc00f4447880a103c291823f088e03743558f270d7d111e1fe840b094a11c4339868b0926007a204c1e9041a003420a83b90811105623e8446852b07a4202840f0aa2043c1068523004a1054356866d052a1aaa20ac10f041a07cc133851b082a125a2a8c3fd081e141420085508abf13f4385455188160ff40768bcb04f205240a58145163e305402784a48a7b147401245318d021c840ff851b188a1d02237c25b04ce099435682fd0df507a623781e888fb11f429886c68a67124c39b4531888e3d8c06e869a8a5b093c727450981ba37c2240cae5162d11f67b18f74888f1ab47b18748888b2b5c5728a5c86db081427e8cac868b146c01243078a320092158ce5f0ca2356c74a41219a3a3602087c24f1ec903ae276847d09dd00961588c1301d62fb401282cd181100960128bd5060e2fec1588c13088a03ac5f68121179a142400f812517b614cc60f83450c56043a1a2cdb90b1e17dc6fd82db028a176a183c307004b00945fd8c090562304c22380eb17da10642fa84dd0c5212041b68b20804b0ac460980eb17da106404b8c1b068a009429643079b862f52075c0eb060d043e4fd8c0881d703ac5ea82b1182604940878bda898729240a58b62860f19245e642b1856204b45e642b181d604a45ea410f886e14cc60f40eb81d62fec6e68c13181213740878b5b012e306c0b2806b0c9e2c82087c0eb17f6043c5f68dcd1826302426e81630bca193c2cd8b210b520ac40c3814b003d043e604830716b6130c30d810e898703ac5fd82cd098514b65d1864d181d0c1e0758bfb18120c1c261cdcd182503ae07584c317da0b1c60444c3805a130c075c0eb1811130e60982cb18110db6263806b0bca2d6a075c4530b922d6c0758c130a5a043a075c5c916b603ac087c06b164103ae1b68c1b08a600a407a803b029203ac298858d098e043c0b084c300de23a42728c208a63005422a8a490c82007c60f84e11ae103ae229852d1826115430d8bed085a03aa296c4dd0c65113e1d784fd0c8e36aa15cc20509fa30fc262419b81ae03541ca82b8820709bc227819b04de04e40b88dc10a7614f43b581030932367a295cd690c2d149e10184a082a302940a8451387863a3a27bc1f71e9d135e1e88f7a84670bdc11944d183f2340a0e5ced1039508a61278228898b090431341db84be076a250c71f07bd127e0288ef084f309e4237c0f101da071e12881c6852f11bc2b0427983d21b5c24f829704f219cc06e86a109421ba428c8f5d0dc912860c886d31e4e1b92220c1e90dae03743394297893e0ff407780f1052e2f747828bcf0c1a2f640b286cd05fa05cc1378440852f127c0f486d701e21284369820d052e13145d282fd00aa1a8437182590ac20f3c77244c589421b4c10686cf03d21b5c14b849f0d9a095c13e85c11abe356c3b986e903221a84260cec51b9d12860f481c90426128436681c908161014077840f0a46146c5ea81650992306a250c1c9080a03c420780090882148c28d827314ee07ba24fc673040e07a436b4497841a1c846188680835b07d40c781ac874b08341d2447f87aa0362238c51b0cfd11be2e08d5f1ab6110a233ce551cbd118611f82030d3e36aa22ecdb71ecd10462088b1d029a052c58a4451831e3d4a221cdcf1e6e101a220c6730da630c4350443f8dd605f438144279ac6255214ac2950d7d10961e28417875e0f7a20acd870e490bf607780f104e6109214bc23b047a1b3a13fc4170e121c84100867e83d307a417e822301e603b41088f1083d30bf4134826b052e1be438486d303d2105420283fd081e1414213827f1e0a11d4782842701da139c21f82050cfd10fe616814b1959109e12280ef01da320c21381650efa150214bc41505fa09ac134840507fa103c2918505052e1bd40fc851b196209fc6a8429787fa103c21f8505082a0bf42078269080a148c077851b1aa20a5c13f84e51e0910fe20a82fd04d609a4205840507fa103c26085230a0a102c1fe849f087e1b34383848f149910fe077851b052d094e1d78f7683d3105417e826b04d209b412986a10d521aac353818f026a091433681f7087e146c0f4443f8ca2151c6d986b483d3356c23b85b903b20e3c0f4443d896e01642d144398296151220ac2fd082a10e46d9865e887309a46d9840f080a148c21c8493003e13f428d87088873) (ReplayFast.packedGroup 6 0x38c357870d07ae093c03e8e4f0e720c0c062839906990c0e1d7803b009a10e436c429385fa0ebc1e1829285fb18fc3a1428f88d60f7a13fc3c3051e1da417e8781075e0a34148830304fe0f7430b847b0bf60bb4266848086071d14071869685fb0f0c1fe878085270c0c1ef428f875e1a5c6d98e4f0e8a093c07183ed0e3508a6130831f045109fe18f8778816709e413f878901661a7413f83530e960de437682930d920f5c741826d00aa036404f827f0f060a3c148832f02261dec38280d3079a12dc03f831b08e21202149c27f051a0a4c14880b907a236cc3b6843f09260da42f382f100760bf21bcc27f06a61d2c6a983630d9202e41e8804d05fb3ad417e436387ae3a0c13680d9013e0df21a9c27f01ba1b241eb832f0e0a05f43768251009a37243c180bf07320acc38e8085069b0df40cd80db017608b401c41db83b616cc1c942fd84fe0a3414982910f0610fc1a940b384fe1e24059834d0d9202e41e882fc869b09fc0c8869d03fe1cb2059c27f01661b241a6874b0f060f4405c8293052210241bc85c285fb09fc17e8782869b09fc05986c907a202e4146829305220d346d980d30eda10fc01d804d06d21bb42f38362869b09fc05986c900fe1e0c14682930a060e241a6450387a202e414982910bf20da41c4cdb3087d02ce13f83d7071201fc281874b04da1a7406c8783011212042bf80b28a07096c1c4807f04fe08fc13e85c30bf612043c1438984fe140c3a5878303221cb411f83b307123d1438e85c3049e3b4c6b180bf07761514026876d09261bb2281ce8301a600c408844cd80763ad2004c00901b1108e1e0842289830a4c14880b9078a037c312407d867e027c042807c896708fc731443f84fe10fc3c183b10ed9066e1be819a88730a341488438888b1a8c21c86b6887f0eac1d6876486fb018400842b387660e2213cc27904fe1a741d7843e84f30acc13c837d088a1d0a22ec3af08ba36aa1f6c23b04020a4c14884a1043a18921becdb30eca0eb421f436389260bc21a8c51907d90ace13c827f0f0509e613c82b302b609fc727824f05f21c72159c35705660df41d983c9051a0a4c1a883630bf20d340568be286fb0d5c25942b384fe0a341be427986ae09fc146827905660df61be8ac2856709e41ab827f051e0df41598ad484f30eac13c42b39ee60aca259c27f06fd11f61d5828d0526034c03f834d1d460f72207c31f0d750ff615283038c2e17ec18142cf810211f213fc27f07660b3a1c1c04f171d0b3e20782cf087e0ff41c1443f84f2087421f435185260a441e4836884ff0b3c3c0827f06a21b0213fc14704fe1d0a1f6c2050a690e4e3328ec28707051c361427985260a3c14883c904f10b3e20782cf028e36cc35b876501720e4a167c2cf081e0f4c1dc8b8f0c222d2c1f6803b00fe154c1c1875706561e1a1c1c28d05260a441d8834d0bfe17f4278865705e2123475586f0859f0b3c2078b8f00760b6c0ad8147051a12942a98abf17c20e0c3c383930d9512961dc8d32859f103c1e9828d051e12942ff84cd077212cc3a882cf08da39fc3b844b39b66103a252c40f094a36cc3b244a5881e0ee4308807f09030a3414983b306990c0e14682930605103e13f840e888f101c1868dce87070a4414683b505da17ac2598005051e111a1b1c293051e0d8a13fc38304fe081c34a427f87061a541c1823f04fe096c22287650f020f4c72780c10446093c24080dd0d82125e29480d8890301fc17a447d89fe0b121c4c28d052637b42808e0a84ff0e2413f8e32871309fc1c186c101720ee41f58445071111c62f785f884ff09fc1c1869501ba1b046248b4b0e0205f4373446f8ca23aaa220c1c9088109fe1c0827f05b60e0c360815b051a0a3c0c88bdf1c760d14393427f87a202e4149829104fe17041da836884ff0ed41e880b905260a441b4827f0ca2198c1b08ec2888f11b4167444584b610fa220c5250a7910fe149828f0a323a4c1e48f2c88170d04205436384fe18141b144399d56124c32c84f105e1105655885f8881f0a34149874316961b641d9824509f6382c697440b8cc63a4a204c23f0ac110161038d8688030a34149829107660d4e27d835287fb02e43c0839387a20bf21c4c3bd07a60bf43c04383851a0a4c27d83b31c16397a1b0c23f1df214bc2b04279868209e217ec3b305f90d461e58293051e14641b08db50cca3602181c4fb07660d2a17ec28d05260a4427d8c7f072509e63028278858b0d441c48354857b083472c41998332004214acd5f1ab6130213fc29105260d0213cc51906c108be6f681a70cb60e2c2b182a4845312dc2f841ef84a2142a0f6c1fd03fe07e43e741eb8226187401c41e9888a12020f3c3d501e703cc06c41e1875e351c73b41cb84de083c6b5413f827e00e20d1c06502e9068625589a08013002415e417180120b120a3c0090605044e00485cc80930024024400b8012002a088c009045d043e0048228821b00240f540f380120782078c009039503b600481a28187002408840bb80120432023c009008d01c600480708023002400840a781be3df2006c39501b10026053800d03d20bf413c800902fa043c75f400987b2156400d80f104f20bf4205840507fa103c00486fb017609c40c881ef09921cf41c185050abe305a05dc245075e101420780ed0a46))))) (q (q (q (ReplayFast.packedGroup 6 0x20bc3d7835b0c2e18146b186610cf9044618f83ad04ca0134036868f00c20442347c06d00aa0f0c1ef85cb0c2e358c15186818d021984430468d80a6209a345c2690d0f0f642af46059192029c3d744999ac606443308604820b1264082468580a62182340cdab10a119fe14a86148cfb255445c4425884a059c0b28b668bd330140b28bd28acf3aac3db44c99c5a1832220c3d90bd1109663b81631709103e132840e874b0eb42b341bd89b613220dac1bd03690c6e1e0831a86eb0d5c220435b81be10920eac0e30b45071613783a48363071409c826b049206c20bcc0df06e9027e0bc809f06b6075407180e10f2d07561ad809f02f2075449b88091106095c33dc3c5060507561ad809f02f20f0433e81d504b20f04181c3af0cf507561e087c10606075233ec797107e0ebc12b867a86b705e404f835b063e3afc320c0e301c21e621c4c23d0711027e0bc809f0c82038c0c887e300fa07843e9467b847e0e2204fc17906b60c7c32080e3013e1f0a33cc201047612820bcc35b02f2274c19189c882f30ca40bc43ed87da3aaa25ec4bd01be21b418f886e8ceb19d44ed831f13c519d6193832d13a512f63f8831f0fe50d6e25e8ebf06b519ce24684f48cab080411d8d8c86b7195425e83c312420eb41f086171ac60d6c33988a0868739441a18e008ce72554483804d124a13ec70084871de519be14f82ce8cab195425e8ebe8cab195425e866f075a21b433b89d28cdf0f0c25e83e10c2a0a5425e865507860f8430a8d5b1a9621ba336c677101117ae13185ea8cbf1fc41ad87a8813f095c1d6809e8cab12f4320c3d90b9b156403e85cc8c6b02ec06c409f80fa06441eb863500aa035c04f8113007202ea31ac635081e1f940fa87d48c6b05f420787e50faa204c3d78501031e09440268eb11bcd12f625e80e101c618d431dc78d0f320f043cb857d0f3518d625e80e307b2064403e859f83da084c2ac859b8a0e32cc27e84fb0fad15fe3e185630afd01f61eb807d0b3601141be80bb01ad166e1eb807d033602ec1be8038897b12f40c8859b01be21bc41d886d07820dc61d683708b371fc43de87f30b0e1e4a25ec4bd13260ebc02944bd87860eb437983c30b36167a15dc51b0fbd067673b87a683330a8c4ca403981b608b401c82ba823f04e40cc4117822e04e408f8dd1097a011c0ce80ec8c672ddc0b28b648c5339dc3f24199833208da313c85103c2218230ec4fb10a506c60d881568c3710a47a343f987f2368a30cc2a3122d181e1fc83f51ed918164aa88368bff133c68545f98a36255a2fbcdab12f112161fa84848beb132468984d31a31132626784d91a2910d6612806e81d713b407584c882bb057421a81568bd7016406745e9870a2ffa2f3c25b09411746324806e8b9b06442dbc21303da2f72181cd5f060516ce6e18c70819f0f140674483890600dc0af41ed8b6e07b42d945c99b56212a2ddc5070b5e34e22dbc1ed0b6d028605080108b6f081c10187cc8b671f7c10289528b5f13f427d8966843f096c30a821f0c3d168e12d8220836b02940da459f8a9e164c25b8e771221166e1328f78845f02041174039873200e219fc007067e30ca2c9ce7713290e3619683ad09f6123470086570cb2196c2fe84f10ac60f741c6838b05de2134767458983fe383a2c3c26300b2103a2bcc3c30af10c6618c86688aff0f0418f828a882b0f0420a457d863e19546a5413d82ae01bc214813c88a307dc2284579881a0cb4379457789fe14e22b7c20704061f622b4c3ab075a282a2b0c26f1d65157e2aa8dba80a70f0c02945519d8213d229ec3b3076a282a29dc6511ab6352c4ef42ed853e0bb2299c4fd09f626121adc3af06b60f82298c51b1195148e1368da88a4309141bc41cd8a360732285c24507860de2282c48d091e23ba281c3cd1b19039e29d8dda816702cc07343f381660fca266c0b31cd107a66a588f683cf11b429b41cf83d22b5a0cbc24f03cd06560ff84fb1d36383c1a7864480cf04e412882731da2065c0618177039e019c0ca839b021d13061e08814889f081422744818cc20a8c4d7447d84863e3a238c1fb1b5d11ae05982450c2a185c6ad8d63080e3b0c7bb854509e6112420e848b0c751116125826b0edd10fe3e38677102910e628d886482ab1344625838702a9079e5c6803184e2079c0188e34882b0c7c17d440f896e0c7c6a644019a960c7c37943fd9a5e0fb66cc8e76878f0f3c257805903aa16241e34393896e36321c4c20709410bf61d782fc86f334bc6db82a486a7133c7b8434d864e12ac7b8431b864e3e2a181c615082d0bf67558db70acd0ace0c9820d11e10a4e11f8c4b1aaa398a148c55314b10a362c386631d863c0c287808905b109fe1058f3a84f303747a8400984da0f5c0048e828453094402680c6816709e4059827f04520a341488e1b0ce90a4614680c10d1a0f0c712831f0d210a361e1807f0d2a120420085f9043a02e46ad854f0cde003c33d84b70d2108a613f8293075e13041d7828d052236cc11482b301a508a66d983af051a0a4411482b3807601340228111088908a603f8db304521adc3b28e83001e0acc030810c84530f0c11486c1081e11f2114c07f05220644741800f00aa018408682b30e4e1dd4114870085670acc2408717082a1bda149c3af098209fc17e82b30526) (q (ReplayFast.packedGroup 6 0x352c4db419d9e0e20e2052c26302f101de0ce80a5014e1fc475f80a5014e06743f8807701c2003c3cb419d8c7e029c0528077033a037c007886c84a7091469789d4833b01dc00780a7014a21b405380a5033a30c44c9419d80ee0f1405380a50d26185415289d4814f01dc29080a500ee029c08b87ad048a202c1fe83e90fc5029e03b800f033a037c05383db014a094c442419d814a01dc0ce83c3022e1eb412283791015067603b800f014e132c03b80a502c2045c1bb83af033a0d0c198437780ee045c05384cb014a05843308331075e0f0c1a183df109e0d8621386168687099c6f1830d0b950676151885e822309141fe40a780ee003c03b80a5014e1e5c1e281170f5a0914405852b0515029e05280a701be0ebc1e1819d02220f72053c077014a045c1f1861707d2358c1d7819d014e231c79189ac8663220c3b088eb075e11ac1ad419d80a6217a0a0c4830282057a052c0a507ae0cbc03b40ed80a6230a073c4230c81029607680a501ce01dc1e1819d0f1619f4712419d8f260f0c1d6819d0f420cb47088672833b0eb433e80c300a61e42073c58900ee03b405281170f163aac3288d5b0786312c1f48790814b039c05280e101da06743fd87f506861fca15dcd670fe5067603b826b0d0e039e05280e101da0aec0ce87a91d56196c2b180e68577067407682bb063e0fa42be42bb80ee09ac0ce83c501da36a40f983e91c4a125a0cec0a501c203b403b8117018607bc3ef84871bde1fd20a8c4b30f4d029605280ed074605420ccc1f3177e1e9a0a8c33101da02940a886151ab63b0c0cc80770d26067415d823d043f060c10f80b6866303b405281510c2a06641d6807710f60dda0ccc0a50b1105461e283ad07460f82052c33102a203b41d68361063e1ebc18f815100ee0f1407683ad014a066414987e486c3099c1e2807707c239c430a86170c3e358c2e3837710f60d8432f437784ce0f141f0861f0b8e185c6b18e7106c20aea0a8c07701da0cc408b826b078a0eb46d481f3092e19843d2860512aa36dc1d240ed82a203b4071862682bb04e40e340ed82a203b4347807701c60eb40ae831f054621820aec3c304b60eb40ae80e307121a320aec6171ac609440268d8f090e13d20a8c3770d1e03b40738e7910b503b607680e302a2189a08dc595010d03b60a8837701cf0eb41e183df097a0f72061c26f04a204e40268d8f02ba039c07680c30235054631f807706ee1a3c0a84141828205ca0a8c6171ac60eb40a88eab1051064e33785e3059d0546137813903de071c0a881930b91180608a86011749047e14f8e50814b09bc12881390206071c03180a5023d1a5611789dc8d1f0ddc34741b59d7206d40e346939ab6357c08a84428d1f0f642ac80df07b20e14608462787860c621bbc3770b1301dc290c26b0d0d0dde03b85210786045c1d683e906ee16241ee831f0d223aac3288d5b1cee21822c4c6150c2e356c6b185891d5606c4348437787d2067c08b86910846189a08bc26b1b5236ec12581ef022e138c1bb452180ee09ac6d4824b07d2084429041b1809a06c2290c68f01be0f141d68693014e256429088b08d27045c780468f81be0f141d6828e8b1339dc4244319875a0f7a0cacd570fa5027e61f8daa80ef01dc18c809f0f82037c41f807d0322242448a84511271027e0ca8363013d06560ca8319013e0ebc2c487ad101609143148d2e8b130134069880b0b1218a63288d5b1a9620222c4cded0fa6161e31784871bc9065604f831900ee037c0ca888284a713ec2c483e910bd065606f83af1a96198c6b18195105a094c27d8884832b0134069888500fe37b4427866110be146c0ca45799ace1f0a1a1c48d01720cb41e183ad05aa359c331847b1ac60d0a1f6c3ad0af10c661f6809f06c6161c18c87a31d5619446ad8e7707d21eea18cc3c3009a034c3e2807f09f618a418c87ba8c531f1433087b9082a1f0a068ceff01a1161e03b80df013e0fb41e1884309f6162441c8661106e105442044978f4e067428d86650ad63a6c3d843ed813e0d8c3148497013e0fa42c3878b07da1e422c3c5870af918a604f83630c5201dc24b80df0d1d1a461e188270b1213ec418468f84ca0f0c3478eab0ca2356c6a5854d0a362182347c3ad105e209c342c31f00a518a61f4809e8afb1ebc2b88628892f027c2be8dc9009a0e5406983e9092e0134069807f0d0a1e6c3c884fb07860c6673b83191bdd1a1602680d30d0a18bc24385870fca37bc40946858b0e1f940f087d48cfb0c7c3cc46198ca2356c6a587988afb027c03b8dc9009a0e5406983e90afa125e136807d092d15f602680d301be186431784870afa0c7c4308def111915f61d683c300a6218c2be86848c33037c3138499875a0f0420040eb81d613ba194c329063e1ffa220c3c306f22212088c6171ac62554330884e80ef044404f8077126e0f041d783df0546185430b89151abe356c6b184991e063b0c4aa80890a1e0b644844077822211040c88265075e01dc15189aa8883027c0888265075e110403b8882888309941d78677101230c41ad8f1b007a26ac30b850f0112358c16c895512ed0446198809f0222110418f88a7063e0f0c1d683df0c32185c0c8849904ce19f2088c4410222027a075c58501d519f6026868e8223044418f83ad0c0a064415188c88c0b) (ReplayFast.packedGroup 6 0x33407180df02f2275c1d7886d03be264c62780910a3e19946da8d7d13a9077e4ed83c313aa19d417c83dd12c6185409d8d5b081a24820bcc05300ce0f0c03b8179042a07ac12983af0786113c0ef8c4f1356231c193859c84a726bc2278261140e23bc6ce8d990f5507ae50989b3189e024428f86651b6a35f450741df875e198c3348d630ac61eac1ee832711d505e606680df00a6019c1e18077110e1a2c42f8c4f0122147c3328db51afa2212066c3af02f2014c033807707b2077c7b386150c2e356c6b18c4f04a6156c06680b703d6264a066c0531ece18546ad86171ac60a14206807707b21eac0f588d312420334029845d12c50a1675f89da84a701dc029806702f2077c7b386151ab6313c30b8d6307b2085405b840d0f56245472288c6842b019c34541df9426077c4eb834d140d077e50983d9140e0c6c47781a3089d05e61d7817903bd07ae12d84f5099e378a0bcc17900a63d9c30a8d5b0429077e03b805300ce221c1338a1307b23afc2aa89d71bc62964256893a80cf0ebc31f81df00ce037c1e1805300ee0a1443689d51c0a035c4c988d303d636641294285850a0b761368d56850b014c06f83c3110a3814330885e83d708740f5406783be014c03b82851ece05e430a86171ab6358c10a82dd04a63c1c469806712410b7603b8661060d0856749821508810a1624089d683bf077c06f8053050a0e244b1884f04da0f6c28c8da9116e07cc1228c4512f10a1603b89d712f6221c1fe8955140e061449d41eb9242352c4e941df80ee014c0ef8f670c2a356c30b8d6307863a4c10a83790bed077e1e1828f12f5070e1238284818f04340634039849e0ccc0e1811306fa03141ca803881af0944026811d017e3724042839506fa035a0dfc2dd068d066e1ec874c82f70c7c2f5413b80ca0cbc1b78395073a02740f5810e823b01341288b45017e0e6c042810b1dad03b6026820d020236140df813b0219014e029807701c609d41ec83e0819f14a47a68086819b07941bf8af680a703b41d680770786014c06780cd023a0cb40bd83dd0c2a185c6ad85ef0336313c4ca417b93320fb4493832f13be0e543108dc90cc63d8446c411d816e27b4627851f012219946da8d7d13d103361e183ad061e0cb4066817907ba216c7898614819b21cc4cc80df0199033e02983c301da0eb403b80cf0cea04740bd83dd0c2a185c6ad85ef1ac610340cd892300ca040c1bb417b87860f8c10e8926823b0f0c4f181df125601940818e2511b9033e1e183ad061e0cb4067817907ba185430b8d5b0bde066c43740cf865a0f0c1d6887301be099c7c08ec90806033c08e850f0c2a249c02a84a91abe3c0c044817a861f21dc0bc89ec80a70f0c07683ad00ee0c3c06f834100a60c64196844f06620f7430a86171ab617bc301847b081a066c627891711920cbc1b78491072a02246d8803b05de146478f433180ee0d04076830f01be014c198832f06de0e961ca83a486630c6419683c3075a1bcc198444f84da01346e480d306b30e546e980d886330f0c1d680b70632313c28f80910cca19a46da85631d9a0f7418f8a1880a70f0c1d6807707b20d64196805307ba18546ad840d189e111441c405380ee0eb41ac832d00a50d6605b8899189e147c04886651b6a3b3444b434181da1a2a187c0ed00ee0c3a18cc0b7075a1a1450e430f87b20dfc2aa8c10843b019406a405380a621920d1c2690abd067608a81a283370b542558d971b3a0c541ac821d068103b603b8319033a037c23580ed061d035e6e980d681db0f0c1ec819b089e019406a83ad092e0c7c21180ec892f164c6cc8376889f113c4918f2906ed113e0ef842311410e2628c844e81ab09c406d80d5072a0e220cdc251009a37242ac80bf06fe0e6c2dd80850336042c76b8dd2861f01dc18c80df033a11ac06f851910de12f4187887088d721cc1d6846b065e0dbc4ef839507120c7c029899888d70f0c49383e393be077e1d68400833b0c6412580df00ee0f640ce81171c3a07cc1fe81df07d21494055837f0d2214641228bbb188a0f8a1fec32f06de0e541c483a59ba618420efc11701be20cc211888e833b037c0ef819d07b60e941fe4427863e147c18743fd84da36a40f983db077e0eb428c83fd0cc619943348d630ad6158c7558e9b07ba0c7c47a43fd989e3c1c44f8423122d0e961368da903e6198428c844f074a3c1c33186651ac615ac7558e9b11750e964858423113906761d2819c87c70244431419d877e0eb406f819d0cd2158c1ee831f0cc6358c3408e0511190676627819c874b09a46d481f30cc2037c1d286630cca358c2b589550a323a6c42943a58a323c1c227883683bf077c1ed83e9075a0f0c19886630cd2358c2b183a5063e0f721d2ceab11ed0cc673b833083bf211424c888e80b70dbc02d81a3044e077c70e4389813a044c6b943779d56235218cc07707b20ddc1f0831900eb0cbc1b783950c2236c403a81128633045c1d683c306320f7c30a86171ab6358c1d68c4f02f20fa4755882686330f0c18c86171ac6045c1d281170cc20e221bbc3d900ee0ddc1f0c5590e990dde1d6807707d214941bb43db84da01346e480d3072a3a0406c806100150e9629280251d5614c21c4ceab12aa22f2183c525060d05e6133817886ef0f0c15183df0c2a356c18383319232))) (q (ReplayFast.packedGroup 6 0x1e6c08f879882e70ee46ad83b501720f442038e53095205cc16a831d06d20bbc728833700760a7c1d38b8d00da1f9c1118063022a05020b9c8130fca13ec14f826f022a0b140b9807f0bd90ade3e187c5023f0c7408f40d19ab6357c12d8e930f3a1f1c1e88ec3080e394c28784a90fd209bc08a80f902e6015411880d08537146c3f44277847e077c3288d5b1a96097e0be87ae83bf0ed475582bb0a8506fe6a586231d1905de78a8eaa82cf0b141a5807f072204d42d6415181720f2c19c81be81e313ec6bf40cd87620b5418e82ec80b312b416a832100b1016e06680f107b6033407887b5101e05443e4800f1042286c28c8eab0ca2356c0ef85490952016a0a8c0cd01e2205c3da880f02a21fac2b88c4c82a3064433088210fb613f4794854681e31e7c06680f1101e0ed41f487eb1ca6198c6b18dab0fb604041088d571d5215ec11540f1901e03343da824509260ed405c83330fb613f42a386510cae19746af8d5b092a03c43f5825f03f2063c75385bc81e309141348d6d041e08941138bc715ea01540b384a902ee1f22066c80f0ff203340758151056e09ec13b82eb0fd61fe42ac851b05e21f24139800f0536149425d8cb501e2084a178c3270cc6358c72f881c85d70ed40c888211d26198c6b184f51df236ac24384f90fb608343af42b78ff203ac13d8151009a094405f881d0f3e203c175815b053e20741c284fb19a63a5c6444151901e1ed415b84930ff208fc1da81510f92003c2a286511ab608740ef4151892605443fc42b78ff21e7c40787b5092608fc1da85450ca2356c0be87c9056e394c3f542d9821205d215bc3b50a8a19446ad8d5f04de045457a8ec30952143c09fc0f902e601541188eff09ad02f61cc80bd021a018c09f4151876a08fc2a283310ca104d601d82f082070f5c31a40cd819a11140668825101e205c16a83210205016602c85f0820720943e48817079a0994257854f0be2199c02a80590ada1e7c18a8e8310420adc40240cd826a040c3fc8825101e372406683950ca20cbc6ad879f04b20b6209ac7f9104a06043e441038ff220940c187b481d704d45a58151026a040c14880ea852714643d942418a321f1a075c5b10aa604bc0754151826a2d2c09a8151048231243cb83d10fe2096c14987e31016397c6c3862d0ca1090612087a918921e4c1e88eab0ca2357c6ad8443189604543ef424184820ed4624878b07a2118414987a505661e9a120c23d18920ee412d8eab0ca219742e3827d010a3d440f981ed177e1e3a042c24f1da6021408980c483d70ce4205415182a21fc43d6817d0f81054609a8241076a05443de87a3047e124c12d85450ca219746ad85c71d26398c0f5819783221eea0a8c30f0f5208fc3d481970f66064403e81510f4e07b43d281690b81065e3b983750f4a065c3d3430f82fa3aac3288d5b1a961fca120c3b504821ef43c684610f720a161dc8ed3049e02140898b8c848309043d4878b1d8e397c3d8424182fa1e4c10dceab052a194209ac103043604d408b821b026a0f6c18741358436203c3da813504821f6c33087eb06321e7c00782848633091413581d383a63aaa120c21b026a01d43cf87b5048209ac5028318826b086c09a879f04da0d046ab87da868304d43cf87b50436203c3e484fd0a8e19446ad83631e0e208209ac7c90f6a086c40781350fb60cce33087eb0ae2394a09ac7b5048a098c05c813509fa151c32885b9031e0c661f487ea81af01f406b421b901e040c3fc821b066604e41a0806504b62e9418c43418ff21e7c12c80c306310cce10d87f90f6a08f475586510cba171c73187eb043a1e7c3168408863719ac746421b8ff21f2412b831b0f6a0ed418c87f91c3603b403f821b0fb50cc66ad83279a96205a18dc7f902fa1f22187c30f0f910c663fc8ee71b0e2072187c79f0cee205a16ccd9d102d0a161ba882084a719dc3f941958fca07f43f9417999222ccc1728ca48207040c0ca8554820706544078825091a040c52c87c9095a05e20cac1031696128c12987ad1022123c0bf87c104d60a1432884c503290a166ad881118920a143cb425382062d2c25182530f6e159c24986511abe356c0a387a11e06394c76180890fda143c16c881f0a0e12fa129cb4b0946051c129830f1d5619446ad817f0af21e32187c48d076a1e2c3d1816d0cc6358c29f82bb89f61ec2129cc5900fe051c125848d076a09ac70e81f304a63aac3288d5b050a0fa46ab87911d0a1e3a142c40709aa300a129c1470f1609ac1f48d570f4e3c843d2417998321dfc60e410384a6040c3fc87f116961ea475586511ab62d2c3d482bb0f2631240bf87bc8207094c081880f1696060c3d64103847e096c76a81830ca219740c08d5b0b8e3cf413e81f3050a040c0bc800f03bd05e612d8183047e3b5432881811ab63cf432e85c704fa07cc081830f16961e9c0bc878a861f1e7c0bc87ea82070a140818bbf0f3e2d2c3c542858f922d2c3d1425390221fec4128253016e08fc5a587b70ace3b043d0817d18921f2a129c23f04b62d2c3db85670ca219742e3817d04fa1f2c0f98c49177e1e82081c7c31892019408187b4842b2efc3cc41df83d6313c0ef87ea83d7208462487c683bf31243dd4179876a08fc7608672819b20943ad87f881230f642ae874c80cf0f0c033805300ee) (q (ReplayFast.packedGroup 6 0xf41338db300ee0dfc08880ab0a4a14645dd80930f4e059c3f1403d84d6082c01e81c282f7096411e83c507be12840bd862d0c2905ee11e83c5043e0f7a01ecf3b0ab100be01e819f005e0f640bd825c836b09bc09c81b482f709fc77b40e980ce067c017803d027201446c2409185463c543c8407380ee0cdc40687b305fa2052025c077101a108c3d9403d8122012c033819f005e05840bd84cb00ee0ebc1bb83c301720f7c30b82671ac6378c73d803d0b96112414982450046150c074848b083a13cc1f984cd0c6e12e4188862500e60d74697833c80970b740cf802f04ce0ebc2e580550bb2012c08642dd9b660ebc1e183df0c2e358c0bd8ebf10520914697887085471e5c755878a812314b403b80910cc20976296806700ee097429283450fd10a2e26e864e84c7123452a419b872e0e820bdc17b06ae066c13183d90cc21562131c17b04bb0d5c18342198432133c2698d26843334b426c8d2882f70864151817a843305ec123800882f714b403b80671d7e1fda052c17b023e035c052802e83d7043405f40a5814a0974145826301720d5c1ec837f077e36cc1d786610156149416e87e70fc6360427d81eb04320b7c6ee428b877e1e6c1d782651d260ce424e84fb0cc619a403f85fb1ac6158c308834b1c020a2c1dd82e30f2d0b760498eea84bb14b41d7825d01c21fc40a8c7f51b0213ec10c866302a219a212ec79305621e6a052c0671b66038c06f852d00a621b2017c02f0cc202940bd811f01ae097433f830284bb1e4412e82dc86070efc20b40a5850200be08f817b014a0c0c06b837104ae0ebc017437184ae0cc41d5879a8607047c05280d70f2605ec13187f507560cc2052c17b023e035c0528257077e0c0a052c0a500ce354c4148245077e0de443840a5875e02920bdc17b06e20e3433082471b66013403380bf0fd2206c31784871bdd0e3633081119b66019c3d987e90222206a151cdb30cc215a403382a30fd10e261c6881a86e30dc40bd43778f16142c3cd43719b6601da0bdc3710a5a047c06b837707120eb4029879d01c205ec40a43898a5a0dc41bb837d80a61fda1bbc3710a5a035c44389d7078a038411f837914150dd6033880c86e314b403b436980d201b21a6c263005d0d1e03387f68483135426d8af482a317ec0a8411f823e1ee40338db3023e1ee406b883701be241c12c867a823f035c08f82810f1a0f646d9866100ee1eec3e3824106fe02ac292809317750d063798d80823f035c2968077023e019c3e3878d0f82038412c81bf875a0cc208fc7bd00a6248206bc0d7023e06fc3dc82819b66019a0dfc6610a5a019c3e083af0f861a143dd411f81ae06fc48383410f79040e4608eab12fd035e06b811f0786040c03387d307460dc43ea41039b66040a08fc10304da035c08f824905020d341a380670fa60ebc3ea833708010d361368249050201dc1a3c12b093d047e08180d71b660d8c03387d30fb2099408f410381ae06fc3e78067020625a478386631ac6393c11c8d2f12cd040e06b81bf0f9e019c72784a70446040a16ec3af0661041e083813081af06fc16e83410a5a1fc406b87a908461fca1a0c52d00cd029e0ff8e748013029c1dd86110012031219dc9950322277a0dfc33b037e18fc3dc433383fa0cca19dc1bf0682019c19d87d28683095c13a83d90ab2030403f83411d7e038c3ec849d0fad0d0613a819103da084c2db80e30b350cee3ea840f1a9601543318d631d562aac3d2429b80a2126c7b5849e837f06fc296807700ce1f1c3e087c50a2615fc334419584ea081c0ca41bf867606fc033807704ea0f642ac811d0a4a0dfc14d8d3a8677354c0dfc52d00ce01dc19b81bf0cc6358c7ad4337877e1302199c51d1eb90cc67b38d950c290c9e28f8c4f0c123b3218cc04f00d90b5e27e85350c8619143018d6305ad0c5e25884b509990c56031804a81e709c4079430f844a184a178c98719650166133805885df018c19d40499e56012215bc2671abe356c6e78f0300aa022407c8ef5056d0bb649488750cee2782157c2af06010bae268854c842f085c6c442bb84aa037423842b784de180213bc5191a063c1a0efc0bf00fe392a0e5c267093903ae2558af4819b13f4121812080b7033402d80eb0aa6129402d80cd01d603be2a980ee81d7033402d80eb028e204440f87a110322d2c1d887b70ace0914249865115ea356c25484b71d8631343e5850f03961fb2075c0cd00b6051c02d80eb0f2e20240ef8b4b0f5903ae02d80eb1696123425183b504ee056c002832b062d09de3cd881304ee1ec214dc5190535077e6b386631ac609140ef427789562bf20efcd2f1015047e7a4811e827f099c0b340cd819a04fc02d419789522bd20b3c5711d2504fe3f88b4b0f52091424983b50fea1fbc27d8d2f053e195c32c85fd09e2059a08fc3b51d5636ac3d240cd80b6033408f880b18921f043148e5e823f1e5c40583d104b2202472f84670ca21f8c6af8d5b1a963a342a787c10a1e12a41378115027d033602d8b4b00b603ac08f80cc82e70614755411f9892034408f87a3079a3aac3288d5b1d1a31340cb8240823f31240688d4b0cc6358c11f81de81a3097c3e140cd84ee08fc0ef86510cae19642fe84f101a20f4c002801b023e1ebc3d884fb053e03345da82c4823f0ed424982b702e6) (ReplayFast.packedGroup 6 0x14b4025833900461e3a025c03d009601d4004805301c2038c3cd800900a6038c02580e10086024403b404b8096019c039803d0012354c02980e30f8a05f43d840738012014c0718ded0a02194432b8d5b092a352c0cc4067807a00246a9805301c60342025c009007a354c02980e301c209d4025817d0f19014e0398053019a035c03a806681af014c066800f00861fda066c009007a14b406680df109621bc0488870819b002401e852d0f9e1fcc3fa809184fe0012029c07300a6035c048804301d2114406689110322249a074c04313ca06440f08996819b37b422886511ab6352c19d409180a6035c08f87bc80a7014c004809102f61f3a048c0cd012200246f686511ab6352c3f980df10dd033600487bd01be20ea048c0090fea037c438402f86a2190c3228d5b0b563a942a64023801e1f62004cebf00e6072c01780e9075e019c0278009037e22cc2868023090e01d442589650686054203bc799001e2052017c073005e048403983c3075e01dc11d825b0a4d01de17f87f48013002414080090276024406b80cd0359002609d809100861f1c004813b00861ef43e380770122035c0c880c10f8a1eec03f81f5060d04ee09d8281036907566e684e8836b04ec04880d7036a0f0c20b41b58c2a187c6ad85c71a96075434a413b80e6024406b803d1aa6047c12f8d4b02fa198c39887b0823f1fcc6a586630e621fd2048c09102760f0c3c6811f00e620ec2d185c50ac60a94421413b8276024402983af04ca06d46f184b710a106d603983c3045e223443884b70ca904ee04880530f1e1e6c30c8dec8123024409d83af04ce0f14039811f0cf206b209dc0910f8a047c039813b0f79024602981b5075e19dc0398091069a25920dac67700a601cc1298ec7036904ee11d813a83970ebc1e1828e837f354c03341b592aa1f520d8c58b0cd23a4a0d6c11f0f7a08bc492408780f2021a0ccc043007a1f1c060819100fe06b43dd409186c20d6a039cdb30079010e0218073012205ec074803d1b660664482884a8333010c039809102f603a412d833107562414429417b807a037c0718db30a5a212a048c03d00e602420a8cf690551033601e8e4f047208041d782a2808700f46d980cd005e010c090cebf0f9d033601e80731b6600f4066852d0f1e03843e740cd807a024606b807580ca0c62039c03d1b66010e1ab83d90ab2010a025c78b01c21ea2021c19f07b2141c1bf833c807b012c03b8067007a010c17e882304960e22021c3d9007a155403382df0096010c52c8053012201cc16e87dc80e70f642aa804b14b2092c6b68150807b019c16f804b00ee00f403987d900a606c403a4073809601dc125806703c235b43f4403d8096010c0338073022e00f40488121009601cc08b803d00ee03341f4804a80e7010c033805300e602420a8c05300ee033628c852507b2141c1bf84fd1a6d024616f80cd0fa501ce03980530086019c0488121827e1e92048c06705be0334021407380a6019c16f804b00860134069807f019a072c3eb404b81220484017807700ce012c0cc87d280970484017804300ce01cc02582410fb9012e039806705be05440908043078a08ec02581bf036a09042b3817b0ca106fe77682410fd906d67aa804280e7019c16f8151024200bc021807700e61f64776823f0f9a06d40df846f0f4901ce03382df02a204841918073008601dc03380c303de1fa42438328864704843b941bf977e07cc15141b582a204840f78487004506663b9880c82f73bb4151817b03310546021812100ee019c21f81210086019c0a8866d0f8105460218267037e048602180e10123010c03387f1075a0544191404b80ee019c411847d05f9010e033804300961e6c0da83270097148c0f9806700ee0f6c19b83390122012c40a409180ce0b7c048851909fa0482021c06700861e6c19381b580ce01dc3ce8797065e1e3c01e81b50f32109c3c8432f80ce1e5c20a8798864f019c31d404386820cbc032836f072a0ef404480d51b9200f4021807700ce1f5c3ec83270f990d060298067067201dc1ec837f0ab2141c19ec4fd1a710cde03b83fc812301dc033833705be1eb404887ae8087019c03b8043101a1fc408887e28087019c03b833d0086389219ec7b30f5204443d3433980a6035c3c741c3838627da196c3f507ee38e2194c23f01c21542120c23f075e0f1412083531b7909761d9825c84ff0f0413f432380ee0d1a18fc2050aed0c461378d4881e30ecc07843078766395a181cb4b03450bf603b83748013092c00442fb879234c2021c04306510b7e1d7805a814b047c4874053833e0292021c2db00a50106021800100810b7619683c506810b0e161814d16550b0e3ac8c5082770eac09d42a38786179a14cc47b0bf60b0a09dc25901c204ea120c3af04810a4e0e1865084ff0c8c17d425d8a0237b47048354843f344c66182e91681070e6af8d5b088d04ee1e285268223063c0fa8e2881cf052c6504091863e0a6201ec03d07560eb42968067101500f603a803d005e14b403380910f261e2c07387968123067c052852d00ee0cbc1b78395049e04ec21d4075833e029403a803d0cc236cc03b811100ce0242090c6471eed00f6017803d0a5a038406f87a90fe21fd403b824506fa13ec09040938ae2312a01ec02f01be03240cf83d9014a)))) (q (q (ReplayFast.packedGroup 6 0x5ea045c0cf04fe02e404582fd01ba0c9c03e833b02f600e473e8168811702e4067827f011608da05cc0cf0172068c11bc237064d068e13f8039186205a205cc2fd007205a413f86ef0b82356c6268238811736cc05c4039834600e404582fc807309fc0d182fd064e03740d182fd0072022c19382591b0e05ea045c19101160cea19ec35d09ee0cf21acc005135230c4440419d803e133c0ce415f9b8e0b02043c15f010e0e9a107c20f04de36a219ac2e50bba173c19a4349889a12221a2c12f025231820fdc1fb04020dd218dc2a5069a11441ae42fb89fa040a07fc23d01fe09f2039c55900e506d60d681b507120ddc11f82d5879e0aea141c07501ba16ba123c433083d082e1e88f588353323465082e5166104fe1cc860a81d30edc79f8e6a81af023408c40b981ae037405c877705fa12944f640d7850a155205cc199017215540478b4b027e23fa05cc0dd017227a4123828318c603a450c40b983320ed41e580dd01721ddc17e80d700fe278c16a84fb08c9066617d888b04ce082c50981a913b6066462c807f093a283a105c20b141e06a44ed831b048e016c1a2888b07a2381475d89b2868b066450781a913b6016c7068191011204644d9420b8332283c18d81a913b6016c10589b3023202240468e0d11150c6e02d831b0352276c0cc80891c1a222c04683e913650c6e0d489db019e066402d82050066222c1e88c5909fa141c2948e0f174e083c4d942fb835200cc4ed41a9833206a44458c49127e2d2c0be88f28353283c02d80dd04b61012062c0c505ea033c02d80c100fe06a440f42f58a5a016a062c08b018a0ac444b408b84ea155c04582b102f50b5e12d831a828708140a142ad8102080406e825904760bd2136c2f107260d1427b8264846f09b410bc55514c1079e0f3838d0302094a0f3c17f030606b20e0c62106b906c647084c512dd036606c81b101e2070455a80e2838300cc0c182fe836300cc0c082fe81b3036401981b102fe2d2c46841b1830203620cec4db1a41054e69788fa828f175c2e840d980660364624892501b231240c18b4b1151036662480d9028e054c0c8819d0f761efc23681fd0a3614dc3218d5b0c421f0a0cec0d9028e054c0c88c49169601f40ce8183113d067622881831139054e6248b4b030622aa0a3c2b101b3051c1ea827101b2064462489271246022428c82fb0c12365a0a3cc490f7a244449186210cca15ac48f81ff0a36079a08cc1ff0231050e1e4851905ad046628d826109f6029c62282170c85023e0478d810c120bea062c25903623a6203dc4fd09f622ea02fc431038100ce1b183e900be00cc745405f80660e947404033889e01940a3837f04da36cc0a3824b007a149468780c50226011403d80330286017c00f83f707fe34d404c8dc51b7e335463e8cf705c60b1c18482ac818b02fc1ac80c480f709b4125811901b201ec00582370736184208cc26d04960e541cf85950c21014e01c805b0646080c29682de80730e8c0298191033a081c0f983a300a6064410282a504e202240a98f170232398401c419d840e0cf450d80230a320efc6da86650ae6352c254819d0359014e1038205054a0e8c02980b10a5a03b4188834d04a613ec79186570bfa0d2417f405386520acc02943bf9afa0d320d5c3610356040a0dec1bd0bea135426e8d3c875f0894786405180a20c043248f7e875b123c12942a389fa0b7a074c94b087a02da067c3ad131a0a8c0678859028e03a21d6c989019e21640c883ad0546051c28381ed042613ec65943ad8546033c42c81470aad0026004895080b7002402d43ab8012261a1b2c00906c90e8e0048ee6855b002415643a18012270a1cec0090e550e5e004879e872700243da438d801222b21c4c009108d0df600487c886f30024504433580120cd21bbc00912350dd6004895c86e300244d843618012269a1aec00913350d6e00489fe86af00245064355801222521a9c00910390d4600489be869b00244f34347801225221a2c00912010d0e0048a0286830024508433d801227aa19dc00914490ce6004887e866f002444443318012219a197c00910ad0ca60048874864f002444d432380121fe2188c00913b10bfe00489ce85fb00244f742f1801222fa176c00912f90b7e00487da85bb00244c542a5801225aa151c009131d0a3e0048820850300243f5427f80122092132c0091199097e004883484a7002446d4241801223f211cc009143d08be0048a1683c300244dc41cb801224f20dfc009129906d60048942835b00244944199801228520bdc009144505a600489c682a3002440b413b80122242090c0091305047e00489f8821700244f94103801225ca078c0091265038e00488e6819f0024067898f07723724078896d1b66038c25180cb0a0e3052078c2670fba033c2028988819f033c3ee40e992da0ac44c440cf81ba25b46d980e9020619446ad80cf1d8503a60048b4b131d033e004850f131e316428d895f04d2083c06740e389f62622070c3f91b49037e2ab8c590aa902a6054814b029a2c8a06bc3b91da5034622a8310819b0edc71140919b42352a03bc3d11db101d627e861c80e7002428382f0808f0944085804702ad019e1e6839280a70024176404b9c1203c2021c1f902d100f60048f1880472784004c043007a002402980e301c2) (q (ReplayFast.packedGroup 6 0xd540b385b110e20504442888d079a0edc12d823d0f3608040608e4f094e0c6403f80750a0e088c1138069002200bc0e4864b194e057c29480791126143c1f3837a83a30d540b385b103a5059e0b381d503a21ddc43841d183a2059a0eac16706aa154c0e9c87103a30504296888482cf0d540b3855300ea21c40a08885111a0f340608e4f044a088c438825b03e6084c325850f024a14a40f8416783e60d540b388710282096c44283b7111a0f3403a81c986aa34cc3ae889282cf07cc52c884310a60d5427e8277094a224a0a0c3550772223475586511ab6352c42183cd04b6153c254854d0a1e0b6c0b38c4d1126218c1e9826f022a158407c83f100360504118836b03e1012e0258d2e82170d1c6a5822e800b031c002810b0bc1070e0d181a1199106fe12380e883770f2428c82d6800b0b4400241b7864a00120d9c31d000906c6166800483570a8400241a3859600120d0c2c90009067e1638004831f13942644177859a0cd20b9c3b504c505b612781ea804300841a44141806e05020aec3b91ae505560bf8183124d051e11f845106aa0b54117406583f60192099c1b506f9047e067875f11b9045e0e884068223051415780a881970f3409d40a381460e1c1c7854302661942055c1c90a4a00cc055808d1d5a36cc1dc8dc90392149401980ab0aa6128c046851b03fe076c00f8ba90422032a085c3b10531040e1c1805a81ff11b400240f7806e01b207ac4db09aa32aa078c00700d1038e195800481b70b9c0db40d9812e0752044c089164e052c59d40898292053461e4065850207d416f400f80660874139806506de003c04480db072a374c7694089843a0dbc044800f1892038c624800f01b20194624800f156a09b418c81fb04b609cc06d83bd06de0224078837507420be41a840f181e20d0416e8eab031e19446ad84770a9e075c25482d881e313dc0bb82ec81c70b7c191828102220a3a06cc33d054903360d48b2d05c62cba063c29f0009029e12780c681470984175402f840a14641e4802e81230984053400581b236cc07f80d90a5a258427e809110d600144e589cd0a0e37b41498c06812303fc06c82ff1c9e088c066847f0fde27341c080890146046404840d981fe0364002803301c627244e58b4b189223440b9891e81b3036407f89cb01b203c407f80e31696234448f8173139103c607f80d901c62d2c46880ff1392312443583d11d56067c15b865081b303640718b4b01e223a4019888113ea03d4107821b126903d606c80f100660d6440340f181c60ee42a98dbb1a6609a407b40e381b203fc17f810b007200cc002833901ea03c41358117041e038c048824503a503d607f82ff00660ce4002810b076a03d4026838506b6051c5f18b1b09f60a5417486510a7d03d607f82ff00660ce4002821b01c5036606c810b01fe0bfc0198339000a040c06c80ff05fe18e407a410381e20f1c08f40f581b2040c07f82ff0066001408584cb091a3abc3288657092a0bec1218155041e06ac07a815d094606c20aac0ff05fe356c019833902da03c206cc15501b200cc00281a1099606c45a584a282ab036401980050342016c0aa88790346358c0df4155969603640aa805b0066001462c81a10996128c0d98d63037e21f441584fb182a05fc0dd85d5107906fe618828d012106ce755853f09f6238a0d8c507185230520d1c1550a7e13ec4f840d981fe27240d084cb1696128c4e580d90642300a06cc4cb01fe036400241a1969606ca0aac3b3076a27c207fc0ff030606fc0d082f5169603fc0aa88b50476364447041a1837e2d2c11f80ff04b60554103827d0b82170c6ad8d631b3a068c0d840ff838607e411f81a1037e096c0aa82071b0e08dc4f880ff1696238a11bc1bf10fa0a6c62488e302fa24c20d0c1c30342055413a87950322024415f8f390ffd070e12d815503860bd43e882031b0e20020e1c25b02aa081c0d18d870812141c61485c10386301a0d0c15504b60684401840513f9068611f815503420ac440041f984b6055440382071b0e28020dfc1bf000a096c13a80531b0e0d6a0dfc15504ea17340df41a382aa096c0fc8d8706b6055412d81f91b0e2d2c29688e3034627c20fcc20705e905560028155012206440df83d507720e041f541bf86860ac41ad415583f206fc28d84fd02a907e628d81fd047e31141ad41bf8a3607f400283b9037e01f40ecc3811c4506fe11f8c4512e1029e0ff851b014e192c3228387069d068e12d80ff077202146ba40d981b227420d0c3c90a32081c16b409183422644048885d0fc209640d186531b0e268a048c9a1034226441b08c49122608fc04889a283470d840028c491226068c6a589a0834706844c886631ac6397c4d141a1806600141b081a10aa6129407b41a19b66267c1b089a901b221741da848d1696231412281a115e9067e3f78991186221aa0bdc25b01fd03de29289a50049032627e819f019206b40bd820301ee06440df8a1b0b2e0d1a07bc55906ee084c28d80f6819300cc1c480c902f6092c6d981cb076a3d0c6b6837682f70e241e884fd048606b42ac820306fa09e406e85c31b1a358c2548541090e13ac00441338a3609840fc818f1ab611dc02185b90a9607641c4813312e905a627e80ce817308fc12282528117146c1a84039811600e40b4827f08a2) (ReplayFast.packedGroup 6 0x992011c02302a208fc00680d4823f047c06e826502f60dc208fc0b902b104760068331065e11440a0407384ca3aac1b8403d801a0d74194808d02320d32019c115052d0036019803d001a01f41098072807b003401e8525006615647854103844e158207fc1670402003419740fb80723cf40e040f385e2114412040ef809e129c1b440eb85861a0c06d40e780023692071ceab01c605ec1ae40e38cba171c3288d5f1df63bf419440d5804607840ac813a819f312c19840c18ce21512059c023096e06b2055c0f114cd027610082f0801b09c406a806101560214008809d001902ae01981910a0e15641d5837f1a7101ce0298072813f0b141a5807f072204d405f409589f60502041c0010c1901c672780c10446129c0b8403f81aa0214030839501e500ae6848ccf033e33ca014c00108e9005e00b802919f6067c689402983620684675401799b232ec0d18cc4801733245a382e9029e036a000c12907ea0b0409780010852002c650842b1a3610bc001842d198a00742e9858d098e31d42398ceb0052183c31880948017104c2158429085a0004097842f0006052c03885910b5215d42c684c707ea0b042398d9f013e109403585e90602016c00580830689002e13d818b015e02c426783e517722e7c663801705d200fc015800a813f061c2678ced0c1e31da038c07101f63e0c643409582c238b468c408382ca328a038c01d1bf6039c2e9814b1a35017627e809e800310bc214842b08e60fd4059807103320004171819f05ca06ac1608c3d1a022cec097812900d62fdc64c8c6f16fa09ec2e9816301061642000c0b308e603140978129016611cc0388199085e10ac214842d01c2038c0d98413012a01ac02e8001051233845f78c37040a09ec0a5811e812b186c217842d08520254173816b029623e204acc35166e052447c400180d601740008cbb16ea2f9c6348453005217ca02ecbd7190a317c5b584530052058c2ef80dd012900060008bd1184609ec0a581a5023e02ac067400180d603ac5ef8bc516aa114c0b1805d0002130a075c06b04f603ac0c485a70b4a163c263860f1f0a30ba075c16102c6063c31940e399ba32fc173812f02522ce45f58c8f18d601ac13d8453005216d45bc40e187ea0b02059c42d08523e1c07180b301c20c440c1811c81c302cc0718b4b01b606dc071818313a5036e0af88d2816706dc071842f085210ac23983791696036c1f480e100b6007c09780ab06da17e2055c22b1aad01c621684291f0d012e1dc8dc900e203bc0598db1006600ec07f804b05ea198429284cb09460914282853d003e10e405580ea81ff23dc4778833195205ca025c071016603bc26583b91b92128c02583e90a4a141400f817f0399012e1dc8dc900e2132c07784a30166184403f80330baa083c0f98525048a141407f801f0a36012a07fc5250a0a14f4299801f1c9610e4075c0eb136d02ce059810310e60f44133807101de275c1dc8dc911b212444ef84ab0642153c333863d01fe137a081c0710772372405988d9001e0552077c0b31b6614b403883b91b92074a05bc3811c7901c614280b3016e01c4077853b0772372446c8f2313c901c603880b70166040c0a98927121a154c125808109fe0a1c04882691231054e03880b3016e0ee46e48291001e23640d4896910e6020404889991e4619446ad84070952158407c822700d62e32081c9e50522251a059c071040e08fc08180b3128e003c0a083d101ba0aec14b8115137902ce1dc8071050a040c299823f040e096c72f8d87188a194432b80dd0a22145c28d8d5b0ad614e40ec850f0a66141c422843910aa09bc0408f5304ba069c08a818d08320e2c44781f10a9e12c471780b31721040e1dc8dc9047e05f40a986511ab607a205bc3b91b92240c05b8899006627b4007817d129d02de5108071020627b405583e9016d040e1568285019d01c617a83b91b92016c08187f70f660c6472780c10446089c03f807108fe1e743ec856f103637b4183865102fa1fa46ad87c71e6215820e9c8d912d21fdc07f82b883a30f3c28441a992d213fc4f2404b92b6012c4ac40db891e123447540cd8352036c0664139827207445f2819f17e907460d881a317bd072e0f380388287327c64381a1192500be0a180ad005d019603281670645028e28d84fd0486028a09ccbf117c2068460040c58072040c02d80390ff60edc2ab80c51a66208a08dc13904de079408d41c986120c2c5b8416b885e10b4592411d823a0c420b3c06506ba07dc15240fd8a0604ea072c19f16a9032607289dc814b032405240e5818e274a04dc4530052039421080fd08f21634263809b0a2a3a72010c30d089a00840b58582823b057c08e837102ce07241ab8333068201f402d80dd066d07261b881fd04aa361c1ab416785da13f40fe8166835f11441ab416784a2372402683a903bd04760af80ed023a0cdc0d782ed00b613f4101804d047e037411084610b860ea42d58d6304523abc03f8166823b04740c8805b06ae0bb417c8340835f096412b8337001e072a0b3cf57035d057e476805b04b6081c0af88a5001e20b406e8d8682bf1b14475414186aa057c4388079112e05044188db3171e221401d8eab0cb213c40b9888c82bf01e444b8141030620c20a0cb4b06a901e61aa8079169620c203cc1d110a6))) (q (q (ReplayFast.packedGroup 6 0x32fc0d18cda819f033c003c007008a028a067c01b019e3cac00840d787020302062c0c5173903560d18bae81a7345c0e18cee81a3330c6748c731ade2e02067c23301ee1592060c5d70182139c03882c100721612060c5d7090a0304065c2c100e103165cc81a11729030e6838b7f0bca31c2060c4e7090a00a205fc4dd09b6349a05ec06f01d502e603781cf0822036a05bc0471b1502ce6868d2b0362334a055cbe317e6067c5ff40a7992a32740cf8c8880e301c46608cb903463332038c07119ce06846834071833e06c4678400980e20022052c2850011028e0ae8008813b06fc00440999a66002204ac0e90011024e09f8008806300c4004408d9cd60022045c1710011020e11a800880ff31640044077971a0022039cb8f0011019e2d6800880cb38cc004406387a6002202fc3e7001101662a9800880a70fbc004404d87d60022025c3b90011011e1db8008807b004c062403996960022019c04b0011008e5c18d1319d60c4c0418d188027002402d83b7099636cc00985571a65004e004805b1b66132c05b400d975a2ec40d08bb68013008c01e8033014a00246d980228013008c009800900720034181804d0486082c02381af06e101360048033001a00e41768059024100360068033001200e419783370486032c7ac40238066002401c8023009a0604052404d8046014c00940238026094402680bf1b920e6c08d802280a70024006832904a200cc152824307a200e40d68f591c9e0c42019c033002604040268052806700cc10680228067004c1268009042e08b402f8157006606e4069405f809a004a029c52d00260934004806f075e017c21a40138012004c2228052802701940098047001a393c113852d00a602e4031832900ca0c6c1a685610766065a032c063001200e41b28db30759004e00484a300c6004c01c800d06520c442ad80b9076a019c6a1405380ca01cc004803902fe014c019407380e6018c129804701e60fa4132407380c6094c006825f008e198412080d704c9018e13a8047001200e4006802303ce060c08a825f01ba0acc04e8062808f016c6a9800900720e4c02381830645019e2698af48027004c03380228027004c093803280cf004c08a83e90012004c091803903ce0024128804d1aa604f2009c12d025e019c00480e700e6004c0e3406780ce04bc039c0090aaa0a240114067801215540338009000204bc23a80e701a1019e61c80658012072a031c0b9001a094c14b825e80a70844052403d94b200242aa403383ba00260048023001a36cc031805300660cdc01e83b51d5614fc12f8487009a18bc06940538012008c6d9806706ae019c02980090046018c032808d1d56394c334858b09ae0154555824080cf014c004802300c6035c032cdb306e201cc1da8eef009a0dd4069858706a1018e00480230ca2018c0328d5b03c2352c31c837680cb195c2b586511ab6014c00681ff1ca6146c74d814080c7014c00486570ad617f43288d5b004636cc265803d080e3b0c72985170a220e741b8837501160c7c1678063083218ac18b81e080c715ac2fe8193063d00f6006803c80a7002401180479b66016a01ec32f01460cc2004c3e9007a002405c80470ca234bc1a64047801200341948d5b080e02cc2ac8009001a0ca46ad8407095213ac2768469090e014c01e826f05de011c15284fd187e37da023c24f0a5a04342ed82bc807b00f41268009001a198402985591c9e030c0268aab062203c408280bf0132011c0dc8178807b00f4124820f001a01340558aaa807b014c2ac8009054a094402684fd0996372405f834d0a0e0ea403f825d16a6348c0bb805c801309d4006825b0ab2002427684ef0952121c0298063007a19446ad84070196153a031c23f04b609f46c685c3070e35e2004c00900c612a4270806501ba016c0168f8680cb08fc12d800d02760f342a786631ac634bc0a0406384ea1564004806300a611a42758487187e00f2031c03301ba016c29682a2807b08fc2a28e03076600cc06e83528067003404a400984ea014c11f825b001a002413e80550b82357c03b8d870281002611f8023001a00cc004813b072e0e2425b817d01fa097c07680fe80130f44019823f04b61564029827d1b1a17042e184a90012356c6b184eb090e13d41d9810a806708fc011803d00a600ca01ec023047e003407c84a900a603f2011c023007a0c8a011c0a7047e008c00683cd017a019406e833100ce033c0be813300c6013c04980d480c70034036806302da03ea033c00d04a2013455581ef1de602aa032c0bd00460f34053823f001a0304067804d03de3bcc0da806500cd030605e823f001a030406a805301c50306053804f0a5a01941098110817b016c296859e814f02f400680c100b60e4c0be804f077604cc18a80a70b3d0306060800d0a5a0474198837501ba106c1a8411d8a5a08fc006815901f7051c19740cf801a097c15d82648183008c1e680bd090e003407d86511ab6014c08f80ce817b121c0608023001a126c02d80bd01f606140da40fb847e376406a40bd80b608fc00680d5076a151432e85c7017a0cc406e8053081102f611f804d04a2056408e8dc9017a02fa06ac00d06e2056419b40c1847e008c00680390302060c09980fb0cc619a46b1858b01aa07bc24380c081ab00341c9825f03a2) (ReplayFast.packedGroup 6 0x16c03380db015e02c40c8802504f6002c46b882905c2031c002811719963314632809b196d003e0178003025e04a4025805909ce139423484cb002a00ec035817500a61094007802d004609ec0a584c3124a228400c800505362482017c003025e012c27384e509960054017806b00a6003c01681b3006200cc210827b0296062c2d382ab0b1e39b42258cbc80672df41868cfe805f000c096804b00b2139c00a806f005e052c0a48040805f0054180805d01b5000e096804b00b2139c00a8003012600bc0358033060201bc06d809505c62c92019c093029a02240cf8b24805f13942d0800e805b0fec026802f060900960528282802b056c00a8433009e066a00ac071003a006c016802502c2018c17984e90952003c04180590996019405b83811c0e01a40288649086e011c027852d063238fc1d3805500660dec16981310a1e07cc00a80750b5e0f3c12c807b0a9a17c404486650346390a00ac01500ee0aa43278b4680ef068c59e828b1881005662a8d3f169a0054261407180c6020c6d9855680d3018c0c880bb0c0d018e031809c80cb0384703406186020232029c00f00a6324c03b8ca280a707240458c9a8097012c029405d8366003a026cb5901ca2d5a021c38100e100fe0f68213002d00ce0b780688063067c184830b16ed00be15a813909ca003c071819f07f50096219832d1c0d00860268138801f0084007804a8043014c007c02500b20084019802f001e0ac473e808f12ca265401f886e801f00940108059001e00ca017c4fd048600ba007c9dd01ba01e40308031001d00ce02187f280430164010805b102a1fcc40984fb1cbe194432b8d5b0ad600cc0c8879901de393c203822709521582019c1951cea1f92010c02500b200cc01089dd09f601740c88995023202b4048405d80b2277427d83b310de0f447028995013e259428382050102017412e8469053a0324069809701de040c727402181ba08fc10380650282033c7ae8d2f0a1e146c32b817d10c216040108115038a09bc42880811ea6063405a81f080cb0644007c039001d009601280a90066029c021c2b110250096054825b047e00946c38d2f016607cc10381950ca202ac0c88214804b02a40318043128201f40a08191154a26d428d802506e6019203ec23f04b6204c103827d0b8230c434989b4808702a411f825b1026081c13e85c100860a540a04043815208fc12d8813040e09f42e08191136a010c03e8980816708fc12d8d871a5e081c0ca8ec703221e62055c7c3080a2502054c0590fe6027c4b284fd040a277428383b30102301c02e81b104b9027e02c803911aa093c29689dd13a60ecc27d8f230926195c32c85fd09e2032404f40a7840e08fc0dd409d87020072046c06f0119019e06d806701990236054808c80170c04005800281170c345b6407786120c4c5b74067840e07fc461400b8016346a007c207001e08fc03389170a3631144a04067847e081c0be88c90a36311447a406180da019c03b80610446022a026c00d015a0132006c00d014e02745d540a78362067c5d9409d81aa0032026c04d0189005e00b814281330a9c274409585ce053406d4093986a067c61e408d819a036a020cb37033e2cea00bc017033e06c464b401f860202e200bcc8b03463212009c4cb002601040468017025e039c0148ca1003e04dc344408d8082004c0468017802e025c0de408d8026132c09780e70b7e00a400f813709aa03d42978d448027004c020c02d037a381c2658d9e8027136c283809309b230040de8013011a04ac001814b012e330c09280d1089601ac2c88b41043e15d40204093899604bc07385bf033a136c2678ca30a5e347a046cc9f018202bc2948bb6809b01340d181b1172501365cd819f172d012e1c0804b013100ae283816901a5007600e815b009e0272013c107061e084a010c92301ba210200ec053009a0074010806b012a017c3418199004e00ac26d85bf0bfd009e6e6804c804301340138dcd004101360388027003a02345bf8d0700d6025c02980951a16017c269804c811b009c00e809300d6014c04a808c81272e1c0d88b72811b017c05f804c804f009c03880a71b96018c049810900aa009c038845f02ea058c00e808d090a0d7c10c80b309f6252a053c027019501363418198804f0074014804d0126042402a801d08b211540ba8b69004e251426a8cf5033e3342026c0930212015400e8cc102c6013405383ff08b2115422b8ce702ea342c6878313128a17fc684812d025e000c64e852f1ade34340a28f34814f029c026c0931982007403882c10212015406185990b1e118c6ea812b0006112c0268d09008e1212053c01d0051024e04985b30126029c0d880ab1b8631e2055cdcd0125029e0498dc318cd024e00e8071012603a46334093812601c400e819f01d231b2049c071003a03a4638402196e62dec0cf8b7e803b008402984e7003900860388021009b01340318dca8043014c038804700be036200ec0931dd2014c02c84cb09ca3734055801d025a02f200ec12d00d600ac094812f02ea2da401080a7098609ec00e8921124606cc660402180062d846298c2700423142074c45b0051038e5f48bdf06262d5206bcf2b0225033e01c882e81832e740588c9e80bf0304104805f019e035a069c0d301c606c40cf8cfc81c7)) (q (ReplayFast.packedGroup 3 0x260428045010e037a000c003000a000401483ff002a013c0f18300800f00d40364005800a007400a804b0412010c003810f014214a403f803e800b007400a804b02720824001803d004200340578017000e043c74b802b01a6004c02f8db300120092001c005009e005400180050096006c00e82090086018c06b8003002a0014021804b0132006c00e820900c6017c17b8048800b001400a80030096017c27180590a5a393c00480ef020600fa002c01500060074025806d00360824021806309d20c042418f2b0145000e04e804b00b2139c2348015025204bc0968003005e003c036830100de007c0308f6900aa) (ReplayFast.packedGroup 2 0x12c00d801d041200040318dcb06ce0e9c0018011006e001a001c01d0096082400d80011b96018c16083ff067e00046e1801d0c9a3734025820900ae005401c80851b663e1c0138e4e80030014097800b00e6002c144801d0412006c0008003000a00a41ff80630011002e00185570095))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24169 : (runProg 6 (evenMask 217) (s24169,get4 s24169 0) p24169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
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
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h62 h63 h64 h68 h72 h78 h80 h84 h88 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u72 (R u68 Z173 68) 72) 84)
  have u66 := (R u84 (R u72 (R u68 Z179 68) 72) 84)
  have u76 := (R u84 (R u72 (R u68 Z184 68) 72) 84)
  have u100 := (R u84 (R u72 (R u68 Z186 68) 72) 84)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s24169 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5014 u76 76) u100 100) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1425,(R (R Z5770 u100 100) u106 106),Z1425,Z1425⟩,⟨(R u113 Z2512 113),(R (R Z7462 u80 80) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3713⟩,⟨⟨Z475,(R Z5273 u100 100),Z475,Z475⟩,⟨(R (R Z1653 u80 80) u88 88),Z6368,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2714 113),Z7630,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4078 u76 76)⟩,⟨⟨(R u84 Z920 84),Z5494,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1973 u104 104),(R Z6672 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 Z2965 62),Z7788,(R u62 Z2965 62),(R u62 Z2965 62)⟩,(R Z4395 u106 106)⟩,⟨⟨(R u24 Z1210 24),(R (R Z5625 u103 103) u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R Z7146 u104 104),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124)⟩,Z3434,(R Z4651 u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5042 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5839 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2529 49),(R (R Z7488 u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3765⟩,⟨⟨Z554,Z5420,Z554,Z554⟩,⟨Z1725,Z6432,Z1725,Z1725⟩,⟨Z2783,(R Z7707 u104 104),Z2783,Z2783⟩,Z4194⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),Z5533,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z2033,(R Z6944 u80 80),Z2033,Z2033⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7813 u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩,Z4470⟩,⟨⟨Z1315,(R (R Z5664 u100 100) u103 103),Z1315,Z1315⟩,⟨(R u109 Z2322 109),Z7284,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3506,(R Z4933 u76 76)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),(R Z5227 u103 103),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u29 Z1505 29),Z6136,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2576 49),Z7536,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3854⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z5439,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z6540 u104 104),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R Z2835 u127 127),(R (R Z7741 u44 44) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R Z4227 u106 106)⟩,⟨⟨(R u93 Z1083 93),(R (R Z5559 u103 103) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2133 u106 106),(R Z7010 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7835,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,(R Z4526 u106 106)⟩,⟨⟨Z1355,(R Z5689 u106 106),Z1355,Z1355⟩,⟨(R u45 Z2384 45),(R Z7394 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3614,(R Z4970 u76 76)⟩⟩,⟨⟨⟨(R u72 Z328 72),(R Z5250 u103 103),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6280,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2614 113),(R Z7580 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3881⟩,⟨⟨Z787,(R (R Z5465 u100 100) u103 103),Z787,Z787⟩,⟨Z1930,Z6596,Z1930,Z1930⟩,⟨Z2867,(R Z7762 u64 64),Z2867,Z2867⟩,Z4336⟩,⟨⟨Z1148,(R Z5598 u100 100),Z1148,Z1148⟩,⟨(R Z2210 u44 44),(R Z7088 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3319,(R Z4589 u103 103)⟩,⟨⟨Z1395,(R Z5727 u103 103),Z1395,Z1395⟩,⟨(R Z2459 u64 64),(R (R Z7445 u80 80) u104 104),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3653,(R (R Z4992 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5021 u76 76) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1434 u20 20),(R Z5791 u103 103),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u113 Z2516 113),(R (R Z7466 u80 80) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3722⟩,⟨⟨Z512,Z5280,Z512,Z512⟩,⟨(R (R Z1657 u80 80) u88 88),Z6380,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2737,(R Z7690 u44 44),Z2737,Z2737⟩,(R (R Z4084 u76 76) u100 100)⟩,⟨⟨Z936,Z5512,Z936,Z936⟩,⟨Z1983,Z6692,Z1983,Z1983⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7798 u44 44) u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩,Z4422⟩,⟨⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R Z5634 u106 106),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨(R u45 Z2298 45),(R Z7154 u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3464,Z4675⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5211,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1488 93),Z6048,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2549 113),(R Z7514 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3793⟩,⟨⟨(R (R Z562 u67 67) u76 76),(R Z5424 u106 106),(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨Z1736,(R Z6448 u64 64),Z1736,Z1736⟩,⟨Z2787,Z7718,Z2787,Z2787⟩,Z4202⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z5537,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z2041,(R Z6951 u104 104),Z2041,Z2041⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7819 u44 44),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩,Z4492⟩,⟨⟨Z1327,(R Z5668 u100 100),Z1327,Z1327⟩,⟨Z2329,Z7351,Z2329,Z2329⟩,Z3547,(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R u72 Z277 72),Z5235,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1528 93),Z6156,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2586 49),(R Z7542 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3861⟩,⟨⟨Z724,(R Z5446 u103 103),Z724,Z724⟩,⟨Z1821,Z6552,Z1821,Z1821⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7745 u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4235⟩,⟨⟨(R u24 Z1107 24),(R Z5567 u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2156,(R Z7017 u44 44),Z2156,Z2156⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7845 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4534⟩,⟨⟨Z1360,(R Z5708 u100 100),Z1360,Z1360⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7406 u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3620,(R Z4974 u76 76)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u103 103),Z5254,(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨(R u93 Z1580 93),(R Z6312 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2628,Z7592,Z2628,Z2628⟩,Z3885⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5469 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1943,(R Z6612 u104 104),Z1943,Z1943⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7770 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,Z4346⟩,⟨⟨Z1161,Z5602,Z1161,Z1161⟩,⟨Z2218,(R Z7100 u44 44),Z2218,Z2218⟩,Z3331,Z4599⟩,⟨⟨Z1408,(R Z5734 u106 106),Z1408,Z1408⟩,⟨Z2473,(R Z7449 u80 80),Z2473,Z2473⟩,Z3672,(R Z4996 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z5025 u76 76),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u84 Z1450 84),Z5802,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u113 Z2521 113),(R (R (R Z7473 u44 44) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3739⟩,⟨⟨Z522,(R Z5287 u103 103),Z522,Z522⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6396,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,(R Z7696 u64 64),Z2750,Z2750⟩,(R (R Z4091 u76 76) u103 103)⟩,⟨⟨(R Z960 u20 20),Z5521,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1993,(R Z6708 u64 64),Z1993,Z1993⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7802 u44 44) u64 64) u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩,Z4434⟩,⟨⟨(R u29 Z1261 29),(R Z5653 u100 100),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2306 45),Z7224,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3491,(R Z4925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5215 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1493 93),Z6084,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2553 113),(R Z7523 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3806⟩,⟨⟨Z577,Z5431,Z577,Z577⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z6508 u44 44),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u63 Z2801 63),Z7730,(R u63 Z2801 63),(R u63 Z2801 63)⟩,Z4212⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z5544 u100 100) u106 106),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z2053 u8 8),Z6987,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u60 Z3061 60),(R (R Z7826 u44 44) u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩,(R Z4513 u100 100)⟩,⟨⟨Z1335,Z5675,Z1335,Z1335⟩,⟨(R u45 Z2334 45),(R Z7362 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3572,(R (R Z4959 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z5239 u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6212,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2590 49),(R Z7547 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3873⟩,⟨⟨Z750,(R Z5454 u100 100),Z750,Z750⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z6568 u64 64),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2846,(R Z7750 u44 44),Z2846,Z2846⟩,Z4320⟩,⟨⟨Z1128,Z5577,Z1128,Z1128⟩,⟨(R Z2160 u44 44),Z7029,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7852 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩,(R Z4555 u100 100)⟩,⟨⟨Z1374,(R Z5713 u100 100),Z1374,Z1374⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7413 u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3639,(R (R Z4981 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z5261 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1591 93),(R Z6332 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u84 Z2661 84),(R (R Z7605 u44 44) u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩,(R Z4056 u76 76)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5476,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1949,(R (R Z6628 u64 64) u104 104),Z1949,Z1949⟩,⟨Z2893,(R Z7776 u44 44),Z2893,Z2893⟩,Z4355⟩,⟨⟨(R Z1195 u88 88),(R (R Z5610 u100 100) u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2224,Z7124,Z2224,Z2224⟩,Z3341,Z4607⟩,⟨⟨Z1412,(R (R Z5754 u100 100) u106 106),Z1412,Z1412⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7453 u80 80) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3684,(R Z5003 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5032 u76 76) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1471 29),(R (R Z5819 u103 103) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2525 49),(R (R Z7482 u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3760⟩,⟨⟨Z536,Z5299,Z536,Z536⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6416,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2773,Z7700,Z2773,Z2773⟩,(R Z4100 u76 76)⟩,⟨⟨(R u84 Z971 84),Z5526,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z2001,(R (R Z6938 u80 80) u104 104),Z2001,Z2001⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7808 u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩,(R Z4442 u106 106)⟩,⟨⟨(R u93 Z1292 93),Z5657,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2315 109),(R Z7257 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3500,(R (R Z4929 u76 76) u103 103)⟩⟩,⟨⟨⟨(R Z244 u77 77),Z5223,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1500,(R Z6112 u80 80),Z1500,Z1500⟩,⟨(R u113 Z2557 113),(R Z7531 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3823⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5435 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1788,Z6528,Z1788,Z1788⟩,⟨Z2810,(R Z7734 u44 44),Z2810,Z2810⟩,Z4220⟩,⟨⟨(R u93 Z1070 93),(R Z5552 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2084 45),Z6998,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7831 u44 44) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,Z4519⟩,⟨⟨Z1347,(R Z5682 u103 103),Z1347,Z1347⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7373 u104 104),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3589,(R Z4966 u76 76)⟩⟩,⟨⟨⟨Z320,Z5243,Z320,Z320⟩,⟨(R u29 Z1556 29),Z6252,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2604 113),Z7559,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3877⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5458,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1920 u103 103),Z6580,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u24 Z2853 24),Z7754,(R u24 Z2853 24),(R u24 Z2853 24)⟩,Z4327⟩,⟨⟨(R Z1143 u88 88),(R Z5591 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2203,(R (R Z7074 u80 80) u104 104),Z2203,Z2203⟩,(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z4568 u100 100)⟩,⟨⟨Z1382,Z5720,Z1382,Z1382⟩,⟨Z2435,(R Z7440 u80 80),Z2435,Z2435⟩,Z3645,(R Z4985 u76 76)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5268 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1620 24),(R (R Z6348 u64 64) u80 80),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2682 49),(R Z7612 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4066 u76 76)⟩,⟨⟨Z901,(R Z5484 u103 103),Z901,Z901⟩,⟨Z1967,Z6656,Z1967,Z1967⟩,⟨Z2946,(R (R Z7781 u44 44) u64 64),Z2946,Z2946⟩,Z4374⟩,⟨⟨(R Z1199 u88 88),(R Z5618 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2237,Z7134,Z2237,Z2237⟩,Z3413,(R Z4627 u103 103)⟩,⟨⟨(R u60 Z1417 60),(R (R Z5763 u100 100) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2508 113),(R Z7457 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3707,(R Z5007 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5015 u76 76) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u60 Z1426 60),(R Z5774 u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2513 113),(R (R Z7463 u80 80) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3716⟩,⟨⟨(R Z480 u14 14),(R Z5277 u103 103),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1654 u88 88),(R Z6369 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2719 113),(R Z7631 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4080 u76 76)⟩,⟨⟨(R u84 Z924 84),Z5495,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1974 u104 104),Z6676,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7789,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,Z4402⟩,⟨⟨(R u24 Z1216 24),(R Z5627 u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z7147 u104 104),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,Z3437,(R Z4655 u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5043 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1484 93),(R Z5843 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2530 49),Z7491,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3767⟩,⟨⟨Z557,(R Z5421 u100 100),Z557,Z557⟩,⟨Z1729,Z6436,Z1729,Z1729⟩,⟨(R Z2784 u126 126),(R Z7708 u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z4195⟩,⟨⟨(R u84 Z1019 84),(R Z5534 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2035,Z6948,Z2035,Z2035⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7816 u64 64) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩,Z4480⟩,⟨⟨Z1321,(R (R Z5665 u100 100) u106 106),Z1321,Z1321⟩,⟨(R u109 Z2323 109),(R Z7305 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3540,(R Z4952 u76 76)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),(R Z5228 u106 106),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6140 u104 104),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2577 49),(R (R Z7539 u44 44) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3858⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z5443,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z6541 u44 44),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R Z2836 u103 103),(R Z7742 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4231⟩,⟨⟨Z1091,(R Z5561 u103 103),Z1091,Z1091⟩,⟨Z2144,(R Z7011 u104 104),Z2144,Z2144⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7836 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,(R Z4527 u106 106)⟩,⟨⟨Z1356,Z5693,Z1356,Z1356⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7397 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3615,(R (R Z4971 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u72 Z329 72),(R Z5251 u106 106),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1567 29),Z6288,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2615 113),(R Z7581 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3882⟩,⟨⟨Z796,(R (R Z5466 u100 100) u106 106),Z796,Z796⟩,⟨Z1936,(R Z6600 u64 64),Z1936,Z1936⟩,⟨Z2868,(R Z7767 u64 64),Z2868,Z2868⟩,(R Z4338 u103 103)⟩,⟨⟨(R u24 Z1154 24),Z5599,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2211 u44 44),Z7091,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3325,(R Z4592 u103 103)⟩,⟨⟨Z1396,(R Z5728 u103 103),Z1396,Z1396⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z7446 u44 44) u80 80),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3654,(R Z4993 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5022 u76 76) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1440,(R Z5796 u106 106),Z1440,Z1440⟩,⟨(R u113 Z2517 113),(R (R (R Z7467 u64 64) u80 80) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3733⟩,⟨⟨Z517,Z5281,Z517,Z517⟩,⟨(R (R Z1658 u80 80) u88 88),Z6384,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u62 Z2743 62),Z7691,(R u62 Z2743 62),(R u62 Z2743 62)⟩,(R Z4086 u76 76)⟩,⟨⟨(R Z957 u20 20),(R Z5513 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1984,Z6696,Z1984,Z1984⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7799 u44 44) u104 104),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩,Z4426⟩,⟨⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),Z5638,(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨(R u45 Z2302 45),Z7164,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3465,(R Z4922 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z5212 u100 100),Z194,Z194⟩,⟨(R u93 Z1489 93),Z6064,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2550 113),Z7517,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3794⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z5425,(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨Z1737,Z6496,Z1737,Z1737⟩,⟨(R u63 Z2795 63),Z7723,(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z4206⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z5538,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z2042,(R Z6952 u44 44),Z2042,Z2042⟩,⟨(R Z3051 u127 127),(R Z7820 u44 44),(R Z3051 u127 127),(R Z3051 u127 127)⟩,Z4493⟩,⟨⟨Z1329,(R Z5672 u103 103),Z1329,Z1329⟩,⟨(R u45 Z2330 45),Z7353,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3564,(R (R Z4956 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u78 Z282 78),Z5236,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6180,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2587 49),(R Z7543 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3864⟩,⟨⟨Z729,Z5448,Z729,Z729⟩,⟨Z1824,Z6556,Z1824,Z1824⟩,⟨Z2840,(R Z7746 u104 104),Z2840,Z2840⟩,Z4239⟩,⟨⟨(R u24 Z1108 24),(R Z5568 u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2157 u44 44),(R Z7019 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7846,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,Z4535⟩,⟨⟨Z1368,(R (R Z5709 u100 100) u103 103),Z1368,Z1368⟩,⟨(R u45 Z2395 45),(R Z7408 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3632,(R Z4975 u76 76)⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),(R Z5258 u100 100),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u93 Z1581 93),(R Z6316 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u60 Z2642 60),Z7594,(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3886⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5473 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1945,(R Z6616 u104 104),Z1945,Z1945⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7771 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,Z4350⟩,⟨⟨Z1167,Z5603,Z1167,Z1167⟩,⟨Z2219,Z7118,Z2219,Z2219⟩,Z3333,Z4602⟩,⟨⟨Z1409,Z5738,Z1409,Z1409⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7450 u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3674,(R Z4997 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z5029 u76 76) u103 103) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5803,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2522,(R Z7477 u80 80),Z2522,Z2522⟩,Z3756⟩,⟨⟨Z531,(R Z5292 u106 106),Z531,Z531⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6400 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u62 Z2754 62),(R Z7697 u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R (R Z4092 u76 76) u103 103)⟩,⟨⟨Z962,(R Z5522 u100 100),Z962,Z962⟩,⟨Z1996,(R Z6712 u64 64),Z1996,Z1996⟩,⟨(R u60 Z3002 60),(R Z7803 u104 104),(R u60 Z3002 60),(R u60 Z3002 60)⟩,Z4436⟩,⟨⟨(R u93 Z1281 93),Z5654,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7248,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3495,(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5216,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1495 93),Z6088,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2554 113),(R Z7524 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3811⟩,⟨⟨(R Z588 u44 44),Z5432,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),Z6512,(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨Z2803,(R Z7731 u64 64),Z2803,Z2803⟩,(R Z4216 u100 100)⟩,⟨⟨Z1042,(R Z5546 u100 100),Z1042,Z1042⟩,⟨(R Z2055 u8 8),(R Z6991 u64 64),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u60 Z3067 60),(R Z7827 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩,(R Z4515 u100 100)⟩,⟨⟨Z1336,Z5676,Z1336,Z1336⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7364,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3575,(R Z4960 u76 76)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z5240 u106 106),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1553,Z6224,Z1553,Z1553⟩,⟨(R u49 Z2591 49),(R Z7548 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3874⟩,⟨⟨Z767,Z5455,Z767,Z767⟩,⟨Z1871,(R Z6572 u104 104),Z1871,Z1871⟩,⟨(R u24 Z2847 24),(R Z7751 u44 44),(R u24 Z2847 24),(R u24 Z2847 24)⟩,Z4322⟩,⟨⟨Z1131,Z5587,Z1131,Z1131⟩,⟨Z2161,(R Z7035 u64 64),Z2161,Z2161⟩,Z3310,(R Z4556 u100 100)⟩,⟨⟨Z1376,(R Z5717 u103 103),Z1376,Z1376⟩,⟨(R u109 Z2409 109),(R (R Z7415 u80 80) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3641,(R Z4982 u76 76)⟩⟩,⟨⟨⟨(R u1 Z421 1),Z5262,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1593 93),(R Z6336 u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u84 Z2667 84),(R Z7606 u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩,(R Z4062 u76 76)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5477,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1956,(R Z6632 u44 44),Z1956,Z1956⟩,⟨(R u49 Z2895 49),(R Z7777 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4356⟩,⟨⟨(R Z1196 u88 88),(R Z5612 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2225,(R Z7130 u44 44),Z2225,Z2225⟩,Z3370,Z4608⟩,⟨⟨Z1413,(R Z5756 u100 100),Z1413,Z1413⟩,⟨(R u49 Z2505 49),(R (R Z7454 u44 44) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3689,(R (R Z5004 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5036 u76 76) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1473 29),(R Z5823 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2526 49),(R Z7484 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3762⟩,⟨⟨Z538,Z5303,Z538,Z538⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6420 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2776,Z7701,Z2776,Z2776⟩,(R Z4102 u76 76)⟩,⟨⟨Z980,Z5527,Z980,Z980⟩,⟨Z2003,(R (R Z6939 u44 44) u80 80),Z2003,Z2003⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7809 u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩,Z4447⟩,⟨⟨(R u93 Z1293 93),Z5658,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2316 109),Z7259,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3501,(R (R Z4930 u76 76) u106 106)⟩⟩,⟨⟨⟨Z247,Z5224,Z247,Z247⟩,⟨(R u29 Z1501 29),Z6116,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2558 113),(R Z7532 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3825⟩,⟨⟨(R u78 Z714 78),(R Z5436 u106 106),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1789,(R Z6532 u64 64),Z1789,Z1789⟩,⟨Z2817,Z7736,Z2817,Z2817⟩,(R Z4223 u103 103)⟩,⟨⟨(R u93 Z1076 93),Z5553,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2090 45),Z7004,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7832 u44 44) u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4520⟩,⟨⟨Z1349,(R Z5683 u103 103),Z1349,Z1349⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7381 u44 44),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3591,(R Z4967 u76 76)⟩⟩,⟨⟨⟨(R Z321 u8 8),Z5247,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6260,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2605 113),(R Z7565 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3878⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5459,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1924,Z6584,Z1924,Z1924⟩,⟨(R u24 Z2856 24),Z7756,(R u24 Z2856 24),(R u24 Z2856 24)⟩,Z4328⟩,⟨⟨(R Z1144 u88 88),Z5592,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2204,(R Z7080 u80 80),Z2204,Z2204⟩,(R (R Z3314 u126 126) u127 127),(R Z4572 u100 100)⟩,⟨⟨Z1383,Z5721,Z1383,Z1383⟩,⟨Z2444,(R Z7442 u80 80),Z2444,Z2444⟩,Z3647,(R Z4986 u76 76)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R Z5269 u100 100) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1623 24),Z6352,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R Z2705 u61 61),(R Z7614 u44 44),(R Z2705 u61 61),(R Z2705 u61 61)⟩,(R Z4067 u76 76)⟩,⟨⟨(R Z905 u20 20),(R Z5488 u106 106),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1969,Z6660,Z1969,Z1969⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7782,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩,Z4378⟩,⟨⟨Z1200,Z5619,Z1200,Z1200⟩,⟨Z2241,(R Z7138 u44 44),Z2241,Z2241⟩,Z3422,(R Z4631 u103 103)⟩,⟨⟨Z1419,(R (R Z5764 u100 100) u103 103),Z1419,Z1419⟩,⟨(R u113 Z2509 113),(R Z7459 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3708,(R Z5008 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5016 u76 76) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u60 Z1429 60),(R Z5779 u100 100),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2514 113),(R (R Z7464 u80 80) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3718⟩,⟨⟨(R u78 Z491 78),(R Z5278 u106 106),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R Z1655 u80 80),(R Z6372 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2720 113),Z7688,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R Z4081 u76 76) u100 100)⟩,⟨⟨Z927,Z5499,Z927,Z927⟩,⟨Z1975,Z6680,Z1975,Z1975⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7796 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩,Z4403⟩,⟨⟨(R u24 (R Z1223 u20 20) 24),(R Z5632 u106 106),(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R Z7148 u104 104),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124)⟩,Z3460,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5047 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1485 93),Z5853,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2531 49),(R Z7493 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3773⟩,⟨⟨(R (R Z559 u67 67) u76 76),Z5422,(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨Z1730,Z6440,Z1730,Z1730⟩,⟨(R Z2785 u126 126),(R (R Z7711 u64 64) u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4196⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R Z5535 u106 106),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z2036,Z6949,Z2036,Z2036⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7817 u64 64) u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩,(R Z4486 u106 106)⟩,⟨⟨Z1322,(R Z5666 u100 100),Z1322,Z1322⟩,⟨(R u109 Z2325 109),(R Z7312 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3545,(R Z4953 u76 76)⟩⟩,⟨⟨⟨(R u78 (R u72 Z275 72) 78),Z5229,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6148,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2578 49),(R Z7540 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3859⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z5444 u100 100),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6544 u44 44),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7743 u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,Z4232⟩,⟨⟨Z1095,(R Z5562 u103 103),Z1095,Z1095⟩,⟨Z2145,(R Z7012 u104 104),Z2145,Z2145⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7843,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,Z4531⟩,⟨⟨Z1357,Z5694,Z1357,Z1357⟩,⟨(R u45 Z2386 45),(R Z7401 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3618,(R (R Z4972 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u72 Z334 72),Z5252,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6296 u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2616 113),(R Z7589 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3883⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5467 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1937,(R (R Z6604 u44 44) u104 104),Z1937,Z1937⟩,⟨Z2871,(R Z7768 u64 64),Z2871,Z2871⟩,(R Z4342 u106 106)⟩,⟨⟨(R u24 Z1155 24),(R Z5600 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2212 u44 44),Z7097,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3327,(R Z4595 u106 106)⟩,⟨⟨Z1406,(R Z5732 u106 106),Z1406,Z1406⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z7447 u80 80),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3656,(R (R Z4994 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5023 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1441 84),(R Z5797 u106 106),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u113 Z2518 113),(R (R Z7468 u44 44) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3735⟩,⟨⟨Z518,(R (R Z5285 u103 103) u106 106),Z518,Z518⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6388,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u62 Z2748 62),Z7692,(R u62 Z2748 62),(R u62 Z2748 62)⟩,(R Z4087 u76 76)⟩,⟨⟨(R Z958 u20 20),Z5515,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1987,(R Z6700 u64 64),Z1987,Z1987⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7800 u44 44) u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,Z4427⟩,⟨⟨Z1254,Z5639,Z1254,Z1254⟩,⟨(R u45 Z2303 45),Z7165,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3488,(R Z4923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5213,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1490 93),(R Z6072 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2551 113),Z7519,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3799⟩,⟨⟨Z566,Z5426,Z566,Z566⟩,⟨(R (R Z1759 u100 100) u106 106),Z6500,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u63 Z2796 63),Z7724,(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z4210⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R Z5542 u100 100),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z2044,Z6982,Z2044,Z2044⟩,⟨(R u60 Z3054 60),(R Z7823 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩,Z4495⟩,⟨⟨Z1330,(R Z5673 u106 106),Z1330,Z1330⟩,⟨(R u45 Z2331 45),(R Z7354 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3566,(R Z4957 u76 76)⟩⟩,⟨⟨⟨(R u78 (R u72 Z287 72) 78),(R Z5237 u100 100),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u93 Z1531 93),Z6184,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2588 49),(R Z7544 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3866⟩,⟨⟨Z747,Z5449,Z747,Z747⟩,⟨Z1830,Z6560,Z1830,Z1830⟩,⟨Z2841,(R Z7748 u44 44),Z2841,Z2841⟩,Z4314⟩,⟨⟨(R u24 Z1111 24),Z5572,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2158 u44 44),Z7024,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7848 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,Z4536⟩,⟨⟨Z1369,(R (R Z5710 u100 100) u106 106),Z1369,Z1369⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7409 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3633,(R Z4979 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z5259,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1582 93),(R (R Z6320 u80 80) u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u60 Z2645 60),(R Z7598 u44 44),(R u60 Z2645 60),(R u60 Z2645 60)⟩,(R Z4054 u76 76)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5474 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1946,(R Z6620 u104 104),Z1946,Z1946⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7772 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,Z4351⟩,⟨⟨Z1174,Z5604,Z1174,Z1174⟩,⟨Z2222,Z7119,Z2222,Z2222⟩,Z3335,Z4603⟩,⟨⟨Z1410,Z5739,Z1410,Z1410⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7451 u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3675,(R Z4998 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5030 u76 76) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1468 29),Z5807,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2523 49),(R Z7480 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3758⟩,⟨⟨Z533,(R Z5293 u106 106),Z533,Z533⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6408,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2757,(R Z7698 u44 44),Z2757,Z2757⟩,(R (R Z4095 u76 76) u106 106)⟩,⟨⟨(R u84 Z967 84),Z5523,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1998,(R Z6932 u80 80),Z1998,Z1998⟩,⟨(R u60 Z3003 60),(R Z7804 u104 104),(R u60 Z3003 60),(R u60 Z3003 60)⟩,(R Z4438 u103 103)⟩,⟨⟨(R u93 Z1286 93),(R Z5655 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2313 109),(R Z7249 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3496,(R (R Z4927 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5217,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1497 93),Z6092,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2555 113),Z7526,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3813⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z5433 u100 100),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1765,Z6520,Z1765,Z1765⟩,⟨(R u63 Z2804 63),(R Z7732 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩,Z4218⟩,⟨⟨(R u29 Z1044 29),(R Z5547 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2056 u8 8),(R Z6994 u44 44),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7828 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,(R Z4516 u100 100)⟩,⟨⟨Z1341,(R (R Z5680 u103 103) u106 106),Z1341,Z1341⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7365,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3581,(R Z4961 u76 76)⟩⟩,⟨⟨⟨Z300,Z5241,Z300,Z300⟩,⟨(R u29 Z1554 29),(R Z6232 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2602 113),Z7554,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3875⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5456 u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u45 Z1873 45),(R Z6573 u44 44),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u24 Z2850 24),(R Z7752 u44 44),(R u24 Z2850 24),(R u24 Z2850 24)⟩,Z4324⟩,⟨⟨Z1139,(R Z5588 u100 100),Z1139,Z1139⟩,⟨(R Z2162 u44 44),(R Z7072 u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z4560 u100 100) u103 103)⟩,⟨⟨Z1380,(R Z5718 u106 106),Z1380,Z1380⟩,⟨(R u109 Z2412 109),(R Z7421 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3642,(R (R Z4983 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5263,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1606,(R Z6340 u80 80),Z1606,Z1606⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z7607 u104 104),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,(R Z4063 u76 76)⟩,⟨⟨Z883,(R (R Z5481 u103 103) u106 106),Z883,Z883⟩,⟨Z1957,(R Z6648 u44 44),Z1957,Z1957⟩,⟨(R u113 Z2921 113),(R Z7778 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4370⟩,⟨⟨(R Z1197 u88 88),(R Z5613 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2235,Z7132,Z2235,Z2235⟩,Z3375,(R (R Z4623 u103 103) u106 106)⟩,⟨⟨Z1414,(R Z5757 u100 100),Z1414,Z1414⟩,⟨(R u113 Z2506 113),(R Z7455 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3691,(R (R Z5005 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5037 u76 76) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1475 29),(R Z5824 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2527 49),(R (R Z7485 u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3763⟩,⟨⟨Z550,Z5418,Z550,Z550⟩,⟨Z1712,(R Z6424 u44 44),Z1712,Z1712⟩,⟨(R Z2781 u126 126),(R (R Z7705 u44 44) u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(R Z4103 u76 76)⟩,⟨⟨(R Z988 u67 67),Z5528,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z2031,(R Z6941 u80 80),Z2031,Z2031⟩,⟨(R u60 Z3009 60),(R Z7810 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩,Z4451⟩,⟨⟨(R u93 Z1299 93),Z5659,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2319 109),(R Z7266 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3503,(R Z4931 u76 76)⟩⟩,⟨⟨⟨Z257,(R Z5225 u100 100),Z257,Z257⟩,⟨(R u29 Z1502 29),Z6120,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2574,Z7534,Z2574,Z2574⟩,Z3829⟩,⟨⟨(R u78 Z715 78),Z5437,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1791,Z6536,Z1791,Z1791⟩,⟨Z2820,Z7737,Z2820,Z2820⟩,(R Z4224 u103 103)⟩,⟨⟨(R u93 Z1077 93),Z5554,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2107,Z7006,Z2107,Z2107⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7833,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4522 u103 103)⟩,⟨⟨Z1350,(R Z5687 u106 106),Z1350,Z1350⟩,⟨Z2382,Z7388,Z2382,Z2382⟩,Z3596,(R Z4968 u76 76)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z5248 u100 100),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1564 29),(R Z6268 u44 44),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2612 113),(R Z7566 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3879⟩,⟨⟨Z783,Z5460,Z783,Z783⟩,⟨Z1925,Z6588,Z1925,Z1925⟩,⟨(R u24 Z2859 24),Z7760,(R u24 Z2859 24),(R u24 Z2859 24)⟩,(R Z4330 u100 100)⟩,⟨⟨(R Z1145 u88 88),Z5593,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2205,Z7086,Z2205,Z2205⟩,(R (R Z3315 u124 124) u127 127),(R Z4574 u100 100)⟩,⟨⟨Z1385,(R (R Z5725 u103 103) u106 106),Z1385,Z1385⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7443 u64 64) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3649,(R Z4987 u76 76)⟩⟩,⟨⟨⟨(R Z455 u77 77),(R (R Z5270 u100 100) u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1629 u64 64),Z6360,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2708 113),(R Z7616 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4070 u76 76)⟩,⟨⟨(R Z906 u20 20),(R Z5489 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1971 u104 104),Z6664,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7784,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩,(R Z4392 u103 103)⟩,⟨⟨(R u24 Z1203 24),Z5620,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z7140,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,Z3427,(R Z4632 u103 103)⟩,⟨⟨(R u60 Z1420 60),(R (R Z5768 u100 100) u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2510 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3710,(R (R Z5012 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5017 u76 76) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u60 Z1432 60),(R Z5790 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2515 113),(R (R Z7465 u80 80) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3719⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u106 106),Z5279,(R (R (R Z509 u66 66) u76 76) u106 106),(R (R (R Z509 u66 66) u76 76) u106 106)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6376 u44 44),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2734,(R Z7689 u104 104),Z2734,Z2734⟩,(R (R Z4083 u76 76) u100 100)⟩,⟨⟨(R Z934 u66 66),Z5510,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1976 u104 104),(R Z6688 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7797 u44 44) u104 104),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,Z4406⟩,⟨⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R Z5633 u106 106),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨(R u45 Z2297 45),(R Z7152 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3462,(R Z4659 u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5210,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1486 93),(R Z6044 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2532 49),(R Z7494 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3774⟩,⟨⟨(R (R Z560 u67 67) u76 76),(R Z5423 u103 103),(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,⟨Z1735,Z6444,Z1735,Z1735⟩,⟨(R Z2786 u126 126),(R Z7715 u44 44),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4198⟩,⟨⟨(R u84 Z1024 84),Z5536,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z2038,Z6950,Z2038,Z2038⟩,⟨(R Z3049 u124 124),(R Z7818 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R Z4487 u106 106)⟩,⟨⟨Z1323,(R Z5667 u100 100),Z1323,Z1323⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7350,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3546,(R Z4954 u76 76)⟩⟩,⟨⟨⟨(R u72 Z276 72),Z5230,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1527 93),Z6152,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2579 49),(R Z7541 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3860⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5445,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1819,Z6548,Z1819,Z1819⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7744 u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,Z4234⟩,⟨⟨(R u24 Z1096 24),(R Z5566 u106 106),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2154,(R Z7013 u104 104),Z2154,Z2154⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7844,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩,Z4532⟩,⟨⟨Z1359,Z5698,Z1359,Z1359⟩,⟨(R u45 Z2393 45),(R (R Z7403 u80 80) u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3619,(R Z4973 u76 76)⟩⟩,⟨⟨⟨Z340,Z5253,Z340,Z340⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6300 u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2617 113),(R Z7590 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3884⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5468 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1940,(R Z6608 u104 104),Z1940,Z1940⟩,⟨Z2877,(R (R Z7769 u44 44) u104 104),Z2877,Z2877⟩,(R Z4343 u106 106)⟩,⟨⟨(R u24 Z1158 24),(R Z5601 u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2217,(R Z7099 u104 104),Z2217,Z2217⟩,Z3328,(R Z4596 u106 106)⟩,⟨⟨Z1407,(R Z5733 u106 106),Z1407,Z1407⟩,⟨Z2467,(R Z7448 u80 80),Z2467,Z2467⟩,Z3671,(R (R Z4995 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5024 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1444 84),(R Z5798 u106 106),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2519 113),(R (R Z7472 u44 44) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3737⟩,⟨⟨Z519,(R Z5286 u103 103),Z519,Z519⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6392,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u62 Z2749 62),Z7694,(R u62 Z2749 62),(R u62 Z2749 62)⟩,(R Z4088 u76 76)⟩,⟨⟨(R Z959 u20 20),Z5516,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1989,Z6704,Z1989,Z1989⟩,⟨Z2999,(R (R Z7801 u44 44) u104 104),Z2999,Z2999⟩,(R Z4430 u100 100)⟩,⟨⟨(R u29 Z1255 29),Z5643,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2305 45),(R Z7207 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3489,(R Z4924 u76 76)⟩⟩,⟨⟨⟨Z218,(R Z5214 u103 103),Z218,Z218⟩,⟨(R u93 Z1492 93),Z6080,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2552 113),Z7522,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3800⟩,⟨⟨Z571,Z5427,Z571,Z571⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),(R Z6504 u104 104),(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩,⟨Z2797,Z7725,Z2797,Z2797⟩,Z4211⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R (R Z5543 u100 100) u103 103),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R Z2052 u8 8),(R Z6984 u104 104),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u60 Z3056 60),(R Z7825 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩,Z4498⟩,⟨⟨Z1333,Z5674,Z1333,Z1333⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7356,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3570,(R (R Z4958 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u78 (R u72 Z288 72) 78),Z5238,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6192,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2589 49),(R (R Z7545 u64 64) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3868⟩,⟨⟨Z748,Z5450,Z748,Z748⟩,⟨(R Z1839 u44 44),Z6564,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u24 Z2844 24),(R Z7749 u44 44),(R u24 Z2844 24),(R u24 Z2844 24)⟩,Z4318⟩,⟨⟨Z1114,Z5573,Z1114,Z1114⟩,⟨(R Z2159 u44 44),Z7028,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7849,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,(R Z4554 u100 100)⟩,⟨⟨Z1370,(R Z5712 u100 100),Z1370,Z1370⟩,⟨(R u45 Z2397 45),(R Z7412 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3635,(R Z4980 u76 76)⟩⟩,⟨⟨⟨Z406,(R Z5260 u103 103),Z406,Z406⟩,⟨(R u93 Z1590 93),(R Z6328 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2651 u20 20),Z7600,(R Z2651 u20 20),(R Z2651 u20 20)⟩,(R Z4055 u76 76)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5475,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1948,(R Z6624 u104 104),Z1948,Z1948⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7773 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,Z4352⟩,⟨⟨Z1193,(R (R Z5609 u100 100) u103 103),Z1193,Z1193⟩,⟨Z2223,(R Z7120 u104 104),Z2223,Z2223⟩,Z3339,Z4604⟩,⟨⟨Z1411,Z5743,Z1411,Z1411⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7452 u64 64) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3680,(R (R Z5002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5031 u76 76) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1469 29),(R (R Z5818 u103 103) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2524 49),(R Z7481 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3759⟩,⟨⟨Z534,(R Z5294 u106 106),Z534,Z534⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6412,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2764,Z7699,Z2764,Z2764⟩,(R Z4099 u76 76)⟩,⟨⟨(R u84 Z969 84),(R Z5524 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1999,(R Z6936 u80 80),Z1999,Z1999⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7805 u104 104),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩,(R Z4439 u103 103)⟩,⟨⟨(R u93 Z1287 93),(R Z5656 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2314 109),Z7251,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3498,(R Z4928 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5222,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6100 u64 64),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2556 113),(R Z7530 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3820⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z5434,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1770,Z6524,Z1770,Z1770⟩,⟨(R u63 Z2807 63),(R Z7733 u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z4219⟩,⟨⟨(R u29 Z1050 29),(R Z5551 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2083,Z6996,Z2083,Z2083⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7830 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,Z4518⟩,⟨⟨Z1344,(R Z5681 u103 103),Z1344,Z1344⟩,⟨(R u109 Z2357 109),(R Z7371 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3585,(R Z4962 u76 76)⟩⟩,⟨⟨⟨Z315,Z5242,Z315,Z315⟩,⟨(R u29 Z1555 29),(R Z6236 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2603 113),Z7558,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3876⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5457 u106 106),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u109 Z1906 109),(R Z6576 u44 44),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2852,(R (R Z7753 u44 44) u64 64),Z2852,Z2852⟩,Z4326⟩,⟨⟨(R Z1142 u88 88),Z5589,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2189,(R Z7073 u80 80),Z2189,Z2189⟩,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z4563 u100 100) u106 106)⟩,⟨⟨Z1381,Z5719,Z1381,Z1381⟩,⟨(R u109 Z2421 109),(R Z7434 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3644,(R (R Z4984 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z5264,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1614 24),(R Z6344 u80 80),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2681,(R Z7608 u104 104),Z2681,Z2681⟩,(R Z4064 u76 76)⟩,⟨⟨Z900,(R Z5482 u103 103),Z900,Z900⟩,⟨Z1960,(R (R Z6652 u44 44) u64 64),Z1960,Z1960⟩,⟨(R u113 Z2933 113),(R Z7780 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4371⟩,⟨⟨(R Z1198 u88 88),(R Z5617 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2236,Z7133,Z2236,Z2236⟩,Z3385,(R (R Z4624 u103 103) u106 106)⟩,⟨⟨Z1416,(R (R (R Z5761 u100 100) u103 103) u106 106),Z1416,Z1416⟩,⟨(R u113 Z2507 113),(R Z7456 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3704,(R Z5006 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z5038 u76 76) u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1477 29),(R Z5828 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2528 49),(R Z7486 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3764⟩,⟨⟨Z551,Z5419,Z551,Z551⟩,⟨Z1723,Z6428,Z1723,Z1723⟩,⟨(R Z2782 u126 126),(R Z7706 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u84 Z1017 84),(R Z5532 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2032,(R Z6943 u80 80),Z2032,Z2032⟩,⟨(R u63 Z3018 63),(R Z7812 u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩,Z4452⟩,⟨⟨Z1307,(R Z5663 u100 100),Z1307,Z1307⟩,⟨(R u109 Z2320 109),(R Z7268 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3505,(R Z4932 u76 76)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5226,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6132,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2575,Z7535,Z2575,Z2575⟩,Z3830⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z5438,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z6537 u104 104),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7738,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,(R Z4226 u106 106)⟩,⟨⟨(R u93 Z1082 93),Z5555,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2122 109),(R (R Z7009 u44 44) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7834,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,(R Z4524 u103 103)⟩,⟨⟨Z1354,(R Z5688 u106 106),Z1354,Z1354⟩,⟨(R u45 Z2383 45),Z7390,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3613,(R (R Z4969 u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z325 u8 8),Z5249,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 Z1565 29),Z6272,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2613 113),Z7578,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3880⟩,⟨⟨Z784,(R Z5464 u100 100),Z784,Z784⟩,⟨Z1927,Z6592,Z1927,Z1927⟩,⟨(R Z2861 u64 64),Z7761,(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4334⟩,⟨⟨(R Z1147 u88 88),Z5594,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2209,(R Z7087 u104 104),Z2209,Z2209⟩,Z3318,(R Z4576 u100 100)⟩,⟨⟨Z1394,(R Z5726 u103 103),Z1394,Z1394⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7444 u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3651,(R Z4991 u76 76)⟩⟩,⟨⟨⟨Z459,(R Z5272 u100 100),Z459,Z459⟩,⟨Z1639,Z6364,Z1639,Z1639⟩,⟨(R u113 Z2713 113),Z7625,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4074 u76 76)⟩,⟨⟨(R Z907 u20 20),(R Z5490 u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1972 u104 104),Z6668,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u60 Z2962 60),Z7787,(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R Z4394 u106 106)⟩,⟨⟨(R u24 Z1205 24),Z5621,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z7145 u44 44) u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3433,(R Z4636 u103 103)⟩,⟨⟨(R u60 Z1423 60),(R (R Z5769 u100 100) u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u113 Z2511 113),(R (R (R Z7461 u44 44) u80 80) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3712,(R (R (R Z5013 u76 76) u100 100) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24169 ok24169)
