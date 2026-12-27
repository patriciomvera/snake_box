import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s42017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 8707836070477622345764) (lf 57349)) (node (lf 3154485291) (lf 7896125283639350624284) (lf 3154485291) (lf 3154485291)) (node (lf 7449698319) (lf 9372081002112122585152) (lf 7449698319) (lf 7449698319)) (node (lf 140203773452463) (lf 1130533262801600592) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 110512261111941) (lf 109964250382408) (lf 8707908146763358076998) (lf 110512261111941)) (node (lf 7852171285) (lf 954875282463555660) (lf 7852171285) (lf 7852171285)) (node (lf 119311441748167) (lf 1130537656016338952) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 8707538817509052563464) (lf 17114783975) (lf 17114783975))) (node (node (lf 5704491029) (lf 1008905279020367907) (lf 5704491029) (lf 5704491029)) (node (lf 4362575917) (lf 9371909854331165917228) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 747682760227078164) (lf 17114603743) (lf 17114603743)) (node (lf 17249067261) (lf 675618012652552206) (lf 17249067261) (lf 17249067261))) (node (node (lf 1843357) (lf 1135030264486920288) (lf 1843357) (lf 1843357)) (node (lf 8486466154191170060422) (lf 8265042163909842763828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 1130537657895387172) (lf 7986864231) (lf 7986864231)) (node (lf 3457327) (lf 1153055654958497812) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3416479) (lf 8560226090190170095654) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 864785697729937452) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223433) (lf 9298113888429124780108) (lf 6510223433) (lf 6510223433)) (node (lf 7047094321) (lf 1130538760896692312) (lf 7047094321) (lf 7047094321))) (node (node (lf 10537246859) (lf 810742501865848876) (lf 1153049061915164752) (lf 10537246859)) (node (lf 7986405415) (lf 7379481350381815316524) (lf 7986405415) (lf 7986405415)) (node (lf 48934106603593) (lf 137998104920076) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249001689) (lf 7969885227341442498568) (lf 17249001689) (lf 17249001689))) (node (node (lf 1237015) (lf 1135014320695902262) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 7822239238048180518958) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441489) (lf 1071941933398343700) (lf 141302345441489) (lf 141302345441489)) (node (lf 3318163) (lf 140747018207246) (lf 3318163) (lf 3318163))) (node (node (lf 10773348927598900822020) (lf 6641602571436743295004) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047159881) (lf 9371954894725486215220) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266164902) (lf 1130534359494672422) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 1062931982679670806) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 878296495806578716) (lf 1071971067906097200) (lf 10000375941)) (node (lf 91277957943850287122169894) (lf 1135002774884286510) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 85221278965768) (lf 14430134419) (lf 14430134419)) (node (lf 13724936101522781798452) (lf 1108015261108060268) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7527046286980775231620) (lf 1135014320024813612) (lf 1153055659521900632) (lf 7527046286980775231620)) (node (lf 9076653868811560468630) (lf 7084369473998944649260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 140747891376140) (lf 15101272277) (lf 15101272277)) (node (lf 1007723) (lf 8707908112678497615880) (lf 1007723) (lf 1007723))) (node (node (lf 117659959222406) (lf 1135012670153392192) (lf 117659959222406) (lf 117659959222406)) (node (lf 12819292335) (lf 9298059828740921819182) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 1130517865746268182) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 7674521155976508391444) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 7895990175650529263644) (lf 1368103) (lf 1368103)) (node (lf 1044949476249747592) (lf 9298077847537477845046) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943819) (lf 138004547862576) (lf 16040943819) (lf 16040943819)) (node (lf 3342675) (lf 1153040261929697302) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10134560903) (lf 1008913529384468508) (lf 140753326932016) (lf 10134560903)) (node (lf 1369129474381430828) (lf 1008906383364194358) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9003002018649834406036) (lf 85221278351368) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 8707493781512778776584) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14026907785) (lf 1008913530592428078) (lf 14026907785) (lf 14026907785)) (node (lf 1548459) (lf 7822320301741961707564) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 1044920335231418382) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345000124) (lf 8560181039900245147660) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286173) (lf 1008918477656555596) (lf 1286173) (lf 1286173)) (node (lf 1459212463857270788) (lf 7379517383576880857140) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 893029) (lf 90170355744804) (lf 893029) (lf 893029)) (node (lf 3195173) (lf 7969885233938512265236) (lf 3195173) (lf 3195173))) (node (node (lf 6715398561535624495238) (lf 9297978754052024352796) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436448781) (lf 9298059838636526469184) (lf 5436448781) (lf 5436448781)) (node (lf 1135037413930598604) (lf 1130533262130511942) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3473761) (lf 140748494602276) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 1153051257985663012) (lf 1138821)) (node (lf 11745452171) (lf 7896161312436369653788) (lf 11745452171) (lf 11745452171)) (node (lf 1504262754050588686) (lf 7896161336625625464904) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 139654017663150) (lf 1130537660848177232) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 9597722763) (lf 116561320149076) (lf 1153051260267364422) (lf 9597722763)) (node (lf 103915996881045) (lf 1144026466813460556) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 140754333794312) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781943) (lf 7674584199774221926408) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 1135014320561684532) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094074909) (lf 6715425586424339398702) (lf 4094074909) (lf 4094074909)) (node (lf 193520556769360) (lf 891797948303196180) (lf 193520556769360) (lf 193520556769360)) (node (lf 17249067201) (lf 6125057700878335901710) (lf 17249067201) (lf 17249067201))) (node (node (lf 303139) (lf 783718704608559132) (lf 303139) (lf 303139)) (node (lf 5973286983) (lf 7896125296833490157620) (lf 5973286983) (lf 5973286983)) (node (lf 7986798631) (lf 137999849750566) (lf 7986798631) (lf 7986798631)) (node (lf 3277113) (lf 7305649325995941199894) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1153040263003439142) (lf 1409359877)) (node (lf 130303739076749) (lf 963864889532268588) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206729) (lf 9371909871923351961676) (lf 15101206729) (lf 15101206729)) (node (lf 1990771) (lf 1130533264412213352) (lf 1990771) (lf 1990771))) (node (node (lf 112710479093899) (lf 900814494413422636) (lf 1153051260938453072) (lf 112710479093899)) (node (lf 65424633159703) (lf 8264925065921484406828) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 1130517865075179532) (lf 5973401673) (lf 5973401673)) (node (lf 16443580633) (lf 1153030365385375752) (lf 16443580633) (lf 16443580633))) (node (node (lf 712727) (lf 900825489529700416) (lf 712727) (lf 712727)) (node (lf 4362592303) (lf 9371765740242601426990) (lf 4362592303) (lf 4362592303)) (node (lf 9445746397716005191888) (lf 1107970730417373204) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3449251) (lf 1153030365788028942) (lf 3449251) (lf 3449251))) (node (node (lf 125905692598437) (lf 7527046286976412385308) (lf 125905692598437) (lf 125905692598437)) (node (lf 119311039013063) (lf 7822284278442500816950) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257833) (lf 1130538757541249062) (lf 15638257833) (lf 15638257833)) (node (lf 3162439) (lf 7674737329858134196246) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 819744752848519196) (lf 1044953867785797680) (lf 1105927)) (node (lf 131404458746023) (lf 900818892795478068) (lf 131404458746023) (lf 131404458746023)) (node (lf 5973385299) (lf 698134917183275016) (lf 5973385299) (lf 5973385299)) (node (lf 13724936101521842143284) (lf 1130537662861443182) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 122887) (lf 878300895061114926) (lf 1153052362060709992) (lf 122887)) (node (lf 532533) (lf 7896026213243641315372) (lf 532533) (lf 532533)) (node (lf 680011) (lf 698140415144149006) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 1153052355618258952) (lf 2056427) (lf 2056427))) (node (node (lf 5972877333) (lf 918844280247222307) (lf 5972877333) (lf 5972877333)) (node (lf 4362592305) (lf 9371864819434403758126) (lf 4362592305) (lf 4362592305)) (node (lf 1925315) (lf 1130531059885998102) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 738671705970737172) (lf 3391773) (lf 3391773))) (node (node (lf 10847144912192639614982) (lf 7084360458003596869660) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 9298113876334496874550) (lf 1663051) (lf 1663051)) (node (lf 8389501035) (lf 138005084799024) (lf 8389501035) (lf 8389501035)) (node (lf 3424599) (lf 1153051257046138902) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208351879) (lf 94569275613228) (lf 8560226107782356140102) (lf 11208351879)) (node (lf 12148170899) (lf 918839888374759488) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 936833943771676680) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 666607514862911496) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 819754091852234787) (lf 1204243) (lf 1204243)) (node (lf 1564843) (lf 9371846803936382615596) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 1071941932995690510) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1720444884832141422) (lf 8560226075896518934540) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 156134677913612) (lf 1144026466477916236) (lf 156134677913612) (lf 156134677913612)) (node (lf 1630279) (lf 9297978767246163886132) (lf 1630279) (lf 1630279)) (node (lf 827429) (lf 1130512369127571492) (lf 827429) (lf 827429)) (node (lf 3326245) (lf 8560226080294565445652) (lf 3326245) (lf 3326245))) (node (node (lf 8486322024707295297670) (lf 7822284264148849655836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323595) (lf 8265060184905422045248) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298226494919463764140) (lf 1130537660177088582) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3162467) (lf 8707755005684329529380) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3277175) (lf 1062940778772693030) (lf 1138823)) (node (lf 1417261) (lf 9298122869240100470812) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 8265105225299742343240) (lf 6510223437) (lf 6510223437)) (node (lf 7449976913) (lf 1044953871208480856) (lf 7449976913) (lf 7449976913))) (node (node (lf 24740957888523) (lf 123156577935456) (lf 8707836094666878156880) (lf 24740957888523)) (node (lf 1098981675319574692) (lf 1135024765116842070) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798002144061571270) (lf 1130484879725854732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310323415) (lf 7969741112153366380552) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117110136348821) (lf 878307492667850806) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107741) (lf 7822230230848925761582) (lf 8389107741) (lf 8389107741)) (node (lf 193520556769360) (lf 1130517865612050452) (lf 193520556769360) (lf 193520556769360)) (node (lf 141304224555201) (lf 7969732108252646506510) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1351843) (lf 900812294920405020) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 7896161325630509187124) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1130517866820010022) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 747680004737122326) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 972886377069330480) (lf 2483134469)) (node (lf 1062944631225090188) (lf 810743601713020974) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933395) (lf 8265105231896812109908) (lf 5704933395) (lf 5704933395)) (node (lf 16443662547) (lf 1130537662458789992) (lf 16443662547) (lf 16443662547))) (node (node (lf 13758472325) (lf 918841537910636588) (lf 8707908156658962727000) (lf 13758472325)) (node (lf 135802505322663) (lf 7084360466799689891884) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 1130531059214909452) (lf 6510288969) (lf 6510288969)) (node (lf 140753999134936) (lf 8781587002582412951560) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 47832446984211) (lf 954868685058244672) (lf 47832446984211) (lf 47832446984211)) (node (lf 516151) (lf 7896071250339426730030) (lf 516151) (lf 516151)) (node (lf 942183) (lf 738675561106538518) (lf 942183) (lf 942183)) (node (lf 3383707) (lf 8781587005880947834894) (lf 3383707) (lf 3383707))) (node (node (lf 99517413499013) (lf 9297933718055750565916) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502125705) (lf 9371810780636921724982) (lf 119310502125705) (lf 119310502125705)) (node (lf 1049465172316979368) (lf 138001997414448) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391821) (lf 7969930271034297679894) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764803079) (lf 900809546141335580) (lf 1108004263508508720) (lf 4764803079)) (node (lf 1071952929991475342) (lf 1008905283852566580) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7852466261) (lf 698139315229851656) (lf 7852466261) (lf 7852466261)) (node (lf 139104664576213) (lf 140754334629998) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95667109314694) (lf 878307492130979886) (lf 1153055660864077932) (lf 95667109314694)) (node (lf 1007677) (lf 7379562415175108132908) (lf 1007677) (lf 1007677)) (node (lf 1810635) (lf 1130494775464869902) (lf 1810635) (lf 1810635)) (node (lf 1711436586065756220) (lf 7305649320498383061004) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 172041) (lf 1008916274136809507) (lf 172041) (lf 172041)) (node (lf 140750441922748) (lf 9371900848231422787630) (lf 140750441922748) (lf 140750441922748)) (node (lf 1597603) (lf 1130534358420930582) (lf 1597603) (lf 1597603)) (node (lf 3522845) (lf 7674593213570546450452) (lf 3522845) (lf 3522845))) (node (node (lf 127005338443943) (lf 8264952078723155656732) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 9371909859828724056118) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 17181925424) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440987) (lf 7674593222366639472676) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13356032135) (lf 107214062026798) (lf 9076734941847163109446) (lf 13356032135)) (node (lf 16308920467) (lf 1135012670488936512) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254295) (lf 1130522262853320712) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798732086116386390102) (lf 8559955857719852957704) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161191059) (lf 900818892459933748) (lf 14161191059) (lf 14161191059)) (node (lf 1466523) (lf 9298077842039919706156) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 1130538755930636302) (lf 15101304989) (lf 15101304989)) (node (lf 141304358953199) (lf 1153040261258608652) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14832345229) (lf 1008922877850550356) (lf 14832345229) (lf 14832345229)) (node (lf 5839052807) (lf 7822284277342989189172) (lf 5839052807) (lf 5839052807)) (node (lf 16443613413) (lf 972867689868099620) (lf 16443613413) (lf 16443613413)) (node (lf 3260711) (lf 9076734914359372414996) (lf 3260711) (lf 3260711))) (node (node (lf 128104447385737) (lf 9371810766343270563868) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062963875027697804) (lf 8265096213702441074752) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 909419) (lf 140754334302278) (lf 909419) (lf 909419)) (node (lf 3178857) (lf 7969930278730879074340) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 7969885243834116915238) (lf 1204363)) (node (lf 59926672416805) (lf 9372080982320913285148) (lf 59926672416805) (lf 59926672416805)) (node (lf 794705) (lf 9371954905720602493000) (lf 794705) (lf 794705)) (node (lf 7449747505) (lf 1071975468972752984) (lf 7449747505) (lf 7449747505))) (node (node (lf 42334217805837) (lf 139649252352126) (lf 1153040265822011472) (lf 42334217805837)) (node (lf 1098981675319459988) (lf 1144052855092527228) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076798002144061472918) (lf 1130493675819008012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249001717) (lf 1044909887320358920) (lf 17249001717) (lf 17249001717))) (node (node (lf 954862087519248530) (lf 963870386754863158) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16980123837) (lf 9371756733043346669614) (lf 16980123837) (lf 16980123837)) (node (lf 17248821471) (lf 1044920335634071572) (lf 17248821471) (lf 17248821471)) (node (lf 3187075) (lf 7674593210272011567118) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 1008898685977493532) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 8265105214304626065460) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1130531060959739942) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 1153012774138593302) (lf 3522881) (lf 3522881)))) (node (node (node (lf 303109) (lf 139651063988259) (lf 140750776483888) (lf 303109)) (node (lf 26941189316623) (lf 918829992770109486) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 9298167937122211463254) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 140754334580840) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95118293049477) (lf 1008900880973791267) (lf 9003074076237361938520) (lf 95118293049477)) (node (lf 1107989974220161190) (lf 7896017206044386557996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509769) (lf 1130534357749841932) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056315) (lf 8781623031379431981064) (lf 2056315) (lf 2056315))) (node (node (lf 100065692762246) (lf 1008911876090232867) (lf 100065692762246) (lf 100065692762246)) (node (lf 1040447) (lf 7527172397661583638574) (lf 1040447) (lf 1040447)) (node (lf 1990885) (lf 137998776008726) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 9076861011850404134926) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113757855906) (lf 7084333436405832597532) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035209) (lf 9371846809433940754486) (lf 128107132035209) (lf 128107132035209)) (node (lf 109412288176133265261412394) (lf 138003205521456) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359055) (lf 9076734915458884042774) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617434119) (lf 954852741669879836) (lf 140753058463792) (lf 2617434119)) (node (lf 35737416622125) (lf 900819992307105846) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771093) (lf 738675560167014408) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980549813) (lf 140754334679156) (lf 16980549813) (lf 16980549813))) (node (node (lf 1171593) (lf 918829992434565166) (lf 1171593) (lf 1171593)) (node (lf 417835) (lf 8265006130714777223212) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 1130512367651176462) (lf 1827019) (lf 1827019)) (node (lf 141304224653533) (lf 936825693676109836) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1261056275651919880) (lf 1135017070347386952) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 5704884297) (lf 9298167915131978907694) (lf 5704884297) (lf 5704884297)) (node (lf 7852597349) (lf 140747891458070) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 1071938082557001748) (lf 3473695) (lf 3473695))) (node (node (lf 100617059360903) (lf 7379517370382741323804) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436448843) (lf 7527172407557188288576) (lf 5436448843) (lf 5436448843)) (node (lf 139104127590605) (lf 1130522267014070342) (lf 139104127590605) (lf 139104127590605)) (node (lf 3318163) (lf 972867685371478052) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11342520455) (lf 100066833752118) (lf 8781623065464292442182) (lf 11342520455)) (node (lf 7852171315) (lf 963880282695057480) (lf 7852171315) (lf 7852171315)) (node (lf 65426780905495) (lf 1130533257969762312) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086115580952630) (lf 675614714117668872) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1220629) (lf 954862087988478004) (lf 1220629) (lf 1220629)) (node (lf 2056347) (lf 9298113870836938735660) (lf 2056347) (lf 2056347)) (node (lf 16980353229) (lf 675621316220600340) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106302) (lf 7674512145478718750734) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 19193643030) (lf 1135024766928781398) (lf 19193643030) (lf 19193643030)) (node (lf 127008023044231) (lf 9371810779537410097204) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449944167) (lf 1062939682415673380) (lf 7449944167) (lf 7449944167)) (node (lf 3391789) (lf 9003074038853966594068) (lf 3391789) (lf 3391789))) (node (node (lf 1044928033423917192) (lf 8265042150715703230492) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449747527) (lf 9298122889031309770816) (lf 7449747527) (lf 7449747527)) (node (lf 909359) (lf 1044949473161969744) (lf 909359) (lf 909359)) (node (lf 3457387) (lf 9002947946860493013028) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 1153040262869221412) (lf 90119)) (node (lf 11745468587) (lf 8265060165114212745244) (lf 11745468587) (lf 11745468587)) (node (lf 7449665551) (lf 8265060189303468556360) (lf 7449665551) (lf 7449665551)) (node (lf 139654017663206) (lf 1071971070926241872) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 13490266249) (lf 112161460944931) (lf 9076843028238220197958) (lf 13490266249)) (node (lf 64324987297813) (lf 963882481718313036) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 1107970729612066824) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 8781325793804024987656) (lf 17114783959) (lf 17114783959))) (node (node (lf 5704687637) (lf 1008905283517022260) (lf 5704687637) (lf 5704687637)) (node (lf 4362575901) (lf 9298167914032467279916) (lf 4362575901) (lf 4362575901)) (node (lf 17114587351) (lf 1130494775867523092) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002337) (lf 7674521152677973508110) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15101075613) (lf 1144037463741677664) (lf 15101075613) (lf 15101075613)) (node (lf 1035945575395639430) (lf 9298059832039456702516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 1130538757407031332) (lf 7449927751) (lf 7449927751)) (node (lf 3506479) (lf 1153056754470141972) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 8707800042780114944038) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 900814494748966956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085556937) (lf 9371900864724097204300) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657385143260479568) (lf 140751985139800) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11610988683) (lf 819749701120606252) (lf 8781713142954398154832) (lf 11610988683)) (node (lf 7986405399) (lf 7527055302971760164908) (lf 7986405399) (lf 7986405399)) (node (lf 5973401685) (lf 891797947766325260) (lf 5973401685) (lf 5973401685)) (node (lf 16577798361) (lf 8560181037701221892104) (lf 16577798361) (lf 16577798361))) (node (node (lf 188435) (lf 1144014371850010678) (lf 188435) (lf 188435)) (node (lf 16980091053) (lf 7896026214343152943150) (lf 16980091053) (lf 16980091053)) (node (lf 15101272273) (lf 1130534358286712852) (lf 15101272273) (lf 15101272273)) (node (lf 3326211) (lf 7674737325460087685134) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414894044026257412) (lf 6715389547731715719196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5973286921) (lf 9372080995515052818484) (lf 5973286921) (lf 5973286921)) (node (lf 1908841) (lf 1098969578946330662) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 1071939182068629526) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074117765) (lf 783715955829489692) (lf 1098992666072973360) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 1144009974139043886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309182611) (lf 85221547401228) (lf 16309182611) (lf 16309182611)) (node (lf 13724936101522781667380) (lf 1130538762238869612) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1171471) (lf 1144008874291871788) (lf 8781713156148537688168) (lf 1171471)) (node (lf 4362526773) (lf 7379517379178834346028) (lf 4362526773) (lf 4362526773)) (node (lf 14564368585) (lf 140754333827084) (lf 14564368585) (lf 14564368585)) (node (lf 2072827) (lf 1153049057083326472) (lf 2072827) (lf 2072827))) (node (node (lf 963870385950048390) (lf 1135014321366990912) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325175) (lf 9371846805035894243374) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 972862741730230294) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 7969669061156398088212) (lf 3293453) (lf 3293453))) (node (node (lf 10846928735012479320070) (lf 8264925057125391384604) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1044953874296258696) (lf 9371864823832450269238) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943787) (lf 130852286480432) (lf 16040943787) (lf 16040943787)) (node (lf 3424597) (lf 8707908120375079010326) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208302727) (lf 1134996726765027356) (lf 140753461166128) (lf 11208302727)) (node (lf 1466419) (lf 1135007172930797622) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109332) (lf 137997836484616) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139104664461493) (lf 7674485120582419595272) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1712269) (lf 1135014320159031342) (lf 1712269) (lf 1712269)) (node (lf 1548443) (lf 7896107278036934131756) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 1130531059349127182) (lf 1728667) (lf 1728667)) (node (lf 9445872513899808129212) (lf 8707754992490189996044) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1279055281468375052) (lf 1008918479804039244) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1459221259950292996) (lf 7527091336166825705524) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7315693605) (lf 137999715532836) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 8560181044298291658772) (lf 3227941) (lf 3227941))) (node (node (lf 8486322024707362447522) (lf 9371765730346996776988) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928820162573) (lf 9371846814931498893376) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 1071965573368102982) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3490145) (lf 7674737337554715590692) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3162487) (lf 1153052357497307172) (lf 1204357)) (node (lf 15772016811) (lf 9298113862040845713436) (lf 15772016811) (lf 15772016811)) (node (lf 1504262754050555918) (lf 8265096218100487585864) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 139654017630382) (lf 1107999867945271376) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 13624254603) (lf 117659019796566) (lf 1153052359779008582) (lf 13624254603)) (node (lf 134702859460757) (lf 1008922876038611028) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 698136016963354636) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 7969732104954111623176) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136283283) (lf 1144013272338382900) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107765) (lf 7084360467899201519662) (lf 8389107765) (lf 8389107765)) (node (lf 193520556769360) (lf 1130512368053829652) (lf 193520556769360) (lf 193520556769360)) (node (lf 141304358772929) (lf 738668407435853838) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 319523) (lf 810740302372831260) (lf 319523) (lf 319523)) (node (lf 7047028807) (lf 8265060178308352278580) (lf 7047028807) (lf 7047028807)) (node (lf 6912794663) (lf 891803996086911014) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 7674584207470803320854) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 9076861025044543668262) (lf 2483101701)) (node (lf 130304812884109) (lf 1008900885806055468) (lf 130304812884109) (lf 130304812884109)) (node (lf 123159329734856) (lf 9298167931624653324364) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986913395) (lf 1071984265065775208) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552835723) (lf 900827139401121836) (lf 9076870055333542608976) (lf 112711552835723)) (node (lf 100617327796375) (lf 9297942734051098345516) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332425) (lf 972862741059141644) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248887001) (lf 7969930263337716285448) (lf 17248887001) (lf 17248887001))) (node (node (lf 5838921751) (lf 900827140743299136) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 7379562416274619760686) (lf 532543) (lf 532543)) (node (lf 843877) (lf 1130538756333289492) (lf 843877) (lf 843877)) (node (lf 3482023) (lf 7969930266636251168782) (lf 3482023) (lf 3482023))) (node (node (lf 99517145063557) (lf 7822194192156302082076) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107132035271) (lf 7896071254737473241142) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 140748629696550) (lf 15638241481) (lf 15638241481)) (node (lf 3211591) (lf 7969885235038023893014) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006706695) (lf 878301993364799516) (lf 1062968266563715120) (lf 1006706695)) (node (lf 131403384938639) (lf 918833291304992820) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369429) (lf 1130480481410842632) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549875) (lf 1108016360619688046) (lf 16980549875) (lf 16980549875))) (node (node (lf 385039) (lf 819750800632234030) (lf 9076870070726705397868) (lf 385039)) (node (lf 171528109342772) (lf 8264961094718503436332) (lf 171528109342772) (lf 171528109342772)) (node (lf 190223699558474) (lf 1130485979371716622) (lf 190223699558474) (lf 190223699558474)) (node (lf 2072701) (lf 1153055654153191432) (lf 2072701) (lf 2072701))) (node (node (lf 188425) (lf 918844288233209928) (lf 188425) (lf 188425)) (node (lf 1441187619047702576) (lf 7896161322331974303790) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925283) (lf 1062934734277804054) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 7305649324896429572116) (lf 3440925) (lf 3440925))) (node (node (lf 88859811120685952352403462) (lf 7379508363183486566428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 630859) (lf 9371900852629469298742) (lf 630859) (lf 630859)) (node (lf 8389501005) (lf 135250333057072) (lf 8389501005) (lf 8389501005)) (node (lf 3539287) (lf 1153052356557783062) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355835527) (lf 107213927809068) (lf 8707800060372300988486) (lf 13355835527)) (node (lf 16308936883) (lf 954868685393788992) (lf 16308936883) (lf 16308936883)) (node (lf 48934106587207) (lf 1130517864806744072) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826975260759) (lf 7305577260705321746440) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1543675923) (lf 819754099167117364) (lf 1543675923) (lf 1543675923)) (node (lf 1564827) (lf 7822338316140471222316) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 1130534357884059662) (lf 15101305045) (lf 15101305045)) (node (lf 1720444884832141374) (lf 8707800028486463782924) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10537312397) (lf 1144026468625399884) (lf 10537312397) (lf 10537312397)) (node (lf 5839069255) (lf 9371765743541136310324) (lf 5839069255) (lf 5839069255)) (node (lf 15906709733) (lf 936838892849070116) (lf 15906709733) (lf 15906709733)) (node (lf 3162407) (lf 8707800032884510294036) (lf 3162407) (lf 3162407))) (node (node (lf 92919941079177) (lf 7896071240443822080028) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323533) (lf 9298077853035035983936) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413527748780) (lf 1107994370387132486) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3195235) (lf 8781541981979301953572) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204359) (lf 3309943) (lf 1107976775717486630) (lf 1204359)) (node (lf 26941055131661) (lf 9371909845535072895004) (lf 26941055131661) (lf 26941055131661)) (node (lf 663629) (lf 9298122893429356281928) (lf 663629) (lf 663629)) (node (lf 7449976881) (lf 1130531064315183192) (lf 7449976881) (lf 7449976881))) (node (node (lf 42334217674763) (lf 123158389915744) (lf 8781623070961850581072) (lf 42334217674763)) (node (lf 1098981675319574676) (lf 1144031964371599446) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8191327264458147414166) (lf 698140415009931276) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310323383) (lf 891787497708060680) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117110136283269) (lf 900819991971561526) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559221) (lf 7896017207143898185774) (lf 12953559221) (lf 12953559221)) (node (lf 15101321433) (lf 972862741596012564) (lf 15101321433) (lf 15101321433)) (node (lf 17248821441) (lf 8560027918612425900046) (lf 17248821441) (lf 17248821441))) (node (node (lf 1368227) (lf 918826693429919772) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 8265096207105371308084) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 972868789379727398) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 7674593214670058078230) (lf 3375425) (lf 3375425)))) (node (node (node (lf 106501) (lf 3506559) (lf 1044943972181000240) (lf 106501)) (node (lf 1062952877763674252) (lf 819750800967778350) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7718232147) (lf 9298122900026426048596) (lf 7718232147) (lf 7718232147)) (node (lf 16443662515) (lf 1108013062084804712) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611119757) (lf 954857689941966892) (lf 8781695132953935151192) (lf 11611119757)) (node (lf 135802505322647) (lf 7379508371979579588652) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509781) (lf 1062934733606715404) (lf 123709622509781) (lf 123709622509781)) (node (lf 135256306680024) (lf 1153035862943596552) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 5838921751) (lf 954870336271843392) (lf 5838921751) (lf 5838921751)) (node (lf 8523341879) (lf 8265006131814288850990) (lf 8523341879) (lf 8523341879)) (node (lf 13060808272824844976162) (lf 747682760361295894) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3178761) (lf 8560262105793049591822) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 9371720694350722990108) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147913) (lf 7896107283534492270646) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 114359611818032) (lf 1925227) (lf 1925227)) (node (lf 3457357) (lf 8560226081394077073430) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1543626759) (lf 900827138327379996) (lf 140751984590896) (lf 1543626759)) (node (lf 1071961176664260750) (lf 1135006073419169844) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973385237) (lf 1130484879457419272) (lf 5973385237) (lf 5973385237)) (node (lf 139104664576181) (lf 1108019659154571380) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9597722761) (lf 900815587817930787) (lf 1153056760375722092) (lf 9597722761)) (node (lf 516147) (lf 7527136367765052981292) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 85221681004558) (lf 2056413) (lf 2056413)) (node (lf 1711436586065690684) (lf 7674584201973245181964) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5972860937) (lf 1008916278633300040) (lf 5972860937) (lf 5972860937)) (node (lf 1630403) (lf 8265105211006091182126) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1130537656955863062) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 936830091722620948) (lf 3359007) (lf 3359007))) (node (node (lf 100616656707719) (lf 9297969746852769595420) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 9298167919530025418806) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 936857584546742342) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473755) (lf 8560036937906308562980) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7305658333200028598407) (lf 98967322124340) (lf 1153035867104346182) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 1144019869743693888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003847) (lf 1044920334828765192) (lf 65426781003847) (lf 65426781003847)) (node (lf 13798732086116386390070) (lf 8707529810309797806088) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12013723795) (lf 900827139937992756) (lf 12013723795) (lf 12013723795)) (node (lf 2056371) (lf 9371864818334892130348) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 140747891392526) (lf 14832804045) (lf 14832804045)) (node (lf 141304358887647) (lf 9076861010750892507148) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8117414155484147122316) (lf 1135023667417153620) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736550504451858438) (lf 7896071253637961613364) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906676901) (lf 1130522264732368932) (lf 15906676901) (lf 15906676901)) (node (lf 3309863) (lf 1153035863748902932) (lf 3309863) (lf 3309863))) (node (node (lf 92919873962120) (lf 7527172387765978988572) (lf 92919873962120) (lf 92919873962120)) (node (lf 1062970472097464460) (lf 9298113881832055013440) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 909415) (lf 972891879123910736) (lf 909415) (lf 909415)) (node (lf 3211625) (lf 8560226089090658467876) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 8560181054193896308774) (lf 1335435)) (node (lf 33538393350157) (lf 783720904437121068) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750395977) (lf 9372081006510169096264) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315726417) (lf 1130534362850115672) (lf 7315726417) (lf 7315726417))) (node (node (lf 9887652997285959254020) (lf 139651064332414) (lf 8707908152260916215888) (lf 9887652997285959254020)) (node (lf 1499191) (lf 6641611587432091074604) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 747682759690207244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896681) (lf 1062924286098276360) (lf 16577896681) (lf 16577896681))) (node (node (lf 954862087049461892) (lf 963877534855512118) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058221) (lf 7084369475098456277038) (lf 12685058221) (lf 12685058221)) (node (lf 15101305049) (lf 1130531059751780372) (lf 15101305049) (lf 15101305049)) (node (lf 3195139) (lf 8781397854696597929998) (lf 3195139) (lf 3195139))) (node (node (lf 10773132750418740527108) (lf 1134999475544096796) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973352521) (lf 9298122882434240004148) (lf 5973352521) (lf 5973352521)) (node (lf 16577781959) (lf 1062940781927301158) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 891795194289455126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 92369916755996) (lf 972891874627551280) (lf 9463472261)) (node (lf 61026184060967) (lf 954858789789138990) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309199059) (lf 9371954913417183887446) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 1071986464089030764) (lf 2007157) (lf 2007157))) (node (node (lf 112710479093893) (lf 1008900885470511148) (lf 9076861052532334362712) (lf 112710479093893)) (node (lf 1107989974220161174) (lf 8264952087519248678956) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272279) (lf 1098963530625744908) (lf 15101272279) (lf 15101272279)) (node (lf 1024123) (lf 9002983960264349253640) (lf 1024123) (lf 1024123))) (node (node (lf 117657878806662) (lf 1008911880586788928) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953575607) (lf 7822320302841473335342) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 891797948437413910) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 1153052356020912142) (lf 3326217) (lf 3326217))) (node (node (lf 8412490009117514285188) (lf 7379481341585722294300) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668906121) (lf 7822338321638029361206) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 127553751547952) (lf 16040960235) (lf 16040960235)) (node (lf 3408207) (lf 1153035863883120662) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764917767) (lf 954870333855924252) (lf 1071986461069115440) (lf 4764917767)) (node (lf 3288719405) (lf 918834390816620598) (lf 3288719405) (lf 3288719405)) (node (lf 134705007206549) (lf 1130493675550572552) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547861) (lf 140753998405750) (lf 16443547861) (lf 16443547861))) (node (node (lf 14026924169) (lf 918841538044854318) (lf 14026924169) (lf 14026924169)) (node (lf 11585104751533025017898) (lf 9298023798844391161900) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056415) (lf 936833944174329870) (lf 2056415) (lf 2056415)) (node (lf 141304224653501) (lf 140746883989516) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1286299) (lf 1144024269602144328) (lf 1286299) (lf 1286299)) (node (lf 6778691661) (lf 9371954891426951331886) (lf 6778691661) (lf 6778691661)) (node (lf 860261) (lf 140754333909014) (lf 860261) (lf 860261)) (node (lf 3490079) (lf 1098959680723877908) (lf 3490079) (lf 3490079))) (node (node (lf 127005875364007) (lf 7527091322972686172188) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315497035) (lf 7822320312737077985344) (lf 7315497035) (lf 7315497035)) (node (lf 139104127590573) (lf 1044943975603830854) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375457) (lf 1044925280483147812) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13490004103) (lf 105564391891008) (lf 9002983994349209714758) (lf 13490004103)) (node (lf 64324987412517) (lf 1008916278968844360) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104419557713788998) (lf 1071941932593037320) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783987) (lf 7674521149379438624776) (lf 17114783987) (lf 17114783987))) (node (node (lf 1946329107) (lf 954870335466537012) (lf 1946329107) (lf 1946329107)) (node (lf 9224227824150015983770) (lf 9371900847131911159852) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 1130485979774369812) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099733975230) (lf 1153002877996924942) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 19193643022) (lf 1144031964036055126) (lf 19193643022) (lf 19193643022)) (node (lf 1035945575462789314) (lf 7527172400960118521908) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986815079) (lf 1130533259848810532) (lf 7986815079) (lf 7986815079)) (node (lf 3457325) (lf 9076861015148939018260) (lf 3457325) (lf 3457325))) (node (node (lf 127554691580040) (lf 9298059818845317169180) (lf 127554691580040) (lf 127554691580040)) (node (lf 5436399631) (lf 9371909865326282195008) (lf 5436399631) (lf 5436399631)) (node (lf 8523735147) (lf 1130531063778312272) (lf 8523735147) (lf 8523735147)) (node (lf 3285391) (lf 9076734923155465437220) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3195253) (lf 8781695104366632828964) (lf 9518673074317735018500)) (node (lf 11611234443) (lf 9298077833243826683932) (lf 11611234443) (lf 11611234443)) (node (lf 1504262754050588742) (lf 9298077857433082495048) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1144045712696983726) (lf 1130534362313244752) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 900812293645844612) (lf 112161461657676) (lf 1153049061244076102) (lf 900812293645844612)) (node (lf 99517816152213) (lf 1008918477992099916) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 1130538755527983112) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783927) (lf 1153003977105915912) (lf 17114783927) (lf 17114783927))) (node (node (lf 46732801187861) (lf 1008913530995081268) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389140541) (lf 9371954890327439704108) (lf 8389140541) (lf 8389140541)) (node (lf 139653010940118) (lf 85222083657748) (lf 139653010940118) (lf 139653010940118)) (node (lf 141304359002305) (lf 8781325797102559870990) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1843393) (lf 1144052856904466556) (lf 1843393) (lf 1843393)) (node (lf 1646665) (lf 9371846808334429126708) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 140754334023716) (lf 7449927719) (lf 7449927719)) (node (lf 3211569) (lf 6125057705276382412822) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3473789) (lf 8781587019075087368230) (lf 1089541)) (node (lf 130303739125925) (lf 918828893258481708) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432137) (lf 8265105227498765598796) (lf 14027432137) (lf 14027432137)) (node (lf 1657385143260479536) (lf 140754334449752) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 13758472331) (lf 864785697394393132) (lf 9003074071839315427408) (lf 13758472331)) (node (lf 65424633258023) (lf 7822203208151649861676) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348809) (lf 1130512367516958732) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248985321) (lf 8707754990291166740488) (lf 17248985321) (lf 17248985321))) (node (node (lf 188423) (lf 1144021519950659638) (lf 188423) (lf 188423)) (node (lf 16980091037) (lf 8264961095818015064110) (lf 16980091037) (lf 16980091037)) (node (lf 17248821465) (lf 1098963531162615828) (lf 17248821465) (lf 17248821465)) (node (lf 3350935) (lf 7969885230639977381902) (lf 3350935) (lf 3350935))) (node (node (lf 99517413531813) (lf 7084324429206577840156) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028745) (lf 7379562420672666271798) (lf 7047028745) (lf 7047028745)) (node (lf 1621353597059760200) (lf 1130537658029604902) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3293509) (lf 1107967979624464406) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 878297595318222876) (lf 1107999865461932080) (lf 11074183301)) (node (lf 91277957943849737030778894) (lf 819754099502661684) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929188018558074372242) (lf 90170356359204) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724904574675183108148) (lf 140754334613612) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3154239499) (lf 1144021519279570988) (lf 9076861061328427384936) (lf 3154239499)) (node (lf 450613) (lf 7527091331768779194412) (lf 450613) (lf 450613)) (node (lf 15101272265) (lf 698139315632504846) (lf 15101272265) (lf 15101272265)) (node (lf 2089211) (lf 9076861008551869251592) (lf 2089211) (lf 2089211))) (node (node (lf 1543675913) (lf 1144019869408149568) (lf 1543675913) (lf 1543675913)) (node (lf 17114325167) (lf 7896125293534955274286) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 1130522263792844822) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 8707538824106122330132) (lf 3424537) (lf 3424537))) (node (node (lf 10847144912193109418018) (lf 9297942725255005323292) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8560262142083443769480) (lf 7896161326730020814902) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9224444023324234301610) (lf 138004682096688) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539285) (lf 1153049058022850582) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355786375) (lf 1135014318951071772) (lf 140753998102576) (lf 13355786375)) (node (lf 3691421747) (lf 1144014372185554998) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364884) (lf 891797947497889800) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664330421) (lf 7969633025762309292040) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1712265) (lf 1144009973803499566) (lf 1712265) (lf 1712265)) (node (lf 2056381) (lf 8265042159511796252716) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1062934733740933134) (lf 2056395) (lf 2056395)) (node (lf 9335178535360133824700) (lf 1153030365653811212) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 156132597465100) (lf 1135019267223158860) (lf 156132597465100) (lf 156132597465100)) (node (lf 1459221260487163908) (lf 7896026217641687826484) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 958565) (lf 891802896575283236) (lf 958565) (lf 958565)) (node (lf 3260709) (lf 1153030366190682132) (lf 3260709) (lf 3260709))) (node (node (lf 8486285992611741450374) (lf 7379562406379015110684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315496973) (lf 7822338327135587500096) (lf 7315496973) (lf 7315496973)) (node (lf 1067481769849749676) (lf 1130534361642156102) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3514795) (lf 7969885242734605287460) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3211639) (lf 1153056755543883812) (lf 1335429)) (node (lf 15771984011) (lf 9371900838335818137628) (lf 15771984011) (lf 15771984011)) (node (lf 1712209) (lf 9298113886230101524552) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 140751448268880) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7453250302387237781643) (lf 117660831776854) (lf 1153055658313941062) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 1135023665605214292) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 1130481581190922252) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310421719) (lf 1153011673687425032) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99516339626117) (lf 1144021519816441908) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094009373) (lf 7379508373079091216430) (lf 4094009373) (lf 4094009373)) (node (lf 23623114840) (lf 936833944576983060) (lf 23623114840) (lf 23623114840)) (node (lf 17249050849) (lf 7305649321597894688782) (lf 17249050849) (lf 17249050849))) (node (node (lf 352291) (lf 819747501627588636) (lf 352291) (lf 352291)) (node (lf 4899528713) (lf 9298077846437966217268) (lf 4899528713) (lf 4899528713)) (node (lf 16040927463) (lf 1130512369261789222) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 7969732112650693017622) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73733) (lf 3383707) (lf 1153052357631524902) (lf 73733)) (node (lf 846771849111306380) (lf 1135001675372658732) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 9371954907919625748556) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 1130534363923857512) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537246853) (lf 918828887084204067) (lf 1153052360450097232) (lf 10537246853)) (node (lf 135801968418983) (lf 9371729710346070769708) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 1130522263121756172) (lf 6510288981) (lf 6510288981)) (node (lf 1153056760913527000) (lf 8560226073697495678984) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 3691175955) (lf 918839888039215168) (lf 3691175955) (lf 3691175955)) (node (lf 8523358271) (lf 7527136368864564609070) (lf 8523358271) (lf 8523358271)) (node (lf 942181) (lf 140747891441684) (lf 942181) (lf 942181)) (node (lf 3514795) (lf 8560226076996030562318) (lf 3514795) (lf 3514795))) (node (node (lf 125906229469349) (lf 7895981168451274506268) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455614601) (lf 8265006136212335362102) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241449) (lf 140754334040102) (lf 15638241449) (lf 15638241449)) (node (lf 3293511) (lf 8560181045397803286550) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 864780749122306076) (lf 1071975465952673840) (lf 1543577607)) (node (lf 855780147877691534) (lf 954862088324022324) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852433491) (lf 698136016694919176) (lf 7852433491) (lf 7852433491)) (node (lf 16443662549) (lf 1130538762373087342) (lf 16443662549) (lf 16443662549))) (node (node (lf 11745222795) (lf 878301994572759086) (lf 1153052362329145452) (lf 11745222795)) (node (lf 516157) (lf 9297978762848117375020) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 738675560569667598) (lf 1827037) (lf 1827037)) (node (lf 1711436586065756268) (lf 5534689831825006821388) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972877321) (lf 954873085252239432) (lf 5972877321) (lf 5972877321)) (node (lf 17248559295) (lf 8265096203806836424750) (lf 17248559295) (lf 17248559295)) (node (lf 1990851) (lf 1130533258909286422) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 7674584206371291693076) (lf 3473693) (lf 3473693))) (node (node (lf 100617059377319) (lf 7527082315773431414812) (lf 100617059377319) (lf 100617059377319)) (node (lf 614411) (lf 8265105215404137693238) (lf 614411) (lf 614411)) (node (lf 8389500973) (lf 138005219033136) (lf 8389500973) (lf 8389500973)) (node (lf 3359067) (lf 747687701318516772) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208417415) (lf 95668786282531) (lf 8781587036667273412678) (lf 11208417415)) (node (lf 12282388627) (lf 963875884648546368) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 972862740790706184) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975260727) (lf 7674512142180183867400) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10134659219) (lf 864790095440904244) (lf 10134659219) (lf 10134659219)) (node (lf 2056383) (lf 7896125292435443646508) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 1098963530759962638) (lf 15101305037) (lf 15101305037)) (node (lf 1720444884832075838) (lf 1153035863212032012) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12684861589) (lf 963886881576763476) (lf 12684861589) (lf 12684861589)) (node (lf 6912811079) (lf 7379562419573154644020) (lf 6912811079) (lf 6912811079)) (node (lf 16443580645) (lf 936838890701586468) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 8781587009179482718228) (lf 3211559) (lf 3211559))) (node (node (lf 128104447402149) (lf 8265006121918684200988) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472298815690) (lf 9371864829330008408128) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1957999) (lf 1130538759688732742) (lf 1957999) (lf 1957999)) (node (lf 3309923) (lf 9076689887159191650340) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335431) (lf 3342711) (lf 140748628820006) (lf 1335431)) (node (lf 24741897609229) (lf 9298167905236374257692) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223433) (lf 9371909869724328706120) (lf 6510223433) (lf 6510223433)) (node (lf 7449944145) (lf 1062968269717995608) (lf 7449944145) (lf 7449944145))) (node (node (lf 24740957888517) (lf 138549740724348) (lf 9002983999846767853648) (lf 24740957888517)) (node (lf 1098977826827436180) (lf 1135030262674980960) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061571222) (lf 1130485979237498892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310192311) (lf 936823494652854280) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 810733704834072708) (lf 900827140072210486) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953559213) (lf 8264952088618760306734) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 972858891627593748) (lf 141302345490641) (lf 141302345490641)) (node (lf 1157564759124213952) (lf 9076536752677232869390) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1400995) (lf 954855490448949276) (lf 1400995) (lf 1400995)) (node (lf 57730333745223) (lf 9298113875234985246772) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 1130522264866586662) (lf 16577847527) (lf 16577847527)) (node (lf 3408193) (lf 7969741119849947774998) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 1062958370958917680) (lf 2483200005)) (node (lf 1062952877763625100) (lf 864786797241565230) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839151123) (lf 9371909876321398472788) (lf 5839151123) (lf 5839151123)) (node (lf 16577880275) (lf 1130538761970434152) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758603405) (lf 954870334929666092) (lf 1153049062452035672) (lf 13758603405)) (node (lf 135801968320663) (lf 7527082324569524437036) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441764553) (lf 1130533258238197772) (lf 119311441764553) (lf 119311441764553)) (node (lf 140753999036632) (lf 8560262102494514708488) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 118209782145171) (lf 963875884313002048) (lf 118209782145171) (lf 118209782145171)) (node (lf 516143) (lf 9298023799943902789678) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1130494776001740822) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 8707836058382994440206) (lf 3211529) (lf 3211529))) (node (node (lf 125906229436549) (lf 6641611578635998052380) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107668971721) (lf 8265042165009354391606) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976939) (lf 138002668585008) (lf 7449976939) (lf 7449976939)) (node (lf 3490125) (lf 8707800033984021921814) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617368583) (lf 918823944650850332) (lf 1062977062656868400) (lf 2617368583)) (node (lf 1071961176664227982) (lf 1144013272673927220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433429) (lf 698140414741495816) (lf 7852433429) (lf 7852433429)) (node (lf 16980549861) (lf 1130538762775740532) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171597) (lf 900815593925050414) (lf 1171597) (lf 1171597)) (node (lf 516139) (lf 7822284272944942678060) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 137998239137806) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 1153011673955860492) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 729109) (lf 1008916280780783688) (lf 729109) (lf 729109)) (node (lf 1663171) (lf 9298122879135705120814) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1107970730551590934) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 972858889278455828) (lf 3408159) (lf 3408159))) (node (node (lf 127005875314855) (lf 9371756723147742019612) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053954476615417994) (lf 9371954895824997842998) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 1130517868967493702) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490139) (lf 891802890870849572) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 107214464679988) (lf 8560262136579375169606) (lf 1122313)) (node (lf 1482805) (lf 918844286421270600) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 1130531058946473992) (lf 47834326425623) (lf 47834326425623)) (node (lf 13798732086116386258998) (lf 1153002877594271752) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 14161207443) (lf 918833290969448500) (lf 14161207443) (lf 14161207443)) (node (lf 1400987) (lf 7896161321232462676012) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 140754333843470) (lf 16980353237) (lf 16980353237)) (node (lf 141304358887615) (lf 1153051256375050252) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 157234323701774) (lf 1144030866671910996) (lf 157234323701774) (lf 157234323701774)) (node (lf 127008023060679) (lf 8265006135112823734324) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 1044925283906158628) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 1153040261795479572) (lf 3326247) (lf 3326247))) (node (node (lf 127554691580068) (lf 7822320292945868685340) (lf 127554691580068) (lf 127554691580068)) (node (lf 1062970472298815628) (lf 9371900858127027437632) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1040495) (lf 972891876976427088) (lf 1040495) (lf 1040495)) (node (lf 3309929) (lf 8707800041680603316260) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597579) (lf 3375485) (lf 1153030367398641702) (lf 1597579)) (node (lf 59926672416781) (lf 810742502201393196) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448841) (lf 7896161338824648720460) (lf 5436448841) (lf 5436448841)) (node (lf 7315726385) (lf 1130537661385048152) (lf 7315726385) (lf 7315726385))) (node (node (lf 9887797112474035109892) (lf 783720904101576748) (lf 8781695128555888640080) (lf 9887797112474035109892)) (node (lf 4228309031) (lf 6715398563727063498796) (lf 4228309031) (lf 4228309031)) (node (lf 1777753) (lf 1130494775330652172) (lf 1777753) (lf 1777753)) (node (lf 16577896665) (lf 140746615554056) (lf 16577896665) (lf 16577896665))) (node (node (lf 7822230220957683957892) (lf 1008913531129298998) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058205) (lf 7379517380278345973806) (lf 12685058205) (lf 12685058205)) (node (lf 15101305041) (lf 1062934734143586324) (lf 15101305041) (lf 15101305041)) (node (lf 3219847) (lf 1153012773601722382) (lf 3219847) (lf 3219847))) (node (node (lf 10773348927599370608674) (lf 1144006674798854172) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7047094345) (lf 9371909858729212428340) (lf 7047094345) (lf 7047094345)) (node (lf 16577781927) (lf 1130533259983028262) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 936831191234248726) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 107213659275292) (lf 1044949469739221040) (lf 10000343173)) (node (lf 61026184060943) (lf 963865989043896366) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 9372081014206750490710) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415253) (lf 1130534364192292972) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 112711552835717) (lf 1008913530458210348) (lf 1153051261475323992) (lf 112711552835717)) (node (lf 1107986125593821334) (lf 9297969755648862617644) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564384969) (lf 1130537656284774412) (lf 14564384969) (lf 14564384969)) (node (lf 1040507) (lf 9076770936559321677832) (lf 1040507) (lf 1040507))) (node (node (lf 117659959222418) (lf 1008913531800387648) (lf 117659959222418) (lf 117659959222418)) (node (lf 12953575599) (lf 7896107279136445759534) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 1130512368188047382) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 6124994653782087483412) (lf 3178765) (lf 3178765))) (node (node (lf 8412526037914533249156) (lf 7527055294175667142684) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044953874766045382) (lf 7896125297933001785398) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15906726091) (lf 138004279394352) (lf 15906726091) (lf 15906726091)) (node (lf 3457359) (lf 8707836062781040951318) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 963877533110681628) (lf 1099008059235991600) (lf 4765048839)) (node (lf 4362477615) (lf 954863187835650102) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269854716114) (lf 747682759421771784) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16443547829) (lf 140754334695542) (lf 16443547829) (lf 16443547829))) (node (node (lf 1712271) (lf 954870335063883822) (lf 1712271) (lf 1712271)) (node (lf 1564861) (lf 9371810775139363586092) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 1130517865209397262) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131228) (lf 7674737324360576057356) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269907) (lf 954875284275494988) (lf 1269907) (lf 1269907)) (node (lf 5704884229) (lf 9372080992216517935150) (lf 5704884229) (lf 5704884229)) (node (lf 7047258149) (lf 747687708499165220) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 140747420860436) (lf 3522847) (lf 3522847))) (node (node (lf 127005338427527) (lf 7896026204447548293148) (lf 127005338427527) (lf 127005338427527)) (node (lf 5167996941) (lf 7896107289032050409536) (lf 5167996941) (lf 5167996941)) (node (lf 130307497500845) (lf 1130531063107223622) (lf 130307497500845) (lf 130307497500845)) (node (lf 3408225) (lf 1062939679261065252) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11342520453) (lf 107215269986368) (lf 9076770970644182138950) (lf 11342520453)) (node (lf 3557072917) (lf 1135017068535447624) (lf 3557072917) (lf 3557072917)) (node (lf 12617969311018801217558) (lf 1130534357481406472) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16577880279) (lf 7969669054559328321544) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190509587) (lf 963869287243235380) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548349) (lf 8265105209906579554348) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 738675560972320788) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099197104318) (lf 6051207674188580175886) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 157234323701774) (lf 1144031966183538774) (lf 157234323701774) (lf 157234323701774)) (node (lf 963880284776317062) (lf 7822320306140008218676) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 1071946881670430756) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 1153051256911921172) (lf 3359023) (lf 3359023))) (node (node (lf 127554691563656) (lf 9371846795140289593372) (lf 127554691563656) (lf 127554691563656)) (node (lf 7449747471) (lf 9298167925027583557696) (lf 7449747471) (lf 7449747471)) (node (lf 8523735087) (lf 1062963871671484496) (lf 8523735087) (lf 8523735087)) (node (lf 3375473) (lf 1153035864822644772) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 1106053) (lf 3277173) (lf 9076861023945032040484) (lf 1106053)) (node (lf 15772000427) (lf 9371864809538799108124) (lf 15772000427) (lf 15772000427)) (node (lf 1504246260973486094) (lf 9371864833728054919240) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 131407344877742) (lf 1098992668690514000) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1006739467) (lf 112163273637964) (lf 9076861042636729712710) (lf 1006739467)) (node (lf 134702322573477) (lf 1135019267558703180) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441649815) (lf 140747891343368) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 738665108900970504) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 1135006073083625524) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074925) (lf 9372080991117006307372) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 137998641790996) (lf 1843297) (lf 1843297)) (node (lf 17249067233) (lf 1153003977508569102) (lf 17249067233) (lf 17249067233))) (node (node (lf 15033958556) (lf 774711505353801756) (lf 15033958556) (lf 15033958556)) (node (lf 5436416071) (lf 7822338320538517733428) (lf 5436416071) (lf 5436416071)) (node (lf 7986798663) (lf 91269867372582) (lf 7986798663) (lf 7986798663)) (node (lf 3244337) (lf 738672805482364950) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3506557) (lf 8560262118987189125158) (lf 872488965)) (node (lf 130304812884133) (lf 954857690277511212) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206733) (lf 9298122895628379537484) (lf 15101206733) (lf 15101206733)) (node (lf 1657385143260282928) (lf 1062977065811017832) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 95118293049483) (lf 900814488306286627) (lf 9076861048134287851600) (lf 95118293049483)) (node (lf 65424633258007) (lf 7895990184446622285868) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510288983) (lf 936833944040112140) (lf 6510288983) (lf 6510288983)) (node (lf 17248985305) (lf 9002902895471056437256) (lf 17248985305) (lf 17248985305))) (node (node (lf 450583) (lf 900825483422728227) (lf 450583) (lf 450583)) (node (lf 1564735) (lf 9297978763947629002798) (lf 1564735) (lf 1564735)) (node (lf 17248821457) (lf 1130537656821645332) (lf 17248821457) (lf 17248821457)) (node (lf 3416479) (lf 8560181040999756775438) (lf 3416479) (lf 3416479))) (node (node (lf 95119098552453) (lf 7379472334386467536924) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 7527136373262611120182) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 1107976778201088038) (lf 15638257865) (lf 15638257865)) (node (lf 3342661) (lf 140747555078166) (lf 3342661) (lf 3342661)))) (node (node (node (lf 738671712145571973) (lf 810737553593761820) (lf 140751447654448) (lf 738671712145571973)) (node (lf 131403384971431) (lf 864790095776448564) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 129752774959212) (lf 1744981) (lf 1744981)) (node (lf 112434676543674628493180980) (lf 1099009161364930670) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 122891) (lf 810743601377476654) (lf 1153051262549065832) (lf 122891)) (node (lf 532535) (lf 7822239236948668891180) (lf 532535) (lf 532535)) (node (lf 1008925627905638600) (lf 1130484879860072462) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2056435) (lf 1153051256106614792) (lf 2056435) (lf 2056435))) (node (node (lf 188437) (lf 1144021520621748288) (lf 188437) (lf 188437)) (node (lf 1581121) (lf 8265060175009817395246) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1044920335768289302) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 1153003977911222292) (lf 3375389) (lf 3375389))) (node (node (lf 10847144907794593103878) (lf 9371729701549977747484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044953874766045320) (lf 8265096208204882935862) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1941613) (lf 134150821412912) (lf 1941613) (lf 1941613)) (node (lf 3359063) (lf 9076861016248450646038) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10134610055) (lf 1144021518205829148) (lf 7969930297422576746566) (lf 10134610055)) (node (lf 12282405043) (lf 900825489865244736) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269854716052) (lf 1130512367248523272) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 9298262528114529304756) (lf 5534689829625983565832) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 114358739894408) (lf 1144021519413788718) (lf 114358739894408) (lf 114358739894408)) (node (lf 1564851) (lf 9298059827641410191404) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 1130533258372415502) (lf 1663131) (lf 1663131)) (node (lf 2089087) (lf 7969930265536739541004) (lf 2089087) (lf 2089087))) (node (node (lf 156134677913620) (lf 1135019269370642508) (lf 156134677913620) (lf 156134677913620)) (node (lf 1459221260487196676) (lf 8264961099116549947444) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 7852564517) (lf 891802894427799588) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 7969930269934786052116) (lf 3309861) (lf 3309861))) (node (node (lf 8486322021408760414342) (lf 7527136358968959959068) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124497688531386380) (lf 7896125303430559924288) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1135037413930401964) (lf 1098987171132375110) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3539297) (lf 8560181053094384680996) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 936839987327270950) (lf 1597573)) (node (lf 8633859947400709554314) (lf 8265105201110486532124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436448841) (lf 9371900862525073948744) (lf 5436448841) (lf 5436448841)) (node (lf 7449976937) (lf 140754334384208) (lf 7449976937) (lf 7449976937))) (node (node (lf 1155085) (lf 123156577386531) (lf 8560262142076933308496) (lf 1155085)) (node (lf 846776247694688404) (lf 1008923975550238806) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116066455) (lf 698139315498287116) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 7674593206973476683784) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117108525670533) (lf 864791194952532022) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389107757) (lf 7527082325669036064814) (lf 8389107757) (lf 8389107757)) (node (lf 23623114832) (lf 936830094608564244) (lf 23623114832) (lf 23623114832)) (node (lf 17249050817) (lf 7674584203072756809742) (lf 17249050817) (lf 17249050817))) (node (node (lf 417827) (lf 864783497901375516) (lf 417827) (lf 417827)) (node (lf 48933703852103) (lf 9371864822732938641460) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 936839992360697894) (lf 16577798375) (lf 16577798375)) (node (lf 3522875) (lf 9076536757075279380502) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 936857579513495600) (lf 1409392645)) (node (lf 1062952877763674276) (lf 1144008874627416108) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 9372081008709192351820) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 1099005862830047336) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988677) (lf 918828892922937388) (lf 1153055658985029712) (lf 11610988677)) (node (lf 105015642742935) (lf 6715425585324827770924) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 1044920335097200652) (lf 5973385289) (lf 5973385289)) (node (lf 140753999134952) (lf 8707800026287440527368) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 5838659603) (lf 918841539252813888) (lf 5838659603) (lf 5838659603)) (node (lf 4228309039) (lf 7822284274044454305838) (lf 4228309039) (lf 4228309039)) (node (lf 827427) (lf 140754333892628) (lf 827427) (lf 827427)) (node (lf 3547567) (lf 8707800029585975410702) (lf 3547567) (lf 3547567))) (node (node (lf 125905424130181) (lf 8264916049926136627228) (lf 125905424130181) (lf 125905424130181)) (node (lf 128107668906183) (lf 9298023804341949300790) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638012073) (lf 108862053597232) (lf 15638012073) (lf 15638012073)) (node (lf 3342663) (lf 1153030366324899862) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 878307490923020316) (lf 1098997064119550000) (lf 2617319431)) (node (lf 1071961176664260774) (lf 963869287578779700) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933397) (lf 1130481580922486792) (lf 5704933397) (lf 5704933397)) (node (lf 16443662517) (lf 140753461534830) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222791) (lf 864786796906020910) (lf 9076897092324469669996) (lf 11745222791)) (node (lf 499755) (lf 9371765739143089799212) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 747682759824424974) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347516) (lf 738667307924226060) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 729111) (lf 963880284506996808) (lf 729111) (lf 729111)) (node (lf 17248559293) (lf 9298113871936450363438) (lf 17248559293) (lf 17248559293)) (node (lf 1990819) (lf 1071941933532561430) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 8707601874500905631764) (lf 3490077) (lf 3490077))) (node (node (lf 96218610196615) (lf 7896017197248293535772) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772262603) (lf 9298122883533751631926) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 17181138992) (lf 7315497005) (lf 7315497005)) (node (lf 3391835) (lf 7305658340891777351716) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355901063) (lf 95668787241006) (lf 9002947965552190685254) (lf 13355901063)) (node (lf 16308953267) (lf 1008911880922333248) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 972852294557827080) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975031351) (lf 7969660047360073564168) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013707411) (lf 878307492533633076) (lf 12013707411) (lf 12013707411)) (node (lf 1466539) (lf 8265060173910305767468) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 1107970730014720014) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529086) (lf 8707836057283482812428) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14832345237) (lf 1008922875703066708) (lf 14832345237) (lf 14832345237)) (node (lf 6912925767) (lf 7527136372163099492404) (lf 6912925767) (lf 6912925767)) (node (lf 15638241445) (lf 1130517866685792292) (lf 15638241445) (lf 15638241445)) (node (lf 3227943) (lf 9002947938064399990804) (lf 3227943) (lf 3227943))) (node (node (lf 128104447402121) (lf 9298023790048298139676) (lf 128104447402121) (lf 128104447402121)) (node (lf 990906280989769868) (lf 7896161332227578953792) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523735147) (lf 140750777180230) (lf 8523735147) (lf 8523735147)) (node (lf 3342691) (lf 1153030367264423972) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 7674737338654227218470) (lf 1597575)) (node (lf 26941055082509) (lf 9371954881531346681884) (lf 26941055082509) (lf 26941055082509)) (node (lf 663625) (lf 9298167929425630068808) (lf 663625) (lf 663625)) (node (lf 7449944113) (lf 1130533263338471512) (lf 7449944113) (lf 7449944113))) (node (node (lf 42333143932933) (lf 138551552704636) (lf 9076770976141740277840) (lf 42333143932933)) (node (lf 9002857884217955877012) (lf 1144037461929738336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 738675560435449868) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372058511608756486326) (lf 972852292208689160) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 954848892909928580) (lf 954863187500105782) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559197) (lf 9297969756748374245422) (lf 12953559197) (lf 12953559197)) (node (lf 15101321425) (lf 1130522263658627092) (lf 15101321425) (lf 15101321425)) (node (lf 3162371) (lf 1153011674090078222) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 963862689703706652) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 9371900851529957670964) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 1044926383417786406) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 8781397859094644441110) (lf 3506497) (lf 3506497)))) (node (node (node (lf 172037) (lf 117660831105059) (lf 1107994367903711280) (lf 172037)) (node (lf 1433647) (lf 900815594260594734) (lf 1433647) (lf 1433647)) (node (lf 12470512451469814947858) (lf 9372081013107238862932) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16309182643) (lf 140753058881640) (lf 16309182643) (lf 16309182643))) (node (node (lf 13758734477) (lf 963864884028997667) (lf 8781713147352444665944) (lf 13758734477)) (node (lf 855784546461073558) (lf 7822230229749414133804) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564384981) (lf 1071941932861472780) (lf 14564384981) (lf 14564384981)) (node (lf 140753864818904) (lf 8707836055084459556872) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 118209782145159) (lf 963877535526600768) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341871) (lf 9371810776238875213870) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 85222217875478) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 1153040261392826382) (lf 3227913) (lf 3227913))) (node (node (lf 6641602578041397330052) (lf 6715398554930970476572) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 119311039013001) (lf 9298059833138968330294) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742795) (lf 118757658394672) (lf 7315742795) (lf 7315742795)) (node (lf 3539277) (lf 8781587010278994346006) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4764852231) (lf 918841536836894748) (lf 1071984262045827120) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 864791195288076342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308436063486623764) (lf 1130485978969063432) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549845) (lf 140753864188020) (lf 16980549845) (lf 16980549845))) (node (node (lf 14026924173) (lf 900827139535339566) (lf 14026924173) (lf 14026924173)) (node (lf 1007679) (lf 7896071249239915102252) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 891797947900542990) (lf 1827027) (lf 1827027)) (node (lf 141304224719037) (lf 891789696731316236) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 729097) (lf 1135017068199903304) (lf 729097) (lf 729097)) (node (lf 1728707) (lf 9371909855430677545006) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1130538756467507222) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 1062930883168043028) (lf 3440927) (lf 3440927))) (node (node (lf 127004935774343) (lf 7084369465202851627036) (lf 127004935774343) (lf 127004935774343)) (node (lf 1679437) (lf 9372080996614564446262) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 972886381565771846) (lf 130307900154029) (lf 130307900154029)) (node (lf 3539291) (lf 936838887815643172) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1188989884648439812) (lf 100066832859171) (lf 8707836089169320017990) (lf 1188989884648439812)) (node (lf 3557187621) (lf 954873083440300104) (lf 3557187621) (lf 3557187621)) (node (lf 65426781003799) (lf 1062934733338279944) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798700558169410289718) (lf 6051207670890045292552) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7748434236364146507923) (lf 918841538447507508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056363) (lf 8265096202707324796972) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 698140415546802196) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099734106334) (lf 6051198666989325418510) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 19193315342) (lf 1008923977362178134) (lf 19193315342) (lf 19193315342)) (node (lf 118210990497927) (lf 9298023803242437673012) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 1130531060825522212) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 1153049057888632852) (lf 3375405) (lf 3375405))) (node (node (lf 1044928033423917192) (lf 7896107269240841109532) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436432399) (lf 8265105220901695832128) (lf 5436432399) (lf 5436432399)) (node (lf 8523735087) (lf 1130522267685158992) (lf 8523735087) (lf 8523735087)) (node (lf 3342697) (lf 8781587017975575740452) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 7969930279830390702118) (lf 1335443)) (node (lf 59926403915789) (lf 819749701456150572) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223437) (lf 8265096220299510841420) (lf 6510223437) (lf 6510223437)) (node (lf 7315529777) (lf 1108004265991782488) (lf 7315529777) (lf 7315529777))) (node (node (lf 9887797121270128132100) (lf 878297596391964716) (lf 9076843033735778336848) (lf 9887797121270128132100)) (node (lf 3691307031) (lf 7084333445201925619756) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348821) (lf 85221546786828) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249001705) (lf 7674737322161552801800) (lf 17249001705) (lf 17249001705))) (node (node (lf 954862087519248516) (lf 1135007172595253302) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16980091061) (lf 7527091332868290822190) (lf 16980091061) (lf 16980091061)) (node (lf 17248821469) (lf 1130533258775068692) (lf 17248821469) (lf 17248821469)) (node (lf 3293443) (lf 936826793187737614) (lf 3293443) (lf 3293443))) (node (node (lf 10773348923200854310916) (lf 6420241642551826022428) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436416009) (lf 9298167918430513791028) (lf 5436416009) (lf 5436416009)) (node (lf 15503777959) (lf 1071947981182058534) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 972859988790083606) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 774708756574732316) (lf 1062963868517138480) (lf 11074084997)) (node (lf 61026049777679) (lf 1008901985317683246) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 9372081019704308629600) (lf 16309215443) (lf 16309215443)) (node (lf 68727329169461) (lf 1130537662727225452) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112711552966797) (lf 1135001675037114412) (lf 1153052360986968152) (lf 112711552966797)) (node (lf 1107989974220062870) (lf 9371756731943835041836) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622493385) (lf 1107970729880502284) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007731) (lf 1153040260990173192) (lf 1007731) (lf 1007731))) (node (node (lf 963870385950048390) (lf 1135012667535654947) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114341567) (lf 8265042160611307880494) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 936833944711200790) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 675621311187435540) (lf 3195149) (lf 3195149))) (node (node (lf 8412526040113556504708) (lf 7822203199355556839452) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972891882211819656) (lf 8265060179407863906358) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15906726059) (lf 129752774836272) (lf 15906726059) (lf 15906726059)) (node (lf 3539279) (lf 8781623039076013375510) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9597689991) (lf 1008895937198424092) (lf 1108015258624950320) (lf 9597689991)) (node (lf 4362477613) (lf 963870387090407478) (lf 4362477613) (lf 4362477613)) (node (lf 990910679573217428) (lf 1130494775062216712) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16443416757) (lf 7674476113383164837896) (lf 16443416757) (lf 16443416757))) (node (node (lf 1155209) (lf 963865988708352046) (lf 1155209) (lf 1155209)) (node (lf 1548467) (lf 7527172396562072010796) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 972862741193359374) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131196) (lf 7969885229540465754124) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269899) (lf 963882483530252364) (lf 1269899) (lf 1269899)) (node (lf 1459221260487196744) (lf 7084369478396991160372) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 7852630117) (lf 1130494776941264932) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 7674737328758622568468) (lf 3178789) (lf 3178789))) (node (node (lf 127005875298439) (lf 8264961085922410414108) (lf 127005875298439) (lf 127005875298439)) (node (lf 7315529805) (lf 8265042170506912530496) (lf 7315529805) (lf 7315529805)) (node (lf 139104127393965) (lf 1062958374113345606) (lf 139104127393965) (lf 139104127393965)) (node (lf 3440993) (lf 1071946878650023972) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13490004101) (lf 109962438402120) (lf 1153040265150922822) (lf 13490004101)) (node (lf 7852171301) (lf 1144024267790205000) (lf 7852171301) (lf 7852171301)) (node (lf 12618104419557713788950) (lf 1098963530357309448) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577880247) (lf 8559964864919107715080) (lf 16577880247) (lf 16577880247))) (node (node (lf 3557007381) (lf 963877534721294388) (lf 3557007381) (lf 3557007381)) (node (lf 4362575925) (lf 9298122878036193493036) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 1130493676355878932) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 6124994650483552600078) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1581213) (lf 1135030262339436640) (lf 1581213) (lf 1581213)) (node (lf 1035937878814244998) (lf 7896107282434980642868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274535) (lf 1130534359360454692) (lf 7047274535) (lf 7047274535)) (node (lf 3408175) (lf 1153052356423565332) (lf 3408175) (lf 3408175))) (node (node (lf 1400875) (lf 7822338307344378200092) (lf 1400875) (lf 1400875)) (node (lf 5033746447) (lf 9371954901322555981888) (lf 5033746447) (lf 5033746447)) (node (lf 140203773485231) (lf 1062963869524000848) (lf 140203773485231) (lf 140203773485231)) (node (lf 3408241) (lf 8560262117887677497380) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p42017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc7fd873905421f643b99262a4e31634303526f88d20a6c09f5255a4aa3fea936c6f10c1149ae3a48754901f082c17d4679901e1e7a33ac6790a6219d2934c02d2489499e2c88353075e0dfa932cff324c2490a931c18b0b160722930c6ab1ff9497e0168076a4bb08e40e3525b846e034292cc16b0082472a92bc58708da0dca92ac69f1ff9494e8a487aaa4a3052c7c5524f8fb21dca926c4d907d9492e0168362a493165434b85470c19491e11d81c6a48b15942288364a487055c7f8449982da17aa24bc49709ae1262920c0710c6548fe21c8494a47b114c1b2523b855248aa91cc02b004e3b4a91bc58708f20dca91ac7d90e7148ce0308084857f166c0328380857b0af417382bea457062c9155231890e0e02917c00b000e04e2916c007027548ae2bf805903910dee1a9837a853301ac1bf429585320b7c14a52298d7a0ce43759227a1da05e28a3c071228d1fae242837a8ce314cc33887eb10362032912d22316ee0c3c5585223860a0bfc1808abc8283134c26683430df504f60a0801302794676342919ca443064402181b6a43f0cac38545eb81da04522f3c5eb0a6e179a90ec8250ef7200c3bd521b8afa169290cc2010485485e1a082b6a42b03b409d50fd84861af487e52138f221fda0cfc1890062087c0cf521181da046a907c1110525483681f90410c1e40f20f4c1930b3a07a2905c33d22b9482641a878f85b61e6c3c75207887618e2902c81b1009480e0ca82050045480615081c8a3ff08dc30351fd802a154a8fdc05d06e5191e2b381a30c8e47e63b288078ff6201a8fbc26705f547d617182f5045947ce0c985990aa547c60278051203547be3058732a3db01dc3b0c761101f206c39a4787901e1e1a8f5c60b0fe147a603b87a910321cca8f3c3a70722319a8f2c203049943e613e8d268f87205c3e1481f8d7643e231ac5530d8e18d42744727903e1c9c8f1c7dd0a19478618286cea3bf20643d451dd89aa139c1f751db854229628ecc189033d1b3e35d86cea3af093430351d58d760c2c36746318d8e18c28e9c55b073a0d8a8e8c7410ec518c631884e8a39f156c1d085a4a39b199437051cb81da045a385c70b0a19472627983eea38f1b1428186950df54716198812702f1470e19a80cb02f5464e1949192a3830c3c2e886d2a37f143c385c34b0fc61f943cb46e38d8a0cfc280870b0df6165418c84ef0dc616ec08f51b78a0246da8dec4ab0a1146ee36184f50cae1b928dcc5cb21f146de362870b236b0cfc37e51b388fe1ca43ab51b189f21b8a8d7c4190bea42b208fc6c30dc21b8c31785710aa5046608c800b023d1c76002871d0e3546b62e083d4a34b01bc8d251ab8d8a19ec37d84d70c7146a628786ed234f43ac3ed4745902e1d128d2c353091e166c1c151a3868a1bfa8d0c56f03da16c28cfc55d033d45fe1a9917ea33b0d0c37c519b890a0e028bdc00122f5466613782faa32f197c359519584ce0ae28c9c3050695464600c813aa287056c8a1518f81da04fa37fc6c50dfd1e263fd878886fb0d4c1be518d887213a2404c20304591c863908808a31733ac67484e8a31346143f951878fb21e928c2c81b0ec10df624383a906f9460e1d591818b2245da8bfc48707520e028bec0ef05f51da6022828d02351c963928768811b057c046517b8ab6169489a8364a28713a417281728ea7450c3a9517986a60df28bbc35306fd45d62cb916b8b3e093a319c35322d50a1e14385750c66199a8b0d1610ea545ce2f68252880f101c8b8c72b0eb11cc639887528d9b1aec366516f8b76180a8b6c7b9103945ae2cf837ea2d316740f35167832607a28b2c0f30271458e0768138a2c320b43ed515f821e0424011515d8406094a8adc4f308bd45661a98382a2af4514287515586a6167c1c151538326167c0f451518e0e1c243808bfca29f1e843a0c80f0e811ee641687b8a29b13b41f7514b8d861b8a8a4c81b0f3d451e2cf81e68f8f20b43e347bd8e921f72395c72b0f791de641087788e631cc43ed850ea28b43dc3ee5143905a2072394c7290f9145063d287d90ecd44fe27c83f2a27b0c5488b513b8b5e0f1a37cc6c50df144e6000855b226f0d8c2d291358f3e206c3f951338b76178a898c82b0c4d44be2ca8602a25b080c127512b840617740d4822ea25315042a38602a24f14d429b8602a24b1cb44135123811e44862e39116905720ac41687fc90031cac4005109861a442288fd0eb1039447635e85f50dd1446e16082ef04ad44660ca819705f5445e1018232a1bf1af42fa90dea22b1b0c19185df0dc91b4635d86d0a2271e543a4c8210e9144460d2910f863608b2886c35506ae13a2885c0f90c761182884c5cd0da5441e1339102a20b0c1418189faa207080c18d82faa20343dc3ca50ff885a13a23f4c6bb061e173487c47998ebe182e40c876a8c13182429f860a8e5f1cbc3cc47198e321fa429950fd8dda20c43c0c8030f011df6416877ca1f710e423050f98c4e1b4c3ff90f79042207a878c6bd21e143d63c990f3905a1d4a878c5f506721bb4877c17b21db20cc3adc7e50eb543ae416882aa1d3023c11950e785be0ae2872c82b0e62207436950e3863a0a42870c31b045d437e19686ed21bb0d2c3a7c82b105a1e4a396c72d0e9d436e20c850ea1b30c0c0b350d7865605e286ac3cf07d9) (q (ReplayFast.packedGroup 6 0x6440df41bd832206f20dcc191037106ee0c881ba83c3064c0f045c58d921712370c6c30dc11b7e36186de8dbb1b0c36e438186a60e02139c19704e511161ab8444836f06440db46e58d861b92314c3110da11236036916888b7166c7f9444f8686471a1c1c07122a50dfe27c9114846b0bbc17482b88117022c7f1844f00ae3c3a0f3c4390921022e3fb823500c20dfc95281e7234a3fec2bd859f06a60e0c234855b070a16943f987f1103620643cf880b011619dc14d8083228d022e11a837f0b3e0d4c3fb80610706123424591a51ff64a941d88ff102aa3d340768193007a008c0f3855b070a35ac6b786290c563fe422d84e907a6022c2a98ed30ae200cc7fa44998516126222dc16f08b6472a7e8c62b0c890dfe1bf8fd103ce1fdc2ad83850afe08d48d28ffb258e015494c437f86a61fdc11a806106fe165c7eb8ff69e1f4b347874fd79fae079a883c3a125913e2e32b8714839315fc0c591eb039108d63fb8f8b2556018c11a80d91e1e014c319844e846b3e2c0a78ff10fee0ec4883805b1fc508c611882e104694b0e1d092c2a583166c8bb52ab9f163f4402c910725563fc2952c59f0fee4a8e0329176a48700dc96151078fee113c0f391071fee3f5e30b8fd6a20f0ec47fec0651adb165c8bb47a987620d4c24282be8ed716ec2f0444f889e3fc495287f70f52079c6b68f8b00c23f8c2be844f1fe20e54076876b10321fc48e74d6d889e4a8a402c341220d113e0f38fe30716079c3d492cf093a3f8c2be8d6d24864b1c90d8f4d028e113a3d4c1e71fc60e2c7e888051e9a1ea47f8814f25a23e2a3d4d2c11ff61ea47fe526f84ea046a3d4cfe31e9a4b3c0f3921b0fe220643d492371f1615f41b984690fee018c076813f05560a6c405803d0d4e3fe4315867324de49f426191cb21c6046a937c1e71fc615f47a692cf24361fc440c87a906e611a43fb80631f1603b409f81cd0dce3f8c3fb80d91e1e100c3048ff6900b3f440a381551f163fc440282b5091204f2402cffb1ffa05547f881e71fc61a9c7fc8281257e18ac3f9881b100a4a6a3bac7910ee91dae0c5876b0f5207249378372a5a711a409f52d19fe23f8c07692d10f5a1f643fa81e70afa473a968c7f700c6079c1ca857d06e6495c2348ffb056a04fa921d2cf0fee079c2be85a50fe220643b592511f1601840769242a59f156c0f352cd81b21fda965c50323454b2601b91cf226a4b0a227c0370fe61fc440d88190f3e1ea41b1836506e6113c3e4c3cb09961f2423f52c7a40247ae8f585a4a2d3064c15a9168a58b0f1c8bb47eb8b361faa961c55b24794ae631884e901ea11123fbc7f71fad4a560c581c8a4a3062c2bf9294a48f05ac08a4e8988de0dca3fbce8902ae1fda40bc18b248d1fde3fb8ff11d1249443fb83531d12052c7c5806f0706079c2cb86171fed1f263e488170fa1492e2ad924aa51315fc92e5251890e494291cc06b22b11fde74481511fe23a247f1814b1f1601440f383991e9a4a2492c923900ee1cec3c887f7257e3fe43538ffca51301440f3839925124ae490d52c18d423ff295fc55924354af62dd86f10c054aee2de84e8a57300b495bc7f50e731f6439c8076a56b01c48aa52b3a26a486a958c5bb255f1b542f05213a4261cea956c7750a661e443f7523180de48c2932c59124c30d4c9564ff386a601bc247838083cf49847f9859103ce0e141a9926500ca0dfa956c38506fd49969328e888e37013c2c4871aa557053c7c552619fc649840f383891fe14aa60f78084a4c349847f9529b8aca1154322528b8032034293ec03d0109490e02e928a8f1720b43c582da83cf3fcc0f3924300d63c3c0328e8900de3e2c0388fd10092005c93e8fd7075e164492f87390fb21dcc92e85890fd63fea939c5ad0aa5490e0f392431fe549760c5925ca487490c0308f8b2546018c03083bb00f23f447c5829f2535490e7448fe32486494403692731fa14a9e2b59278a53f151c303528388aa293293fc29f24c5079e9328e891fe6079c92ac3530b220ecc1bf51478326451a38dd2010c5619dc941877488cf1a2c15e41e7a4ca3a247f98fe3253e49542d785a707763fc40f38fd101be1c6c769446388c6133c233471b81b23f5c38d8f0e83cf064c0f382b51ff6037c769803301b23c3c02b925724fe1eaa92acfe324c24a9c7e892611fe24954949c05d25254a9e7f881ef010a00f4952c1551e994a7e7c5929f07764a8e0a78ff0a5430c54116529f9fc63e2c02d814f028e3fc47a686a3007a3fec04281ef251a3f42945d26324020a6c9458ffaa53b14dc30347af89be1364248471b8b1601740c58239010e071c3b6877510361e4438d87af06e611a490a813b1e9a03a40178004a5373f4406c8fd71e1e08e452c8a37242e0d04177824ca5330364787529785c2093294ac29f03914a2622c9288a527495c9279201831648027fac36307ca3fd2918c59106a60ebc9185291890e4852947c5430a8a008a946c2a9246e498c927d24f0f594a2e244813ea3370d4c2c783af23354a262b28ff8a50f180c942c67b0aa50ac60289256855b0ab415882faa5071e4440a47a58326079a390c7210f494a0640c880aa4ff206c3cf92451ff21a947fe527d829a3fc293dc18b009e48062c49200a4f316ec2f25277805a0d9293ac5bb0c0d49ce028802d0d46) (ReplayFast.packedGroup 6 0x476297bc03704fa068297ac3bb007e07c491952f380b20a7c94a4f17890e4a323e7c7c30f9d3c4e82f8f17218a039478952f18aea06f28c4c039071606848c4921aa5d3099c1a082baa5a3133424a52ab8a6a45da937c03f0109495618d91169e2f3bf478b519f816e0fc27fac06301093fb62c685b09f9f15bc0dd4f179e2e421c1fd80d91e713e2601c8569247a09f47a5c7a70e4a068278bc0e5214d3c4e31090a69e23164c2b78f0d8f4a07940de880503753c2617482329dfb019492a4ef780ca4602744c2bd053e297a1fac03906ca0684223926e87e30fc426883f49ad300dc9744d678ab64acc8b7480d8b32459a36dc24b1fe919d602d8e888437192c2a9416d82da086c77e8675029e3c4233ac16d1e2e0eec36d421b82da3c2478b808b0cea3c440aa821b1ded1e8e31592450cee1f4c3d146dba33e022a33ac3bb233d0fde3ed850c82db022c1fd816c8437018c90a416d9e123c4c0f7806301be164c3d2829b03ca3c5c1d985a3070a022c7868d671da2021c1f0803307ee3f3c1238fd5229e3fa42dd86030dce1a147f6816d1f124aac0a48675101a452439f8361013e0274224821b25a2059a0b6c56b03de018c06f8ed11ad235942c981e50f4a0d0415582fb0db605b401e85eb100a0c7c2f146db80660f847a5845306c21e847f787410db6027c10885e2a59f0cec1a852cd8a1a1c5c3ee4f13a59e3c4a8bfc6210c2a3f7a7ffc267051d3fc62ce81e49e27022c7898ff09fd7082c2a94fcfa2aa3faa78ac53f0bc13c4e784806322a93c367868fe707763f92786c3b107663ffa784cfcf01163c5c7858f091e220eec8bf4f099f9e3c240458f17259a3c3478583850c423c5478952cd9e160ecc8bf4fcf81160fec7e750058cbe11727e9c1230e393f3e78b808b200a3f347e783b30c423f4a8a7c561010e00cc10e809f229e0d8a802c08b1e2e01ec8028ff107763f9402a818b070a037c966814f1f114b3676883e10066021c90a8f4b08a60d843ce92cd000940161d9806525e2188480252f180ca3f6c30a92d71fbd4bbe2838186a5db117408d52eb87be474a974c45306c14b9e1a182faa5cb44a434b52e389de1b72970c74921b14b660309214a5af165c8ac525180b24942968c7c10e8d4b36074813aa38313ac22f500587fa45642cb9004a2a7156c0e44f178116454c78b806323823bf49668085007a4b42966c1ef233d470678b80631042454c04591c103de021401e92d707f63d2c0a491a51fc947060458f1700c620848e052c98ab216928b7c03322dd3c5e966915325b24b249448f0d1e12162c77e80590fca1dcc3d6837308de3c5a964c08b07f64b2296fc56506c94b268a992d925123e247f786ab25914b6604592d9233d4b7694a924f06e54b6e0958372a5b34b348a9808b251a07d496a92d787f63e2296ac12914f14b460a38ef6a36f46dc04552cf87f6022a966c41701154b260a78fe4a58f14ac1b15253806615f48b7925306e54ae622f84df07dd4aae23784711fd94a960f785b0a533097c86f4feb87fa0fec7f5528d80ca45e2944c065103549fe1e8808ca4c735946b484e8a2370d0488d4f8f853e0a847c752438e3e1dca78bcf110d563c5a903c3e106c5454e8a9800b23d7018409d51cd8ad616c28e3c0fb0e3947061fd8ff0a37329ec20f8a74a36f0e1c1ce8fe6a36b015494451ad8afe071a8d0c6210c3240128a9c061011645e48d091530d5646b28d8d24f1e9946b68d283fb1e2d439e8738350a34b1aac7f75153811646840309179010a07bc8d2915307f63c447848f15a5263c5434f8f16a2a745e48a951a58116454c1c783fb1e21454e90a9152a34301848bc8ff107f6467e785917f8c423c4a8b7c3e123a545a68e591970bd5454e7f281551e9544561638b66a21316b435186a90c72154a872c34105713fee05080229ff343dc3ea4ff78b1a45ba7fac59903c93fce1cd83871fc93fc67ea86211fcd20b614d813c9043167c1c0481b8b220e0240cc6bb21c9204688692b88c8f062432348038d7646e23fdc57f258d1fe602592888e370a8438d47ef809e49723f6c05d25191f9602e927e8fc706248cf47d98d7647023ebc6c323991b8e37191b6833b06240ce41a38312068a0cdc189033506860c481a08397062c0e541c38316070a0e3c18b038d07160c581c48ddf1af437746eb8d7a1baa374c6bd0dd11f5635d91088da71aec36946ed8d7a1bb23cdc3a124851d763cd875c8ea31e6c3a8478d8fca1e323dac7e50fc51e463f287b48e471e44391473b8f221cea38fc7d90e3d1eb63ec87ac8e871f643a145b9900616e23d9c8030f651c5e410871685b7208416d47b190421ec23e0c82d0f811f4e3fd88108e7f206c39f4005903200122dcc7f90b7114ce3f785328fa31fb429944cb8fae132a3e7c7d109951f363e984ca8f831f34265478d8faa132a38bc7cf099510de3e0843685b71e3416d40058e2e001238fc71f00091c8e39180049fc7151c2f14fd78b2e0dea7a6c05d24c50afe1a982be85630e5c158429986a60a62787c6c7240d067e2b1819e9da70d548d64d6f8d8646c26b5c6c523690df6037837c901701bc8bf479f8b26468207bc15d01ed18e63638638841f065410746f78d8a1bda37dc6c50df51bf636286fc83cb064c0f241e38326078a1eac35507a905ce0ad8172837f))) (q (ReplayFast.packedGroup 6 0x4e0e19686eaa7030c2c31f86d0a6cf13bc19185010e060d0c8a586fb0dfa17549b35377815e4dda9bfc203068a094a9bec33926bd4dee1339379834a0a3a9bbc0a300454dd60d281f2a6e7099c14953718cae4daa9b7c66902420af29b6d1010da544c62fa9130a6d70c8c386936989de1b82415c82b0c454d9e2ca811ea6cb43ac376536383b24d86067824c8f8b1d443e2535f8bea1bb29aec0cb02f94d6e11693598ae606f29abc31126ab171c3695353834a0a429a8c43909254d3e31d8292a69b0f2c204534b80d2008a803c539200d4d2605b8232a68f01bc8b15131a2621bb29a2d17108114b962ca92e4a66f17343ea9335a43a0882995c0ff02cd4ca6177822ea62f10e422e530185d208ba97ec66f0dd54a262c981e2a18b1ecc3a650bb8b364a8a3c8c791104d421e1ea84e8a0bf08b4815c2070bc1401e2a385e09f8f048433482ba9ef707341264f138ade06e2788c06f22f13bce2b492f89d8b15bc721c03f03751f361d99288890700e498f91412489092699b905f09061cd48c29149262e3dec07687cd2176092499493011e263b149458ef300820fd23e6d2fd0491120e85d93291c8509268038f110492120c79c9087218a1f340f6902b0b164ca49808f131d8a0e3499a8fc70e654ca6789802d1d894c560788022a60f162c0e344838906417a721d3012669120e7898ec526020e1401684831c86401a981d1e906e54a2e8f692f88907120c8438f131d8a00b486287cd070a4c0412481ed266a40ac399858b1f8f182c8ef92f3038e4a541b98fc7046e0a6c234928aa60343147898ec5009a01447e39307210d43167898ec5218a014498050c5a18a4c062419086a18b3c4c762802d1e263b1486283990afa4cd4399860b23be4c041b9528b80ce4a2c0a1530188d23c4c762930126063f1c0a892151ef54c06124806900ce40ac7e3812b82563d3296ec02b23da4cf2241c24900d6120c78847cda0be42ec7898ec51e22092436d902b009e1f34803802b1c8701dc39a918525ba390a97ec55d218a159c99552dd81aa0922869c5010df542ee1248f11070a3ce497e90869e7301ac6b647cd9e223c4c7628f390f9a0e146b69087073243142c6856f0b611f3679c8f110f9a421c241c59722b24d1424147cd9e263b143e69314a14f115496f47cd9e223ce412486db20564cdc076858b1e263b14027813b22c611a414d92dc8e731ce43b943cd809e062c016871d079a102439587cc9e73092403393368db701a436d4249a14e3c4c7628f39009600b403b87352292434c124902b266e42ec295858b0afe0d941b19087218a111c03792591de60f8498050bba14e3c4c7628f39009600b403b87330c16092485d902aa39f15fc8e750bba4ba417a853d3290e66182c39a8f131d8a0e9486283a321760e3484392311f8e0e7c853802d049240ac0c58f390096038c82f8ef304724d0e04381c3267704b438e53299e263b141d290c5005a3ce40259328a64f1e2c3bb8222a587432c909d2130b494a7e2a0929ea1a73c4c98a8ec4805300a41d1923ca19f09f40cd4e41890e4562124cf131d8a4c9c7898ec520be3904803802b0492431479c804b26521cd48c2931f219e055c0a890bb1ef6116492c8e438ad24be477943f58ad20fd2720cf131d8a09248628e431c8207b499b933b26091da60f681bc8de7079440287a48daf011414481b7064217aa28ac0450aea0a340de42499e263b1482f8f391e2216640258e431c824d0c843807124c200b403b8735229246149a3915922ee0ea485d92c3248a3dec86790d30ed203b407880ef092a1bcc28a86090492091c17d86d7069e1c523b4c55b1e263b140168365088e1da4803933d07ea010477953479e263c442cc9343210e01c42d1915922ee0f1c9a2c487266d4d0e7898ec507323ce40259341805a4cfe2ad8077246a1fd490d533d8aba4be299dc04526294cde9818fc6a197009c02580769e233c4486293372195120e85d8f1302ae3b12240c483090213a299cc3d706c54cde30b905ea66b3c4c03b8ec49e9701040b592590bd6111c13a8f4b06c94cb62ad93329e23432c7889087265a0fe406e90a6a6670d941b1842f26130f9c3d987cc9e233c4c7628f11009a4c1c7e34f11a6124cb498590a71e263b14999802d1e214cce789839f1d893c4682f90cb265a4c2c853806b1e263b1403b87350e664524305881720563c449998ef29e233c440229207200d3c467218e41240e401c0f68f10902f161440b533381aa4cb69968f38a66311a48ac532d9e263b140168f131d8a417c865804b26521cd439991850c164cbc8158403210e4cb43cf90d3200e1a9498f90cea65f16143f7531f84fe4c7a996cf131d8a012c994873522920e141d790bb248a4cae86786a521a54ca67898ec500ee055c0a590bb1f8e48c41c69086a64f052c7e3532580de4602991c3d7264315a41b1530b8b224c2a988c585004e4c4298fc5670341481e2b492068b8b0f3c2e2531d84ce0aea98dc36526331e9c39d8076a62f3c4c0a88ec4a62b05447bd531380d64602984d3091ef54c4611f930f80ee4c368f781c6a6170eac14c53099e263b140a281531f8e48c485d53079e263b14918815721754c160368f10a6073c4c0a58ec4a603460c85352ff8b3e079297ecf13071a3b1297dc0050e7a027a97cc031042e) (q (ReplayFast.packedGroup 6 0x5044a10804503560fcc57883e502b626a455a80ff0b5e1aa456f83a31a252bc626a84e707e60b8c0ad84e30dca11941f28ab513522bc457594238c7e0414692542180ea07caa0ad31906c5504617182f50466139c26a83f3043a5042a09c21d05c60bd411984e709aa504c55181ed282a506e0af941984960342a0ac21d012e00946668087282a012c012941900ed505639a873f07ca027a8a7c3e5229d4fee06c8252850711541418ab695470bd404b82e304662a8c30984e709aa32dc63d821d07e65052551c2f505d62a8c1298097004a4feca0d85630c3a184c30f8e2b196e393c701930b1bc6014494583970d563862a0fc1511a1150760ab8d12a837184c6be541982ae052c6b88d3124620e346b2541781ba3132551c09705c60bd411993fb0c262a8aa0ac3e500fa2892551d3ed154635f2a09c3f328230f945124aa38ac632dc0cf87630ece1d048c38aa2a80703448c54aa3996e0094273815b09aa0fcc1f28aa313520d8c1b3940318f600f40808d20a807139c26e84d509c60e341cf83a5013e378c7018e2b018a4c2c8c553fb812e0b8c17a823309ce056c26a804507e6184c65b8d2107ca08744d48a2503561eee07f8ab48e77164c0f243dd890a0aea04bc2e305ea08cc0ae815f07ba025c0c884090e76008c3dd93fb043a184c65b53fb89aa139c1f982f502b60bac6598e3b27f6093c6cd823b11b6026442253fb83da4fce30b8e268f770b8c17a8233012e135427383f30e760f74175925b0f7632cc71d83e11bfa4fcc9f793f981ba094a9f9c23d01ba33923ddc2e305ea08cc26a84e702be057404b83f30322008c39d819907ba0bac9f9824f0f75025e1ee82e305ea08cc0ae82eb02be4fe4a0993ed24b65044129824f0326008ca0193ed02b621046598d79012e4feaa08d3ed02ba057c9f794110f7638ec6bc823b0062366c0c993fb00451eee9f7815f01a205740af940b03261eec0115411a7de057c65b823d01a2322a9f6d41127da32caa09c4e709aa0fcaa08c217043a35e2a05d40b047a08e46cf540b89ce137426a84e3199e08ec8c5540582be03429fcc2e305ea08cc27384d51b7e4fe464f43dd85c60bd411984e709aa0f746df8c9f0e764fe61f98d61043e0f9492d473b993e36fc17182f50466139c0ae84d502be0644204802307e60d4c1f28561006636bc9fb894b06c6020c3d38c610e764fe29fbc38b071a36ec0f88c60881305740af940487bb0f7417182f504664fdc0ae815f0812086410e8c970322008ca05940f8c3e329aa05c21d06a6328c64d940b00ba162c06d8c49005a50361c69406a81715242a1940985ea0bac8eb540782be034411b930ea80b06ec0c8853b0045102617182f504664fdc1ee84d509ce0fcc204925b2807037444f525b82ba057c45788b10045227e1ef83e5194d102617a815d05d6057c12693ef0f76008c20488ae8f7722c4204c0cb07ca322a1eec2e305ea08cc9fb815d02be0f7401182e305ea08cc6cd81911af232cc10b88690a8a139c26a8ef307e61d7c457860b07c237f42048ddf22ee460c04181f68813057c2c5805d08110f7617182f504664fdc6cd8cb30bda057c1a98ddf0066162c02e83dd1af2085c2b491d90f761d7a1eecd9b06a6377c02e858b006614ec0af81bb07ba389c0f88c77071a01dc39987bb8c16102692e81c724b633921eecd9b06a6377c02e858b0066311c17a815b05d60e2c2ad93fd2806461c3d6836506c645bc1b983dd085e1c5c3dd8409018608e412688450132227aa01c773236a188467280db1bf94ff62d181faa7ef05740af819300460d4c29d93f71966377c01993fd1af206ec0f581ed18ee389c1d2940180a24cfa9ffd21300ed4ff6019821727f74fec7138569042e00cc1a98ddf10d607bc63b93f5871a4fd29fdc3531bbe0e2c3f188ab10d61d9c041923518ee4fe60288076a7ef135427383f327e6086445883e527e2135427383f3043222c41f282e30b96330446086a50dc94fd6028928aa7e714ec9f9821d07ca22c29f9cc97037607b49f8c61d195d4fbe0ae815f113e227401153ed8432325a9f5c12902ed1f5e27a831f0fad4fa604c8168a7cf104404c8169218a4e429f2c57108b94f8e36485c109d14f860ca81930499044e08993df8cbe118a9eec28d277d4f6e1048252a7b30d541f646638ca6198c2a953d7878e0efc2c89158a7ab458428840bb817605ca26cc4df09b212529e9c17b27a3458428653cf9d5a0e3483453cd89ee1c3432b93c8a79716f41ea53c9864a1b829e3c42f0946115a9e2c25b0bee416a9c9c4fd27254f0e0e681f2a6c30b8416e81cf26c14f06035849aa77f15d40df53bd868a095634185030df5094612a82e904a14eee21787c0a773073415e53b7868207349dac235049d44c62e6825f22614ece2b781bea763104c89853af8a021c1c9d6c3450df91d3e3a786eaa7570cf412741e38b3a078a9d4c44101ed4e9e18c914aa74b133c24a42438402032c1215389a712208a9d1c5f727430ce4376539f8ae606ea9a7c0f9269d4c9e1009326a2e7030c8b9539d8f161ddc110539b8f06090a0dcc57303714e6634286fa8f071d6c3c153978aea15cc37253958402096c1115393864a452a9c8c3cb07cd4e3e386938d8cb21b829c5c57124f144c61969130a7131f0c22b53878cd20af29c2c1d9242d) (ReplayFast.packedGroup 6 0xd8aa19c0971b7602041d09433093a05740af802306a650d4a1bc0e5077950d604b8dbb01020e8464f84e709aa03946d983ef07c2252aa19c03f007a35847c48d04a85b056c41d53f786a60f0a43fc57b0b49020604b8dbb010221fc1d28c60998314fc2f2487f873a03946d9414382ba121c09d4081812e36ec43f855b004a327c273815b09aa050c01f803d01ca35846828db307de45bc1f087a70e4a068407f8993010227ca0a1c0971b7621fc0128db7193e31840a18cc100ed44e60d8822c998348d43fa87352292156c8b78db30b4a15e42be8dc3115a36ba0a1c15d00a2013c0268daf1b0e34dc2cf880b090e050c15a8db31b960f842bd913890ff057c0ae887f00460d4c6d78cc1012e36ec1c580e518c201442ad8c9f00664fdc223931aa7ef4fdc660542b82ba056c08b487f9982025c6dd8c9f05ea0b8c0c8822d10fe0e940728c6090ff06440c9815b01ca07dc43f8869107602642128884a7ef05740ad80e518c2054408b8d049983000c0af815d1982008c29e854b05c60bd40c88dc7845a50aa660cdb3012e36ec64f800309ce13541a9853b0a920fbc6d7916f073a15f48a487f30bc2373c36a92c91b8d025e64f800309ce057426a815f198250b401193f71b660fbc1f080970a9215ac26a84e3093a373c2f086d51b8e1174228895ca7ef057c0ae8cc1285a008c947800327ee36dc07293f0a7ef0d4c6d785490ad60bd417182eb09aa0bc41da85b10d521aac35186e11b96178c116879f27ee361c15c943185422452a16c0030ad60bd417184d50322152c116942d1b6e178c575c6a915d550be1f785e4a85b330400181931b0e06446b082e305ea08b42a5856b02ba056c17584d505e2178ca1686e10d36195c32c82b91b9604741508d0504fa23aaa16c49d0322358417184d505e2138c3528dc708ba0a44228827f11f150ae8ee85e4a8530a844755425870a16c2947c15d02be4a3aa0cc0dd281d505e1d187350e6645248ef92690562371c34d8dcaa82310942d8540f99a6100c6e152f78806334a71dc24f01a1025e04b8db699830094001856b05ea0b8c04b8db7198216ec71d8c61007e00f41168d611a0a17942b4845307ae0d9c3d3872525ed38ee04b8e3aa7e7114c54053f182ae3182660c0971982318471dc1571b6d330604b8db7000615ac26a84e3007a341422f845319820ee471d92a58b264a9271dcdc305ea0bac6c3824f01b6334c11f807d1475330604b8db7007a341422984e309aa117c64f8db323ba0f8403e8a80988316ec88485b095d71aac37041a38542291204bc6ab1b9d000e0018c9f1b7e025c0d1821f15d635820d1c003012e068c575c03f008a31842b1c1511a09068e26a84e707e6000c64f8dbf07ca158404b802505c60bd411981a318c235841f28561033e28943b381fd230e0d8c1c2838d230236ba0d1cd6102b626a4012803d1a0a03fc0ad81a30ece461c62083668007025c17182f50466139c26a800319660fcc2b18c77007e4fb4575807f1bbe330467280db1bfa0f841c38ade998303946ef83fb1bf92bae00180970ac631dc575807f1ad92bae0018e3b27e6000c04b856318ee00fc6bc8cb3004a49947798767230e481c551c0e51bf9158e0018097004a32cc2b18d79008a10c2456c3a91ad9158e7798767246a22b471385631bbe01441c68076915b3bcc3b39235074a432c03b861719ca013c71d94050496366a2b1cef30ece461c91a92652196481c672930b1bf910c60a88d1c8053054c70a4003812e0b8c17a82331546000c218856300fe138c26a803d08be139c1f98029043a0f945758cc11a2622b46b68d089983056c620c1011351158e17182f50466025c001802907ca000c551809705c60bd411980290862158c6b68c6518da08744564af1810e027a456c4e709aa0e241f98ade8ac70e1404b800305c60bd411980290f7603748a78c4c88630b8c17a8233012e2a8c001856308621eee30f8c688863000c17182f50466025c551856318821274014821d004a139c26a840d0ac20f941f988ad0a4603745778c4d0a16021c8a787db013e0e1439e87411ada1e8463283670f76001421883ff0f811eee02b94168ac700a426a84e707e600f401f821d07ca0a0c2b1861f1a19158e1f284d509ce0fcc17182f1076e35b456f8d0907163464354829715e10a0e0ad89a9007a00fc17182f1051e1eea014cc49007e00f49f6861d195e00a43528cc08053323c64b82e309aa0bc42718cbb052e1194141400380064fc400180291946460ca0740298006025c30e8caf00520e5c65586ab198100a6012861d195e014403b8735229246140148c970ac65042014c025008a323c2b08029214e32ac3548cbaa8234fb48ec8c96a81b01440af80d10496326c44fc58b280d000e5518097004a000c44f941100a2506430e8ce1280a092c6cb858b281950661c6914ea823504430e8ddaa823165c8bb8385229e037430e8ce0a7eb0e141d38f391bb5227e001861f0c3a37e2001caa3012e0094a08856328324fd403a802500060e140738f392849000e2b192f90ec61d0410e928b0006227c04f5419a822158c97c8767246a2a8c04b802502be460ca14928b219601440278cd72832362aa14c38d2849509e0a88d12a84b504ca10c6ab1bdd504e1d18dd6a823087404b82e305ea08cc27384d52826)))) (q (q (ReplayFast.packedGroup 6 0x321c36a819105c613542718c7f0dc2191c8f480450356314423291f188aa0a0458851e982ba057c01193ef04be1c3c468464785c60bc4789864708111e1e17182f103da3c4c20486590c8f0114149434998f615ac62c834907ae17942d98569042e0624365803305c60bc4779875f190e1b543c38c7f05221c6413f85830c8e31941ac83ab15651e1e36a8c7f0c561a7c64143498ad24be42b4821700661d8c3b38741230e2bc41b18c4d2616319470f838918d9047600185bb023a1e1c1a44e2f871a504a70fc2e309aa2baa703c02b004e325a456c6030e024e623c3c56b0bc6163417184dd05d6135430187010dc21a6c37d4349800604743f58081195e31cc01383491aea3bcc2b48767246a1e1c94590cb009e3384a0d8d968f0f0e141c68d6d1bb50d266398e07069215dc2cb859923e2365c03b8733280e1cda1a4c57324f21e1c1a4804b283633821a4c57324f20f5c2dd85e309ba0bac03b873522920d8c2b28e2f0daa1ff468c8d691c22180c1a486fa8ffb01149ee47879b2e10940278d6d00ee376c39980dd0b161cde30587ef19c1047600187eb05ea0b8c1169303023a32bc7038737004e1e1c2ca92bd1c6d1e1e7088573032216ec26e82eb05e2138c71987871bb60d4c2cb8d6d0aa6180c31c86fb0daa10942f0478780a247a415847378ae622b46ed80270e6e38cc2c3805102ba01dc39991df246e396ca1c8d468e6f22b46ed8051004e16ec1a4c2e309aa1a8434e8e2f0dc215942f083d72829047698187eb1c0e084408e83490d464cb21a4d183000616ec20680810b8e137417594110df61aac2c68cab1bae387c013805100ee1ccc39b91df0f0e48dc8ff85ed04c2188c3fe90f3069205e2a08c58d0c0504762c687eb000616ec70384dd05d61274996943309c612742c682e305ea08b40018573032216ec26a82f10d4a117431c85530c06003c352858d00060b8c17a822d0ae616ec380811d0bc14cb62c687eb000616ec17182f5045a15cc703815f02ba064426a84e30d3e1a6c22e86e10bc24cb4011811d823a4444a08411d82ba056c0de811d0b5e25344ac88f32846214a996c58d0322003c94353038fd6000c17182f5045a381c6399303230616349968c5d03da1e94a1a943d8d3e321aa1ac15d09ba0bac17884e328631244a10c13b05754cb6632930318da4a4c6419435190d4c0e2c68573032216ec17582f109c60ed435185b10f3e320c15c910928623172703c3851ada381c6328c73071231b4957c6ab190d381e1c683a31bb650846eb47eb8fd6381c1c28d6d074a45ae1c58c649ca70e941ce8c689c0f1fac1d2943e9ae30bd4175815f01a245ac14c47eb8102394c9578e072606009c6b887eb2802484a3f5cd710102394c703932d06a6103404082f509ba0bac0af83a90fd645dc37f859f049e0344a05852316862cfca13c6bd0bea0ce48d4532d8c2e3862909c6171bc535c67298e071ae24cb495780812606009c001943d284e22b490985770b32362c027940700ee335c399860b0ff1484e2ad85bb0c0e4af46f5857b2426009c865807719ae013c1258d8aa84f394c9578d71265a057c0ae81911bae0d4c0118045284d50f62dd857303221374175943d1bae0d4c2cb855322b2180c34686faa87b22b46f7532da55e394c7039303004e5002981c0030b8e32ac016943d196e22b49968ca30afa0144981532d805a1034456932d194535c6703840d01024abc72980030b8e185c6b88cab192e32dc01588ad194615f402880770e66477c72d932d80a2310c03b8735281a452464583ff265935c604086171c0e4abc72980271ae25004a2354418ab616926b8c08109ce137426a84e31ae222b46be92dd009603748c54d71a88a35c2703c0811c0e18846534e0781024abc0138e070c4250046e94e0789ce1354a2483ef000615cc95780270102394c1a9944b0b761784a2694410e6a4524a2186211c1a429c36a8e06a89f08dca02544d8c4237caa25c0810c42185c701544981024abc7299449288e512c99e8617288a1d9c91a86212882380aa25c0810c42022aa24c02702be15f402892dd01160fe41fd8d7d199a501c068824b1ab9511e2d184e709ba1354271926325ba185c027804b1bc6362c66b81fd0db5511696e8617009e012c70c8d932836337aa21c15d02be0644011804522de3432a20c027219601dc027804d028634cca0d8cc8a55f4abca1fcc7b287b185c040543b81ba31a2957c003190e394c6368c49010250b42dd815f115a31942be943519064abca1e80d1189a015ca1d543da876017402b8c5d04963132a1dc15d246e0dcc62a943988d204ea957c0330ab61eac3d69149230a1fd41b1933d257e0f5c62c8c7f0ae64abaa1ac595257950ce37d8602a85b18846344e538102394c00152b1a56216642ca8da6a563392c2ce8d9e9cb701441b94e5782ba056c02281169ca7156c0ae815b1ca6169488387f3229246140ab8c4918a200cc7798365248a31642238c7f008a0a3408e4e538aee15e42bd8e5302ae393a729c15718f5393e64192bd190d18be3178e471ca64af472b462f8ae218bc72592b11cb518be2b8862f0d32393c6d593f18b7647ca04bcdeb1bde1a646f3408181024fc404b8dbb0102327c17a82e3074250cc0c88193045a35846c381f5006215742bf942d0b4a21a43f980992292) (q (ReplayFast.packedGroup 6 0x1cd4295873f15e23384a0380d10496365a1a4c0810fd604742c08c730692057c0ae83530326008c0128caf1bf218cc6ba80450f47054468c4633873e18ca2c0c349023a000c17a82e30ad616042dd87a303da371a438c64b0c711e8e2b583530b7647cc27384d505e2138c8a3867f07de18e432585e08b0349942c045b382b6061a2c0c58123020ebc08e85b302ae37ca2d9c58123020ebc04081570c3238622c0d181069231ec64383af18da057c0ae83530326008c01285af0d3e1a948a39155190631fc14d84690b021e8a1a4c11d0b6631a462483490b22000c2b5835309ce057426a84e302be23442dd8cbb0322008c1f7804510e217941f08c51075e069c636845f27e532ee001834911a216ec08e856b09ce0bd417184d5045a50ba468c5b3023a31a404088c98c3231ea2d9c081023a0d242c880030ad60d4c27382f505c613542d98c9b009e23241f7802d00ee1cd439991490c16205c65b85bb10e217942f083af045a32ac0c892450aa6192c65d48cd80ee47bc40b48c98b6604741cf8ca68b670d2493285b290e3000c2b582f502ba0b8c0af85bb0bca16c411681a70322008a2d9c081023a0d242c880030ad60d4c27382f505c6135417884e307de16cc2dd85e50bc208b40c885530c9618e434f86e08b67009c1a9815d02be16cc0c88023008a21c402780770e6a1ccc8a4860b102e380c69083e11ad2499c70c48718b66057c0ae83530322008c0228d01028a054c69992311b2516ce01385b31b1e3574319cef32282481a2d9c027009e01dc39a8733230a182c40b8ef31af90d2608e87eb010232bc6398df91b2e013c01383e1073e01dc39a87332292182c1b1852b0fde071ca278ce0823b1fac040811d069232bc7158c73004e21c431985b31b2e013c40b876d0ee6461491a8077070a35c467088c9251e01147798d748b670d4c0ae815f0326167c01180451aea3bcc3b392350b66232693090ca8c6702043f5834918e621c408e88c91ae232bc6708e2b1a3223343198d96919b021c025802703164c4440b83a30eda384438e837d01d6351a464cd190752054c70848718fd60d246ed87eb0692047471584030b6703746704349823a020400182f505c60bac2b58349045a16cc6248c7b10e2234463288c903da093c20194051899232663d858300660bd417585b1076a100c6368c4d280a093c3d2829b119250f464148c98b620e1423687a318fe14540aa8c5090e331ec17a82eb0b2616442c7928f18ba093c022823b255e31446418c6509ba13542718c6d0922117c229846d169516ce17182f5069208b408e808105d6037412988cd0b660ed4464879f281628da2d9c08101ba0bd408e82eb04a600b427384dd09aa138c43885770b2616442c7940b265a47fc37f85b3148617d48c54871919a020406e82f5023a0bac129815f02ba0b8c1a4822d005a0644001856b02b6135427188d123fe0794a058871004606c4022845f265a013c4c48a3100ee28ec39981050c1634849978cc490e3502c438532d9b3e362c981c403199d47fe08e80dd119a020417a82eb04a6057c0ae82e3069208b40c881a703da008ca0591f18b5e235a468c19102ba057c1a983ab11a123360af815d05c60bd41a4822d0322000c2b58385119a38bc1a9859111a3008c0d385b0919b047404080dd05c60bd41a4822d00060e143cf940b05d6094c2b582f1119216c42c7928f0d560ae40d88351146a28c41618a3291930b8c17a8349045a047404080dd0f3e502c175825303220574178815f034e069401188c90d561a8c1a882b911a20b0c4664e4b849e5012323c56b05c613542d8853f0d521aac37085e08c7b328c655926924ae32ec34d8cbe8693047417a82eb27f2191ca02811d0102460c31e940b069118f60ae82e309ba0bac17884e30b26459c1a8869f0d5650c21a4c3490c7a1094213918323e2392c71781f3146d47c60ae815b09c6057c0c88e4b1c5e235c4dd8b3f146e008c0d58045161a456c07f8b3b095a344a725c2e305d61aac1a846478c7a056c21381868c7b000c2f384d505c618f4370815f02ba15ac2f285490a96008c0128349023a020417a82eb05e2138c8f88787008a191c0d5824f08ca392c34f870f01ba0ae4a0591ff26062cb41ac8b2ea607097c54e82c3153547fe550825f1655392e1c283b5075650147258735229247fc676cde71c8e100c67651ffa14e49a468951f185c60bc431e82910006057c0ae856b0bca15242a58023008e179c26a815b09c6387c22e81189c9701dc02881571bad18f600185e70daa057c0ae856b0bca15242a58023004a056c354869b0cb2195c31e87870232011a31ec349023a020406e863d1c96367c67485890b6518f66d5858519e616ce02587ef0ee648d48c18e2f00ed0d26040811d000615ac62483490bce178c2d9853f02be05742a58549004618f43528c86a3d3474404f463d98f60bd417591e90c7a3134129823d23e118f61eb930b18ca160c31e81ed0c8d18f663f856500660b8c1788c590522062410b827f25f22af43af87670e32461c31e8366a3e331fc17182f103ca07b462c8291042e09fc54d51e998fe159463d82f505c60bac26a82f109c63174127823b280a313402a91e9008a3144232829323e147a662e8c5925f21e6440b434998f60bd417583490f0e093c3c38c5d0476) (ReplayFast.packedGroup 6 0xd4c0ae815b107a22041de8633111212d409d888d025234fa319c4470202395c6864081850602042c089490122000c2dd84e709aa0fbc17a82e309c608b44358633144a00f403f8a2306b21794513857108c9252604883490326000c2c085bb09ce13541f782f502ba0b8c0af81eb045a01f4011853b0bc90a0e0488349032602040ae815f12920a0c0f781eb194e0d4c4f94ca78c4235d46ed83e10066085c2b491d9070e323e8a083628507020431080030692139c26a809103260fbc2c085990f4a22b436d808112920bd40ae82e302be0f846478353004600fc01e822d1aea346410b8282991f33841fd8dda915b16642dd84dd05d622b24a4c3490b02166400185bb09ce13541f784dd05d625243d28c8f195e22b62b588ad0bc1323e1a4858112921b6c6458091032605740af8c8f007e329a647c193073a322c0ae815f191e329e011835307f6328a647c03d191e325c17182f1051e09f403f8a48929302441a4808103de329a46cc617196d16062738091069213540c983ef0b020b8c17a81eb045a000c03e8e108b03252404085811c06185c6fc458181220d2417a82eb0b0200fc94788d88b0302040488349129232ec27384d503260fbc00182f505c608b470885810b3e01fc8bb458189ce13541f7858107c201fc56f8387073a376a708c15d02be008c6f3c53b0a92179265dc2111bce32ec4354de7807e10226e3ccaf042e35d265dcca7042e4682653c621195d2526048834905ea0bac0f7859311b34fec0f2486b994e085c04547eb8d160aea1a4c7eb06910d8627384dd09aa138c651821724c50d2617a886b0692020400182eb049a32ec1b0940b0ffa210c46c933d0ece461c8b748d999c208e46cb48439aba08e466647fd8b7649c21b0ccbb05d60bd412682e310d608b40ad8361113a210c04c91dd11b10d861a482eb05ea09343fe809109ce057426a815f07de0d844a4802299770bac17a824d0ffa0d2404880811946326c6458239197535a638086e099770d4c0ae815f12924a3c0119177010621ba4a4c4e709aa0fbc03f807d146e103c51c47fd86921fac4a487fc93e701f4011494985ea1fac27382e310d608b41a48091010213541c383ef07c227cc4a4821700fe2b7a4f9d25b042e25261fd8ccc91b70bd41758e4a90d70d2404880810006139c17a815d05d613540af8191007e0fbc947802306c21fac12687fd10d649d4a05486b87c2236a3fec3fb19151fae06c809086c30d4c048808119460f8406c83531b160bd4175824d19ae08e446d4349812205740af83491ba60d4c1b08191007e008a1b0cd8f194e024404082f505c60bac116808b042e03641268cdb0472286c03e93ee8693363c0488349194e02440408361000518ce0ae815f10d221ac01143618b1601740af80d119b649743b68403230a380c2dd86070b1a4a3c6fc803f267a022a1a4c2f505d6047606c824c81230bd4175815f023a1ff4319811d012231a41a48dd300a200b40408ca706c2022c1c687ea913f09fc50e47eb8ad24a2a1b0c081023a1fac1a48361012231a46e9802d0b261ff4701858300a207b43d2838d00ee1ccc8ef8e5b08d2227c2468d3f0cea1a8c6f9489f82ba0bac17894208ffb1ff400185bb01021fac08e834906c21634303809118d2374c028802d05ea0bac4a4824d113e363a4a4c0030b7602043f5811d06920d842c686070496039a3fec11d069202446e9838d18d1024620980908b0316046514091800602043f5811d06920d8427384d501221ff462c83ef119216340c8856b0b76180c2f082f109c6106464386d5257a1c0c31c89630aa51ff617182f5033208b4048808100061fac08e834906c21ff463288d187f231ea319ce3b01cd03f62b580fc81230e7c04840fd8b76387c2f140918692024407e8ca28b030fe465b40fd810200b430c8cb707f6503464540918102009c3198081023a1fac1a483610006139c17a82e309ba13542718091045a498c1fc8948812302440138081023a000c3f5834906c2139c26a83ef0b0223440f68d8b009e01dc39a87330e7e182c578881701f923460af815d0322056c5128993110e008c02281b11a1203fc525458180a2139c08e84d507de024401380810fd60d241b0800300ee0fe439a873f15e2160407ec1ed032205740af80fd254e069c01185af12951606273811d09aa0fbc1a48a75077e10642628a8481fb139c17a84dd05d61354271815f049e500a048c5810e66182c39a8081042e0844013811d00061fac1a4836111a203f41fc8091129335f43fed1dd254d02461fc91490422009c273815b09ba135427183ef254e0d8c295852f0aca391c1fd87fd23163484a038d9f03da024207ed149042e0844273815b09aa35941f792a706c6378c2978565102e379c6c587fd03da3424048c993012203f2468c081023a1fac1a488d106c116060408217042204743f5834906c21604468c051009e362c6b281ed08120114a0f4581804e01da1b0c4e702ba056c26a815f195e31cc6fc8ddb004e0e4c02883e10b02085c6ba819107de0f044f989491296024401180451a3203f439a807681fb452438e80fd06c116066578c731bf2376c1f0839309ce05740ad84d502be16046ba819107de0f044f98adf1296008c02281b11a3203fc5bd458187c201441c9802702be0fe403b928b1c56))) (q (ReplayFast.packedGroup 6 0xedc70a83ad1bbe15f48838d1c879b04b40018dfd026231dc1db8e15079a055468e43cd82ba056c14681148263064409680031bfa05740af81311bbe0d4c1d480231c2a01bc8aa41318afa156c096838519664b0c047812d00a215f401683850006311c6728077012236fc39a873300ce01a430591df1a96366c72d8617245611d409883cc9967000c6fe8cb323da035c67251ed825a0e140018c4723bb014401680770e6a1ccc1ff914923be4ccc72d51c782a634728b5c1571c2904b68b5812d00c631dc0168dbf00e2377c8e38049000e0bd4171815b02be01dc39a9149230a4774295857d06c6389c1eb879f1af208bc8ec80c127d947768b5812d00e2377c8e3806318ee00b402480770e66477c0368d4b000637f427384d50cea3854291842b1547038c1f9412d9b7e471c8b580491b362a8c63b802d025a377c2c591dd000637f409080dd00e504b66df8d9b154631dc01691c722d601240018dfd00d601bc6728d4b047201dc39980e3025a021c65951dd9a96019c67287390fdd471e5518c77071a377c297d16b00de14ba551c003154545ae0018dfd1c97038c048443182ba057c0c980710045000e8b58d79081a135427383ed1c9633940018cb302b6057c8e38c77073e012c8b782110182010421851c785ea0b8c0ad815f007608bc060516f8ad200e48f691d8a2d7000c659815d02be064402191c71b3647bc8b7802306a6377c02e858b22d6034c63b802d280d45ae0018cb302be010c0ae916f0322008c1a9916b1bbd45be8b7806f00ca47728f7d1ef073e31da8f7d1ff00ca47ba8ffc0031966010c0c8815d02be008c1a991ef870e377a8e3d1c700c601b48eecd4b029631da8e3c0031966010c0c8815d02be008c1a9916f9bbe392c8b5c3fb19c9392e00180d51965000e7258c7722d63394047800300ce14ba725d16b19ca023c725516b811e45ac63b83fb1bbe0194001516b81861034047807501cd45560a68d4a825b062c30581c3025a0012727c0cf0121392e02f800287270e4c9fa4409808a1022723c59b070138ee6d98e03102e363a708c3110da534666d983f91b5d32ee099866f1aa9323e6dd83991b5d321e0658a3698ff1eec1fe8c4987f6378a456c07125fd1eee27384dd09aa138c66d918b07f2335a2c0c523030d14be0a58d4a813b318404e8c4d0a5e03743dd8c768a5f1604048809d189a01ac0348c5d00ce318417a82eb115a31ec127823b287a14ba456c581012202744568c4c98834af408f48ad8b1a22b24f9c56b002a005c17884e30b1a3102456c5bb019e181a2c0c09d189a31846398621287514be62a8c5d18ca137417582f109c6320c160849b08f20aa4591409d98c2024404e8c6500e201bc17580c305ea093462e82390a5e315462e82eb05e20adc14f8a328a5f3184048809d18ca01c417580c305ea093403784dd09c614bc2c888ad18ee039c1d5861318f6321c304837b0de21602456c09d18ca14bc2c88c61012201c417580c305ea093445683ab24ea23264648c68915b14bc04e8c65012201bc2c884dd09c60dec643869f0b031aac24a452f81220274632807103f50276624803301223184624858118da02740368c55191e073c17a80c305d6094c653804903ba00540038017115a109429748ad8a4610ac1c283b5229e31cc63b855b0b7627cc3af879d267a22b462c84470ae650ac2f081bd18a2198c8538c7e93e7477c91b8e4e8a5f02446308c4906d202740368c55191e073c0248123010e001c27384d507ae0fcc68c89f315e21cf4002852f03120d8c65d8c5893e708444f94d198f3a1e8400287410312027c62c8211273d32ee3cf916b18e5329e06180e6991f030c073858118da024404e806d18aa3124630840318f61664647814718a1323e2918007285611642238c7f0066159445687a10e8249d463b821d12930f9457848ad86ca0d9c1c283d7085502762c08c6d06d2312404380c318c20244024800705ea056c1758c5d049a01cc0c5858b04720484073840d0a46100c63d8609115a04f414d81cb0eda45244a4836b013a3144a158459088e31fc01992de813b1cfc017871d01f6026c04e8211043a085c1eb8c7718b215cc93c494993822d4c28587df0e8a056401791c6915b056c291818709ba0bac244886b8e121bea2c0c0cb012222b462e806d18aa127426e84e306d2124c2c081d910d611bc6248c6105ea0b8c1198c77043a049c564486b85ea030c17582530122073c0368c4918c20124003894910d627ce10b939f18b121ae1c48c5508de127426e84e306d2124c571886b254e0f0a4a4c2f501860bac12985bb012207740e7806d18aa11bc6248049002a001c00b82e309aa0bc42718211045a15cc8f981bd10d617843318639257a1b82435c3d700660e24578873d0e82477c3d092c706e516062c0840318f516062cc8c4918c221ac2c048ad818602440e082eb05ea093463082390b16012492e877308061eb463d886b24ae320c30486f1190d21ae24e83691892318417a82e309ba138c1ca836b18e616343049275046631dc10e8aa70c671a0c2484581a4ea453c63b4349807215a46478ef28507149c37040918102039404840818122000c27384d506920fbc2c08599050602046fc81ef115a1e92040c0910692064c141815d02be168c4a48081007e008c1a98dd30716) (q (ReplayFast.packedGroup 6 0x31140c48718919b36bc028934088f70f5c1f591d31b650e4e2ad862106c60f2c9994361809e001c0129406813f07ec63b40298122027c034802906c2366c6c343618122027c034802908f6323c1c9806706c2024402480770e66182c8d685f90122019c39fc14b1a9d0e4e04880491b7632bc6cb8e2b004e2332014c09f01ba000c2dd8091013e019c034847b0726393c39f8ddb1b2e351c3f680291c651cfe23d809f07260244024873f105b1dcc91a925e8e7f11ec04f83931c9e000c2dd809100ce01a4014873f1b1634ec91d8dea8e7f024404f806700d2012439f802700ee1ccc8ef882d0c42363c69f87ed1c1520b669b92371b950e4e1c98df90732374a39fccaf1926326c65f83990fd90d860138a1a825f4b6c7a6409f88f604bc1b0809f1bb518be26e82eb05e2138c31c86d50df5027e66b8daf1946000c1d290cb0e66182c8da8d8b0e6a1cfc01380870ae6024400a8007002e0bc427192130b7616648f986070c06073c0de81bb0422027c1eb85e1188637ba1b0c003025e15cc23d809100920d841cc882d00da286c01380770e6a1ccc91a91490e7e477c3fa8c8b19a618bc30b8ce88c5f01b466485ed0c5d322e048806d000615cc00a8007002e0bc42718087080618bc6a785bb0b3247cc3038603039e06f40dd8211013e0f5c2f08d591887198c37886388c5f012491b81c10afa005c2ad836307ae4ac400192c90c5d286e0a58c92905b00b403a809100e615f41cc804900ee1ccc30591df06e611a450d882d199d1c7667785950e3a33ca50dc3990afa024402480770e66477c1b98469246a1fd4305873522920bac17a824d00ea01cc50d8d87105b20b47a64a1b8732000c26e82eb236a4cb42dd860900521bec95f8da30daa178446cc3d70fdf156c1b14361812201246dd8caf19c2009c1c680770e66182c1b08d4700da365c2c587ee86c333846578091025e11ec03a812106c201ca38ec5bb0de218121b0c003000e0e342018e2b0b3216ec0248573002a005c1b082110376073c3034361800616ec043802705c6135403b87350e661cfc8ef809f246e0f5c7198c410bc104be23d809100920bd41758e07191e01dc39a8733230a477c1b088d9049a076403681cf143636ec6ba8caf19c2351c0c4928b010e1c74295812f06e5286e04880491c0e01dc39991df0afa0dcc50d8ccd192e34c4043812f026621dc0024a1b8122012403b873323be15f41b987350312286c6698c9f1a6e021c097871c943715742be92dd0c42310c8ee8c8a86c3376c6d783610fc6359246cc091143601d40fb81d7009211ec6478dc71c2a37f46a592dd11b1385693a80029b8f02440248e0708f6323c03b8735230a36ec6ba8ef3195d323e1c683a51bb5286e8fa847b191e352c6e3838d06c2335c0658a1a9b8f11ec64784e709ba01d407391f502b613542718dc71c2a37f49314dc79312286c51b8429084a0c346e34e158122012470380770e6a46146a585f904b61f8c7154dfd999a100c6be4d4ba81e36ba647c47b1c0e47d40488049000616ec6a58c8f1b7601dc2ad873522920d8c30383d70a6a49e26a5c07508f6039c8fa85ed02b6352c4c48a1b061a0d8412f838d146a28dc0c284251b8f28fc9f38a389a9710348fa825d04b6288419a818514561374271850f0fb643cc87591c502f24e8450f8121025228bc5148695093511ee03a809100e211ec0fb82eb00d60bd41268049000633946a58d971aba361c6e38c9a9a9702440248d4b1b8638ac6be8cb71b8f0e9496e4d4b9c0e47d404880491bbe1dcc91a80771a9608fc50d8dfd074a371a6fec3a51b75377e2c28817038e36fe11f8cd288f70244038807503f611ea6cdcd970c2e367a6a5c3a519c1347603580e688f711ec6dd8c9f012201ac66980711b0e01241d293111a3a370a23dc091000e000c2b981bb037a0bac03582f500e20934037807502b613741788d1d281626240738d4b1b3629042ea847b06f2166c51e82c10dfe28cc65d8a429b3710340ad8989062235e451f84290a4e28dc1d28e369af3455c369447b881a0da400a801700060b8c26a82f109c6154c2f086530dc2149c31c842b147e19a4287837707521f6c51e845d0f8e28ec217849f08f5352e2ef8427148228fc18890db228a1b4a68ec2eb012201ac17a8071049a000c672c5bb1967165c3034c77808631da390c721253511d623a8df898ef15cc11481ba988f01ec040452f81a6024223ac3871bb504c617184d50bce17942b886e0825b05740af85490a96008a040c0e501be0202014c5950c0d000e09680031bfa04c463b83ad1bbe0ee471380291af215a41c292b3025a000c6fe813118ee0edc70a80291af215a401c838502ba056c1b2923d088e34741e6c03d022d04c60148d790ad204b41c280031bfa14bc6ef8131246a1fd48b583b52436389a098c52f1bbe01440148d790072311c0964029825a000c6fe8131007e011463b8d1d079a377c1d48028879b04c401f8c77025a0e140018dfd079a38541da8e270afa32cc39991df1cb611a409880451a3a00fc63b800702ba11d2659c12d026200fc63b8051004a311e1c2807688eb051409d8d4a879b04c401f8c77008a471a098c12d000637f40988e2707720ed48b58c76826304b40018dfd09aa138c0988c77076e0f3422e8e57000637f4096813118ee) (ReplayFast.packedGroup 6 0x380a39fc1ed18ed191e0958003005215ac2dd86470bc202dc2f146478052163400185bb02560144012856b00ea0bd40ad82eb02be191c39b80770e6a452430380d5049a1cfc060878707ae0fac99087688e7f000c09582110452038c03a873f0ed333341fd87f68e7f01448b74737802e47f2323c58d0b7615342a787f48c5f16ec17184d50c5d04ae048800300520094095863d00ce01a42c685bb00a201dc39991df0c16181c3018237260e34cc91b8da70de236aa31ec58d0b760bd417591d7012200542b5858d002e16ec2a982f109c618f431c864f0c961da48fa85e28c7b00542b5858d002e16ec943412f810e4cea095c12f00a201dc399860b0122027c014812b0c8e01b431e85830e7d18f602880770e66477c27384dd09aa138c1b9863d2316353c1fd846f1c060ed470c463d87f2100c66d8cc9076a11bc66f412b80a201dc39991df0c16024403480670c7a0dcc09583f9102e363c69983b508de364a095c05100ee1ccc8ef809100d218f41b980670c16367c0958d4e8c7b160c2c58d9e825f014403b87330c16024401480750006158c31e80e700d2019c71d83f923be182c0288d9f1a9e162c097463d800600a4048856300a201dc399860b013e0374323805100ee1ccc8ef879f1bfa1cd48c2914906d24c7c67686a91de618f2323c369265a502c9834563802a005c2b585bb0b1a154c30184dd05d60bc4271867b0df61a9431c409f800600a42b18dc30b1a16ec04f8daf071a137417587371b6e180c35186ab0df5158e2b1809f1a31158e04f8daf071a00a42b183b51b6e00b43238dae8ac7000c014809f1b5e0e342b183eb01221cdc6db89f32831158e04f8daf071a00a42b18db70e6f00b4323c051282e01da2b1c5230855027e2b1809f074636da04fc563070a027c0378d37004a00a42c8815d02b605146828117096e0dea2b1c09f00d60d4c01284311b0e013c01480030ac636dc1d789f31b8620b46ef4563813e01bc39b409f86a600942188029000605740af8091004604b4016809f0ac636dc3238737829a34da323cdb7032235842b480911f123d2c68245639b0e0bac178919b24620ebc6e582c11a6e0aa4489409f8ad60e7c1d18db31b6e0fac70f85e0804b001c04880410ac6001c0488041013e0094323941f02a2001c04880411a42100c6624647800e0d8606a8090804b00a40128593000e024400780030ad616ec1b091f2804b009404f8007012200340078003005215ac3fc80071b16367c46d9302804b027c00380290006070402786471c5e1cdc46d940b004a1ccc3058817038e162c6f14025804a01da421c4dd05d61c0c37e4737800e0244006800f0ad61fe2323c1c1013e001c048800d001e000c014856b00ea191c23d87370ff316ec2c6855306c30d842dd800d001e1fd617184d50c0618be620862e8e6f0704012800711b61eec02781c100ee1ccc3058817189238ea23dc0070122010c1f583b508f5191e0038091008601d41c2839307d611ee0f9864687270e341cf8dd286c3178405e85e2813f054401480070122010404f941c8263001c8c0409f800e499a014c09f074a027c014839f01c637e204fc1311b7600b41c98d9708f6376c04f858b009e01dc1b087370e65027e09883931b2e013c01480750006050c04f8d7488f704c41c98d97009e00a46dd802d0006056c0af847b000e01ac0a18ce100ee35d439a87330452452430580c124ba1f8e1eb92c688f70d4c098802902ba057c23d8d750ec30644021802288f700a41c981311b2e013c23d4393826200a43b08353072610c23b0c00302b6057c6ed87611aea08a402180c107d637e406a87a387f633823b0c05108f7050c1c9c0410f45050e2b4802d02b6057c03b916f0e6a08448a49339018104c6016847b072600a400182f502b60bac0af81310286001c024806b049a1d841f58ce501820844114807722de358442187e28ec336cc3fa8d8e828704c423d83930052000c0a187f91b1e013c3b047f985ea0bac67280d704991d862bf87608feb336c39c87f88ec3000c17a82eb19ca501c1264143826211ec1c98353005201d417a82eb049e050c6c38db31b86013c3b08041008634140fb81531b6e0ea46b88dbf146d1d8600183eb02ba056c0af802301820644108916f1ac1050e3b0940b0286012c03b87e38e66182c8d68d9a8ec3030c0a1c6170ec104c6014839306a610c402180410b3e01c42ad847b0006050c0a88d0519fa343430b83eb1a4216eca0d8cc5009621fc8b78d2904224af4098476189ce137426a84e32316035c701447b8c4211ea0a1c0070fea48d403b804d02a233dc0a1941c88f700a4016847b008601046b0855b1a0a0354669804b00ee1cd48a491850d7e0d9223dc029005a1d841c983530862233400187352292188423d476187260d4c218802d0052056c0af80c104221d843f18767246a233603b804f0096035466747618006057c0ad80c1045218846b0439380522334016862114361d8402880770e6a452446c805100ee1cd48a48003011e056c0af80c104520e4a3b0c00302b6057c6e983eb01ae030466b82110452012c6b280770ec21f8a621c04b01aa335a50dc0430082023c50d873500ee0144a0f4a1ba30a45242ad8365072634246b286bf820606821c9c55b00a215f403b873323be0dcc1c986bf0d82))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c9a94035806a433a630c03724791b0602a925c8b731b042dc4c5d861a4fa262cc33325f918f618f863c98a30c440b44c4d80724c82624c05d260d311e1d19268988b00dc8534c4380b648da620c4fd279128f60f88ec4904301c441049f3867243cc87589f294374df48d390da93e744740bc86690242125246dc3450c02074489648d9883e143a469c10f02e52346133920e919b207441490f321d61cbc0bd93a1047a464a464c3110e9243dc0b3934f0c5121b6080882d8622059a3fcc1cd242d1fde28083430df51fd609390d68ed310643b447e3995a32ac27447bba36605e23d1c2e905ba08ba3c3c12902f11da625385108ec31af428791a90fb617b4879920b018605ea38ec50d234e1baa323c3411ef5132e1e584ca8c7b196436f462f85de0b7c0d2822e8113093c12980892695160618d93290521158e18d81a526524d4a297c5df1add139e340928488f715c49f844318afa156c90d802d0fe61fc48a491df06ca128c72d4407880e05da1fad149230a0fd21d7c061231d0eae33a924f25e50e4e0ae815f0ec104c62dd812d8b2e180a06bc4bd0d69027e14f81c8813b195c370402980ce0342012c00305ea0bac01280d7013e31340968c6902620e4c6328591005209341fe927518f500a6014802501ae31b40968c6902620274001839318ca0e6c1a984310e7e010462c8f8918a10e4e06b8025025a31a404f83fb189904c606b8025025a31a4630862118e504b606b812c813f009404f80d781ae017c29740d781ae020403280e5005204be0978dd70736374a097c389070e37ca06bc02901020bd426e82eb09c6019403d806300c201e41268493146e4b5469b8d3304723322014c0d70052019404040fd816e178206bc0250052035c1d78c7318c20ea4a1640d7804a318404e800302b6057c0978c7301ae31640218229018203f41f588c881af009404e80d5004a000c014812f18e6035c6348c61013a313409880fd072504c69188c5500a6000c01c856906a6084405791d908621d7c62e860b24ba205c2c48c7b190627cc8cd412f804a027409780e31ca504be012809d0052000c0978c7301aa04c4626809d01c631a4630835305ea0574175815f08623174126823911aa008c4f9839387fa31ea097c025013a038c1c94029804a04bc04e80e3025e00940148393a85a3182097c12f0101050e1ce838b1ba504be0728029025e0e4c0a186211ba5050e01480e505d6018c17a805f049a1374273806100061354271814319b6333c664839107f21fb438e918a828704bc01482eb00c60bd402f824d0716050a1c9c2eb00c60bd402f824d1b5e36cc6698391028701e464340298052009463980e50052376c0128c731bf2050c040412f988e04ba0a1c05f0f4504be01483c1025b009406bc0e30139027e06a809c8053009401483bb255d00a6001856b004a00a42c985b103de4aba014c0030ad600a42c6856301fa16c40488229012f037c0f940298006009417a84dd05d60bc4271824f01ae025c00380490052017c030940b00f247342c786ff0572126c04f4029804a000c0ad815f013a31ec62e881700521db41f59185018208441148c59025700e42b491d8812f00940018091012e00ec23d8028812f000c048856b004a04b470f85e107d6025a06bcc611b5e370c06b88db25ed035e6d78dc300be4bda04fca43147a32ec51940978122037c014cc6511a231a2012c025012e38bc01280970726027c014409780ea025c048806b01ce00a40128097012201bc04f83a30296350a04fc2e305d61aac1a8815b0b01025e012838500524c9401280e3073e1da2012c09f004a000c01482f502ba0bac0af8097005a035c1a9843107564c2c1268ce528162354011804900de038c17582f5049a502c46982f100ee1cd4399860b0256377c64d8ccf1a6604bc15b8b1c8257139c26e84d509c632dc6cf918b2686353a06bc0030052009404b802d0256027c2b580d70122005c00a804900ee1cd439991490c16050c0348d8b102e378c2dd858d0c06154c303862f046e17843f181c68287137409584d509ce138c0018029004a025c06b8ca3013e00b4048804900ee1cd48c28ef324c61ccc30582f505d6335c31e80871bc6094c6ef823d1b1607b4036886d1fa634ea06bc00302b6057c1f580d70182335c114804b0286359204bc7870256000c0148647012e1cfc6b280251886050a04bc12b0f0e191c012800302b6057c6c5804f0f7608a4060802d07ae01dc39a87332292182c1b192010aca025a3ddc7870256362c027809f0c8e000c0148d65005601dc399860b102e378c2dd858d01aa50223c3c64701aa0d4c01284310f0e013c0258cce8f0f0bac1a9802508620bd4126809f02be05743dd8023032204b432380290b22181c3c347bb8c8e00a40018353004a10c404f82f502b60bac0af804900d609343dd940b0f0e08a406083d7005a01dc39a87332292182c1b187f50a561a940e38daa8feb00b41b1852b0aca071c6d147bb8b2249d23c3c7870c3220b471d478782b6057c6be802b22de01dc1088735018245249914647825602443238dd300de1da60a58d3e8c8f024403a8d1d012204ac04f80290006158c30c8de2825700b402880250006056c0af812b0c8e1da41f580d701820844114916f1bf91da6323812b06d203543dd8c7f0806) (q (ReplayFast.packedGroup 6 0x154a9f4c6570db94e562d681fa9b774e546dd93e8a867073488d5431839a191c12892dd85de4b72a17c05d24863122a16c5af03f550ae1a081cd28561d6c419911d274219a42f693b4a8570ce4995817901860484a10d4210c8d21ae1a1868510d5508e31d92689b5705dc09093b90ff21bc46d550e786761c2434290e6a8430bbc3fc53e786224f9a9dfc03f277d47b615c81c104811e3e3c791eca81f15cca07541f83b20932a0ec2ab0499506e13682faa833080c88b9417845e010ca09c56f03793c3e3268f0ea81f00fc0de540da1e643ac71982ef1c31502e1019123105e1d5470c54098ade08c2a03c6110da550162e383f0a807456c26f91c88cb7196c3268ceca7f315b43334d218b2634829fac309020a059a891c3110e9243dc8914e1986723862666c3311999448e62891230da54fce34085b0a7df0ccc9af53ed8e92059a9f3c74921ee059c1408628a7bb0cf41a853c9904e1cb463d539f8cb6154a92ec31124ba31429cdc233045e010c9785399995a1a849a9c35708b919260218041051d190e324852d0c854d3e196935ea6970c041104ced8bfe33b29a1c5990c054d062ae81a0a677001c08b5339863e4a6c3725337852601141485333a1da4712997c33902f14cb618f866509ea1b92995c33902f54ca627983f309be1192991d2fd007e0a3a990c38518991fae09087eaa2a7454c537531186ea0f12054c209015249fa983c5ed01860942982c4b50872456a981c5710bc506d608681b505294b7637892dca60306540c9824e8c4b2004312521da43a1b3a97fd3a1067243ba97ec28f255e06ea97bc5730bc54b7e133865d0c9e32da407c6c9101d4b7612382b8a5b710e425a84f308b948ae29f85e2854f43ac91586bd066243cc875817b054e030c3c581ff04a54b562799268854f0ccc88e82a702f134763638d1ca597094c12685990f4935a618f86591ad14636279918ca58f19643808c40817713ec18e80baa587110427452bd86020d2a4b0c96112c6008a959c15b221a13ec4b152a58cbe13dc9524e538c76394a719c33921e643ac71952b186864e62957c28f0aea0a4a930c20124c11eee25187baa54b0444934529d8b961b3a94dc2910ae635f2947c8330ddd4a1e27d83f2844736ec1115285865a0d2a938c067027149a625b90fa9c4f03e471352678d0a0aea880d1010695499627983eca4c317e46a5525f8e5a20ca92ec75123d9496e27084d308bd495e18192538202059a927c05f00c6093291ed30106a148de2a185490c0545be18d81b122dd48d60078021022d48c619c8267057247f471bc669024238da915c5ed2741489e2c981fca427049c783520f887e19f43278d868f7710bc3dd52078672489c9d051ff87163a7a8aac33922a947f613382b6a353023c8d451f5a1e6471270ac3111c2947be0a48e749b7f36fc62851ed90521b3a8eec0610271475e177822c998b13dc66251d38eb620cc88e51c7867231640999226a3670a1417d51ad904e1cb443651a98e5a31428cdc6eb119220ba8c7cfc102963afa8c4c2670d0a0ae28b9c061027d45be01d822ca2ab080c126912d018617b48aa817a9fe3018c7f8516b80c61e92826d04d2092183c825515783fa07d403181e8901b07f40fa806310193d2e01c8f4aa2ab43b49d04d4f868a353a677c4f719dd078e1f186d283c3078c1c181e100da125a7e9c2671bfa20143638fd2a2a70b1c53050cf84d203b414750cb860a1b42853c6950dfd3fae09081789fa7099c40283410d9232da7e3c1a504613dee30091a29a9f18042ff8d4e9de71c0434281410dc13b1632e81ad0529394e0cc82909c9f073415c4e3b82420ada71bd227223938ce88e8fc702f138ae26784df07e5389e0cc82949c3f065c6b04e19a74245cc0bd4e158da644946284e0b85ce0a3a703c6c9040e0bea6fec31b036637e632e82909bd71734100822099d302fc6744ddf9b4e059a6edc7950695375e87b86d29ba7057413491029b970c446df81669b8f16ac32e86b28177043405d4dc384c606641474dbfa24a18a26ddc77b0e9936de03681e49b67041c08680229b5f13340b94dab85de093a6d3d1130695368e87a834a899710bc2654d9f8b7608ba6cdc31b05de0a141164d978a6a4a726c9c2ef05c20bd46944d8f85de0b841484d8b82522f326c3c26b0c711c863908c449afb0a441498045037535d645d88bd0aa535c62e68aee9acf09ac32791aa9acb1a0c9654d6184d2008a6acc65d0d5d353e18d9103223209ac2a94cc989e6332422e4d4ba3860cd49cd4ce989f605ca349c69319d134de1278d2104a534a688c8feb05f5348603487a49a3b09ac17d4d1985f6446410385529a1306cc1184d05878e0ef4032915899e706c41184cef822205ca676c6010aa533a63478552887710ec22e4ce1840e171266fc4c308c5336e31480f90c76118a66bc32b02f5334e19080bf0465333e3ae84ca999b04cc0bc4cc989be0fb2662c31b022202fc0b94cbf8b961b4a65dc1ad03f932de2a98cad03b60ae2657c26718e532b633f86890aa532ae0d281fc9947080c1174c9f86224cda64dc6bd235110c61c58430992f0ee495243ab8b160eaa649c30d27cd323e2b4918899170e446b34c8783da4c12641c39124a523461d0915288eb197c4684143828611d263fc411272131ee184932a98e7) (ReplayFast.packedGroup 6 0x4346a9e90d0aa93037c1f85545a30e0d9a98bc06303c912ae2d6856b0ade16ac34d86a30d3e12acaa2924d262d4cee009933aa47b0c5491e554782ae0e240a78ea908b63a1298bc69f0d461a6c2d5856f0ad616b425595450aaa5524aa385cd2a9e12b4aa385cd2a9e55345118a27094a13cc98b8a28aa9f28acaa6c0b7046155261eb90c12a92111c31f845520060f5c01c81a10ece461c6268f752a963afc01e8085002605fc08b554b871a052c83f845b1f81552680190c100724c7c8a0d14106cd55160c295450b9642f42e59547a1a2402424183892112116c0a78fc8aa8b29d454284b1217a400c86085cd04fe28942c08a4aaa7b114485e44ab8d3615ac34f85ad0ade16ac35184ab030a54ec53e8a95096254ec5438a7d085654f2aa0c5cf145954f620e808b212242542e7827f06b204ac321d1f90c8512ae2d685ab0d3615ac34f953b14fa15bc351953d152a10842559541151a13cc231845d01f2137c1f9808f02d6266caa1c1650f7a142aaa0d53b14fa2a54255842102fe266c28587dd0e924fd4529953f862653e41a8553d8ad61a7c351924d884e13b49268528895712942558a91151a13cc98b4fef87123fbaa9dc3190dbd54e60938331297d1c4638886e0a1f713ac25990faaa6f14248a28628a80b1f743a490f718a238440479404a5774f942f086c9257549ae416926b02f154d663d926b0f0d54ce12f92bcaa630c1412f952f8b9a4db495e552d8e1e4e9a9b2c65926c954ae31388010fc1522e387948aaa530d1437c55278b220deaa92d1a70a21548e26195218b4e0ef22e2c5d30b894d160659344a4131af4100920927454e269c0863f2711547e19b871ca9fb0e94a7e54f1860653c2a4bc323292d11d618e8474888709c422142f585ea00942e382e304654c06015808a8ec30ce43b04089a6020222744c1211d1144262d49108a8b30574a2c48cd86522332822d0450a194c5624395068227197c9a98113200a4c5423154c3a9da530ca8ec39d1d69546e1868168aa330b7415d54f1861a53c2a8bc4a5095625b2a8ad26b21b1544e74a838d205d54463a4886caa1f44943ec550d86561e1aa85c06d242954263a48c51011e0c6c11982ef119143a64648c5105de43a2a83c06f07015416a60850eaa07167c2a9550189622ba2a7fc339193553f61c69032a9cf53b4a738eb49d333a641c58e92a9f70c340b35365863e1b92822d3650fb51c6e74a900f208a1c6c82154f985ce0b7414854f78cbe1192078c0f1022d53ae0c894eaa9eb13f437254f3865a326aa78c31115b533be18e8ceea9df0c0c0b454ed874a0e3483a54eb832a08baa74c3a529cf0e2c7505285860a4a12a5ac31d1b66387ca5a54e58b8e0092a71c219042e3baa0b7c16f221a36caa70c56d0ade0a42a6fc4ad1419537625684a717dd536e1969100a9b312b42538c328cc70c7c33186e4a9af0c7470f8293052206446d954d589f60fb2a62c19129891cc63988176a9a7333449a54d18162008a721c5731c85533e9e88176a99b0cac1a554cb88be0a3422e4d1986363462a64c2dd0dfd531e5d78ccd17f153160c981f2a987419c84783991d551a3e1a1868f28bd26c61818301060a26c2a60d16102f152fe9e88178a5cf1b1413392e6a97b019c03491fca9770c740ad8d61a232358417d5101860a440486554b9865652de287916102f552d60b98023099e03daa59c32b27a552c674b81511ea94e7e7cf8e97028a3d5270cd0eb21e6080c1a08e188c9b19349cf511398ba444c95e53e989ea4fa26ddc0990b9e36eaa57c17f13a14e2e19a87868c4b1894418522198824e2c9c941b9837248841f854ad86221d2487b8c510da6023ca3354aba7921f52a54c26528f9529e90a82bca94b15ac2b886ae9b17049c6c554a38ad644caa50c1cd046a191a8b3c06d22cd527e27b845ea93b186c823549b828e3dcaa4cc197003e005409d82c0a92f176c32a86dea92b09fc13e8f5aa92713d422e549184fa3f82674c32119d1234e27b83210172234aa06c1730a2a08b23c7c34128190856183821504fe09dc3c7548f8d1604eaa46c31906765122a45c3190139522611f9014a90f0114116548583164ab40e2511585924452a41c3050da518d62cd8634a903040c9e3547f86620ce45ea547d84020c1c16d547b83de1ad271bc341039a0ce43fc8e37057109ee87b86cf0ef20b6c13d82209baf17341878dd6a8f31a2c25b86b0a8ef449c3b54d719ae230ac2e78b029ae3172c6b8452f864614ba05ec1a7017951d6191864b0dc151ce19182faa8e34f9c3aa546f845a16eca36c5730bc1510e3419442a8d749ac63d54698fa619caa33c5c70461519607c8464817b02f41165463867e1c241a846378c6e1104139539ba7361b7aa30c99928170cf418a940aa8bf09bc15c545d839a0d048aa545b839a0d048964443888618e2a2cc6c704e20beaa2bc5450a96180aa2ad0f321d63862a29c5af09860f1aa11c1670c5203e4a115451861632faa27d3f5224a4e02a26d3e7105d47b60c8819303e90b660e08466813b13d404e426385b2098c8f6544b8bea17e45ad54498e1e0d42a23c1a7017a08c2a22c26d0575510e25b923ea87f182c62450a789f2429a9dfc1f5277e07eaa1ec5ed04ad429e2ec86550db935be1a190a6843713e46b786e10ba6176410d54358b22))) (q (ReplayFast.packedGroup 6 0x45ee2cb860c9a730bcc17681eb05721b1469c80831e722ee42fe8da09a73020c0f581c70fda08ec17982ed0572030c1b486c517724e8c418872b0c42102a3f6c60b1b1215fc9288d390fda1fcc8a493991b9a0a849008f4d1b6245ec78bc3b11e2d45ee6dc8001007e441c8bd92451a0e111c6e4828d24214e6630587ed0fe645249288d3923be1b2427282f909b6134c0c894411b724e646d8835308b618d41d685730aea36d46e0835f1b914e663628c491e9a252411b829b08d24e62a20c60b0d8a1ea42448db118923d3411b829b273349246e2840307f2335406d8db4838f07ac0f887f1038e36f43f68d88a663371430a8db48fdb15fca2041c78fe21e740f581f105da0bcc8e78d992662377402e81c70cd21fb490082b91a921dcc3d6894908d204f22afc0e51bf5071e0f881eb0fe2473c6cc879d266237742c5805d032238d42af81c70ee61eb44a484692ab61654aa89398aab738b420183f919c6036c6fd53998d921b1c26986c50d2e154caa58e131c721a649cc8e3108a2020c4a6555183e207ac3f891cf1b321e749988ddd0b1601742af81c70ee61eb44a484691c6a00fc36382ed09a61b1417984e10a6a15d40d686971c620adc6228d1b01da046c22e954b8d4238e22afc1f11c6a07ac6cc86c90d8a08dc11d8e2d0b2a18321afc55f08a20f7c1af533183e207ac6cc86c905ee139417c84db05da134c270819106a64cc471a86350f5215542b985751c2611747148e3108a249141af803307be32c46fd80d3075a0934671823916754cc60f881eb06a6366436486c705da1b1417981910cd2162415082b92a96154c2aa85730aea38a4718862b2aa238b49989559846e1832998cd990542162403281c50ee21f4c9988676aaa308ec2da9484aa97366415082f705da165c1278e2d04762c741ba83b11646384c23881551a920ebc68d51cfa39e55161a986c90d8e0644aa285530aee5102aa3c6171c7955162b98575284a15fc30e8d9ca84b18749648e3ea39f5134a1292c9218237a48e78dd90d4e37c2a26c57d0afe3632a12d0c11b19507630b8de4a7d31884702538f8c1646d46d084031b194c2e6ee838d18e949862c586c10f3204aa388c3190e2147e620f91418b9635e2860c55b0716486a85cc4510aca1912390c2810e4142be19b91c30bfa1d6c947508d85de5072814c5f71935400e19591be9fdf032c9304f99861e17346bc4d4f8d8a353a255c4ab0b1e16c277bc31f09de4e3a765c101105a1ef4aad4e8d8636440c70386068ec7018493e45318d461a7c1c28ef70a621d8c0f790292aa2116c0a78f988ec70e14351869f2a8e55623a7c76322823aa2298c69f0d461a6c77b90b920060e141d183890e9e116c1c78ea9211a07c42b284511fde47e401c827f263e1d7c3b2860b100e191429886c101b63ca23a7c69f0d461a6c77b90b920060e143a78e8d03e2551a3a7c69f0d461a6c77b90b920060e241d1908d215e1d3c7654e8d8d3e1a8c34d8ef72172400c1c48e8d029e3eba746c69f0d461a6c77b90b9200611442b283a31d1a00e413f931f029e1d7c3b28fbb0c16201c98586451e0e3e9c29886c09d1b1a7c1c2858f25463a32801c38521824264aac81f12006414c01c931f0ebe182c9f4845b20fe162c36080db1e6d4fa698f875f0c163f043f2829f00b241fc0e1930b04724fa285cc385081a42e41c781f103de116ca12839b2182400c8298fc100720a7c02c931f0ebe182c40b81c3217e08e479c8f36a84b0e6c814474382aa3dca295c031042e2bc43b787430a561d9c97c53e99e6e053c783476f8d822bc43a0876ea3f747ec75f81551ce947ee0ab81511ee90e3e1c79073073641fa7c0c27d04fe3e028fcd053071240e28a0c3a320fd42e685c8ebf07363aca85cc3a3073e4262827c14f1d091d8e1c4838d1d7d0e3e1c7838721310e3e1b4838f0ec53fbe7f790029def190c2c794249de3053c7dd4ec7809e01da4a4c58b23f51d8e1c490728c871d8c255856b0d3e252432183892111190e4a48763095615bc2aa869b0d3e3fbc1c48039211a4c7c32184510ece172caa249498b1e3b1c2d592a28ec73b1c77b87630d3e1a8c83f47638d3e1a8c2b7856b09563b1c82787630e8242f4801838720a600e410c909901c2036c77889491e6d413e34f86a30d3615bc2b5904f200242e401c931ea09f400c01c812b04324c7c8274ec78d3e1a8c7638ebf0d3e1a8c2d584ab2a963b1e255856b0ade155434d869f1d8e055c7658e8d0c8700e4228827f0c864c7a868d1f903413b1e86883a31d8d43460ab85cd0b963a347658451025600e48a04ef78b563bda3a7c065230512ae25585ad0ad616ac34d86a30d3e29f49f49497214e29dc5118a750b9e43422c0d3ed105d12ae25585ad0ad615bc2d5869b0b0229243a785ab0b5a12ac53382c314b11d3e2d585ad0d0a29fc34d85ab0ade15ac2d684ab0b02299c3348a490e9e513412e825f146e288c1909418a89b4e0ca2689908b03299c2c082c72abd558687b8e10aabf19a452c86850e9e29fa6efc3051bbd5576aae868b0d0a3052aaecbb30d062ee2aadc49f0a19160612f858114451d3e196874f25095566aa58ebeaaaf1d24416555589e60fcaaa9c4eb08b955461c4901c9d270e2474951a78a1e469c88e44d189be134422e554f89d61174a9ec4d70a51) (q (ReplayFast.packedGroup 6 0x1b24363819118ea318c63383530b3e154c2b9861d18f11f3e0e187cf0e7207b463a8c630d921b1430b934318f9559e244955a8f9f1ce40f687cf256e38b42018ce307f203746fd554baa9638d295bc6c90d8a4d0a3e7d2b7073215f435c802d08621f3aab2c44728811f3e0a890c10fe61fc48a491df28821fbc72d842f08ae0f2c3e75563a182557e89a9440aab71b1c362859d056a1a5a95bc39900a200b495b92beaaa30e642be91490fe64b22a26c38b188951062ad83a524ed4bb636482f705da1b142cb8f39049a183294ac0dd19c51ce60e1873903f536a60ab8e128e7316a439c4c478a4e37da39cc1910ade50d462381c30d921b1c2a98da9005a1ce40e386ab1be11ce639c869f1be11ce66c6804f1bda1ce493d4da989b60bb436282f309c20e3494a82b91b5216bc4ad8915054219bc6d6894f0d5612426d4cda91b9a0bdc17685af25da093c726823b11ad4a561c684d309c21a7c34d86a30b5e11744a68e2508a23962623d2950386064463a856f0b5250d436486c7188e154a8f8cc850d3e3222623cc6318be1b24362944123e2311aa20c1c70d563222a1ac6c90d8e0d4ca1a541d82ae38729fec15702a2345a9ccc59103f54e3e2fa8b42a5db1b1491b51f185ee0bb42f6823b049e47c294ac1c327f949261f28362a36b013c3fd4c478c0631f2242c04f06a61b2436386c50322154c2aa8575236a490c9248697090a311a924c09f1aad311e2bf804f013e16946a98d45188e1fca921c14b1a91311e8a48c46a36b1b1c36283a51c6a1a5c1d184851c2542ee24286969a7337c41f5c38d19110e563378da9053e355a0e3c1c718e20e346ec41c787120e8c63341c383d6070c1c281c71a720fac85d8394891f0e841ce8df6872b123c17982ed056e1b1c26d86c509c2124c34b8595072a50746d84395872a3c5a247c7a90716123a1f5cd39038e070c1c281eb0d92136c36184e1236a126c2af87ed071636c46c68d3d24a2156c3b691490c3a37c46f085210ae617841f583d7194a00cc1b38447098d46d669c81c7038607ac072806506a600fc17b84e50322037c06c808d004603a41ce8d411b2232a466e805924a2062c0198087248534e60e183851a7246d48e7c4871e2146d60e183851a72116c1a981c703e21b2436381910d6615d42a9859722f70e8478bcdb90c2e386a6cecdb50c2e381269cc1c70386310e07287ed873a0e2c6ea455f87160e846ec448f8d4237c20e3c1c303e2071c6ee83870abd0d7e36486c522f5071e0f881eb0d920bdc17686c501b20934072917b1bf6338c1fe8e2c838707c41af81c7038637720e3c35f03e2071c30581eb1b3236f48ef86c500ba162c6248f4d1292205c360823705363c5c23492491c59070e1af81f1038e182c0f58d991b7a1fb46a486c70d8a310c671823900aa1b040e192010aee0a6c2478e34988707c40f5835f1b7a0d4c0e3860b1b321b2427282f909b6134c0c893991c5a161411d81c518860a8431a8e34988738b46de85730c2638a23f6c6c90d8a0164979829f102e15dc0e195591c590d7e0e391df0c1607ac17682f30fda473c3f991491a720adc621857f236a367497986c709b61b142708ccb1a8a017c94a8d5706be34f4249805d0d2e205c2ca8d5086bf1b2427282f909b6134c0c883530b3618d42b985751a9a354c1af8d41075a0a6294acd4509b6138433482a1252612540e28d3d04764b5c6a84d9da36a15fc9288ccb1b3a355c1508f4d038a34f411d83b11e7235426cec6c50f5234f402e8c491292205c11b846924923542621c1eb05e60bb469c82b7038e1fb48ef86c70d8a34d46ce944d1b1a016c62183731b5211a434b8595271e368466883f901b636426cecd3903d634d417982ed056e071c3f6928105ee4a542cd85971b52093c6d082a31b3a0ec458e823d2aa14a56976806506a61b2436381910aa615d46d292951b520a8c315867708d211c41c083b11b294bb62bd8da9252b1ea46cec14f1b2934e60f581c70fda473c3f991491a7215dc2bf92ed289934e60f581c70fda182c36386c51a7236748da929505363c5ca20859b091f123c34b5441a3be182c40b9295053646d427286c709b6134c36284e128821a5c2ca80d923155106234837301b2336278bc1c70c16480406c8cf09b3b34e40f581c70fda477c17682f31b3a36341b984691e2e047415c813c823b1b2417b82ed0d8a165408e860c9e2f4e3caa84d9d83d6071c3f691cf0fe6452417682f31b3a0ae4a208d03220e3c5c6ca544180c2458a976c2f305da07ac6ce82b906a600fc36486c709a613840c885530aea06b46d28c451a060ebc076848725d936761a986c909ca0be426d84d303221ea422d86351b2a0eb42b985751b2236741af8da49a7334e4a20808308b551060f581c70fda182caad80d92881556e0f58d8d00ae554606c8cd09a7307ac0e387ed0c1634e406c94411b1a015c6685441a36a017466c4d3981b234e29ccc0831e7134e669c81eb038e1fb43059399236a0a8467853998c4203946c84d3985e60bb40f582b90002071c3f6860b0d920bdc3628d39049a4e64a2091b5047645ec67554418d921b14668823d22f6368269cc35305e60bb40f582b9038e1fb48e787f32292182c36482f70d8e064469c81c52732093c2cb8f390aa60eb42b98d9125d636729ccc0831639) (ReplayFast.packedGroup 6 0x1fc48a4860b23be1fec52e87c919021f8c6a987e523ce36923e4c57d005a49dc0a58e5b06c610bc3e44a5d82261a9c34e8e5c8ff7388470e86991c491eae2be81cb0b491c8653e8a770c7e2922089d13714ba1eac089840d0396013407287211812148436286c3218229fc53e8a7b0fe6452464d82cd1af247e430e8c608e43156c0e586c30d8a386c63e85210d4e1fec38a8e491b421c84aa89564a26f2974089802703960134716866905da0bcc95b8d9919ab0ae48ed4a5d8f56044c3348027009a0bb436186c505e6335429086a7076e1c542618347226e38b47188c75256e366415c927b05421dc45318a5d0f1218fc165513799aa1eac26186c50d86148438a83b70d4e044c89b87218d921b149a181cb1c9231f431587211a4601140a58d5102fe472a89bccd50ab612f41db81cb05e60bb433482b90ff6317c0a5813d1a69335608980271c26386c604c55b03961b2436287fb268636523fdc05d0ff51f8e01f83b724651eae08980271c7239443d58e450c3a37423d5c55b0396013436486c30d8a31dc2b985e125ee330c1eb821100660d8c3ce87a10c161d045788cf50db618246d682371891044e60481130ab61eac29a85870396013436484e509b6134c36184e119aa31dc2f087e307ae00cc89b4cd5822630243078e168227302433485ed004e0da43d585a10a6a156c66a860f022533560e5804d0d921b0c2f08cd523cf00fc1db8ff499ab0f5c90d87f32292185c630d24b18c53026013840325291eae3d5804d03221b1c36485530d8a17d444d47ab804e15cc089860f0563184c6de4113804e38a430b8dc0804f013436486c709a606442b78c09004e0ed421287390b4e154c39b801d001e504c08982b10d8a1b243018e1b03221b1c66a85528563064436386c90ade154c00e873709a60134007941302261b1430182b10f56318466ac5f519a931863618e3d08a225742e589728f571eac34f869b1cb11eae72a86a51cb90ac61b484db0d8a1384334846d09220ac42fa897c8563072c0268e1b1c7a3934016856105621eac8a4924518c244d672485151a45335602686c30d8a25ac4c289750b96385c22984511a3e145471f4c5794fe17dc51b402781ba038c026856f1fda009c65c84031919009e026856f1fda0bb417b82531812072c27282e509b6134c270802704663f3c003873b18ae37148c5914f1c79009e013804d0ade3fb417682f704a6072c36484e509b6134c36184e10e7216c497b879f07ae15dc1088c571b8a36843b7918a98af315c2018cd498af100c668823b146d30260728c088cd70bdc172866a9813315c8f88c810ade0da40e586c90d8e136c26984e1032219a464486ab08ba31c4248845108da30244b68d398b4e154a62bc04d0a2a1aa4629815518e11ce636486c30bc115fe02684e509a60fbc63b83ec839715fc0e581c70e721aac69c47398e7215fc0e5930a989f0e941c58c668f9f479c63583991ba91ce61c581cb0afe0e94633466b81c208ca2bfc57f00be072c07280170d921b1c0c887ed0cd6375466c8ddd0ade154c2c683fd1bc919ae2bf80e500c6017c17682f7049a1b14304866b19aa100c6e2466b8d8a18243358cdd0c3233aa335c6c50c12100c1fd8e048bf737741c38dfa8aff0e142bf418b831650ba299c5331bb20e1c6fb453387360e246ea41cb86a61b2417b84e50d8e0be426d82ed09a61b1417981910e72156c1d285332a0618d42a985770b2e1f3c024806f00d601941bc8c570582095c6278c5f190a31f4154823f03162c8c59481cb0bf619ac95647cf8e720e940c885332a060e141d0839d0afe317c36386c906a6154c2cb84db09a6139417c8635190a31ac638804d05da0bcc1be8c5705820aa42dacc7d18be0bdc176824f0f9e318a2bfc04d24dd14ce39c83a1074a0e142ba85730a6a156c17682f305324aac024806f00e2019462b8c5f18e231e46408c4f0afe4bb463e85b5047e14cc64282b7038514ce0c5862b055214cc3ba81caa17701340424739809a390439c8c75070a01949374e41832215bca1a473987460e7c6fd87391c251f3e11d8a328e730df492141c38d8e1b142cd90ba835f451c1ee8820809b1ce40268385248201343e7873903da070c63383a51bb901363e7804d0e7236c40f68ddd0d921b1430b93431bc901360c887392a0615cc2cf81ed009a36f46e086c90d8a183c3018dc4809b064439c95030ae6167c36486c5258a1ce40f69569009a0644a8185730aea167c0d781ad248639046fd861d1c01311689a8c449c83134c270880b08ba3902962c61d0c2e180c71e4e41a4224ff2026c73903da1f3c0c8804d0aea540cab78ddc809b55a439c81ed03860644a2092eb2a061554720861b1a9200b41ef804d28293906038859f1c8210342cf807125894baea2085c72ad655a43e7873903da37746d894250fe6452401692eaa88355b4ab595692ae215cc0d781ad1b8238fca1287f322925104622814b088e347c9088d4caae355b43e787390322540cab7c6211b61540e36486c706a6540aab6c7cf0e7207b436486c70322377471483530b3e15cc2a9556b8e7207b4ab587cf0d92139417c84db09a60644ab686210af636c46e68dc106a615cc31a556d8f9e1ce40f686c71b7a3774714861906a615cc9f88e2caad7187c30d8dbcaad31f3c39c81ed0386)))) (q (q (ReplayFast.packedGroup 6 0x64430b8e3d18ee15cc65c95030c6a00cc6d08e4d247635441be8e1b0f36491489a40a18d921b0c2bf8113004e375472081c91bf5027e36482f705da1b1430186090b32093201bc5990c19009e013857f0396013436486c70322028401b856f013e0f7c3f18a74813f00dc2b780a1013e009c2bf81cb009a06441ad86a902aa37da1adc0f90d921b1c26986c309c2119470487e508aa1f8c2e58a8c806f028404f80f9004e15fc02684d30d86138401b857508ca0d6c30d8e0908aa2a342e58a8086b737ec71883df08aa2a0201bc0a10ac2027c01b80270afe072c02686c90d8e1b0c362819106b637ec1ef8a87110e220c54483630b92154c3ce86110aee182c716871923e616546cc8e350cda3d321adc0a10c36028401381c98c3a36d2050c0270afe1b2436180a1022751b470040a1813e03e4013857f06d2072c02686c90d8e0644050925b022615d41ad845314ee22240e4435b8d921b0c2f08e168227027c07c80a124b6009c2bf8369039601343358c0908aa29dc1df83bd06ba1ae2050c09f004e15fc050811306b619ac604856508aa0d7471486b90f9119ae07c804d05ca134c04783e102e62a04080899286b7027c08981cb191643046228c0882271a9c3548e39191639140268c7719850286013857f039601343fd804d0396104426184c114f5027e013857f0396013426984e102261454050845d0cd6027c1f087fa813f19ac02681130a2a138426980a108ba009c2bf81cb1292013428a8c0906b6297422387ab0986027a3d5c7ab18f2558c71447ab8396013463b8c4b0f5632c2604c04d1c7e31dc65e4a5d8ab61594718435b888e013428a836914ba30241ad87c918ee159471f4c098396013426d82ed0d8a0bcc27083bb25ea29fc351849b057629e452c81290cde355a3e4c1cb009a0d6c63b87c918f129760e5804d12930f7c3fdc4c314e919ae02681130a2a028422380270afe072c70485651b6a19ac63587c980a200b498d47abaabe4afa050c113004e15fc0e580a10f5631ac028802d0f9232a43fd933f1bf51fee02685151c12072c36486c7032215bc3fd8e0107ca1f8c3f247fb8ade1ce23f1c8871a711f260268515004e38241b481cb18ee38046da87c90fca1f8c1df47e594ee11446fb87e38d56383a3e4c61d1bf51eae0508113004e36d4013857f0cd70d740268515008a072c17b82e50cd637ec7e780df046519ae7008e090aca15f4a1287f3229219ac06f8ca88cd700cc924435d8d921b0ca3640a18226009c2bf866b07be0f841ae80a08d7315bc0e5804d0d921b1c0c88e3f0d72154c2c683f91c791ae644088890776114470b435d808a01347e7856f0d921b1c0c8835b18ee0fe471e858d0aa60084059811686b715bc36486c30bc232d2050c3e107be01340e580a114ee0d6c1ae809f0d7232c4a008c4a8d73013463b8c79029649646a6409f809a072c3b180df1962027c64a40a187be0f840268515008a009c1b481cb07821ae405091cb01be32f46588c950aca027e02d809f0c2a1eac64e86db19711eae1fd8c8c8143013428a80450142060420888928d73011402681bd0ae6037c65a466b804e15fc0268a8102261ae4013857f009a221c3618a87039629d428a804506d21b2436381910f5618fc52584bd098a2a0c5428ecb13261f2433583c08f93221c050c2f709ca01eca6b80a101b202323d5c113009a009c2bf86c30a2a1b243d58e310c3651b471f47ab809a221c36486c705da0bcc0c8856f0aa6164c2c782b91b4a39541508a5a8d730134013857f110e072c53a83690d921b1c0c883bd0cd715bc69c41138226009c688857f09a61384232925b0aea1aa468d86c90d86186c2f08d1e8ab3347c30e8d068227009c2bf8d110ab2044c68b866b0d4e34ba335c0271a220da40e5804d0d921b1c17286c305e6064469382930e4206f4007803f0aa60f041fc858d1a45156602682e509a61b0c17984e10ae615d49578d1f1a4e11941ef8a81150e18fc5254113804e0da40e5804d05ca1b0c1798191093a496c08985750ade4abc69383bd0e41044e24e83690d921b1c26d84e102261244695846d111a29e40e4d5210aa5044e68886c90d8a0fe48978d22804f072c02686c705ca1b0c1798113093a15642be80270aea145492d86670862441c6299323039234ac34c8d2e839312741b484db09c219a4236849114f21b2436184250bc219aa013c559022610c4013845101ca3202013c113093a1384269845d004e0da40e5804d03911566089849d004e0da40e5804d09a613842ac845d1c6211440e44559804e044c24e83690396013428a925b1a36114c0e4ca7701ca0f0a089c1cb02261eac3f187e51c4215642be86b925921fcc3f891490c16477ca2687c91a2e31c40e48d950b3a1b2436286031e2d072602e9251039225246a2829b08d20eba3f2c7e30f56044c0e587e5076e1fec64485590afa4b243f987f12292477c35c87c88ff71f941db87ab0fc6156408981cb0d721a8464290c10fe61fc48a491df0f911f963f18113081a072c02686c30d8a1f942908a7d14fe29ec28487db0fba43ac87b86eb0dd20b3430786d28fcb1f8c3d585590afa044c0e586b90b4a1fcc3f8914923be1f240728c888fc7044c013954b1c251eae08980270f56384c718869d1c691eae2ad81130396013435c87ab0fe6) (q (ReplayFast.packedGroup 6 0x1b2c2a4853b01ca48dc2f085cb0bea428a604d3f70b46172c2fa862295e3130c001479b8006130c3cd446b8006130c2354a898eaa0c4c3cec267119111ae38c879b099a11ac31989768f370d5c3cd466b8c76372a235c71900060c440108017001e0074235842512c232fc413872d105a03e4231865f18f62412235c719088e078c18886cb0d76152429d83530cf219ac1e585e1197e172c40e906b212211ac3e0463386a60d5c319471983c6143c38c879d00061f743a490f718a2384404785c714bb10941f847198e32078c287479d83c6143c00187dd2a221e744ae494989e64d4a48ac50f110754443ee48818fba143a3cec4c30f391fbe18891f883c7000c0f187ab081a1fbc440867911061f7487b8e110e92314404785c707e2130c4ae4883893a1432440c1e3081a12fc441895c8cf325c44b184f30cf11fbe3d5800303c6127420683110a92150c29d854d2a221f74440850d12c61fbc9294881898a078e0f1840d0ff62204441c4ed0cf122060b08021001e115408b831111021d444148e11197e187c4ae810108a63d52440c86d082625723fdc40d0042005c007801d0ff61eac4b0480b82aa20b23fdc5490a8614ec2a6866b12e221b43f7c751105238443ea85c7233e35d23f2c5190a3e44320f1c40d21b61f743a490f70f3a078c6288e11011e171c1f8886d12b91f2625384ad12d9078e188874921ee078c628479d8e9243dc66d882c8d7312b428640038f3a25543e4850f00060c443ee874921ee20b431480f90c76118c35c47c98f3a2554001840d0f921f74208850d129619ac3f1c4ad12991f2620683110e9243dc6288e11011e078c2e383f112951e6e3cd845c8f570f841ef8e148f434494708479d800611544a6835306ae0614495886d0e8e43cca86894f058e13fc4f9955d092111561ab84eb08aa1e6e22f87398c7603e46e5445586ae554a001c739093a11544a583110d96152429d85e10b9647e465f800312aa2074413872d18ba22ac3cd895b0a361d023cdd0eb2746316446b8e1912291d06362850122191ce624e84551296253c25d89550a1a1c663ee87118e9243dc62883e51c211156388840d0a46255428695370e321f742798749129a1154416471986ae1434a9b87dd0c761d2441680f908aa11944a647118cf213b44aa94050a191ae6929894c8cf30d549ec83ef0b8e19b60478e1488a711442298dca8cd70d541ab84f308ba49941f7863b0b8e023c92e460da38a24521b3c45506cd172682884791f3d16d607280df1dce022c10b903a86c70e9c2ad802d06c619e42ab45a58b7616fc129458f8a6a33022bfc2a1047607122bcc5670072434485c4577820603fc4ca4561949a04044c5455780960e9c03b4487a9fa3a62242c30f0b9a1b4a1eec21700620f8c0cf91d115e10d261f0834886fb00e41b2435f89de1c421aec7dd21b5072e53482c714b504b615c8c85054216d2050c161030d01361fd83f919d5009e01381cb009a451c038859f1c8204b403a80a1081a0bb4179924122b20f1c24383dc83970d740138e41025a02840e5861b1b3200b42b083df0aee0d8a0d7c1af1c510d761be80271c8238a405081af8c423702013c12d00ea0284206857f004e072c02681af07820d746f08c77194a0f8453a435d835e0284206812d00ea0f042bf81cb009a0f7c53a41af825a009c03a80a1081a15fc0e586c90d8e06442b7837d1bc20f7c3088de50b1a154c4a58df10d560efa096c027025a39046d880a1081a15fc30f835d1bc104b609681ae85630ff466c41af804e02846ee837d0c363782096c1af05620d7c1be86c9025a38f21bec0a1081a15fc1ae435f8c2a0282158c1af06a60284206857f009a1b2417b86c705da06447148c770ae632c4a8185531b7a0f846cc85971c5a093c11d8a38835f072c0d782b101b2338c06f8dbd229e32c2158c61b014106be050861b18e9036e11b835e814306bc050802705623774013837d0b4e009c06d86c90d8a36c430986031bc90df62b781cb009a1b24363819106fa22042a9437d85da0bcc2c785931bda33546c642b19c8206bc1be8e2d01420ac406d437d8d9204b6362812c835f0df405081af0d921b142428579025a31f2242c02701ca319a0d7c0a1035e036c013861d1b6106be1be80a101b6155c2d283a903920ea42d181cb009a0bb417985c9101606bc15b8d511b42296415184848b93167c2cd8da1236a39322d2c37d0d921b140ab812d1c350df61be80a08af300fc03283ad21750df630780da8227055c71240db804e044c6f0804d0af2319c721821118ee3294019837d1bba072c1ae83d70fde1e843a08af101b633622bcc04d18ee3294019837d1bba36c40e586c90d8a185c6f2835d26860f5c6c687ef0aef19e4763437d9b6215cc0e5873906fa319c2bb8d8d084a1e7a2bbc6c90d8a013c76387330c16205ca088de486fb072c02682f705da1b141dc8c971fda37941278c568227072c02686c90d8e06441a98e41022638a463b85731962540c2a98dbd006636642bb85971c5a08ec1ad80e518e90d6e027930e82271b24362812d0225072692092ec8227072c0c881130392551c2b995032a8907262ad81cb1b8a15e42d24113839601343f991490226370463b8ca100661fbc1eb835c82271fc430587f322920d4c0e5804d0d92139417c84db09a6) (ReplayFast.packedGroup 6 0x3f9498f827f0ede1d9436587890e2a0d1c165814b053604e42f8464186a641ec315927b054205443b687711ec248143c484a104ea190416586cb068e1c52250c021001e0d5c250811a8edf00ac98f856704fe1d9440386408ce30db40a885b706a60e347b045f18b6e0db41a9838d1f5516de1d1836c8b0f0e8ca7644a586a61d3a250c45d09ee04521b6c35306da1284a7488f71d6912861b6835307120e8447b8ea2889b258c2e5898086db14ac2a4853b06a60db4234844d0712129425089490b0e258c2f089810b963a922c3c357292511361a9836d06d63a821b6c3530ede3a8475d8565110e161c4b6844d0be20db4373852b12ee20dc3cc840d06a653a475a8c6f0e9e14c48de87090e023af43ed87dd126e25e431586710f8243dc18285b70da517c64be85490a86180c3d345878a861dbc1a98ebb1d4215241ab8af11d7a124428186031d7218ac2c385650bea20e42f8867095e31dbc1a994e90a623ad2443c53b0ede0d4ca748eb50a920d5c4a4845d099a13d42f08eb715e2221a3b7c52b0a9214ec1a9835707121dbc250894908ba13d42f088871d491dbe1a9838907423a8c75383570ede11742668af18a6212423b7c4510a561dba250d51712ee12844b848f78d4a1d3a443c95f0b9625e23b7c4b112e118ce28186328a571dbc1c4852a8ff70e84751452b8ede14ac1a981c70ff6319438847fb8ede14ac1a981c71c5e1c423b7c353038e1dbc3cc871186aa0d5c38847a78bea3ae23ccc3530f323a841c38eaa8f330e7c1a9838d20cd1dbe1a98e2f18d91c9619895048e33256c1fd83f925fd067e27693d88007000c0cf812f86a60d541ab812f0e861494289851b070e37bc6f884e8825f0d4c3928719025e10342938c09071237ba392c3530a6610342938af1071237c238cc35306aa0d5c3f2838f0e23147428b84e883c71e6498f419f8006078c38c819f093a1c442bc84210ff515e62958353074241a40f8808b06a60e84834849d071e1a94298906f20e209fc31585788e230e24001452b87460d4c62b419f8e32000c3658353033e0e7c3d58387073a1c44629839d070e152429d835301be036447b852b03e207ac7938ee1210a406c0198725042208742f190808e4b0d4c3b785890d42420a295c387073a23dc06c80df06a61e9c01c85690a5607bc392452b870e0e743d388f70a56221a47bc35320721aac819488786a64074355901a8f4f0d4c8d28fe68a570e1c29547259e4e3b84043821723d24be2295c0d901be0d4c0fa86ab1e5214ac77247118006067c1ce83870f560e7c38c83531d4241d40f881ef1fe64064818836781be036476f852b1e49067e38c81e300060d4c0cf836720ce0e341c58eab211e07c40f7808b203e40ec06c85b524c23caa1b3c1e300060d4c1b380df0cf24f3c388838d0d563aca388c1e306a61aac8394679874a47fa1b3c1e30006008400b800f003a0d9c1ac896107e2171c3cd436783c61c6400185490a8614ec1a9854d0cf20d9c3a888291c221f642e383e51aea3b741c6838b0462397c0f88ee886cf078c33c87190a92150c29d854d105a317407c8d7518f6312c482419f80060d4c28887dd0e9243dc388882d18a218a4708802f011e15942e383f106ce1e9c392819f011631ec47b81a5116208748179513071607c481e471980060e1400b800f010a078c0018353110e1c6462bc39b07123a7a38cc35318ae3aac7598e9f07161c6262bc353070e0e747508c539d521aac751488783c6000c44988870fba0e8c1cf8510910f1d2487b871118a2384404785c707e2221a38cc6ab279d078e38c81e31125312e18d81a522220bbc14747a18f4220b2622c26706364de20f1c1e30e3225c42a485430a761534622882d0ea220a43148e110c76171c62589050ac61f546ba4c4b905a1d4441486290c760c440b08021002e003c1ab801d04ea045423284f3197e2582623c2c9127931160f1871912e2311432f80ff1209311607c85490a8614ec0108017001e15341ab801d08ca13cc4b080ff120a0a540d28d75116b543c62e4889862a518a38cc003070a10ac38c87dd21ee38442e381e301c61d24242835507e613cc45a8c7b11f61ffe87b8e110b8e542238cc40d000612c42884623831a063c16d445584ba464a229d0f32385078ea27840d062215242a1853b0a9a544422987dd0a22241407192530ea220a470887d50b8e35d47e388928007000c0f1871908aa11ac4b8951108a61ffc1ed862312e20584010800f022e04047b346238d96152429d83530042005c007801d084a039406e89610bc24fdc2e590770b463cd4201862287b71c64235845512e2000c1888021002e003c00e83db084a25848d68cbe87b7115438c846b12e2040438c846b08aa25c40f1800302c21aec1a98021001e20b43a38751097a20a44bb81171c2210bc7b985c70f821aac1ed83c12a92258a235c1e308d61d0e29185250a26146c7068e0f221911ae0f1800308521d0c4448af1181211ac84c488988aa000c1a98429077e020c22988888e8711540b08021001e000c214811703c6311428f8742988b147428f9098981337cc2938e2295e3311c712479ba35a3842235c51922191156001846b097e1152235c71908d6260c0f180030042005c007801d0f3613cc4b087110ffe2bc4604800f0042007400b89611306))) (q (q (ReplayFast.packedGroup 6 0x21840b782d113020c1464b42d185a224f41078c6a85a3083c43089490d8605bc168815b0a92150c29d8021002e003c2a6801d05fe0c044828d75016625b4677896112e20d9c4c1844d12ee2554419875b238647144a7444d82de0b34107886102b6471c3c3891d0eb6201441993a311c10d9e281889712ed05be107886102fe05ba0b8c413272105be1078861127a05bc27e8325188e241432c92c7130622f405981731b3631cc449416f927a0b244c0820f10c20d540b78cbf12c613ec05a935507e505be482893d041e2184163891d02de11d44b8416f920a24f4163891d04ce208c3e1881d21d6083c430817106ce005c60492150d8a056c2a88017003a140c0b74171863a05c42a4853b19520a4c2f0844d0c763df49e387150d4e18cc4bb497d816a33ba4aac50306cf4d3c4c1420f92aa083c0018367130125560b0820f127a000c4c089550cb20c0c010800f022e13d46b48983058e2474133889318e622f694c88bc86cf24f416382c9123a24141338c52841f0d9c4c08319041e24144be835106760b1448e43678d960d9a636ce11223e4e824aac021001e04521edc20104b6327a107c20f06260584010800f022e25f41b38c5305ce0d42107c003291626020b8c0f907b6325c0b884f712e2040c482831d09fa260426984cd2566056c18280f9197e207487582c7123a099c14782670a76150c2a48017001e00749a789830d0a20dc97383431e1a07341078e8d0dfd05c60b885a301f20d4c0bf893d194a25c40818905063a05cc07180b301be22f41e0895504be121a0b8c1711125225e2178ccf2a1905c60b8890501fe3274430417182e2020c4aa80f918da218418e8ca912c6225c1ac8970912f037c67743b586ae13dca7b417181f20f6c4498c8d01f232944b88103120a0c746548151112631bc27e8171197a152429d83b50bc23f1a1dac9630a9214ec44b85e91cc23b041f083b51d5d31be07c8ca512e2040c482831d1952258c0a885490a7605cc0bf80b301c624f445e85e504be31ba65ec0f9194a25c40818905063a32a44b1835912a932a627d80b502e5329607c835709ee119432f8905193b0b2464bc17f127932361a9813f12aa16bc1e14af186ae527a1edc86107b603fc578890498fb0c940b94c77868a44b2637ce9507be3a6a636c0f907b62bc6578836698d705fc4304c6586264dca630c4f91ad1314e32c831f05253026133834324cd2bc61ab866509ea11924bec70f06cd25b61aa85df016e44fa4a7c8e1100a24724a4c6c302b613f4886493787ca3bb247fc26711ef0cec15b48979302174445e4887834a0a5243ac3fb1df50f6e080897082ef030c0bb412f825e12fc4ac83db10a5215e4b9800310b5213e196871c907b048433484968f931f242864839834a07341074837868646223f2c12121ad19060809542837b07c40de446b8c8204fc00b835506ae11ac36184ef0e1a3bdc3c4874109d213fc0c281810fca16bc41b897d10ce251c486832b2a6920de41b88ff059224da41bc339107a54d443a47e592b623cc4a788530f330ce4a9a478989ba392c2944711a0da424c8559293204919c6338840307f23c62338d02507f63c6a2f8c4ef0a021c0c294446b8be21b1400b87110be2140409f87070a5219c42f885010e0e14a427684eb06a600841df8083256218cc8b988970be213c491a85490a76178409f846b0b96104c8488f6b02923ed2235c46b10ad13c60ad84f10e8117c62a485430c0604fc3c487e50f32256c4a585f5082638142f847998fca04fc32087890a92150c301883712ce261420985f51c0a380c3cc483788d616bc0c0883c8fcb04fc3c4819f0a7615242f184ed06aa1e9e05b83ee8f331f9485647898a9214ec3c484270bc11e2600b87890e23392c3884789804e0bdc172840d030a10a4117892b12b2256c89888aa8c830d4c320876fa86e0f0a320c13f0c8206144954641827e19043b787110d862564235818110a51dbe00b8e4a8e3313fc2484641827e19044ad85010ce21d04294815b0e06214c23589588ce313bc27889590006214a320c5490a861b9c2fa934f0c0620d439786410be11916209894a8c831b0c7028e2d12b2188494245f18be20d4c3f290ad0e32422a2f8c3531c061c646f145c98b96173445845798b9240c2250d0351faa087c76b436d909e000c4a141e3867a479209fc1e3027e0e1400b800f07120e6c2f8857901090d9e001898085970e8481941e386ce17c4250813f059607c41b681ef06a60e1c01c901f00ba0e3c29886a5212e078c84a44a581b23caa0f1c1e324010d9e1a9813f09420d9c80c81ef0949159606f8ede86cf0d4c2b28fe5027e17c4833903101be0d9c1f08ede8be3039409f45b7868650c22b2c353094204fc0f884a5a0ea0e740729066894304fc1c28017001e02121b6c3531fe6022a165c3870716423a09fc3850a8614ec1a9836d0b0e16c41a9836d0b0e1294352869f05961b9c25081ed0c6604fa295c38d206104fe09f8670894316dc1b68353071a41f483d90190c5649ec150858928d21dc209fc4a106da363c1c684a104ea16dc1a9836d1c5e008400b800f20fa41ec7f2802d0aca18ac98f8765100e19142238117063a4b9c09f814b0be10b2e1a9836d0b0e129434f86a50b6e14ac0108017005a0e3483e907b0aca18ac320901903da) (ReplayFast.packedGroup 6 0x2194a46884a8a87494c166830d26be231220ac49d027e1f8a1adc18502de005c206835b07db1d24440435b830a05bc0bf8017081a509c4b54355930a25e403bc3390f0d015619b9208809b0c64a24404b867e1be200bc18502de0d5c00b88c5030a286c0b740179982005c20a808f06b601340c2816f06a60154470804b01be13cc27c83bf093a3e64432864112e50156266804b802e0d541f6841506b60e141eb819f06a6037c06a83c1009641b48208f311d62096c02b802d00ee1cd439991490c163134624808b0e7e4092025c0550e7e022c02585830116014498080770e6a4524626404b86a63a7c7918c4d0072012c98c405586a6150c74f9017205e3c8c016858500aa3b1c11d930c8a87067c2a185838806398a2a1c02d00a201dc2fc8671287e1cca1adc017082a0d6c455808f02fe214c186800302d225643a390f3291a18321adc017030a05bc0cf813f0a8605fc1ad83570d56160c27c91af1239160e00b854306b604fc2a4853b06aa0fb42f1831915d50d6e1ad895e8a87005c06f841586aa0fbc43e83f086b70614210816e803b0c349294017830a05bc00b8415002e150c29d85c90b6200746f3835b011600e42b4835320d617242c181ef1d5e40fc1c68051251632f47754583803a379c1ad808b0ad2067c851835320d6408c02e8583207e205c3b6918525f23bac06984031e5d160e0f9835b833e00746f390a306a641ac2c185c903da28f481f90231d5e08ec1c6802d06b517262a4853b0bca00740cf90a32136185c81f401d8b9200742e3819f0c3a48322e4c5c7002e06140b785c906320d5c38793dd2a761aa442e813f0bf2235a00ec19f213a184c81e40178a760d4c0078cc1002e0f0400e808b010606ea00ec5490a76179466088b1003a1c3c458c353002e0ef42a4853b0bca33042e48ca520d6426c3538aa32149005e2a4853b0bca33041c28353002e0efc51e808b1162172465290910d4a120c85248b19982005c1a983bf147a022c2a4853b0bca1c3c00e40c1843e085c81f401d801e00749c990a9018224dc4588eec994b152429d85e51949005e00b817f199d005e1dd85490a7617946608017194b17248544017802e007418c8ca506a20cf40684ccf87761274660818502de329406185110fb61f748798749199e1c14995896b90ce25ac62e88c4999f152429d85e50b923abc0a594ce9983061420c816e997b0354652c00f003a039c0bf80c0856308646dc404d856203740264aa384fe323a158c6c30a9214ec1a982b10bd217246f0819f1c7a100c67342b186aa01342698aa30d86152429d85e2809b067c1a9804d1c0a3754158840319b90ac61588ca4809b329402682b186aa134c06a83ee809b067c02682b08e4f1c9c36948b1843e22c2652c18502de1524361853b0bd210642e48e0093070bdc4c142b1833e0d4c6f282b11ba9252e217810327110f6621783d90f81105620884151295327e1f08ecc98df13f432b811b02e5241618992ce91df086476a481985922432322c8192741067e0cf88ee841f0d54107419f98de103491b864509da067ca7287408c8b24142628c6f082e19146374c9d865654ca64dc185123521f62a4853b10fa17922e4c5c91182173c4b34c9786aa5552278c4f11235324e059817298df48dc637891a991b13bc3a04c6f8e862412635d52b0a21260e013822e90470cf4411495b867241124a7d073071642824a6c31f2719250e627930a925f0c346dd48938e0a0c64449491d930a000c433491b86ae05ba482c46b11df05bc1ab9236911b173c649487d89f2178a42ec46b02de04fc4ad894b0672107c64d420f89f6083a41cc1511e8518ce1828cbe86af005c010863302720d5c48e4633920a15242a18021002e0d0c342863304aa1be409d8607277221f4488888c8c6720e448287010c660db61b6891b12850db61b6885d060a0c2c477485d91e647e449e892e86db000c1b6885d122310644a748f386aa02d427d83f307de171c2068d788c671c0434283431072241436285070a0618cc25b84bd0dfe1274355818711c2141c2a48543002e003c3038419085614343ee90f711e6257c04280d9294123ce47989592702253241cc9050a0e20e418e81869073241401080171306244436285490a8614ec0108017001e00741a1868518124654133813b0c6612dc35382930522395c786883925cd260e4828021002e260c1a18911827224441abc35306ae140c341849a988f43d48c949838042005c12a813b1812247648289118832244248dc979123a45843b449118a1e1f6c87991c512360cac4884905867e1c24430833f0e1205fc1a883150632241420c88411f322192482c709067e0d4418c8021002e095409d8971000624124c0c70912ef0cfc430491ba38a1e1c48d4971867e1a1415d82df12c525b6182900292c71c2496744578642115a471c8450006238a4afc35312be0e2c9e749618e0214ba4afc3530cf241a24aac347030d253e25393d52a1924f6195895f1243129c09494be923b54344bc49098e92494a1dac1110769241649082c512111ef628587bd18f523860ad84fb221922f6253953891270cfc1a8486186260d42411c31506a11f16208892e8aa3382c1a8454d8cb21c3c62044578166445a226d3f50f8a115a1b3c25904020b460658d4a841f02d41f7416f841e)) (q (ReplayFast.packedGroup 6 0x4c7c0ab8e591c4a1a6c07093411c710716024805919121b2436386c503a601c40ef81d91be21cdc0e28e3907320eae53f8111146d07160138d8500b20b94179856d29c239641f5827f1491070e17682f3057201b415d404980b23224024806d01b501260018049002a1b2427282f909b6134c6d683ab1cba0ebc6f8806f038618d46ad8e250c860a7c0e243af9b5a162c1d58e5d004e361402c8c8900561b1c36281571c4a1a7472c931f0ebe182c62492f31ab6019c2448cf50d2e08fc2ca8e50875736b401380590d921b141d5806700de33d46f883eb08061724728941103f10eae02c8c8901b7052c6ad405985ee136c17682f309c2374402c805f00c601940308cf5049a36b46f88d5b056e08e414f857f1cba126c23c8b2280b3009c17282ed09a60bcc270805901b60ebc1d586a30d520ae415d829103de48cc93e803b1a5e11940b983e4875f009c6c2827f0d5239621d5c0db00b2009c17284d305e613843548e5905220eac93e8d2f08ca4a0a1d5c0030d46397436482f309c207bc88494291b5903860138d8504fe1a7472c40db9c72016407087a91be2374406d86211c1d038671c8059004e361417282ed06a20bcc72e86af01c20eac15d83af191e37c42cf9314875f009c6c2827504fa34bc01e845924210eae0138d851ba20bdc36382e50d860ebc697803d08b20eac13a8667023615c40768e45045e356c10c82a305922b021d5c027075636121d7c0271b0a09f41d5cc8f038349046f840e19cba009c6c282e505da0bcc6d681f505720a8493e8d2f051e09f452240db81b646143f990c081b7009c6c2933d01c2330a02cc0591b5a490400181931c4a009c6c28dd105ca0bb41a886c905ee1b1c26d84e11be20e2406d81c10922167424682b50aa607bc35b85711c7239141178219191e2b0c1618ad0838338946f8838901b6556c72e846d28f629e206dce25029e356a02cce2501b6356c02c8df1023b0e241d540598006356c02c829f05da0bcc0e082b70d921b1c08e859b075e14c432189130aa50ebe71281c591a238e208ecd5b0382389401384db09c2397424a8471103607d474440db9ba2036c3b68771230a1f4c08e845b1cba162415086b5004e361440d84690cee14b497c80df198504766f883af023a394420181c48aff009c5198b1d0a62455a1d7c1c11c4a136c17682f309c20ae424883af02aa34ba08ec1c10239036e06d8df10b161b040e2c0d919e9036e22d8e5d0b120a842bf81c501b639422e4c2ed05e619a466a4577887212cc22e4165820205922b0c2030c8e0d0417d87f9004a019c2e383b5045d141600183410406099c4028dd302be0bd43248023297a507a278c2ef05c20a3a235c003014a5342056c003015a3fea1f2c5770ac1067ea6e819e87bf000c2b993f0876b000c1c9809086db002c916435580061a3c67643539d5e05447b5420f841e0f941ef8ee6841f42441f08eee833f2fc42518bf682df173c4d7413fa1e2285a097c32b297d04469d190ed2385008629786a706fd003e97087dc800704442788111001e000c0c3846b004204ba088c19f001e12dc007800308d6061c5788111027e20644a3413f800611ac0c3816f027e067c1a9892b041e1f1430694fe86a711ac0b7835306aa1f6c86d4355a1e643ac86b883d2705067e0cf800f06aa13040b74355801e000c28381870a0a25241da836c833f003c001846b02de061c2828af1129204441b6400f833e003c1aa846b0a4a146c289874105d61bf21aac91b001d00860cf88431919003e0cf83530042003c1aa846b0302149428d8513022e17243e487430e7d1f26235819f06a6219c3a1c5f50e8643c41fd908a8b9334bc696910c86ab000c0b783551266251c256850d0fb643ac30693a086ab0d54361800302de0084007818702b60c9427e85c912ea12b4a5995390a1a24943f3872f193a231406580b311ce05cc402811a8b9319c40b74415a1d64d3a1aac16f06aa000c50d894686ab05bc00181870b920d543e4832b060a47e420a94bf2a721f8c090892511361a2c9dc4415882a12b4107895c8fc70cac18290450e1618643098d788f93286c4c243558f921f6c8798355060a47e4479893c8b931f8c46e84ad0b920fda3f1c32904ba1f8c4ba8985095a0c1490f47e3883240a239fc10112e91cce28086f68e63037c1f74671883219062fa94f2841f1094107460d800617d44a345858a064d42156c5f5217d000e0bf8cc1030a05bc64d850f0fb643ac0018585055a24749d1876111c50ab63618cc1030a05bc64d850f0fb643cc15691c30b910ab6660818502de326c28787dd0e921f6c8798003062a067c19e920b040614ec3b080c30e6205ec8e28c7b02420b34492890d02ce4c74156814501b250ea2e4d0eb26fa239a2c2ccc1030a05bc64d850f0fb643ac001886727461d84422458386764c722a4c3372051150e790948920c514ee19e912c87db02cc116435b824e1c921abc0f902cd005e3828d6a80070d5c0c2816f002e10341ad948b0a9214ec2f1800311820fb462e951b12ce023c64b435b830a05bc0bf83571082005c2068f99291621921abc18502de0d5c0c2816f02fe005c206835b084a10542a1885710b613e438787bd129a23ea2a1c18502de05fc00b840d06b6109420a850b0fba1d243ed90eb0a8621044338f9927de) (ReplayFast.packedGroup 6 0x486c13a81a30fe645248c2837d0256111c33385710562385a1a4c1c7005601241cc83af0aba120c1ee83eb086237a41fa80390aba1b1c3619149230a0df409581a1088e09d43338571069237821f5c55d0d8e136c36184e118ce3204647921b04ea1fcc8a4918506fa313409584470cce15c434c8c79092232142e8846d18250f76241855d07ba37a41f583f58fe621fc34c8dec87d73e2468583eb029e34f21eecf890906157436386c30afa323c90d82750fe61fc48a491df06fa19d422383dd07ea349c33385710ab10fd61f580e51a810f762ae921b0fe6322c1fd83dd192a32441f5c0ed007a0fd21eec0d319963d2c66343af804e139426d84d309c2498c1d7808b0c42358a1d7c0270862039462d4399a482013a1caca49270229da0e3c04f038e00aa1a4c2191b61071e920855e809f00ac02781c7074a0e8463841c78056168c013804f03f20b9417981c7052229241a4827f07310d26a0e8c80838f00ac2d18027009e07e43628a7f05e60bb4024869905722964199863b038e0b1c53341c78d8a29fc3618a7d00560124172871314f6071c24286cd1446171c4c141c7903a209c87587b50dda1854287404f809200ac02780270b4607d40e386990692157c0e4917a86931b1453f82ed05e60adc52c84db09c212541ca8a78838f0bb4179802b009e0adc01385a303ea0b9426986c309c20a4422e81c714b21c846d2829f1aa5071e01580e5091d013e01385a303ea0b9426982f309c21d8c147845f038e070c5248a4d0abe116c02741c78ec61384269845f004e0bcc172828f05ee139436386c30cce15c41179233007603841f981c1944e28941ac8a22834709fc70e4059854634d2027c2f305da0ae401382e50522013c2288da503463952027c2f305da0ae46ca81a31c4100d601a85cd0b962ad201acb8d0b9e2af2015c02b0092013c35586c700920d2435280270d920bdc17284d309c200d402c856b08ba08bc0e08db91b920a04631845107462df20e0c4e109a6117401386c30382071c6b98d8107461c820e3c1c70432385c71f83a30905071e5118a1d04fe0e8c70e41c1804e316c0e0889f1901016636386c9006a01642a285b080b3000c36386c9006a50d42a9859305ee0bb47f6824f0d4a009c36281c700b235fc70d84831c9100d600194c500690e6662d81571ae50d2601382e505e60a6e35282908503009c6b1827f1b91070e01381c31b020a0467f41c384fe43e2070c02701c2358c650821f1b81013e01582f705da013c0e1859303de36dc06c809f04a5071660d89fd170a513c60741c38092013c17682f303861a7c15c41c38d921b1c917800300c202142d485ad0aa6007c09c404f80921aac027419b80c607bc93e404f80921a7c17682f30576013c08ec59303de45aa027c0d909b6138424a802701be03940b687cd023a15ac027411d8f9a0bdc1728027045a1b2436185e3009f14cc26d84e505ee0bb412684d30d8a138404f80591b8a1c448c58cb907ba38f201ac5a924e500ae024802705ca0bcc015804f03ea04740cd828f01be346c0138d771b7a0bdc27282e509b6134c36184e1196208b48a18217006a2af44d0876502aa051c08088071c2635242929567157638d428687dd21ee18a42b38fd0833704740158027009e07d403191ed1b7a000c01e80271aee062417b84e501b2037c671808d1962021c0118031042e03a4076819b1a921d7c0298004823b00ac013804f03ea47b46bb8dbd04fe38c408e80d901be03946718cb11bf6070c1ee95030ae238a208ec0271aee037c0728cb1069237ea027c02b004e35dc02781c5149209fc13e8e311a3600f43b18d49010a018c08e8d98838b013c015802705ca0bcc148828f007a02140318398809f013c01580e50385013e01580271aee01940e2804f04fa49f468d41c580ca009c17282f324fa0a3a027c02b2482013c3d486991c26134c2708e3108ba1144526404f9b320bb41798e350572068a015c0271aee36f417282f318ea07f4015829b052238c413f931f14921d7c305804f2482250a027cc750d921b146cc804f2402205c71a8e2d038a16546ee955918910e666cc85c90d3238d214dcc750d4e36a20e2c45b2485047601e801300ca046c6ee8459023a384a0e1c7ed0bf507060138c5b043231e2070c027038203846bd41c18432085c65a411381be08b2070c21d1931036e2fc85f516ad01662fc938e8093016464481131c7201240708df108b6036a070c0271b0a157401583992436055c3f98e25230a0382024c0271b0a044c71c855d0382012402c8c891cba15ec0e192411be20e6490d814b02a21fc46ad8d2f23be03b49698e5a8387044c72e8e39004e01646448dad03f20e942e4411380b2322408981c30d4639720e1c003038201240138d8500b2322401586c905e613843548e59263e1d7c305927b1b5a064c2c991090f4907060e181c10006070c0c98059004e361436482f70d8e0b9417981c51c72164c2a9856d0ad6538472c83eb1c8a3744117827f04322aca0e2c0591912071406d40e181c206820e2c57d004e36142ae805919120e64024921b02a21fc469791df01da50e472d41c38536009c6c28059191200ac17682f31b5a0ae415b845b075d01260138d8500b2322401582ed05e6012414d81c3038a36b415b806f075f37c47a6876d230a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c4878d251a261a9c1a8455585d6064c00a801f032e1552317c00d003e065c0c88291051e197c08b458582b61b0c19291188aab0adc1c9d48f05710d8648382c912810bc616e82b684a70d04101825302b60c8417d826d04de196c05380b900450676209934c828707348ca407182ba057c011836127c101a6390833d06260d44101814300d2138c17884dd05ea0a3c1498191034a0e4c282924f00e21a640c280b701aa038c126806d0936067429d855508262a122aac411117a296a0ceca83151e104429d4069833a1064101872100d20cf418991191ba6050c06f80d501c60a04126806d0a7714ec73d81511e8114ee0a3814b1cd90a1612983950499067619e831306a21c3c19e82030e42440c034819d0c5e43840d98dd3008602241f5818502fe2a5ca308a9484530e1c751419d80d202dc0a1806904520a542b8833d0bc203542d240698e42201419e910304060c4c888822d036201a427280cd259501a61898203067a347403480cf0cb501a690580690a75050e101872106260cf40a18d9b05ea0bea038c06b00e209320a1c33d0406067487083130e420a1417d81a5051a135427194eb0a0a01046e9816b01aa0614071824d022e117425b9147067a0c4c1a884c30d56050c3a1419d81c61c842e38025100a010419e816b1ba6080c39f85350bb615ac06a824d033a15543d2916b228e01b41e18185022e1d7c3a185850e811d7e2c38c5729851d0e52c8a7b117a29e22aac73f0ad61d0a0cec203067a0c4c39f85dd01aa09342b585350aaa1c842e38025100a01046e9808906a208a42f6821104ea08dc0ce874381be32aa0cec525093a0d1c8b5914707821d0c1308785230a06748db91b901151d0e2438a7514f6107c635474194fe29f4a0589908e7f0cf439085c7004a080c1898d1d0082374c04485bb034603540f1472186260bcc01382910cbe1c8239bc1f510d11c8619e831306a206140bf872105e6009c14886c905ee1b0c35386a50d321cdc4c180fd04591cde1798027051e03e414886c905ee1b0c981873701c2192492c80df01aa045c98e81fd00264b2a39bc63b0d921b0c39b873f1b962c0c2568af88e7f36e4709861d1c2d1cde41f89ab135e1144256953913451c8617980271bf11c4613385050d8e009c4c1837d05211bde25887bc8dd3165c21491768b8b082c2e246e3a1ea470a08fc11f0df51a5e348868d013d1a4e182936d069519d69e382270f0d196e101865a8cc7080c8ae865b849a445c1ef822c8c9b1d2487b94228c6b03e4aab460d89de195c2bb460b8cbe1ac22fdc74921ee20b488586d08b93140427786fb023e1bf22cfd34523851136082844c8b3b04a43dd42278f861d5a112c225044e0bea2cad31f0c561d7c94086768aff0a8c14f90128a833e941508f90869314fc13385410a6a0d222bdc5cd0faa2094413877b0e5a4d2c713882c8abf0c8ca3a94972296175404f411f8b2a452c2dd811e8abb1a143fb455980d645e22a9c5bb0b2e027a2a8c42f08f9079e27f81e68a67530428540038006535a296c0031a31139e001866289cb000c70f44db800652d2269c0031ac1123e00194ba88f7000c6d944598006193210dc0030435114600192de8863000c67643f58006196a1f5c0031a9d0f760018d28875f000c6c943ab80063f4a1d3c0030d25022600180888733000c273439380060e4a1cac00327e10df6001847a8693000c65b42ed800632b2158c00322bd0a06001937683a3000c9b341c7800644220dec0032405068e00191f2825b000c371411f8006047a04fc0030aa5008e001802280bf0c4c2a840598a061a0c37b404f807e06f2024c2a100b100de0138d8304fe3952015c04f00561a84024402b813e017c01580370346071c06c87cf1e7204b41d38d9c825b009c2d181f505e60bb409641c79b220e9c06c8c5e8347037404fc05f005600dc027849d0b46012401382f705da0bcc35086a7057207d4126809f0346009c17982e50522071c52282c914ad068e17b82ed049a009c17982e5052212743628d5f1b123694668827f0a4a291c52a8a3114a20cb411e9044813f0bdc176824d004e168c0fa82f305ca0a4415c8713013e07446af8da504fe294421081a283a3009c17982e50522071e01382a11b9a360c72a8cf104fe08e4518409f804e0bcc17282910d8629145318a6105020c2c30e872680bf00dc01585a3004e07d40278049013e1b1401b8a7f0d8629f4027849d0092009c17282ed05e614343ed87dd21d643dc02f86690572296462c8a790d4e12dc148839480bf1b1401b8a7f009e127428687db21d6017c17b82ed2a3e1ba4a1e8a3680bf00ac01b85a3004e017c0fc86c314fa013c24e804905ee0b9406a822d1446038418785c70e4e027e2928a7a80bf00ac01b804f0b46012401382e505e6017c0fa927d051e292435381c2806f00ac2d18027006e07f40e3809f0d8a0eaa01bc02b006e0394998861727d100de04f8036838f071c0159241188500de36486c5006d071e0159241189d068e3628a3114aa1524528409f8346071c36d809e838f013c0248525034600ac92082f705da1b1412980d901ba1f3c53f8a1b14f5068e01585a3004e0bdc17681fd27f6000c36386c9032607442a986c5224d04ae0769246809f071c027802b069249040138d730aba1b1c3618dd9191e) (q (ReplayFast.packedGroup 6 0x1f8c1b0830b059224ec8fc892c872300dc2a5853d0cb2178c1f881af072224ec4a0892d07270c3c8fc43918842097c83041af914a22fc45d88af060a47e2024c049113a097c467404984b609744524037806e0cec16e804902fe0a72040c57f0a81012601b82dd0092065c0c8833b11460a4419e88cb067e248c2a585450a7a19640d74049810201220d7c6050dee178c9e240e1861e17343e24049809200dc19f890b06760b144914049806e012419e8390809306bc3a486bd006e0cec1938393009222fca5489068093522c0bf87490d7a00dc193804901c252a447c40e181c200744234393923e23aca45891727ea05fc42441af832600dc41783270eaa05ec06183270dda0d3418b4081806e0cf419d833f064e1aec0d7890b1186248c472830b0402099416d8080835f00dc19e81af0723231c19d833d058a232a0d7c1af27450c5e2f68543047a08ec78e429b896254e20d7c037067620cc3ad8445105e1d2401b833b266605fc63d884881c3099435e947d01031d548e24049806e0cec45088a3116620fc9fa91f50e8d00de14d82c301020b94361854b0a7a0d442f1803723da1cdc44a88910b9a06bc7cc40378a9614f436185e30056064c00681970d4a1a7c2d782b910d203844398879038600dc095804885370204172819703220c5c14d8350862f47b404082e50d86065c0c8889502fe0a441478739107502060ca819701020c6417d84d5004a171ca964081872202041c983168f771bb4308850e862f22fc18b883f0626228416188bb27ce0d7239bc19303221cda1c9c39107260202210c5cd0b9e2592040c195002a065c04082fa87270d3c1c8839301be108237bc5cd123d10860c8842111de3b6c210c191043e08747f043918f760d440ca8197069e0e4417d4393804a44643dd8393062e0c4c17e854b0a7a0d3c8f687c90c760b0c2d785e30fc61bdc42f842110a11bde8f685af0dee4f2436747d3a79238423e4d1ed0f92152c29e82c30b5e178c3e987e3920623c4210c0e5084242a237bc97f12ae108437b47d3801a007c0c8811501fe1f3e7bc827f1e9d1f264318083030a214442f87c5884235e23ddc193032207cc1c9c31710760c4c4398c7b0e8e43cc8e2839310f11ea60ca8197062a53aca7282fa8f13177c19194ea8ef703fc42c47718bea242a3a0c015003e04ea2c2c8ed21be242a2a7c193032e43921c9c193002a007c0cb833b0726064c0cb88f68587060416186dd058606040c2854f003e003408a80150ee203fc47c84c10ef604ec47e812902aa3f022a7c2c3030a0604383877101fe242c2fa8147240d0b0e0c081850ee206040c2854f003e003408a82c30b0a0b244a08931105a13ac3a390f30e821c1c6e589450c760ce4934953512691d06260877b0e8224d42ae8787067225123bdc4eb0872117a335c4eb098214a22c2c2c311f223b448384eb105a1d1c879950d11fa19ac934454f8586064c3b8854f11da241c195926b0aaa048409488eb08ce23f22a7d44f06c111168e288ea8587041426084bb098a0b0c2c280150a8a0e04006854f003e111408d84ef0d8606440c085130a46061409d86dd08c2037c06c816d012213a41e487710ef623f4476842f24ae04a43a38cf90f811dee9fa874b059209fc3e193c712691dc63b888468dbb040408188468b0b23c40c282c912511186230838d073e3d7a230ce6b070e39b2161c10509820b0c47c410583021614006801f022a11843bd8105058706141648930820b041425784a30612494c3a390f30e1a06143c4842901ba24a416191c312261b7446a478989de14a42f884ff12f6471448c932b2386030c46f86dd86824f82082c70d09de00543c486c30a96006c0c2810509fe14a436e84270c760f5487f844c820b041400a801f02763d0c09482c912691dee3bd858488c31c3427784608ef706143b8c2c91099118632b84610dba54f23b6c4230a511d06a69890e8b0b16140c08193032e1db4345874105711db6475829d063215523a0c58503020b74193877b0e8e43cc3b881931fd6119a2c2c74111f2064c00a801f11fa1db42c28183064e04ec2aa859d270e23aa3b6c8470e8223e4386876d0ef61d1c8798ccd11d6157403b890a8ef7211c3a088f90d8606540cb839105f6495c476833b0ee30a74475476d85ba0bf418c88ed06561db448487548edb064c0cb8ccd02f238ec4754741801a007c9e681150e811d961e593088dbb1c34277854b0a7a1b749b584270bc91d0e32b92688e83195c39fc4c108c51c862819442853b007c00a81390539155616282c711d90a7600f800d0c5e04541c88193032a065c14e855505f60c9c16282c711da0cf419f88c71216049c8e28f3d0eb60a844198f3f04761bba2aacd03053e33ea14ec1470c5e0e440c98195032e064414e8d351f0a0bec13e8327108e05540808f950aaa23e214ec2c5053a18bc1c88847058e055408088ed11f215540ca81971a8a0bec1a68fc08aab12dc26088fd1242240a1c8c193001a005400f815b0c5e04542aa81390e421cfc42381271a6633dc150815102aa04046aa8c551a8623e43d480e50d46130c69d8d3f1a8e0e44478473f803e00542aa81390326064439f827d1a620a7c6ae473f9a020a7c67b4721803e00542aa8139001a056c317811505d6064442488eb01fe33f467b82c904fe) (ReplayFast.packedGroup 6 0x13ac22245c989ea1d0a0f3c4b303cd15de19d91948ac313ac2bb412b808204aa0cdc3bb03350bde17482f68abb1c1c2ae404f8ade013a2a7c2e513050b4e2eb8ce0843f0eb47fe4215843e0852131c2d304c5152e190940c88a30d0422843af861e37aa17bc2f7075d151625b845c87c7140c34b86fa802f0c6419f8016823f09bc31c40178e0a047c00b43178e02027214ec33f0e120952115c2c914a5065e0c9949882771c0c2e440fd8646177c9a440158ef6152c2a28193032a065c0c8813b002a0c54a75822d0b8e009411580fd0722181419d834d053a0354161c3171e7608e4816429d862a06540c888cb07da0a72115c195032e1b1419f82fa81fb0c5407e40158ef606540c8801529d64384191832107c60644118808f29d60c844268323128231443a88829032a438402486290c76513c49894ad0fba0b0c49d800d003e04543b48935096e118a00ac13b0ef606540c8801504560b7411680df04ba5314437422b8b8e00940ca819704560e463619472845706440ca83ed01fa0c6c1648048802b171c09d877b0722023c00a89411c2a02cc42640158456171c012819503220fb406a8195032e1b0c17d8327119e005400f81870a9e1d041a18703121e04e4909454f8196233a1c8c5c70ef606540c8822d06460c8418d8941109a1f4c476413b82761dec0c9819503220e4418a84898f52078a1c8c191032a0fb4426854f12820e442448751125a20a405b94671c21153e31a818689130c441c88751105232fa1c8c1950322314463d808f221e23b209dc77b032206541f687ed032206541f683470326003400a801f032e47b4a62808300561bdc1c881150ac2153c90b8323056e1a6c09d848908c51fb616486f710e51f8e1a282fa8f53035411643ed86420fb23bdc01b10d114f6995823d274103f62a5853d032a064411680fd29d500c601891e923b11d064a290ef27451cde3d480368dbf0cf43d446359dee0b0a317c5f7240d189631293a08093012447643e385920122145c7490fba1da2024c2b700921b7c48189070c5e0a2c3ed87dd21e61d2487b90d9219603e431d86352a1a23f2145c737051618ec6e583e321951cde006801f02290a2e317830305161cdc0b4428b8c5e0a2c39bc74721e618d43b488fc8c6b10e425b92690d1613343f2849485170c0c86c83e3051638421f1c81d21e6051c86b428b8ed223f4a1184f307c60a2a317c34707210f8e1f1850e856f1b7c15b82c911f206bc86c87490fba1ae215bc0490dbe25fc481944f12dd012615b84bb058618bc18d87370dbe0adc161862f05ba0c6c31a834705861c1c024832b0e8118d61a382c309fe064412a877b009218d23bdc77b09da109c29444218c7610823e4d3a50a511dee4b488b511851d060c886350e8115063838254856f0adc383850125621dec161862f06360cac1a395310a811f16217844c8ef70adc38382b70aba0b1c48f42b7858618bc18d82b70e6f006c44a42b7856e0b0c317831b0dbe006c163873710f101260c981950092515c1274635a9b64a1431d87950c6a0a5215bc2c30c5e0b740c98015003e065c16382b712451d06a988741032e06443b8c2910e720a3a39bc32d0606064c0cb92310e6e0b74334919a8e6f064c0cb81910e6d1d0618d88c28e6f0af415c812105ba05e4147875501f24fb215bc13b056d1bb6a3881788dbf1bb416186df0def0c6c31746ed90c60c140ca885f0dbe20ec8fc8855016e444416488468dbf006c41d46dd8d5647b22c2c6a523d915fe13e80348af7109c2f84555a6564c1c9d044839d7e3f040a28f74888b13fc2598528884303e487d4361847e08f4807428b90aa31ec47a41af8dba1dec47c410589fa31f200dd4c5006e064c0ca801b009203641268251068a515a00dd1ed020a1a9434f94c5002a007c06c801b027247b4082869f0b5e1a94a6280e501b2152c2a28193032a065c0c88647057253e41a182c30c0a06bc20b841912a506be0c8808b2082410c13f8770803700dc0c9800d032a00540cb819100360af4040890f11460e44001829129f2212418f824d123e232c100857a820b47b42d794c5006e064c0ca819101b206bc0828049049a191ca7c8390820b47b4a6285af035e036407280370a9614f40c9800d003e065c0c881050bc6179462084f90dc2253416e82fd0722045415c86850d1605b4a4a8584820b47b4a6285af035e039406f80370326003400a801f0322006c08286a305160d841c88003052a18f408b84b707e21d043e6842101023e84250824908f224621c8c55507210d868f686a30326003400f819703220ae415e82dd29f20d0c3a086df05860d84a3c8187061e046c6548585084252547ee428b8326065c0c888a50a820b2415c94f9114104168f694c50b5e06bc07280df006e1ac40828531115104160c883f10516108431e81051882061a145d05d1fba40fc825839b090506be06c80e501be00dc2a5853d032606540cb81910d521a6c0d784450c5e196414582dd0bc6093415c83f1009215042108f571fba40fc825839b1f11150645282c71145111601b82c3030d06be06c80e501be00dc0c98195002a007c0cb8181035e0b7418e824d0572012409c8081072323ac164890e835f00dc2a5853d072215042f1844507e206ba2a0c00d003e31ba222c0370a9614f42f183f10842))) (q (ReplayFast.packedGroup 6 0x23961648a4e91c70ca45ab48e1861647e243dc87b0da1237e3fa8bce91bb277463d8b648b6f07342db80c31b55235e09086690b062c4a46ac78f0fb523462c1950b0aed233e2fc80cb238645c40ce477186360694133877091971ce414848c7865a097486e93a28abf09742af8454918b184ca7948c388323e62062c053018a03ae3a490f701d5230619a8419019652da075c311105a05a465f80eb005e4bea45fc31304ce232440148bd8212456a45dc55f250922ce334858291630ba471948af85ba38ca401c755105e447499786690242160a37ec30504ba200a21fc43f00450b8e28182dd05c61bf49f183e29157197c96d48a98cbe3192452c37d057921c613788708cfb1a1c33e80228dc30c6438286e0887f10fc6c348a38bb61b92450c5cb04ba1a4a121c5f9066a090a44fc3211925227621291c89137226c380805904aa16ec1a28cb291371c049c94899884a225626883ee91231064a92937c9117097437145458872195c2a2488584be487a00bc4f5002d22061928316884343dc3a4882d084218a2426c4ff109921fe1338e36834744a49f181a290fb1c3429747378e6e18ec66484d10b8e19b48e4487b8c761b4c2e38cc890f310a42f848738e1a14a2437c72f193921a6395840490cf1d740bc48658252218e2fa920690bf020ca29485d8b8e44f23b6c4ed0ed9216e2e58e1090b3140438385288f971f2c3ae807690931d548e14847862647da41dc31f0cb23bca415c16b290e046a403c19126391fce2c980228f770d040e6824f05de38da29ed0f321d614f23c4c3111af11cde2798dcb0c5203e441391a925711cce2e980228e234e0441387b50d710306a7180c08dbf369c0b446dd8412023234bc1551cd1161602294128abf1e5c3da879321d60cb43dd869280971c2402545538e0e1cca282c0c321e1139e209934f0bea20aa26dc5cb0d2511ee23d80ff020627d223dc9cb02022df20f5c1eb100d11ae2b885bd00450036006884888b300344234451801a1fca218c00d0e21005e006801687c700341f143f5801a154a1d5c00d0d2d0e9e006855e8277003409d4253801a094a1a4c00d06910e660068504815b00340564355801a11aa176c00d06a90ade00684e68563003426d42a9801a11ea140c00d08b1086e006821a83a3003422841c7801a10c20ddc00d07e906be00683aa832b00341d34193801a0e620c8c00d05d904b600682b0813f00341404097801a0742024c00d038d00de006812c8047003404f401f801a008a00dc225037500560a481531cf1003636f8015006e006c0068195003e064404b8193222208b408a8323009206bc0c894911eb906be01b81950036064c88886df012e064411683230092003400f8115002a1b742c28463035e0adc7ad89410c7e24c20c9c2a9006d025e01b81930322025c42c46df806e006c0ca819107d90aa60c98191012d005601b801b042200520cbc33721f900de42d86c3032e21ec01b87370dbe1e24193833f10de061444288991122107c814419790ba065c44c883b0656064c1a5879321e643ac2aa811110dd065e42d883b0656064c42e834b0f2643cc3808197202a21e486b82a9199a4194341888a907706540c88301060621a41f6883a90bb097c00a41978686065a42dc89510ba21ec195885b2a6221a242ec895032a064401b8859062a023c11785c702fe385441d485b860a064410880150d260d2c2e3879529d652b4190883a90b306540c892a1006d1b8e371919290af032ca5c48558cae4b6a0cbc44f0d0a065a018c0870061214e18787d90ba24cd2428d0eb21e605e49b7911c909b10e42598494909706a4651484988b2211e27b82b124d1211627c86e489cb06c427242af83f600fc0fa42ab855e0aac17d484384da4ea2420c67f04de0aea41ec63b1b7d206e35885310d6d206619294f4900f00fc7fa47eb865654c2388c15d05020bd2331c4a705fb10643de422b86824f84101824d03b2198c403881905ea0bec18a82fd04a6457438887f30c8e08ac5388a47131e1fac2ae8a6f0832436ca2791f91af21f745358a690b8e1d241fa88408fd729c4539833901fe54d493587eb14d908ae1a093e1040609348ae87110fe6191c115834127c2080c12681d90cc6201c129915d0e22191c40d883d1086048493348439086157419586ed14a1210e19587ed21ad20f6195855d0d0a266415d87ed1fd5206e1a093e1040609340ec880704a64574388864710360d049f08203049a45740ec86630bda20f49038e330e8e051c416483d86824f84101824d22ba1c44323883c908320b42798e2b28c920fe539883d8592295240cc34127c2080c12681d90cc6201c140815d05f60c5405b808f04a6457438887f30c8e20641158819107a172c3a1483d9032385440dc2c9131520665388a69131e205e2e58e14900f0d0436386c522ba1b24101824d224e068a331c34105be09b413782810cc51fce1a08203049a076436183230fe60a040ae941a8fe70c8c361834104060bd48cc86628e230c6c38847f18a061a0c38083450df51fb6182875521e643dc3c987db29060d2c30f850e8f53053c0aa951521ad1dee1a082ef04de0a123a1c2c9149503060608ed88aa30d0c96e449f893e1542112c027044919e61ce86788e830b9c84646f784b63fba1d7c25b075d18d60138c86888b) (q (ReplayFast.packedGroup 6 0xab43208a1b118231ba587cb0f18f626f2637c29d16912cee0bf8a0695e32bc428642ad883e1904649850f0fba43dc3ed90f3055a2cec0bf91c518de2c9a59dc641053a43dc156833b02fe330465e8a1b16762d72660c33b05be0c547198cb4997b099c7198b5d196a23e44e34cb98f7243cc1e5840506d2124424b842d02421f0416b81789497292c8e28c6f90b626da59dc85b11c226d2578c4b118dd292ea9c8b26926754e44f1489980da04e21b0caf106c23c7c11d8f188f7b16646db42ad855a2264320948b0f7a24cc52584b1095a2cea3dec41f0c821c3c15688990a0e10ac30490ad02fe17d42fc87bc996f278c62e8ace996b2ab444689c6855b107c44c8641097a1c3ca458cb5291a143c3ed90f30a9232dc25682ac996f471459042ad8c120ab265ac70f29160c649678c9316a212b459447bd9652271c48287bd16312ca6a9c8b2895e3410481282391e61226614e8640801f051c00746278826189a05cc1bd017115ce2798898803715cc00d493d8c3e2bc2144c28912792476380891c908f0cec4234cb186024a624a5c4a3129529a617f8a6890e319fc4384caf8406191a0a1c34102850d261a083488c9b0c4432642158d760852038c2eb00e10e6618d83989293053c4a44cad895a54e264bc2c716c52eee1638bba963f2dbc3888be490af0b145b746418832215c6498b1f192e190428782c90fb643cc8e287dd21ee2d245948b1916ba099c47d90cb155a18ec6398a42992f2c7c649885725de0b2464b8ca18ce22c6264bc32b0a1e1f6c87991c50fce1cbc87583250cb24d7c59482672a660a4455681a514852c7e649885714362cda42bcc970656328442b850f0fb61f7487990f702f204843fa82c9195a2c7c6048b0e995b0b243198ca5964e302458b4ca1992e0cac28787db0fba43cc3a4817902421fd4164885712d21c845848b21258e495c4db485790ae325e64b8c93165a143c3ed90f3238a2c6c59a91f911c20b3458581790242302264dc50f0fb643cc39e87dd21ee471464ccbaf0fb22b0239ed1c5174d026e39e809a992f324c28787db21e647144b48b1a992b1c0402c42c182b60d0c34a85031ade1b1413392e7021a041c74681bd0b3204dc1604543834a46540ea85429927143c648c4530fb5323e1638b08991b0ca412c92bc8c4f17e43134c8b896e4f7a313c5cf04b6189a644c5cb160d321e2428c2e990b483c32e802299031aac0fa41bf85520412021c1bf008a010c0824c75896a48fa47cd0f711f100fe01f8c74814f06946558c7503ea018c00180a7070531d601e84f122dd23e69ab88f88a8731d430342c38586150a63ec1bd045918162dd858d0c0931e62b8829698eb081c6cf40bd840602f4101912b039e071ca2c893098e3140c378849a84a7078c0ec825298df47145dc46d98db217548434c6b80ce4592633c1551cd9318e2b5940898bf0f4c046495fa4ea257a62dc5031add3166a9c8bc298af052c7d8495f92be181a62ac23314ea1782421c1351085314ea0b8232989f4c942484c4d84060c549ad913c9893483c49a4697a962055c34b44e38a6a3c52270c4e309c1310e74b814f1cf12e46715849095f32be49064b65867a080c18a913d14ea16942f04af995e2426c30b90a295e3184c30e909c95d705748be4aa3a0be08c21c1c1a51b1e44420f4c38303d2125a53fcf55028e3e7a0a2cf671d5605147d84a77899e251c9a3849094eb08cc2b9822c8c6318c49fc463791e62512233c1d9026e119a270c4e10c6e0bea05cc01f01720232249c49b0d42124a535c3830d561a7c2c99167092d29a6185830913dd29562588532949f10e425b90049497107c2a4488391061ae24fac65913ea314a2d0c3750b4128c6133868b06824c7414989f5a66e472a4c2c5030baa176c1f583ab2345260e09b8135126125fe91791ca8c7b241c31e410b8216456a4bdc439092201bc91f4979928a34224bac63b0ac525ce27c82b692df451486d496ba5b61ce498249698a061c04958496797b627949fa8b6c92cb057496148a3864619544514931926202ac00f429f853e407a4afc20704651f8e36282030fc52576920901e92b308cc11880450379255e1f5808892a704dc09a801e9293141c997875521ee432c31d87150d61251e26792d08583099c16049458bba175c01149319262007a1f9c3cf07e5250e32c837e92831a64149493d804e46ca49dc08d09b20f4c33e49378cf24f3a49ac5a70b56008a499c4b1095a303a498c1bd24fd02e605380b8925b2fac5f2938116dd24ae1bb83be925308b4118856b205524960d2911104621b546c749238026001c08d491f8b1a0942077c15b040620ac0778390813b0c8c04e491da92e064a36fc3030dbd246e0c99528923312b438540b98172007a48bc26d003d243e19287011882429c10d864b121d244e3809497074e51d4487c1c70d0254a2486c701074d242e33d81c6917b10f445e49098bf24862483c5db0baa008a112c2250521206e32c8cae833b17e40ce46b78a723f8a255c6b1103612ac35b49038b8e38aa471c32d11c523f624289ac8fa31c7c3e848fb8a1e45143ec48f98e9243a247bc5cb0b9a2bb2211c423097e332247ac2c7159123ce363919891e303fc0808b908c7f18fc8ea48ef8662049c080926a91db13b421188eb898a2162473c5231d7d) (ReplayFast.packedGroup 6 0xa4a284c6c30731132633882ac82374844a22811a88ff160c2bb836d00da485497e42ad800a152450d817f17f6129c20f85090fbe1d143ee87b10fb61f1c87982ad124204a4a9c93eb064e0b345d880c323f2212c6008add09fa0c942e7853101f205cc04783e7099229cc23f8669294114c609484a702b201d453981cd285a05dc0fd853117c50d6e1ad8baa8b93471459145498a0e15240c380050b92129c32b892112660b348fc948d1431195e2e484a70a1a195c372868700d232da372c5c9094e0a1c59446578b92129c28687dd0e9231ec62e90f70cae08dc42d948d0e79195e2e48657050e32d232bc5c9094e14343ee90f710b61d2463d8c5d062a0a1c58c873d12420b34929816716a203e433293728b93284c46c87db0fba43cc87b91c510b62f44a468c3c8a930014283818705f2172420f88d90a921f6c4e090f3238a1e3c4ee45c98fde1b94256841f11b2152444687db21e617243b091c5159117262e486568fdf1fbc46a88d88fdf107c46c85490fb61f748798749234e4cbc63d88d68e7b2e8c5ae8069160d195e32b8127083e1c92372c50d0fb643ac19c953927a64e844ee80c30bda107c2a4888d1646482c5644657979e1fbc4ee45c9a9162d2a22cc07b01cd0be619c8920855b2cdc5fd8287866a248212bc1af05f20e62002c73d11f60014156828704ae1fc422c832b058e2b14a988bc088b31fc40da832b05922ad4a988b8c84af001447d873d055a0a1c46d825708b22eec37286b888b34a941444257865606d442b894904ae11645798c2304be246222cc2c919622ad212bc32509fa1b0c1a0815b087212dc32b85c9237621c4084858f27ca179417b85bb01de095c0ec82ab08b202b449d494986562524617953115e525260da894885130b2464b41b58d160d040ad831d0692099c90792e908ce203c011813503a24abc0da801f05220824144494985921a2c5c688d50a1a12744a44287855a23ec14387f11aca17fc1d54287855a080c47d80b30e7a236c002828707222c7a143c2030166141c38a8b1f040602cc1908233075616ec29f8123004e056c1a0868b100a516c17d8985050e1abc35884bd23992c7e16482c716c6444452d485786020bfc55a473d855a001446d88fb163e2e9c39e90f30fb61ae45f292a510ad2c7e6328bc317d6056c0d78985163d1ea6a9c8ba6801f0cac3d4850d001e52fa632c7f114362fb24edc2c713b52f0e5f588c315a51b963ed87e721e61cbc39e8c9d0dc923ee46d92ee91d31c3c4a648db800a286c0bf829d140e436c3ed87dd21e61d248e28c7b17862e3ca46831304ce2324617487781f2199463246e5a38a2b1236ccb6318f6276a320c6411351088e2e7825f04451a3634688fb111a2782346d141159915464e4885b16ed10b65d788e116bd07f621687c0835706ac0fe454598f61d241ae44e18fba236216ac2c71345088e180911305aa088a0bbc1cd27720ae409081770e810f8e1a091f687570c8405991170bc204961908203016629d2091c20307d9043e0a1933881df043c084809b819a033c00f400591b2151434682ad0fb61f743f390f321ee1cbc8e2841f0136435c3198c9d29720b240028acd0fe23302002c123024a1f6c87991c50fba1ec40b08321040602cc88b85c701de444443b800481df23a4002409b8a8a1f6c87991c5083e43ac64982ad01de326c3f8809a81df1a342a287db21e6471464982ad0642080c059911714ea03bc3ed90f3238a43ac2f085bb1aca026e9be8bb0800b031c63f8033000a026a077c2ad04060fb40598105008a0c8488b85d509fa009c53a815b14362ec4281834507c61b941d584e101de1b6436a93592346004422e88db22c612d48bb8c708a8b23642a2832b0d1a0ab43ed87e721e61cbc86b817b05920484061884b0d164ee4974953314391516156868d0aa2324c4b484fd0a8a286c5fa835917c629cc65cc1cd010650b21c8c391064a1b0c1a0815b01662014077810487230d040ad820308a20e444698917819a033c48b45518d1a324c1568a1b11b21f6c66187dd21ee1a2c20c855118022fcc2818d650bda32e425e835917c115460ad88fb198e255c56e831d25ce4ef42a88d64998f0d040ad8321040602cc479911714ea171c14286d301860b34a5b4cc38d1612dc9528419130a255c60085031aca17b465c49858642080c05988d307da445c53a93590bc216eca2d495791f62384558484b8682056c19082030166115c4798a7505091a3664992ee87c70d1428193ad0bfe0f8c37d868d0c021b0c10183230dca241c425939a8dcb0c8c1a282031ba6255c26a802505ea171c05790e10dca02240d98653038d255e1a28203130a495487080af0366255a649c17f1925330650d8ace997b31ec62e8abc9927324c156829d143632f419e8cc10e1e5234430868711b1330644688d9160e1f74034874918f62e8a65eca1929165234a6f8932996f1f6c3ee90f30e92471465b4c93855a1fbc14e8cbd192643cc8e28cc10f1e0e4c4d94cc18726268a65ec29d067a080c0348cbd11c2275265ed45519271f6c46c49f5824e0cc437646878fb61f748798749238a31ec5b5463d929a1334267920f0cb2522c18c863d10c21a1c17386af13ea164424d422398ba02641114c6f80fa07da52ac9cd058a276a20dc41b14a9190663d8ab4855b)))) (q (q (ReplayFast.packedGroup 6 0x163c1ee46418a8a2e221b8c48515a50dbe1b783710fa1153e2a792ee8c4f54345f5460baa1a0a1c596455faa1a2dba2a7c005006a094c2a787690fba43dc2af860b140a121414389a900d226f2305c26706261da43ee8749006a232449082cd02ce494c07c88a91841157e002803504a6153c3b487dd21ee1d244908287059a2c3c2af8c7b02d22e3404784850da62174320455f84a600d45028485099226a22a7cc271402220c60e854517120c4c13388c90fba143424e87090d0a182a129c0350abe0014614825312222fb2129c005006a157c6148253094e3162129c005006a157c1298c2916761da449087dd059a1d249298c7b02ce308c43b8b8e84a7001401a855f185230bc3b487dd21ee321c57983150ed21f7487b87db21e6129c0948787050e533c1668b4901861b4c2e391230a9e094c503447388e62f9a2afc2f90abd138627089e68abf157c01a80050ce22f9a2afc55f006a001431382f9177a4714879948b0fb61ae460e4627a91a157e17c8035000a309c19c862717ce157ca9882c7168a2bb45de945d1505189e0bf82f9006a00145008c270622003c5f386271016195e3a387490ea243ac3ee88292742501c28746278622256c39385f711ee502c5a2457f97120b242bf45f38f1e2d122e4c2c9171115fe0bf8be689c30b244e64473858e2ef21ecc3d90e8d10b618c92b11de64674266865524f24e9a1add19d106e1ef460442ad862a4b3a0b9c2a902e50656337859c806b0d6c00282ad006a0654216891111b21f6c3ee90f321ee18cc2bf84730e0231043258655038e4674195953309c115fe64e8afe89c31fd45644473859211cc9638ab9191a2c4a239caff191a2d52216c195006a0ab4002842d09fa4b1c489891111b21f6c16490f323862c4a1adc35b0f2d10b648880b3064223643ed87dd21e643dc34384730756445c2ff85c72906237c36283430d0a212c067842c88e718cc5aa442da3461334208c203064202cc09180cd02e60114575801e86b71ed446c4195806a0d1c9774035855a065401a92c706b50e4e6668ac086b70d6c977419586b600d40ca82ad000a4bbc18e8393094e14343ee90f70822099c6048685106e0db4036921525fa0a4c0a1863b0e5a172c366439395ae0e4c5fc435b806a260415641df8e12218201ac2ad032a00d40ef835b083700143808c41272619542f285bb233a04f4253892102520c9c7e0869d0df10d6e0ef8195006a05fc1ad4411aa7232621adc5e7094e14343ee87b10fb61ee487982ad0dce10641e5895712424faca9c8c9b15b624fc16b80c9018e173c9668c7f086610d4019871f10261a14124867308e617cc20241df806a05fc002835b000a065401a817f15ae0ab41c98bf911b229b43f0880109fa0c943138b31039a1c048ce8ef322964a9c9df40358a0e061c0ca82ad1126001415681df050e248416684a70a1a1f743a490f7006a195c3ed90f327d6030c16b95390f720f2c20887c10d1a1c242f38685233a25c4a5085ed06da17ac0db840508e64034124857f1f0500d665e8c7b006a38420efc1df0e0a106a20fc8f1139e040c504441b83be0c64967841e83bf23643ee874921ee077c42d88fc83bf32f45084195832a077c20d842d000a02cc67794dd02b60ab41ad92c709c2080c1a28125075644441f5853f1a6d1386a9c85c8885b077c977841b855a0cfc18d83510e120ab20efc195055a00140ef841b06b6129c2709539085a13f448945c9850e2c6a270c857094e14343ed90f3058a470c58d435b88220d6a20dc41b094e14343ee87492a722d7c63d89d683bf06540ef817f09c20ab444984a70a1a1f743a487db21e62484a9c93eb059a030c5b2808f02d247e44f044e1800a05fc20fc8d90fb61f748798749238a23720efc17f032a0ab4449800503be129c28687dd21ee1f6c87982871495077e46c87db21e6470c2e44195855a1b1428384e1032a01a42d98804832b138420f86e5055a0d0c362831b04ce056c17d8205032a302441b828f1b6e077c15441958dca02cc1a186c50636099c0ad82fb040a381c0d98195263a46546db81df0b320aa46d786fe883f21c427082ad000a107c156883b094e14343ee90f70e5a216c14389b88e5b0a1c59a441f93d6107c41d8bf8883f107c42d8915104e2fbc39687b5105a144407c849d27bd195e8fc89c489c3195c270817f0e7a129c28687db21e615462a8884a8e7b00145b9839117f226143888bee89c3195c00288710836129c28687dd0fb643cc270855181864faa270d0f70e9211442a8441b89c2106a32bc2ad000a195c0bf873d0d0a0c8405987ef0e0213f418b890d020a46744918599294d1fbe3f788568e7b05fc39e46578cae21c4253850d0fba1d2442b828718f626e2438c4c90559195e15680050cad215e1438b0a8fdf0a1c4708b348e7b2cc4343cc9111b115462a88c7b28a227ba32bc8d90fba1d2420d84c9862a258a20dc9eb18f62dca156c4c9055a001420d89110d0d152618082ff157d106e2a484c9055a001432b873d1222099c1958a930ff232e4090841b18291cf639e891116022d5c471830104b2107c8df4657800a0ab426489110cad1cf6488873c8ec343cca86473d85922e7454986e58166069488884f1040a0aa403c81d326e91a1e1638bd089c31d24270465785922e72298c2ef05c2) (q (ReplayFast.packedGroup 6 0x40e081817d0e3e2dd20bec103222905064678bbe82071b8408186eb067217dc46393a30592481c1678831024204a43c08b9905b20902081c0350646040c5ff8b3316ea0c5c4b48ef3066a2fc45fb863b0252032ca40822702f9040e01a83230dde0c5c4b4854d2a1a1d543a481030e720c0c92982c91725040e3428701028200d4059810302091bbe5ad88cf1859040e191831712d2248c90a81028dd70b2458a454d96a6233c612424184ba090227ed1c304ba368a26ad0f309aa214499581d301860d5493f801e89bb04445ff440f819a4f6a178c2df05e1063e501840f13f102a612d9326806b00d40c780a915b2013458281111551013619e804c831f137427e818f067a1c3c430418f89fa00d4382947f09ba522c387854d129a13e4375818f238a1d543ac875b0e921e0441987791386096c10085f70dde0a8412046eb96b6285c4978c2c89fb137418c84fd067a512227ec70509ba00d4375817f2916046439686090bea13f407f8f59058a096c592418f831e2efa3bcc01d18ba307a375c0350dd51c16a4684dc8dd71bdc5ad44dd815200d45ff84dd0dd62eb226ec0a9006a2ffc26e80a917fe1a2c382473d839a528406c81f28e0b1bdc59985f5240e04849dc8a6e89bb21945fb403581521c14449803501521bdc59984dd037e2fa226ec0a9258e17244f64035815200d456c8abb09ba0b145654035806a02a439e8779037e1cb23bcc8930e3d1cf626e80a9006a1bdc0df8b32806b02a401a870591262b6201ac0350e7a1c142e482c5177d1cf62e48b8a8e0b02a426e85c917d100d6054873d006a1c140bf871f858a2eb2382c2c513bd00d6054871f13da1c1401a471f81521b2c38f473da95e2dd238fd15124424672370c6e117d119d62d480228c03082c89740a981522552087c65904ce064408745c589f2174c86a453f82f243cc3c9953289fb1bdc4e141bf868a1c0485381bf04360b7c27e81c70b8a008a27ec7010c9646aa0dfc53f0c02246a081c3430e021a147798841233a22948a540a98152040c58286eb09fa2b2a081c0a9258e1c7a054c67502060caca99879321e60c0405491c525322f52054c32b2a661e4c87980b502f605e406181210dee1cf405482c90ef2099c9c281be8ef30c0494c8ba08e7b0c0494c8b5a820719d40818cb1185919d63cb8675121e4b1c164872d8dee2c5233ac1610e7905be2ec8972820725540b78103160a19d456586eb824e218a33ac16f02062c1427ec4fd0cea2aa4375871f85922aea375c2670cb221fc99c4675865a09749d185f7118e20c490382cf0f020484094824105b22bf2081c32507ae1c0496383171882488455d8af70c760164081832b0cea2bf20b7c77b02de097c2e793b1058e2f520b7c6eb0ef605ba375c6eb0ef60cac192825f0b9e54cc3ca87790e5a099c32c81b5052206649a582010e3d1cb63bd832b2a661e4c87986eb0d16097c2e7817902421cb49dc87a9a7622a5a396c2c90e591c7e9d88b5a8dd71dec19595330f2643ac87983010f0e1c7c61d932b01861baa3bdc77b0f2e172416389de831f063c4ef4797a58e44523bdc70107ae20ec8ce92210b921ce239ec701107646749108739859227420b7c22302de285a38fc71f16a51cb658a8abb17420c0446346eb98761bac99793a10cd204842f69433151d010e19284fd272e010a38fc8c718751bee173828585de09ac14246f98daa4a6a370c8cf166505be0b789af04be4ec2346c5f704ba418a26ac2ef11610fae3a88162833b06748b69450856f1c0434640898646080c1179117068a1b146e981b3011218042ff83eb09aa0ada36cc497128e0fd48a546cd8196067234ec343232a4c743de86fe8d1b0d1448984cd275a1bec2ff891c8d0f06cc46592ae8ce7097451f418f959624bc592418d831a063c3c546618bea1912320c5f70c89065e2fe80cb032d04ee18f813a8c4f04f47d3460b868207340c8945e83fb1af40fe89f28bf70c442fd44f1834a44441c1873909e114f619687470e9214f46ed45598ab20dea2e4c5cf0132317486281708aff423c1d18eac8ab315642cb924104a115461e38591077d0a5e2b7829688eb2a8c1778c7888e7056c19087e2885b1c1c9de441b8d06154a1b8c121109900d6264842c802f005c01a8005051211cc25389110f510a26097898104a504be0978017006a00141448017000a04f412980350a0e1c041b88129030e522c08c8f470a9e2952097c12f002e001401a828986e2129c0bf82890f510dc65de82c5171104be00b8035000a04bc25387690fba1d24a9c86d8825f309c5de8a0113ea2e2200bc41b002e094c96386410836005c1298035000a11d4604812106e22f9c60e84ad025d106e002803504a6005c2a886410b921da43ed90f309fa182c489841a8aa3001401a80170afe05fc1b8c7690fb643cc31387690fba43dc3ed90f3002e00d4a86860b0aa20dc22e4c5c917cd19060bf80168abf153c4e6810313fd153e07f8101170d005e2a78507002e061c12987051209005e2a78253006a005c4e682c913ce137618c8705259d005e01a8005002e13743b487db0fba43cc3a48c7b0abd13760078be6802f153c12983430d8a00d40028705063219043b487db0fba43cc3a48c7b12420a1c9f582cd161e030c9298b87002e13d426e86e1274e194433084510ef6) (ReplayFast.packedGroup 6 0xd5a18fc68b04ce0c4c32e94e1146205be25b9196821f005c27c816f04ea0ffc18f8659108a174c08787a918c211644be87fa8fcf0cac35c89210fce21bc56447fb8ff60b1c4008bcb19622b1a400c6b90fce1cbc64e8cc08ff71fec50d8bb08ff7049c8e290f30fb61ae45fa87b1240d11663d492ee887b43d464e410b887a042a039c0cf00e503362128458814b082406683d1014a0232142c0cf05091bbe0d681f503e615b406c86ee80e71564039447f84ce0c4c23f453784ce0cf418985770b06076c0ec813507ba0d54048416f8a6a14dc0b743e384ce0f8c01382908feb172c0b8407380f2073c03947efa7da1f722c3d4e70b0e0e243fd47e58e121c3a3f0c80f03a11f463548294835701f40d5473984a209342c682f68e5b1ce439647c7a4a630323ded4e11af91ee60a88f728e63039439847b18bea2fd2377c11d03e21bba23ccfb108f2419a3bcd49b1f75123e05d848e8e43413439086130c2e42c2390d0b70c3a42ca38ec99b1186261a387c31327b91c16101831b22711be679b907f07f64262377cd8f04991bae41c8e7c8dc30c7465446738b8e1de232bd4bf024230f4a9c871d11662f3a320ca19136603844fe4625986e1c8450c45338a1a1f743a4953917922b3400e89e0854b195c0b34245854a0912285c301095a487a26ad4e10d650ffe46080be872317dc3124317926a1aca16bc439096e25ec2489181232d0a262e6830f0c8109069e891c2837b186430f8644825f02dc073411b885e04a425684190a1614cc3ed87dd05ae43cc3e3871707fe4faa05fc0bf037a046c58984a7025e2c5c3b482f92a721f7458c8b0921ee12142648a9a825f06f409484a7017e522c58886b9085e2484a6787db05ae1f1c1ff92cc823706f405f829d14362c6205fc1bd16160cac05f8921162502fe0de8b0b194206f4097800f136a0cac3418289162e0c14a9887ed058e2a6c0bd8b09064233a405f80c304820d0c49184191af2171c08d800b12b10a260de8325062e25a45888cad161106f614481bc858305540a7926a85130a243d4898102fe135425384ad05822d2c37089c0858312b425882890f5205fc33983130dde1bac16088f90eaa200c8e283908dd712b425882890f520c4c375839104ce200c87b88c90e091bbe4e38b5112d62d0a375c4ad096247143aa86ef0cbe13cc32692db13751356339850d09aa1f743ed83130676099c3ce8e33138d135628687dd2a720c4c3dc84d48ce7286c5ae44d5aa7214343de8a9d1ff21f72160c9bb115626fa0ded2ef002e06f44be82c109aa12b43878b2e89ab54e428687db21d6135433987b10dca4df45214673964e1b9452044d58a1a1f9c39787dd21ee13543f283052906487c24286130c3e53cc55644d5966a327455542c1863a32a4083897d09f602ec4a1894d26ca135425682c089ab2cbc5a88cb115490b064a195390a1a1f6c3f3872f0fa2099c37c82c1166e327455642c1867213520dec01701760c740ad8c61195225f408381bd0dd612b459786ef058219ca0ded5390a1a1f6c3ee90f321ee1f843d88c0925ce20dc090806d21ae06f43f2c485153d1ec628687e70e5e1f7487b953916361ec4a4190cb0b8e25d451947e1966a1f9465247d18f622c6a3ded539136d1ee647c89b686af0c341ab47b1993a2a723d4c4f911d11e5e12d89088ef703e43bcc63b26511ce60a8814b1e8d1cb674281471ce91a766288e11011e240a24fc6850d390ffe1ff849e8e430074583471f9d962bea387c67116a11c16242899e8ddf2d3c4618aa48dc31b8421284a709622cf2375c4a7095a2d2a370c49d094e1cdc5aa4673858e2c82333c4250986500a329c4250e6d18f6102927e8a9b25e401144518962129c2568c1b08a230f2284c65f25a911464558c3687232c844558b1c86ff13cc3264307a94a44ca054c307066a02a2157c1cd06821a1434794a127724edc15c81c7019a033c07985ad055e007a16cc33526b909ee17b824e84f349d429a913284ef0c2c35d827a83af130c0eb91c8842b0cac8c987930f2a43cc0bd80c502f1075e1e783f1260615ca054c2010b9a1aec0eb8277042a02a2120c8d313061c82110c17902f6014e063805301d5075e35d939d04f248741104195832a0e6c1d0857e8053019c8c88028832b54747554103a53e365c333403580fe01ec00f4021806a040c01085df09f254b2010c0350646040c05b85df222e13e4297837f03ae4d943048f8b2896008434c8195124604644ac8cd3001603b4174811b07e2039489f84d91b163a0c0ab8fbe832b00d408184f90329075e01a89610205065644f8186802b4e7c00a8f3f029a39a20a0c0af19e5040e01a81d702fe050408182d90fae090431e897710c20c9c5308a97151606545474241864606941a8953f247a0ba432991110482241a16cc70f03ad090606f922726e9075e0a09153020600d432c888718e60e0c13480b3015e045c3eb932d0cca2494639809f04d601e448381d726e9050608180350a1252340a0818682fb19cc5374141806a040c32c88190b8e20ec40d86e10ce61ea454241038282040c01a870f10450506081817d291a0b140a08b24844f001c08a417d9716233c58a4103806a040c0be8b75044e0adc5ff824108a21c7a120c9ed018651ac9954227806a0e4438f417d830e040c01a83912229))) (q (ReplayFast.packedGroup 6 0x75c228871102d217ec0cf840083af05a400b80b50642075c1858711118210641ca8b2e83af1b1400b84fb113e09d4491816903a217ec20083430822212a0e8c1090d06140c00b827502d21c041928969192a1fc444d821b12c216642c681f8823710940eb4109848205a4084811b11862b5a08dc1690ed21f6c3ee90f321ee046c242816903a20abc510411b8ed21f7487b8485050e2a7a084c2410616005c05a811b02d20c8408488c108322cc41cad1211af1042600b830b09f6227c08488d30ed21f7487b86d30b8e0c8400b80b5222e1da43ed90f302d20a1c9f584d101861a144988a3503a608d46694241823622040b48bf9094e090420c8b350a221f6c87994c7033f0abc538411b82d2141c0cf83950a1a1f6c3ee90f321ee046c9c08bef050e4fac6668b2f01862ea4425845082372fcc08d8bf8872b005c0b48701037e0e541208b3088cb22741e88464896b01940734465a60a12d445e8035125604b20ddc89f01de212a0b4c889112602ec0bf829d08ca05a4255876903761f746eb89a0895702ec4618ab88377005c23280bb02d2220c18887690fba1d2487b8c5102ce121436986d1011e03e43398ab682d3005c305846502fe02ec14e870913a62af420c8b9b061a1da4094811b094e1f743928b9509561d245b480f902d24674342808f03760c1c99444658ba60c2c388854521b60a7400b817f0c161f6c3ee90f321ee121436889ab0c76471427989a321ce25c443581d9242a135c23245d382fe182c2a285d28c4b080c18a913d05ea18da305c89307fe05fc3058545053a23044e0460b8ed205fc331860b0e12129c3ee90f7090a0a1c4cf9539055a26da305c66302fe0a1c4e245df81b205b227cc5ed04c507e627c80431952248c8b1849b09be1cc40fc85df146917ee1628bae8ba7174c26482af0e39174e16289e08a970b7ca8c43958a5e152c23483950bbe13421cac3251952220449192152726174c62085710326192c8ce83950579177e2ef82c50dee2ac22efc6f71581134605f82c516350a0644e84c3079e0a042684477816e177c1919116886f109442f42f98cc60be416489f08803230459a421589e61d2487b869d0bf506a612e821482f7100406480c70f821c8c23b862d086d02ae0de89d506561fb40bd80c3015602dc1828203068a4dfc126841921b635e43ee85c721ee262c11890cb039e511c0d4863b003e071c33d8442837b0c1445d81bd118a35e2044c6c5068a16dc6e980890136171c2ed86fb004a440a087c56f021d06d625e81b48baf0d049da45398a72182a2dbc0af0e09153605f8b148a9709d41ff40ab815618f22a1c1430a8514de1a285b6817b092c05e453390560462285c4cd14ed1426060808a898f3bf424b44ab8fde143223fc78f103911ce2e68c2e88b30d143428e4e88a32fcc4618ad487274e842f687ba86af096437143498dee2cd218fca1b16f10a6e12f8a1c85173ee484b846f20e10a16457879c84132fe40998bae83bb322457941bd837a22ea0e8c39315ad06d690786831aca371c0e3410f83da1ce2067c6c5068a374c18d80b7021e0bd43f140bb8176033c362827507fe0d146e98017036a11cc087c31b040602dc0528705046629d4142801e819f141c13a83ff017601a400b8187198a02ec00b827507fe0c6c10180b70466175c53a9111014a141c03489430e2a06d427d8ce90a96043c15484ab098e033c907867d0a9a1abc0ee891e836b09d41ff80bb0a0e01a40c3410f814a1b8405a82a9019e033205dc01705360a2c4be86e1036a043c18f810701760c740ad827507fe0d241a08267101e07441f182910412007c0ec9385106e46540908669032248a40d68a2f0fd629ca1a4c3490ed21ae45e243498fb61f7487990f7090a2b24a868ac0863f141c163819f2a71043e0da828b05361b84083897d01760c740ad810f29b20c7c13a83ff0682099c40781d107c60a44104801f03b24e1441b9195024219a40c89229035a2a6218fd539175e1f9c5e441b584ea0ffc087828b01760a6c4be86e1020e06d418f920f014a007c15288c319820d146b281c7143e073c377431f854a2ebc5e48acd04be142a152c12708321c9214dc17f0517141c0c3827507fe1f94189810f063e0a2c1a4829b16022c1c4d984a70ed254e43ee879d159d0a6e32f833906ae0be44d682a501f222a466f8ac905362b8a1abc92115fd0d261a482f9160e1c7c4d9434995fe26b44418af485170c7c08783490516230c50c8c3d08a21da4a9c87dd08b22f5a145c28b090a209c3da86b90ed230d2145cc3d051618921a4c31f021e09d41ff834906ae50ac40188a908fe1d2487b80f90cd21214a7d9229025228421abc33904ea0ffc19e8357090a038418785cd1242207439382a7093a27743298bb286af197c19c827507fe0cf4490865714222f3c258830d054e304c3a3835719bd0d2613a83ff067a0d24401878f21ee1f6c24294d90a190d2619c89210692121418785cd103a1c9c15384ad17890d26a6c8532863f043c18f8a1b160e26cc4418afb0cbe13cc96d8439096e17eca8091e2854b0c44152431fa41e09d41ff810f14360c7c1a4865f25b6142432080f929f61d1c3a490f30fba2bc21a4c349090a207441390f30f6a471435c8bca86931144299431f86921a2c18f80230d9214da22cc8a90e92) (q (ReplayFast.packedGroup 6 0x25ea04cc6911ef5010e0028bfd0302094c090804310c63002021c00517fa026425c8429008613ac42c4253800a2ff404c84b90852010c27584ff18ea216460085f50d16481c0938bae808727bc5f9804304ea02641298127175e0a1c600811126fa1a2c59a882f25d21d249fa8b76850f00145fe8099097210a4276885884a700145fe8099097210a4276825284eb00145fe8099097210a402184ed0242094e43181af90b23002021c00513de2fcc0808bfd013212e42148beb0086104c1e58f671a1e34342e48adb119e2cd41018253024206bc5d791c50eaa112438b41af800a2ff42ae81af18022ddca35932e84a700145fe8099097210a47b38f41024e05345d78e6d0d16210c06c80df09b2023401a4043800a2ff44f78beb02322fcc04c84b909fe10a402188cf166a16dc8e580f104ae12545d786690d060cc48e28c010eb617d49474099800a2ff4262800517fa2fe404c842904a62fcc27588ea84a700145fe818117f2026421488eb000a2fe425189ef02522ff4276851f17d6094c2098fb084a704042518447027a0db43fb91cb0cd23d9c68a859d07b20b340b3409990ca3002021cbeb08262b6ca7880430bce02646ff817121221d943db844b07d509062b5876a843713bc43941bf8d8e1b2401141bd830206f42ae85af0b560654262842910b213ac0df8a41147628cc477898883f32c6c4dc88ef165d06fe47685af0aba06f421484c510b213ac4678a5b13262a1c4778a80837b131443c41958e0e06540de401789de005a0dec34521a5065648593ae82f70b7478441778ade07c42d8405380a605e2096c00513f2513c605411f800a2e648e38b6682372d0c4678c06821313b43d340e186560c0c27e40cd84ba2a9205fc195074a0e7c2bf40bb800a137459940aba8a224b2026c67f023d010e56d85cf17d5005e38683a6801f17342e58ad2801b1a2c72740058176286c007801706ba010c00280bf001a1d2487b8c51090a3844047885d157d005e002800d009a12b400b8b96809b00340028ba32a7252345b5400f80860014006800f063d010e0218005001a286c4ea4017801a2e8c12984b1094e2e1442a8b9c800b151400280cd096212b4026830b002e127402180bf0156046c0848419118619c46bc89a701c22792084c30b0212005a08dc017008600344fe8109884a25bc43d40ab809a0c2c00b8043017e02ac20c88c30ce235e44d589e901c3171c070404d802e010c25384ad0962284450589fb084a013414080b7086e1c72026c3752a45001605f804d0a8a03340218109059200144f54109894e0332002c005095a12c40df89e8819b224406682fd0086003416289e2820b43ac87986bd06724cac99793a1223a06340bd40e1816e44f2066c0cd017e1e3c1fb40cd85fa010c05f800d019a28640708a130a1a1f6c34590f302ee2672070c30b001a010c00b80bf0ed21f7487b86d3090a171c4d980b7227a0be2066c00d00860b24a4689f08157010c0068a0d0e222862021c00d04a602ec021810901c2129c25880bf020a046c10d80ab065a0334a9881f881572e6c0558b82819b02fc00682530176010c082810901c2129c258811b043602d405284fb113e03bc09680cd037a2e0a10dc477196207e655c80ab1565046e5ce80ab170903860fc821b0212003412980b5017e13ec0dd824101c1042602180bb001a04242568a1b172d04260bf80bb0086086c0849225020a02fc08d832d109e411438586690bda0b1c14d93b7155e54c45b4411b8212041402180bb0235042605d821b001a094c05a84fb017e042407083410483171c0828043017614343ee90f7290654e45b4421b801a094c05f847703f3041402180bb023619c4082411b801a2afc2a48884820b02ec0bf8043001a0c7a021c2c90085038619091168087286c0bf800d00860a945d84043801a010c3888bf50d96094c27d80bf016a06ec56e80e102362f8a021c419001a010c0bf82c51761010e08280bb001a094c05f817f18022fec23b80430d161cf45394177868205da082c4a70a221f7c3a287db21e602ec0068253017e04a49f580c302fe02d44258c01020a010c07c815900ea4f0c53941098246009c08441d189860c5a0dfc85513c902fe50d88c1001a02fc0df8545138d06fe460800d017e05fc1648b3682d331ec2298746815702d42128464801b02ec0fc81bf001a05a40558241065654c410d40ab83a200340df816903f2090400b800f0155090600789d282d300340df81d1002e02f40fc832b058e244420c816912da230ca5b84ab05362abc0618683294105a60068169244a2af412f90028437003c4d041f9801a05a40e881bf16ee005c20c88c321b62ac43ee80b70e9243dc05e89c911061e24314882d16e2171c3bd40bd868a1b1427d80bd021106fe0e881bf002d075e18d937b093d07461ff800d8a8a0b240068169002e23044dc8345037e29a44f784190e22143c6bc8f9913d21f6c3ee85c7134a43cc87b80b70406471436882330462275c31d82df0d0a0abc99486d7057506a68c684b7079e32cc3d7419f8fd606a2006c2c9001902f61a284fb016a0c8444f88d30246080c88b80ef26b2093405e937e82130c8444f820315d614ca006c0170212067c341850302b61b1421c918d096e12441e783d112f600340968597299232a20cfc16903a2) (ReplayFast.packedGroup 6 0x1772398c2c508a51ca6261825d0ba51c9e2e687a08e4b418c39185dd04121a34224472384b6097c152471fa7de151238ed061293a416238bc1ef0e711c462fa83708e17096c1fb47058c7a179c2158417215114ae2958e931d2d14ae1d1852a872f42441cb8eae8e030b2425646fb83622a8a377c18113750b061fb8a2d1dee2872142c55d027a0cac3838285058e2b243c381290eaa06043a482d510da0b0456384c11f810a161d38ef7033e2c1c2ae82c71599067e0cf83a71dee2bfc14291c7159a21fc5164285850a0e9e0108450850b3bdc57f8aab274620cc3ad938a833f067c16a8305118e0a140c085dd10fe0fda142c1810a0e471c229419f874e067c182832d050a1bbc1a5428584ce1e4c1428794833f22dc0cf8aa710fe28a21d3c8f5074e1bbe094950d240e1d543099560874f0c1486f42d5874e0b540c289a485ab0b544d986ef074e3bdc4d888c7058e267c4d1887f130d1bbe16489a085ab0e9c280870725620b522b8d25f26f9041619e831304ce1f8414840fb8ae20a4204ac7d51c2a1e8440e809501f6040408246eb8a6a48aa371c6e31e8a054474046e38296051c73945cf8a4611ce375815702aa399a0eec1dd0b9e11ca36bc2f3004e0a3a368c549095e1442364c0b709e11b1e1ec825f07ed10fe0d6843e8d73161c0fd82f889cb0b1c22944d386360bec26984e5015e19ca34ec5cb0f411a462cf834911420b3233dc4e3239919de49e8af90c32188486142e38b960b8a096c29b025a069a339c2df23ad19c62e684488cc70dec41093988cb304441b84595a3860a920c7c4e1199a151205ec0cf01790006150862b0b2a19dc00088150eea4802002c005031d195e002944a82fb00140be4021800a008209fc005027d192e0028d8a8c830014a3f463d800a35c231bc00522a518b600291508c1700145e645fb800a22e22eec0051551174e0028b588b570014615459f800a28522bfc005186115d60028b248ab300144ef4555800a2d9a2a7c005177d15260028bb48a8b00145d64533800a2f4a28fc00517a914560028c0a8a2300145e3450f800a2fc2286c0051699141e0028afc89fb001460844e7800a283a270c00517ed13760028c3889af001461d44d1800a24e2261c00517f912c60028be8895b00145ef44ab800a2402253c005157512660028b8a890b00145c9447d800a2e62232c00516e9117e0028b9e88b300145d04453800a2b2a228c0051605112e0028aee8893001456c4421800a2bda20cc005111d10460028a8e8803001452843ff800a28fa1fbc00514550fae0028a6087b3001453743c9800a2a521d3c005135d0e5600289ec86e3001450b435d800a27e21a4c00514050c9600289d0863f001454b4317800a266217ec00515090be60028a7a85c700145a342cd800a270a152c00516650a6e0028c16850f00145ff4275800a30b2129c005187d083e0028b5a8413001458241fd800a30620e2c00512a106be0028c02834f00145c0417b800a2cfa0b2c00515c904be19c8421105e1d5488e81790cd20dc2006ccb9025e516c0588321062a0b7c1019111195e07341a08f39035e069c0bd85a3048208c422c87f905720034351869b03e217ac2318165038a07f4230416584064444107820904a612a40b24253986a2fbc61985cb09cd0826257816482f705ec0e681fa83fb153c27041c597b20b245bd41a7a8b604bc0d38231039a1dac2b58c6e835f037465741a39ed20e2c7af417b81b232ba0b2d45d038904be06a8cae8163080ca379116808700145fe80b1008612ec5fc404382ca2ebc1988469041202c40218be10f0e1d5c394836b025d05960218be106d600145fe80b10aba300409487cb025f001424e8bfd08fa10bc2608bf28163010c5f0801d17f20dac20b812f0252059406e80e5016229c20b2d0671e223ec2097c04317c21274254801d17f102c60028bfd01622cd41a488cf15b62fac213812e816300145fe818113de010c5f0841701622fe42ac836b095204a40b290671f56109c09e8beb195e172456d4165800a2ff45fc804317c20dac20b85230a4a41ca058c00517fa06044f7801d0966148c2928bf301ce023c0b2874721e643ac8e28baf089e07342aa8c00803b05ec00e804303462f8200ec00501622ff40c089ef02f613fc02184ed084e0fbc1e484df035e001c00e874721e607f48e191c518022cd45d780990d2a45dc248401d97e6010c5f0801d27ea2b6c5bb85b7166a105c2fc859e835f00145fe842709da02c41f783cf09be13fc1f8818113de05ec5f9810100862f8425781af003a2b6c2ee867d082e12548e58f66835f06bc3a340b1800a2ff40c089ef02f62fcc080804317c212bc04780df01c605943a381a309da02c40d780f11ece0e7c73741af800a2ff427f81ae83472fcc1ac8bea82f700145fe804317c215840bd84450346037c35280be834700145fe817b09d610e422f84ff00862f840d183ef07e20f441e793e504a619f424a81e7264a458c05f803d12a5068e0028beb17fa13ac21c845f0ac206044f784ff0086233c2e48b3515b60bd495d8231222e011428a849926c24d44960884c82f700145fe8561087213ac0c089ef09fe109c07180dd0a4e2fac46785c9166a2b6c10182f5257608c40bd91170aea457412682e3034506be4f981ae84a700145fe84ff0cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x33c10180891ba6026c8ae824d0ed217fc18b83ab039e05c44cd80cf01120d142db86c51ba6026c8ae85ff0756080c18d8769062e011c18c818502e206544ed89e6832b033c04483450b6e1b146e9809b22ba17fc1d58203049a0c6c3b48317039e0c640c281710162023c4c787f50f2218ca0b8c3190b6e1b141a28dd30136080c04480cf06364574058808f02e2065470a41718b6e1b141a28dd30136080c1268089019e0c6c3b48317039e2a1c0448319030a010c1a285b70d8a374c04d80cf06364574058808f29de1d343d9808906320d1410185b70d8a374c04d80cf06364574058808f02e206562e3822f0366065218cc5b70d8a0d146e9809b0406093404480cf06361da418b81cf22ba02c404783190792205c17e43198b6e1b141a28dd301360224067831b22ba02c404785ff07560d242cf85cb02e21ecc412863300d20e5218bc43109a50c1e182830f08910bde3b580b7222109ee1a281c704f50bb604f84f083a30c740ad826706864b9c34a8c5b046a0aec2cc81d10b8601b40f28c85087e0a42155c39d0f6909be0938129177907660c28004836f45fc7ed4159849a18041284091837e0f72002c09102b2001433486850d1606dc23e845923a601da0dbc17f062e0c7c3cc841082b306dc0e6833d02fe0014048942b06e2116407f8c7b0e8e1d2c33f86890d1632e4879874509ae07f49f581290952030c0ac824d00ea4e5417b41b7839a439a096c2030911035682a861120ad012e2778020800b00142eb81db03b24edc1a0817f0122061401081b7064a012c253920b04060c5421880dd01b203543128c4d045a1264013804508260aac29d404b88be04b4183804b08b106de0c28021000a175c9db81b704de0bb2183c47f1c210bb69db83c918f61d1c3a888290faa1e3c025820884df061401081db03b202441a0920b04060c5421880dd01b203543128c4d222e08b42e38027008a03fc155853b0f42104c2d541b7830a00149db817f062d00161a0817f01220744023800506a2061416f831905720aec0e681b68387114416a84a704120ce437641b78242208c1e483f7062e100463d80ff0e8e1d448798829265e0c7c227836d242a17340db91d50c760c1c3e7413fa40e0822096c5cd08bd00160e88047069e0012038c0712a822a1a038c5cd0b962892023c34126c500160c2802103a205fc038800b027e011c00281cd038500160c280210bce02441a0817f056a074412680dd01b2070c0fd81f30d4a1634022863d06a650b43558299000a118c07f84610259070e1e481c307ed07461238234808f01c4005813f008e191c0bf8091030a06e6010814387920fdc18b94ab0801011e038800b06aa04fc0c2802102fe024406e80d90496050c1f881f30b8e011c1e48765062d050e0dc81fb29460fc209fc185004217b41a0817f0122080c218809f11e6445c1168a750cb6171c1ef82ed01864bfc09f87f104a501c61a0817f012201c4177826f04da045400f809b014a09343a0864703b6050c0e8809f189907460c28021056a0ed406f808506fa02341e981d0876b179c31e86e286fb00841be41d188a20b54a2781d108410df61e481c3862e22d417e4143830a0084978837d045e050c06f808d07a6070a15ac45f094e1fb419241c38e12180a0a1c6e307920fdc2e882fc80e301c40c280210bda0d040bf809105720aec0e68247024217ac17d86c5020a070c31d831701fe1ae2082d20708b10246034831302fe061401083b501f20ad42bb81430122091c1f1863b0d71024615a857703b20ed4468858304ce0c4c1a0840f12a61924022809102090ad60c28021120a05fc03483c3056a1c9c22882d5117e1c2410443e3839a0764133829108120f8a1e1c3b5030a24141a091fd0d16485496c806f0d421a7c1e147e18d1648521dac313120a099c4a0831304ce0a4c7ff83410aee07641da87e08d730f246e5831687870f0c35c47279016099c2c1818502fe0c4c384894101f21c9c6eb88028e4f1c9c1b8480b8b060614010880b0e12094a405c66906724474419868b0eb61e1c26e480594fe05540a78f3e900341241c590308003162400047fb8ff60e2c1c3909e8ff741c41ce90828e671ccc0a781571ced1cce7c6814b1d150cde23282c50a890ca619482a5066e0a1a194c32d0652083a380c701034d1c96a2786d3858a15622ecc5d90e6511d638a86570c121c92171c25d05c61b4a0d8c31b08ea08c20a0c31b028206c423ac47504591b4e12e86d305991fde16482c70aa91b4e18286d30f421fdc41480f90e5e11541638575188a0ffa3fbc3050da61e8441480ff0e5e11542a647f18fa611623f7c2c908b11fb645a84988fcf0b2422f47e389fe12ec10d40c58bee4e8c90392ff018a20ba3efc5cb062219823eec43929951f6e18d826b0c9e0a423cdc4c3072a12c428785cb0f351f2e41b87148f830a9416385748eeb00843ba4553837a4fcc2a947bb94ce28dc4458a7c8213109c08447b787624a3233cc36d246508a633c82288f6b3ecc1c38fac8f5339b41ce8e708f4f0cac6ef479d9672222c6024229926e0e7c114478986560cd4152477b8b3e03842e947758b56233c2e94769840a028c04683d318a91ba6275850108361a0c42c897b0dd2079a3b2c0f90f411d5e12e873d8592153239cc09f18c51c8e391844904ba) (q (ReplayFast.packedGroup 6 0x12b403b8be30af600ac00284ad098200140158bdb093a12b429180c7085e12ec5ee40c781c20a140158005018e2db4256807717c61c0c226863b26d2429c2e282dd0326434a063c02b000a12b403b8be30e0614bc568813b068a1bdc59540778056001403b8317066603245ee866f018e16745ed40c7800a00ac06340c98056001406480c7806e031c5f040c9800a00ac5ed8077062e038414280c901d723bc5f040c9800a00ac5ed84ad01c21f8c21382b680ef001401584ad01c2031c5f0870d1dee00dc4b3874721e64cbc090807706ba2f74213868b09760eaa01bc02b000a00dc25640c781c20a1418880050056249c9be90f10bea20bc06480c7240e19142e680ea81fb333403b83170aba0582002c18501fa001418b802105360384142870903fa1f7c8e291c7035e23bc3aa84fd06fe145207ec005062e0cc40938021053607140708285023607f4067817b0dda0cf407e411b800a0c5c19880e1050a0cfc12a84fd2a6a03f643081a6800b0384142802105360714002817b066a033c0fe80fd089e13f4a9a87871512069a07ec0e1050a0714010829b000a05ec067870903f903860c0802b02fe12b204bc439257500ae0158181012e0a140c180fd01c22ce207ec11b00563bdc0c180fd05922c3207ec02b01fa046c381852f05920d2204bc285060600ac07e811b0e06060c04b822315420cac12e834b0f2a1d2486c80ff02022acc3eb8ae0812f046c07e802b012e0d4a08dc18302ca04dc142811b0c6622d42e58829042a38543d0872f011e03e422a82c9146e312c586411b8236060c3ce41658056060401581831682046c602825d06560a14882892f0dbe0d2c573808f0f261e54879874921b203e40b284eb05921e1c5c18c13036212cc3ee416583062d0412e832b220a0d2c3ca87490f8e0a1208dc137050a03840c1802b026e0a145a08167068e0b2458686c90f7503f60b28183168609742fc811b11160d9c1688c1b15d207fc07e41838442060c1768165180e00ac2e482ca85db059401582ed1836109c3f1816085db0caca988182842b00ac0b38214830705941108ae902ca060c12b8352842b08540154221844200aa029c32b00a6335a0b2c02b02ca32c4176816707862b9a176c35305da141411542ed82ca0c0c46382ed00562ce43ef83c316810bb61768cb102ca0c0c19686bd0bea4d3c4178833118e188c3ad90f1240e030c06480c7024203ac17c807716790be61af8a2315c6508417c435f88ee08ac60982f9a38e0c5a176c16506061af4196934f105e188c46385f5196243c490380c9018e0484075802b068e0b1c164831706be2e0c34592e916810596165802a826f0604015c3df03fa008414d8353065600ac27e878721e60be43c982af08aa05ea015c35307be07f462d832b00420a6c01582c9034e302441b81d1026a04dc2cc9531050a0594176809f05ea1bca1efc2c7062e0d1c088817b0e0221fc17c43dd8d6218c435a43d397b2132c5ee435d856e06145ed42b7856e06145ec88cf16550ade77b82b7030a2db215bc2850e1a13bc9fa87470e9643cc3e1835d26d6228c191801728ea061415b863b17c60b14a40932b265e0c5c5ee80c302421a240ed84bb0db2446a1aec285030a0d721e1c34705920d7e01b8ef716fa2db41659257082a1d1a01bcef726e200dc306816106be2acc6588b6c86bf4f3414280370c1a0584164879917b9060e1648b8482c30d7c14283c31836060c5f181fd02c20d4a0c1c35f050a060c0fe43c383fa3bdc5c282c907850d7e60a81fd07a6306c77b8b8507be303c25187c50c760d7c1ee43df83fa3bdc5c2948b07bb0b245f143d383fa0f4c0c28be287a730541e98ae92a1a0b243aa87ff17090f4e2e68e110ec220721e1c18317c50ed6267953c875713fc3e443998f520e941cf8f6886df0f941b783938252049c52f436f993e3d020d1c36f03450df61ec82c908010dbe1ce83871ec50aae1558fb307163ea2165c181050908be11782cb100100de110855d062e00dc77b82c516d90d7656885c917b10d4e163831686931bdc559428586ba0a140c289e4850b0a144fe82c7062e044416489bb139621fc4c8428586ba0886163855d062d08560c089a682cf0cac182821502ce0d2a10ac7eb114e0cac3c9879521e608820b3c7eb144609745508167105e1d54163831702c20e4c5748537089d059e3f5874921ee31443198e11011e2b7c2e3842707e10586015816102ce115464e82c90dde0854559855d033e2ba210ac1810732272a0b3c79321e654340c089f682c30caca9882c902c21d54a868ae316fe1dc453c416186560b24a98816115c61ffc5bf4161860a1d240b3814701f243dc708863306560b24a98950d21e61e4c1a58613240e08543ff8161149108565748285156505863a486cb188a05845bd84c104290c5e2a48353174a0dbc5db83171766543416487eb0eaa2d845618a5903020694a5689d8862f0c5c1a98ba50a920d245dc842d01c22c7218bc3170a910dbe2a48353174a3bdc1648b6086a706142a4434985922d8452c85491dee2edc182832d2a62231c5618b1d0636069465188090b8e023c70a831682c3058423d882d17050c5e0c089d8845f0da41c48800836716e41b74195834a1f6a0b8d3f5224a18fa067c2890189022603592d6808f0c6c36285b7068a) (ReplayFast.packedGroup 6 0x1e2425e920f01960b643ac87810e561e5c3668449096202cc1699111004624d40f085a0813b07a402c84bd053a1a0c0e881b50f12041c18e87c10132151409380cb05b21d643c0872b0f2e1b3422484b1016610944af85970b1a4c448ee8496813300843e082c7111614ca033c77509b60b1c2a7405980ce359490781c7053a07a402c86830132490404e80050d5616b40b381af0a5502760338d650132091c125829d03d2016492085030d060b5c002809d08ce191c93e81af090d027631b81ab039e458c24d84df088203c400f80ad0db9026603381e90a0602646b285ff190a483c0e38683053a016441b809d0d6618dc0d68c80813b16b431b406783d20a740c381e900b20a7404e80050a061a0c36281d1020e13ec05a80b9021a0b9c17486f500ce03940b780a70d4a1aac295872318e605f20b7c40d09f60c740ad8021241e4904037837902de1204106802305a61c8c04085330aea17e43f48452841b197426a416fa41e0fa41e784d919a6008c3558723197602041f5406787de137c03384b509be1ebc24986ab23ba0382086c09d053a07a405a84fb063a016401081d102b6483c28186830dfe365c08683f107de09e41fa87af1b361a9c112410d9b2e02d427d8005241e039408680a70d561ff45c8410d8b2e33941f98022814f121c2c386370e461a9c05340b9816a13ec0868107000a0aa41e883ef01ca037493f80b905d2083439186ff0c0e35b42c68486813b07a402c842b000a03e4010829d0d0611a412a816f045e074408387c1051a1a9c04e80e123ba0a3a04ec42b000a105c0109241013a0a5c9ba817d0e350a5e2f3863d21360e94757428f882e1fec15582a30eea15142a785f90df9027695184e30b2e0272146c1070d6602fc14691dd0c6e125c92081f484ab07a402c842b000a105c07c80210a060a7434186ab04aa08bc0e8810714d60a3c77e932502910a3e010849723ba18dc9ba85e70c7a0e5c8354255a47e10e4627422f8f360cac34890d906061d243ca834b0e460b8c39441678ec6131a02cc1e9241e0a743418059277a095417382dd045e059c147858d0ffa008c2e0842b030e038c943428f80b21a0c9de844f03d20a74357828d101a18da117d4e11ab1059e117825505ba0b9c9de8059089e07a4907829d0d060a3c6ac86370042059c89987230e390a3e00280210d521634a7087fd004617042d88c730e0a53540c3422f84aa0b741738059000a07a401086830d6a1ac42c694e1190a0e3c2d885bb264a059c4a390d50e0907a628186830e0e157425d822f03d2142c29441e98d061c1c25d822f0d6a06f420d858d0a820b7417394e10b621ac4146865f085a15740c080e512fe4cec0f481f2845f1a0c38384bb0a820b9c16e841b045e1ad40de858d0b62197414b422f8d061c1c25d854105ce0b7435a828f037a07c40fcc005042a4c943a7401d803a07e412d88cf15a50056002822f0b2e45dc951806f00290a162578004850708d48ca82b905be314a033c0672781098e3868020845315641628324844315e4237846d1f4904e67cd857908e240da076c0ed0fc204e206ac5f5063d027633b8af901aa2be430a861b20b5005e04e80e5002d021603e8079003d005e0109371002d012e04d8250802f008404e85170096008404e83230506008404e85270096008404e8323084e021400b81810d86452c2e385d5004a08a41108ef7023108a640883d500224642110c1c50b9d005e010809d0a46008404e8429000a012c1918527229617542ed80170cfa1ad42c8874e810b0084291809c8017002c0098084813f027c63e41fd83fa27c210ec651087506c658588cf16dd068e621815702963e7a0a4c1b102ae315a0a2c145034605240a98e7a81b704a406d40d18032004c0684215838a11ca0d1cf671e82053473640bf817e0f1c002409d80423bdc386809d0302046443e804b0646452c3f1936b002e08540c281a30b221a6c2d38593000a0874a0780df045a08d409e836f039508761f284608347060408c81a30b361ad42628005251a0f941cc41a38232068c00284c5077908560108ef70e1a16a410a86b50b3604641de81a3000908563f18ef70e1a131408c800503464a3433141ff829e3eca0fec10117e9068e0d1855f083a253a0e2c147029e052c73741b19d56053c73d41af80421c540be80470d8d069e09e864b1f85064e016855b074a4ffa0c1c13d0c963e820bdd2b5247209320b9c31b06864674342854306b5059e0d282e705d21e8c6fe82f6827704ec16a416586d600120b0c40113ea0faa09dc3350dd904de4fa8458826712840998ed104323b8a099c217043a3fa208dc64f0f7903f61e2875f000903ae3fb833681c30f041148004818f161c002407786b2001202ac5f72746015412d88310f02098a01bc31d02e500ae1a6834f05f500160158005006e12b403b8be3018e2f74064c4b30dd100de0158005095a01dc5f1855d062e2f6c0708285006e03aa063c02b000a01dc5f184ad0aba0c5c002802b199a1d5487b80c7006e2f84070828506220f5c198929d0c7604cc93580f90eba11a435d84ad07a61cfc5ed40c7805600145ec80e1050a00dc5f08311095a01dc5f18501018e1d543a4925317b61c1c213866a818f00ac002846901fa12b201bc037018e00ac00284ad01c20d72063c02b000a))) (q (ReplayFast.packedGroup 6 0x75c82941b783d200140db41e991ce07a483f429d853a4f72199c333000a07a483343339d3e075c75543318cae418a197d2411d210c9631e8fbc8647049c5d543199c320b5218bc66508b90c061128fb281a7089c069428faa1a0c1414742fb86065332147d0f3051d0be60e882251d510bde17b8eb7045e3b0217bc243000a42c2176c98f058e2632007c00f00850bae181830105a90b6e482818685a7044412942cd88b21dc418f426586361a1a122c63d0bce1c8c83042298ba64e2c26e42018bce18f4830410d830e0804166810d0ab208a41928127067a218438483710e22481a114c10d0da50806086855904020c94132822905aa0cbc010859f0d7651f44244201821a0804430870906e20b94317420184520b54100810d0ab20cbc010859f051a1aec19f8371238a1d543ac82db0f02032c2fe8245215d08a618a810d05a608a403482cd0c5e518c1b8422984520436010810d03b20b32086c659021a132416a410d866a167c35d833b061e096c100810d064a0c4c13382eb21e61df4719878b0f0e0dc4273869509f2316a086c20104b6167c2e6833502190bae2e68777103a0ebc72986ce85cb051c09382d300420b6432582e50aaa014c00a851e85cb1e842e684530b8e172c2a780b7105a1d1c879925505c7470c2ba42d9824e14ca16bc66d09e10b4e093855885a301a401085330ba6049c444862f04a50b2e86788988557008415582cb08be15544778324859700841558725056f0b1429942ab8a220b1424242a39d6607a4839416582ca3eba14ec2dd252d0a2e145847908e211b47d4426b84fa3dba08dc26b023508fe52b82c5148d06de0eb8ea8835f08bc7614193845e3cb2098c1fb10420382069c1650815014600b84e2805b0144743802d02ae3f62035d1b1048d0146072808b00a206ec06c8f0b07f63f541d98fdb036e186c7ee80150261014614d802d02de3f62016c1af1fb60a7401683b71d0e0ea47ea80510afa064a016c29d01a63f541d88e87005a01ac0a8814b1e924a447c3402d9e160a740d78fdb0ab6034c7ea83b11d0e00b404585570e6a45241258447047e0d8a069c1af06d203840dd81af06d2038414e8083035e0da4070846901163f6c0698f0b00ae320c06f8ece81a711a40d78fdb01a63b3c641805d1f9a1b6c1fc8fde853b0a740d78fdb04863a1a14ec1af1fb6039410e808a85370394045423f87c23b3c0a8814b1e9249647c3416b82d64cea0d7c6ab1fc1026604c81ae847b192c11dc23f047608f411c8f9684773bfc11d8f04847f3e447d1823f1e01006e133831b05ea080c2db92550682006c116429787020382147c79329990a36188830f05a909e61ed85fb018a082213bc4d72716083a12cc25903a2075c84a4259a0f605bc837425581361b72125c38506c9091e1c28372800b0e8c0024243874a0012117c3a10009089e20b8004844b0e7c002421d873a0012106c4a9000907a61c6800483c30e2c00241d7871200120e8c387000905ee8ba817a836f46840db41c780421f2a0ddc0e50bbd06d627b81ba835f096c12141ad89ea08720d4c5470a71067617286d682073bdc01040a984b602a206bc1bf0a59033616482c71489032600b85e4813b2bd461a8cb117dd014e2b88c7a803b004c1134015813a060404e84bb0e0e140c00a81a90a510056064809d09761ba40298119002a150417582e905ba10b420d855d0e0e140c14e86830a3a109c21480e501c64a7c6cb8103000a1dac35682330b1a008c9f1819d0916120c257801d04be0332064c09d0a820b7420d84bb0e0e13bc2f8914b26d2195400b842724f1005604e854105d60b74216841b09761c1c02985030d0603240d480150b1a1ff4303914b0b820f7200ac09d0976032420d80530232035c00a41a9813a106c25d85030d06133c4a3849100de035c6b6419d8a061b1404e84bb0d061ebc4b28497083610b438380c90aba014c08186ad037a47740c6c74f00090326064809c81af02743838683037a035a0b7c39b0009029e23284b108260f2ca28916d08090276029829d01d6029c157809c814f0084053829d00a6059e22f80210592130a053c0a700a61cf444580a7814e014c281829d0d061b14232816718b605bc2879381103a43cc2ca416f854a12dc4bd84310352032c0ce84b082cf014c14e8336814f0a7405382a50892080419a805308ca008426187230b9a043613b877f0485029e02980a701730b2425340a78656014c0109223014e02e412c952e8173008402987e6814f014c39e409d853a014c1be40998f060b62033d0f300b34714229405380a6029c04e81e900b2140c14e872304ba075c3e04053814e02740f480590042019c3bd832b060a0d2c3ca90f700a5019e0e8806680a71e4c8798795060a1aec1958099031a1f54029406786561b8403340a783d20164010920f053a4ef40da8d65063200142f681c71d8a06bc1e483f7082e1fa204ec1e900b20084907829d098602749de81b51aca0c6400285ed038e112418384171d8a17340d7881e813b07a414e82a500b20cd404e8395063a1b8425883d901721c8c05340b98166312a053c02109861aec22483070fb2080440e88531b861e2a04ec29d03d2028204cc88b059901660f4829d030e07a402c84bd053a06d43418dc70a06074404e86ff05d202642a28127054a) (q (ReplayFast.packedGroup 6 0x8d40c3833b05720b341368023010a036406f8c5e80c30b9401486ab0d3e043451e86a5005a018401080a1074e097c316886304a502860148a3d0d3e1aac352802d021a018405082e501a202d406a87a101f203fc14a84a681ab00a451e869f0d561a94016810d00c20b94309813f0e12061a068cf8f1f090286010853308a61fac2a282e50e12218c28f40618042020429984530b9a1d94402402d80c2458c14a846305550006050810d000200a4010802d01a21aac38480dd07920fdc18f83110432035432240dd805228f406e861f05350376385810d005228f401080dd0ad61baca5185e30b6216fc1dc93ab0116096c107861918d90376086802120020f240aa87a081a328f401080e501a2022c30f86192012528c80540d180420f241fb80b5842e086470a402d814200040148021005a15ac37594a30bc616c42df83b907664eac05a9063208e0fe481c40b5821a008438482d7079100b60148a3d05fa00a451e802d01420434000802120c24044352869f0e12417412483c907ee0c7c2b3862b0b120a841888645051217bca4240a182fe000631b8187014200a405a80d100021a243218a5d0b61000601480a101a23bf451e86c7005a0bf400040d189f602d4010856b0dd6178c2d885bd07720fba000d0612022092481a86ab0d4a412c82e846d000102860108201106e0df2014c0d10052028401083c907ee1fac1ec40a1805203440c380a10166318c06e817d03e620dc14182930d56064434b858507d90a4e3fe919c850707cc05083430d0a00a414141f38052034406e805883530ca40be80210792168c2e38693054a0e4414340dd81a2061c0508341024a0d647fb912c805303440c380a10b5a037419080b3032208cc014812505fd00a606e80d1030e02cc19080a10b5a064411993750b5216bc01080290e2a18140d482a5050e18bc2fb814b1d9106a601087150e7a1a34006419980421c541988757017500a600a86850d1e0af44a280290856039a06ec0a103e6034406e810f002a1a1441b82bd06da4eca087c02108e9037605081f30b5216bc0688021068206a4157810f0e2a037414c82a28143034402280150142063c0be872326ea03aa0c7c13d02ce058635581a28143034402280a1021a0494039856b066901ce0228015027a192c01081430c7a029405a84fb008a005409e863701d616bc039803682873f2474086ab02ae3ef2092c02106b202f463b81250ed5028606880a0826f1f5440e90f30fd6063a068c02102fe03440a181d905ca218c09b8253002a1c2409e8861069a0f2209bc0d1028607640bf810d05ca218c0b0851f026e1aac352834f058a116403482090b9a1e8407c853105260854635824c826f218409b416183b20054384813d10c20d340b0414382fe04340cc90e702861a7c15e812106ae0d7c2bb836f046a034415c834f0d4a1aac07f87a10b8e0bcc1418f1285e70bcc1b3869700820d8a1b3c2f3021a0d9c020836a86df1164317854c86d703fc1b587a10b8e187c11980e31cd90d5e010835686d703fc3d085c70c3e055c11980e31ecd0d9e086836304b6118c1b3850d289e15320a1d0e700422414156814306c6195c3048f7f02a23b220ccc0d103320054384813d10c20d3420082c507d50d36384888906c61cb20ccc17f021a0b641a6835f033209e41b5435f83e60b5a1a6c2d9021a0b9416782d90ffe1d541a6932f041d0d3616c87ff10910b3e08682e506ca18bc167854c85af10641af83fe820b0cc432b82d705ca0b1408240d182fe043419e833f06760d3416c80d106ce0dae2ba85dd238a1d4c3ea4367821a09e40cc818903e60d7e067831e85b3008416c835784a618bc2e940d181a20ffc2ba9375058a1532068c6570c120b0c068927105ca3f2a12dc021074e096c2e9433580421bac35b827a85ff3fdca2d42fd80420f242e585cd05fa55341fb42d788a6096c2ba42cf8dda27d419a8574859b19fca2f42778c9607ee9978276835747142aa4171821a0084021850f02e211920cbc7f9122e5082091c02105fe1382083c5630b8e0b5a057c03f015e039a077c4f722ba03bc44f400d863e0114083820f022200343f58208801b00840068203016e44443f741078222011418f810704120b2422c82cd0dca0432083c35702210166010871506bd011602281ab10c60a1a00fc0a509f602d43708037020e01e400f40458222048c12e825f008a18dc3e08367105e20cc3ad80590406065c1f681a501d5065e0869123063603aa091c637022201140758367106620d43ad872f024653348e2854482470b3c1838311034a04340cb81230f8106ae093854482cf192c31341118042010c129811500420b1c2998111079221fc2e941158042059a00fc1fb0356007a022c287058e147a020caeb022a0114020867286cf4d3c38f436588b20b1428f436383e607ec02293b2803f073c00f435f82fa0cc6304833085f3414c0028e9c84031c543638200835f06bc0028243216906be0d78ebe85470be4151435d865614fa1adc17f02190d6622b81868617078481c4191840e064411a423d847a1f0217fc50f08ca252c26142219bfa035a106c285041a15fa09cc221027108fe17f830b09850336066823e86a745248c286bf04950d2e1a5908103a2426a1a5c21d03c241aa1a4c613217e075c84541e9a072) (ReplayFast.packedGroup 6 0x8422888cf2386112c3aa817f0e9243dc086828d18a23844314882d24a6023c2e3863b01f24ca4210402d809e0cac0168015008254c4010843d04510106027832b0082008422885dd0a0e311c3c3404f805a013c02a82af07ed01560168021002a0cac1ae81292a621372027c4e5009e192c1ae404f802a00b2020c25f09ca0d1c39186c7055e00b61a38045001a00b4363872304be21fc05c402d868e044418390df001900ae30b86448003013c0bf802b0b5e013c020802d00020b9402a805f0e12005495a813d02ca11f202fc041005a0aac02a805f09e6008422f810d08b206ac08f864d0ea9017e010804108be04340278499056a1f7c444845880ab00b4172810d009e008407f805f18f61e843a387511052172c8798055265e18f4444827480bf00b401082b680ab043407f802d000200ac0f687a10faa171caa68730809f00b40758041805a00042c9802b0b5a06fc0f78021008201140278187002a063c39181cf068a01cc2f385e3014a082c247404f8002164c020802b03da16b42d9818701660fb433982e9032a035a020c02d005605fc020810d05a213c4083808f10790106000802b03da00b418982cb03de013ca9f8161008203e4016817f021a01543d0882d0b9a019c3a34055800200ac0f68313009e54fca7c804101f200b416583a704b605fc086830d005a00842998001005607b40f794630d56094c39982a7042e1d1c0b1404f808203e4016817f05ca0434000802b03da0c4c165863b1b961a94387825b1f4d0106000802b03da00b418982cb03de011c02f402d80560004016804103da099c18982910d4a2412020c02d005600040e6804f05b601043728722809f00b41338001005607b435290e3030d01060168267000200ac0f681ef030e0c742d782910d520be2016c02b0002073401680410e4607bc02a8e9d03a6052c0a88fa71eba013c90a4055805600040e6802d00821c8c0e981ef00421aac38a80150d2e48540d14041805a00ac00081d3039a164c0f6802100820c8405983ed125208c41748ca9128a013c90a8840809f00540cc4041830e00b6015817f021a0cec00081cd0b2616b40df81ef004200b4355869f0e12013c22f825306ae174c184805502420714228854b05760bbc020404f805605fc086802d0e1200040e6804f041e014c2a6404f821a00ac00081ed009e52b4424404f821a09e40c480cf041202a422c402d805a00ac00081d3039a07bc0278e9d0662054400a92151eb9013e0168121005605fc156810d000207340f6825b009e0a4c03085dd0276129a030c5cd016a4022027c25b021a000401581ed0042182432b81c3016a402a016c02b259e00040e689710a96182432b86a31f96053c85f402b8002164c015802d03b24c5c0f28db702fe013c00e872d0b2636dc98b8046809f241434f8582805b00ac0008593023a4a2469091470f4a0cf4003806d005a3f3c0bf8061009e2184355869f0e12125c325818f0e66050c3098219027d0186010856b0b4a178a027c02d0371011e3558214805b00042c987a5000e3484944802b00420c54034920b189a506405b824080570df4000859300564a246db8c0900b100ae000802100521b1c01586a50e2a0054016811d031d00b61338187063a1ef2015c0290d8e00042c981871b9e0c7431b811b04ce0d04a7080908053095c02380448003018403e863702fe000401480d903c60c5403e80df00c200ac118822d05d20d4438486ab0d4a181401683ff05ca08ea015c17f021a000401480d903c601f4030804f00560ba4430870901030b5c16c402b8052013c0bf810d000203640f1831500fa037c119802b06a20b9c19f82d90c0a2324161882f26fa083a015c0010052037c77e804f004e05fc08680d903c601f417a87090d561a7c01582d904d21ffc8ee8755092e09da03ec02901be000403e8315259e0cec34f8235232a013c116407d80fa000401480df18c6036403081870642212c0d48191046501f6050802880c300a403080a1002a04f400088890b52036406f8187024a0c844af823c80c300a40f885ad00020184022831502fe043406f812d05b213c4167406183220fb40c38315022500060148a3d000201f403080810142026c0bf92cf03b20cec48282df05e20ae409085eb06de195c304869b1f02402a04dc02900020204050807d0042026c0cb8474813700a40008081014201f405681350d16043c04d94a0815b0204030802900424b6405682dd068209146548186815b00a40008081014216b4166810f01b21c5a050c6850686005405082bc8103018400085a90b5a0204022801502ce1c8c1a2827b1ace03aa040c061005228f407280d902fe0a7404080150f9a192c09e8faf1e0e0fec7dd4081820a020431d953e8103043416c81051b9603e402f406180c205fc01480010d3e018406886a50d5601e42d485af0b5a008438a80150f9a192c09e80810e4609ec22180ad068a035406e4081810204e430540dd8d3e1a9435580210d6e3c3c31c820d1c560c9206ac02900021a7c03080d100421c5400a813d0c96056c35580790b5216bc2d682df05de035405680dd1a3a03aa06ec27b04e61c8c67780810da23e7a06ac2ef05be06fc5759459100a09ec39140d180420af40bf871506860054050c2b904da47aa030c69f000216a401485ad00c2)))) (q (q (ReplayFast.packedGroup 6 0x17842df80df01b20234042405f803203f402a810901fa03bc34f805500320184131805f0d4a51dc33d85e704b207c40f780eb01be03640dd8929070619cc128827f05ba0ae40d8825d191d00c61f0803081fb03f402a8019017e00cc95140fd809e0064352869f1dfa549c0519181264a001c10a8495004e03c2077c0550032037607e80dc81d703bc0754109866605bc199810903a23a82084c2250665041e13f826a820b022c13e8f6681fb03f40b781d720d103f611780dc812f026404b40fb8872034204bc081012d03be0b781d7205d03ae81881d12075037606e906703c2423a06ec1d1043a41d206bc08b03a23f92000c42300010356971800081a706dc00040d1a3820002067d14d0001032e9b48000818b1db400040bd876a000205dc7e3000102e62a98000816b06f400040b384360002058c12f000102b60848000815723b400040a9888a0002053c55d000102960f380008147158400040a18be2000204fd54f0001026e9268000813313fc000409589820002049c4bf0001024625d8000811312e4000408189d6000203ec4c5000101e6280800080e71c0c000406988520002033c42700010186383800080bf1c4c00040598a52000202ac5270001014e290800080a3146c000404f8a320002022c517000101062768000807f00cc8e640378002149c0d7403380a2163a016c513000100ae0c2800080531c64000402783020002010d18f02ae413a00fc483003e47bc742401f82a605347a340198a4a0002006c5230001002612780890499000e00085230d46131414b4001801205fc0868009001a0764000802100060adc22f4003801200340ec80030002007ca058364801b000c0008019041e153400680530219006600c802100060b4a00cc00902fe04340018001003e084400c800902fe05a408640198956031422c400d82fe002600180450222000400f802100120a1c232818702b60c8400682030682455470c8457036a23cc0ed881d128a02aa006c0030176002600180010332000c00680450002007ca2e837c8007002400f80030992000408a4009803e000c264801500020084004823f0032009c270812327161d543ac90f70e5632fc25885f901960df421b80d2804f0b24004401980120b2400f80030992061c0598321002a0d0c0008021054a048c07780bd0161002600a801f00061324000846508fa0a3c12e837d055e1cf2001c01f111203ac000c02b000218dc0048003181201b441b4009805600a400080588007007c01680b3005600a4000817d0032002401082a9004e050434b80030d4e3d740a88e9c804f007c01680b3001200dc266802b005200040be80210792006401f82b10006039431d8027093e0ca438a91011db6411c1f084b0804f00ac02280150279000600f8001034a32ac06f8026805b061c015c02d0052007c000802b120a099c19d931d11fe1a8434c867f0d1231cc1108ff1115a0bd407180fc805726040bf802b021900b64c08029003e04840bf8357021a1ffc3aa81fb00560064004801f06360084133895304ca192437d40278032007c18d8021046219cc07d8aa280330024014801f0636000405b8019222206941748027195605fc1a88085021a0e0c86786c90d32160ca3182d8804f006400f8021004e011438a86e505b5009e00f80b70032002400080271956005401f8079027a0ac40c34027803e1b940c340198032061c014801902fa009c01680090dc20aa40198c0900da071a019c0190c6d00b600a8029003e05cc0b340278052016400cc019024205fc0868027027a0054015c029003e0b643ff8755238a0b8a013c029003e0c6c4b182d706ad00660bf801f004e0bbc174820710c237f438488070031009e0bf801f016e0bd418d822d004e211ca3180198052020408640098052007c18d8009002200640af82050146027c88880270056211c0bf810d010200ac00f831b28c500ae00f82050636028c888815f0052016497386368053007c0348029003f007c086802d004200cc01580410086112402f806100ce0a1a020c0330056007c02a8041000200840ec833d00fa1c24a3180150fca0b84325813d009e05ec7e48fc51f5e179c21b81e08067010403981d9006601f600f82e5021a0154010864102f21d543ad90f7106638449be825280e7007c0c34067802a04da019c709002a059a015c01f021a015402086c703b200ac708881d21e647141f5402b80420f2200fc02d0042007c0bf8042803f05fc02a801f005600540168055003e00ac25883d908920f2c2098307197e20943d983e70126023c01986bb104e1e3440e80210bce134427093bb086a10cc2878cef00ce084c039855b0c2e06cc053407380aa010400082af034d019e02a8041055e060a00fc02d07b200b40208001003e0cdc030c307005a015402082af0cc20a1a02ac02d004201540bf8671008501560108041005a015402181d905ca218c1298001002a18b409e81670c3a3f1202ac041005a173422481d9067a0b942298863058a08240ef84a6809f0104016817103b20aaa015c0210bce00b400080430e2a0a1c18390610056431a020c041005a013c152810f002a13840948098809f0104010804f0ba6173402a820f06b6017e18785cd0129015601085d3067e1c240bf8861021a1f4c2a6404f8dee01062ee802d0892) (q (ReplayFast.packedGroup 6 0x47401e81031b0e008c2f185a90b1a02bc00580b900960f34a938081028e036c7bf403d807e00f40664037857a01343f9403381be004e048807d001e549c35582a2801f01f4048800f012a019403180e11042051c0a5808d004e4cec7238044801f02443db807d00cd000e0068037001e009c001400f806e014403e8091001e2084019804480070144009800f00fa024404a82bf0b36000c99d814b028e0232022c045010900de03e8091006d0146007807d239d00dea93800e8067003c04887b6805b3eec10e8fc4802701f4048800f012e1edc0068062801f01f4007800d00261aac04080910252009c01680130d561a8c354800d001e01f404a8037014e0af42a580cb0066014403b8a011852495c3a3853d0be5014660e8a0918661eac151819b0ef100de1378077024e2f12016c0270252004c35586a30d52003c0158091064627ac5f380a70a962fec06587df17f1004e03e800d00cd003e03e800d00320a8c048813d014e01440168019001a00ac03e80d90cf247ac96c815d01ea03cc02a8103033a3b1462284e9002607c401b805f06960774007825f033d004e0ce84e91d8a1f4414a81f50c9e0754011846b27c6004a02ac05500fa089a02ac0df00a200b400c800d00fa01540f8809e80ab00640068054813f02440b6802b0d521a8c0f78049020e528415c823527c60b7411683610362032c54d87eb162d025e048807d2a4d023629d821d1ce1021603182bd0725020607e8fae80e3319c75540698126027a02cc09901120162033c01900ce0152032d1cf00ca019e00c81d1043a4212032d1cf0032015602a90a080c703bc1218300806f00dc0e8821d2065017e2de85e880ab07848394053802e010a022c007026100fe0138118807b001c2d680cf09be0f441e7808501ee09c433a403b82aa3dc201bc007011a40f2019c30506062842018c311240e4e840a38580804b4b941a08158803f10e4078401180de0852002c01f00220014003803101b23bf40124031803e001400380311e56089473240318022001c9898108803f00440b780310b22007c14c8032806305bc0028007021203640eb8f22802300440b78011000e02fc00280d90325004600380bf000a129400380bf000a036410e8f32800b0044003803101ba0194002803707fa35b410e90b28063004477e800701d6004401d8177000a00dc0e880d70062159201dc005006e001c2c8858d01d618640e89078800b00dc003803d000a16442c690670806424a002c03d000e00dc81d8011000a05dc045803f0076419a01fc03d1dfa004201ec007006e004406e92a3000e40ec84785970c2e424a01dc5b524c10046061803b000e02fc08480e7007a00440b59180807b001c05f9527021100ee10a8007017e4c9408440378186007c0b78033800e02fc08480e7006605242c8950700224962019c007017e04249928144803f075c0b7801f006605540038efd1ebd00ce00f816f000e055401d401f82de001c01e801f01ba00cc22d802722d100ce003816f003e08bc0ff401f800e3bf40a7801f03ae3ea200fc03d000e009c8e592d901521a7c0524005818600cc00f816f000e001411781d72042405c3e68011004e05547a8803d2396053c7c9400582de0014747401f82de001c01b8285003e490406e403b845e3da200fc1eb00c6001c2c981ef003e16c48e6800b007600f42b687390a12118c5134037800e02fc08480e7104200440a4815502ae49647364033800e00cc4ae8033043a00dc9209026806f00cc1128efd065d00c62b48217006100ce01b8007021203740e890190f3e164c0f7801f0b62473401d803d0ada318c1f88133006500de003810901ba407c3cf859303de007c06b85b1239a00ec01e80c10ada318c1f8803388c60702012cf2503a23caa00fc0632551004605486a50145001e0348007001a0114008801f2306549c051869b12f5007e0728055001a01a40c64011818e009c0728045001a001c04080e300ce01a4920801f1fae07246b6843900220344769801d09d2532c18b802505ea07dc038401f808a015400680070102019c034811100260094019917706f6004404b843927961b0c2744013821e044408a4007804e01a40038013267635b4069401380d200dc006805501ca07e2003c03700d2019c06a80e3000e017c019803f0026008c2df800d01ca009c00f811903f1007e08191110bcd004e03380c8800f01540348007001a07a41a4908903ae42f2003c03700d23bf48c193250026001c0068027022e007a01bc00d018e0434029803700aa043a01bc069043e00da087c111218d04360338033021d014e034806701aa014c02f80330236043418586170225046e033876b002e49e2029c06900a6046c072800d05ed046e034861d00aa0c2c2cb810c80a701a408d80530221046e034811500a7014c1178720822b433430b906081ab035429a810e8227078484541118222183c30e906282234324309905881ab0154071856b0ada318c2d680d5022215ac02a80690b5a038c631856f00ce402477a9061042e0702088c06700e1043e08680c780d20034063410d80d24a8c0068036818f039406340d3801a015407280d28193151c064900681fb07447dd40ef9cf6087473f408d83c240ba02fc01900aa013c07e80ef0ad61a7c02f84910f5e110408482630cf6) (ReplayFast.packedGroup 6 0x12c002801f2a1a1d54879874921ee1e4c17d825d001e3144319808f0e86072c512801b1471003e5298a2d14c6095c520400580022a4c54187df1521000e002800f0006001400391fb008a00ca00cc0610045002e03c80070015000601480190056007402183110002171c01280370dce1e8432281010f6100de00c802b003a010c00085c7004e00dc055802e804b0064015801d008600a401b80930ca500760018025004e007201ac36907f60032014c0190056009c025898e803300a400085c70056009c01f804b0032266c176899d29060cb44669531103a0c644c44019809600fc01480190002171c08092570f421d1c20a8a9880530064223802880630b5494c8a128053009c001801d8206098c08c800523f5006600c801d0d96005c00f82c900960b02012c001006e001c04981ad0bb2154400280df0daa15ca00ec019003a0094a86801f05921d543a48029006202b426f80370126010421b900514a500c6164865f157900a601b80930082009c0038463112a03e404780b705d6058c16a4025806e024c32980010b8e009ca86801f0eaa0b5487b80b723c218ec2b9401d803200042e3950d0eaa43dc0128e110069006601c8031003a00a400c802580962a3200cc0190216197c0208007112a028c06f80b706aa00cc57f806f004900e61318029803a00c40818041000e00dc02c8c330cbe01a200ec0370072024c01d804f008e007405184390d3200a424a837502560a02023c03b006e024c003866708c6037c35280be803b00dc0498027000e00749eb80370106239201dc037012601040138007000a0164028801d27ad00e60138119006200ac01c8c33083e005c57a825f013a01cc7ae4039806e001c044803901420b245ca4039806e022401c82c9172d00e60138119006e218c16481c501062932018c0010b8e00c401c8035004e1e8402583e48073009c01b800701261cdc01c82c9139d00e601b8093065600042e38027000e026402480fb014610e431d869923c2125440e81210bd604ac879817500fe329a018c0370082009c003803101261cdc01c8a4f132d00e621b8036806300c401ac02700962652018c32b0002171c3d08e11103a051c87981788003000c0004011865654c40258a27145e040401887a70c261e82000c041000e435401b8a5d01be004405f8c49000e00dc52e80df017e0004019809b27ae05ac037804680230004003803714ba037c0198027023200d401c803b00224f5a01dc03706ee210c1aa40398056033201ac007006e297406f913a8003001c01b8a5d01be02fc04d86a5000100be0fe87a113e1009612f81a2803f04a41ae400d80ca007c0038149001a015406c8025029e016c01b8007053e407c094806a804b019400f8075001a017c0318055006e001c7818f9300ae100c2c586c11f6e1dcc3d6824708d20a2c378802524d9007e006805f00c6019402a807d003e00dc03d8007006a40ec80f8f670b16017406c80df1e563b9c3608239010e00bc3b9818b0f5a03a4a1c8246806b00dc00381551ea63d442c5805d01b23be420186c11eda1dcc3d6824708d211b409e803b0de20acc0ac926c803f00dc03f807b242a009c076801e801b019401b8007001a020c019400d810a01b403b859300ca017c01a8055000e1cec3d2848d001a0db4a85863500e2001c0458237006e020481d8df5020a3d9c2b480390342019c3b38785230e03642da82612642092c1158897145102060ec800702aa00ec7a9846d011a0202006c065000e1ebc09a8033001a00da042c07700ca00dc0038149010601ec08e873b03b202140038149011b03641154085806e001c0328149010601d402f80630d3e125c14580819452097c536407d80ca001c019407780ca1dbc01b4063800e018a03ac0071f3a053c81d406b8b1601aa033c56906a5019602f80070032018e0028eb2806b00dc003815f02ba00d4634405f829601d4003803300be0064016405f806e024c0448007004e00641b691cb0f710156003805f000e015474f815720cd017e00c907280ab001400c800700c6001c833803700fe001434f814f02aa3ea47af8027003e4b62002c003000a0194003800300aa4264778800700aa000c84c8027000a01fc03e4055800e000c002807f004e017c033807702aa015203bc0771eb901961d9806480ef18847bb4065800a001c06c807f004e1be4032806700ed01f60aa80671ee501de0aa8f7310ea3d92033d2d90152472a032c14f0059017e02f8063877a00da02fc037005a0eb41d9814f00ab426485a862120a500b601680071f75014604980bd22b500b60078fa7005a001402a83b300a1015600780d91e0e0fec7d7402d801e103402a802d1dfa020202acfa7077601463108fc48097000c00280830b5e012a026c7df16f1012e00380be8047001c0018005016a008a024c09901120312022c06f242900fe0558036807b04a4191403780060012019c3bf0211008e35a86811a09008656e89f10b922fb200fc01f0051004e1e5840510ce1efa007c0030041003606f807f04aa00d2005c0b300070034048807d001e549c355800b000619e41514003801e1aac005809100fa549c1518003001e02448f580df01ea03cc06783cf0091002e03e800f0026024435586a30d52000c0158095004e00cc06783f109be0f3c2b580d9006e))) (q (q (ReplayFast.packedGroup 3 0x46209800d06d20ce42fa8012800f001c007c0030009001e0018007001e02ec00840198bea4df487883cb082620c401a88688023000c000802b004e010c0088bed0b961a7401780f901fe322c0264011800200ac3ef80b117ca4df492f886c801f00040158be717f617243ef805315ad00160158015014e018401e813d0059000e0018015000e02ec002804b00020b1c164830315322a1c4638223001d001602582c70006005400c80110ffe1e5422a800504ae006a008c32b2a62000c00880b1145d006e0008a5b0fbe299200cc001005620fc3ef8742800b000452187df1471000e000802b0032000c13182c9058e) (ReplayFast.packedGroup 2 0x5c025899a8013001c00180271422005c00582eb0061001e0018027000e012c4cb400780060004013950d0eaa43dc02586331325000e0078001000e04a4001802b0012218c5f640098006001c0078001025211a40158027119e0f2c209800d06d24ad420380c30022008459b820304a200242f683270025)) (q (ReplayFast.packedGroup 1 0x4013802b000e279c002801913e1001600280078006009c00380150012012c4ce4009804e000c00080190096264a003c003004e001c004801f05aa) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42017 : (runProg 6 (evenMask 217) (s42017,get4 s42017 0) p42017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h20 h28 h34 h39 h46 h56 h64 h72 h76 h79 h80 h88 h98 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s42017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,Z7547,(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),Z5159,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1993 39),Z5752,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2831,Z6612,Z2831,Z2831⟩⟩,⟨⟨Z183,(R Z4276 u20 20),Z7782,Z183⟩,⟨(R u28 Z1323 28),(R Z5383 u20 20),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2217,Z6020,Z2217,Z2217⟩,⟨(R u124 Z3030 124),Z6774,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u12 Z472 12),Z4449,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1502 29),Z5498,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),Z6182,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3291 124),(R Z7056 u88 88),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4704,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1815,Z5612,Z1815,Z1815⟩,⟨(R u49 Z2586 49),Z6392,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3540,(R Z7291 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,Z7606,(R u65 Z32 65)⟩,⟨Z1117,(R Z5316 u20 20),Z1117,Z1117⟩,⟨(R u56 Z2047 56),Z5800,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2859 56),Z6648,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u72 Z275 72),Z4318,(R Z7807 u64 64),(R u72 Z275 72)⟩,⟨(R u28 Z1369 28),Z5421,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2244,(R Z6056 u88 88),Z2244,Z2244⟩,⟨(R u124 Z3084 124),Z6849,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z512,Z4508,Z512,Z512⟩,⟨(R u93 Z1534 93),Z5525,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2478,Z6218,Z2478,Z2478⟩,⟨Z3326,(R (R Z7117 u64 64) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z907 u20 20),Z5089,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u34 Z1832 34),Z5646,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2626,Z6436,Z2626,Z2626⟩,⟨Z3635,(R Z7338 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4132,(R Z7663 u88 88),(R u65 Z66 65)⟩,⟨Z1170,(R Z5338 u20 20),Z1170,Z1170⟩,⟨(R u109 Z2122 109),Z5875,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2968 u60 60),Z6682,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z298,Z4364,(R Z7831 u64 64),Z298⟩,⟨Z1412,Z5443,Z1412,Z1412⟩,⟨(R u124 Z2280 124),(R Z6098 u64 64),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6869,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4546,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1590 93),Z5549,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z6264,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3375,Z7180,Z3375,Z3375⟩⟩,⟨⟨Z936,Z5109,Z936,Z936⟩,⟨(R Z1867 u98 98),Z5678,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2719 113),(R Z6476 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3706,(R Z7382 u64 64),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4172,(R (R Z7681 u64 64) u88 88),(R u65 Z116 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5358 u20 20),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2185,(R Z5982 u88 88),Z2185,Z2185⟩,⟨Z2989,Z6726,Z2989,Z2989⟩⟩,⟨⟨(R u72 Z392 72),Z4404,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1486 93),Z5466,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6146,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3207,Z7003,Z3207,Z3207⟩⟩,⟨⟨Z671,Z4602,Z671,Z671⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5588,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 (R u34 Z2528 34) 49),(R Z6354 u88 88),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩,⟨Z3489,Z7258,Z3489,Z3489⟩⟩,⟨⟨Z983,Z5136,Z983,Z983⟩,⟨(R u34 Z1937 34),Z5715,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R Z2781 u120 120),Z6584,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3761,(R (R Z7511 u64 64) u88 88),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R Z7560 u64 64),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),Z5172,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u39 Z2001 39) u47 47),Z5768,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6620,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4288 u20 20),(R Z7790 u64 64),(R u65 Z221 65)⟩,⟨Z1350,(R Z5389 u20 20),Z1350,Z1350⟩,⟨Z2225,(R Z6028 u64 64),Z2225,Z2225⟩,⟨(R u124 Z3034 124),Z6798,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z492,Z4464,Z492,Z492⟩,⟨(R u29 Z1506 29),Z5509,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6198,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨(R u124 Z3297 124),Z7082,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5074 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u34 Z1820 34),Z5619,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 Z2590 49),(R Z6404 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3585,Z7311,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R Z7617 u64 64),(R u1 Z37 1)⟩,⟨Z1140,(R Z5321 u20 20),Z1140,Z1140⟩,⟨(R u72 Z2074 72),Z5806,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2893,Z6656,Z2893,Z2893⟩⟩,⟨⟨Z282,Z4330,(R Z7811 u64 64),Z282⟩,⟨Z1380,Z5426,Z1380,Z1380⟩,⟨(R u12 Z2251 12),Z6072,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z3092 124),(R Z6855 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4514,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 Z1555 29),Z5531,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2482,Z6226,Z2482,Z2482⟩,⟨Z3333,(R Z7144 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z922,Z5093,Z922,Z922⟩,⟨Z1849,Z5656,Z1849,Z1849⟩,⟨(R u124 Z2663 124),Z6444,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3642,Z7362,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z4142,(R Z7667 u88 88),Z88⟩,⟨Z1192,(R Z5342 u20 20),Z1192,Z1192⟩,⟨(R u34 Z2138 34),Z5954,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R Z2972 u60 60),Z6692,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4372,(R Z7839 u64 64),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5448,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u45 Z2306 45),Z6106,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6880 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z569 12),Z4553,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u28 Z1611 28),Z5558,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u113 Z2516 113),Z6272,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3452,(R Z7203 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R Z960 u20 20),Z5116,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1871,Z5691,Z1871,Z1871⟩,⟨(R u56 Z2736 56),(R Z6484 u88 88),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3719,(R Z7391 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4254 u20 20),Z7770,(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),(R Z5364 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,Z5998,Z2189,Z2189⟩,⟨Z2999,(R Z6752 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z406,Z4421,Z406,Z406⟩,⟨(R u93 Z1490 93),Z5472,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z6154,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7010,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4618,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨Z1765,Z5596,Z1765,Z1765⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6368,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩,⟨Z3496,Z7266,Z3496,Z3496⟩⟩,⟨⟨Z988,Z5141,Z988,Z988⟩,⟨Z1953,Z5720,Z1953,Z1953⟩,⟨Z2785,Z6592,Z2785,Z2785⟩,⟨Z3765,Z7534,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3855,(R Z7573 u88 88),(R u65 Z24 65)⟩,⟨Z1095,Z5181,Z1095,Z1095⟩,⟨(R u39 Z2032 39),Z5774,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 Z2843 56),Z6630,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z255,(R Z4294 u20 20),Z7798,Z255⟩,⟨(R Z1355 u92 92),(R Z5406 u20 20),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2236,Z6036,Z2236,Z2236⟩,⟨Z3042,Z6811,Z3042,Z3042⟩⟩,⟨⟨Z504,Z4472,Z504,Z504⟩,⟨(R u29 Z1510 29),Z5514,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6204,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3306,Z7088,Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5078 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1824,Z5632,Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6420,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,(R Z7320 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R Z7653 u88 88),(R u1 Z41 1)⟩,⟨(R Z1144 u88 88),(R Z5327 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2090 45),Z5838,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2927 113),Z6664,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4336,Z7818,(R u72 Z286 72)⟩,⟨Z1404,Z5432,Z1404,Z1404⟩,⟨(R u12 Z2260 12),Z6080,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 (R Z3101 u92 92) 124),Z6859,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z528,Z4526,Z528,Z528⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5536,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2496 49),Z6238,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3341,Z7148,Z3341,Z3341⟩⟩,⟨⟨Z926,Z5100,Z926,Z926⟩,⟨Z1853,Z5662,Z1853,Z1853⟩,⟨(R Z2677 u120 120),(R Z6460 u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3672,Z7370,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4150,(R Z7671 u88 88),(R u1 Z92 1)⟩,⟨(R Z1197 u88 88),(R Z5347 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u34 Z2150 34),Z5962,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2978,(R Z6700 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4380,(R Z7847 u64 64),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1472 29),Z5454,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2315 109),Z6120,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6950,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4569,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5571,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2520 113),Z6280,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3458,Z7219,Z3458,Z3458⟩⟩,⟨⟨Z969,Z5122,Z969,Z969⟩,⟨(R u109 Z1906 109),Z5697,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R (R Z6492 u64 64) u88 88),Z2754,Z2754⟩,⟨Z3737,Z7493,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4260 u20 20),Z7774,(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),(R Z5371 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,Z6004,Z2199,Z2199⟩,⟨(R Z3020 u60 60),Z6758,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4430,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1494 93),Z5479,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z6164,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3242,(R Z7021 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u80 Z712 80),Z4656,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u39 Z1783 39),Z5601,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2553 113),Z6374,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3503,Z7270,Z3503,Z3503⟩⟩,⟨⟨Z1031,Z5147,Z1031,Z1031⟩,⟨(R Z1973 u98 98),Z5733,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6600 u64 64),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,⟨Z3793,Z7539,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,Z7598,(R u65 Z28 65)⟩,⟨Z1108,Z5192,Z1108,Z1108⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5782,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 Z2850 56),Z6638,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z267,(R Z4310 u20 20),(R Z7802 u64 64),Z267⟩,⟨(R Z1359 u92 92),(R Z5417 u20 20),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2240,Z6048,Z2240,Z2240⟩,⟨(R u124 Z3079 124),(R Z6823 u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z508 u76 76),Z4490,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1530 93),Z5520,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2471 80),Z6210,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3318,Z7099,Z3318,Z3318⟩⟩,⟨⟨Z883,(R Z5083 u20 20),Z883,Z883⟩,⟨Z1828,Z5638,Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z6428,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3619,(R Z7331 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3970,(R (R Z7659 u64 64) u88 88),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1154,(R Z5331 u20 20),Z1154,Z1154⟩,⟨(R u109 Z2110 109),Z5855,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,(R Z6672 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z290,Z4349,Z7824,Z290⟩,⟨(R Z1408 u92 92),Z5437,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2273,Z6088,Z2273,Z2273⟩,⟨Z3105,Z6865,Z3105,Z3105⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4533,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5542,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2508 113),(R Z6248 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,Z7165,Z3357,Z3357⟩⟩,⟨⟨Z931,Z5104,Z931,Z931⟩,⟨Z1863,Z5671,Z1863,Z1863⟩,⟨Z2705,(R Z6468 u88 88),Z2705,Z2705⟩,⟨Z3680,Z7375,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4162,(R (R Z7677 u64 64) u88 88),(R u1 Z102 1)⟩,⟨Z1203,(R Z5353 u20 20),Z1203,Z1203⟩,⟨Z2178,Z5974,Z2178,Z2178⟩,⟨(R u124 Z2985 124),(R Z6708 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4386,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1477 29),Z5459,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z6136,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3198,(R Z6974 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4584,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u34 Z1723 34),Z5579,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u49 Z2524 49),(R Z6290 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R Z7234 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z979,Z5128,Z979,Z979⟩,⟨(R u34 Z1925 34),Z5708,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2777,Z6576,Z2777,Z2777⟩,⟨Z3756,(R Z7505 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4266 u20 20),Z7778,(R u72 Z173 72)⟩,⟨(R u28 Z1311 28),(R Z5376 u20 20),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2209,Z6012,Z2209,Z2209⟩,⟨(R Z3024 u60 60),(R Z6767 u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z459,Z4442,Z459,Z459⟩,⟨(R u93 Z1498 93),Z5492,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2363 109),Z6171,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3259,Z7045,Z3259,Z3259⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4688,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1811,Z5607,Z1811,Z1811⟩,⟨(R u49 Z2576 49),Z6382,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3528,Z7284,Z3528,Z3528⟩⟩,⟨⟨(R Z1039 u92 92),Z5152,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u39 Z1983 39),Z5741,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6606,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,⟨Z3806,Z7543,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R Z7551 u64 64),(R u1 Z8 1)⟩,⟨(R u93 Z1070 93),Z5160,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1996 39),Z5756,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6614,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4277 u20 20),Z7785,(R u72 Z186 72)⟩,⟨Z1327,(R Z5384 u20 20),Z1327,Z1327⟩,⟨Z2220,Z6022,Z2220,Z2220⟩,⟨(R u124 Z3031 124),Z6775,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u12 Z475 12),Z4450,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1503 29),Z5501,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2420 109),Z6184,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3293,Z7060,Z3293,Z3293⟩⟩,⟨⟨(R u80 Z819 80),Z4708,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1817 u103 103),Z5615,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),Z6396,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3542,(R Z7292 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,Z7607,(R u65 Z34 65)⟩,⟨Z1119,(R Z5317 u20 20),Z1119,Z1119⟩,⟨Z2067,Z5801,Z2067,Z2067⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6650 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u72 Z276 72),Z4322,Z7808,(R u72 Z276 72)⟩,⟨(R u28 Z1370 28),Z5422,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u12 Z2246 12),Z6066,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 Z3086 124),Z6850,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4510,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1535 93),Z5526,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2479 80),Z6220,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3327,Z7137,Z3327,Z3327⟩⟩,⟨⟨Z908,Z5090,Z908,Z908⟩,⟨(R u34 Z1833 34),Z5652,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2628,Z6438,Z2628,Z2628⟩,⟨Z3637,(R Z7339 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R Z7664 u88 88),(R u65 Z67 65)⟩,⟨Z1172,(R Z5339 u20 20),Z1172,Z1172⟩,⟨(R u109 Z2128 109),Z5879,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2969 u60 60),Z6684,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z300,Z4366,Z7833,Z300⟩,⟨(R u28 Z1414 28),Z5444,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u124 Z2282 124),(R Z6100 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6873 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z564 u79 79),Z4548,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1592 93),Z5550,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),Z6266,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3378,Z7181,Z3378,Z3378⟩⟩,⟨⟨(R Z957 u20 20),Z5110,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1868 u98 98),Z5679,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2720 113),(R Z6478 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3710,Z7383,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4182,(R (R Z7684 u64 64) u88 88),(R u65 Z117 65)⟩,⟨Z1254,(R Z5361 u20 20),Z1254,Z1254⟩,⟨(R Z2186 u98 98),(R Z5984 u88 88),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2990,Z6740,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4416,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1487 93),Z5467,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z6148,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3208,Z7004,Z3208,Z3208⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4604,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5589,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2529 49),(R Z6356 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3491,Z7259,Z3491,Z3491⟩⟩,⟨⟨Z984,Z5137,Z984,Z984⟩,⟨Z1940,Z5716,Z1940,Z1940⟩,⟨(R Z2782 u120 120),Z6586,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3762,Z7531,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3850,(R Z7563 u64 64),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),Z5176,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u39 Z2002 39) u47 47),Z5769,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6622,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4290 u20 20),(R Z7793 u64 64),(R u65 Z227 65)⟩,⟨Z1352,(R Z5398 u20 20),Z1352,Z1352⟩,⟨Z2230,Z6030,Z2230,Z2230⟩,⟨(R u124 Z3035 124),Z6799,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z495,Z4466,Z495,Z495⟩,⟨(R u29 Z1507 29),Z5510,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6200,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3300,(R Z7083 u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5075 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u34 Z1821 34),Z5620,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2591 49),Z6414,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3589,Z7312,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,Z7625,(R u1 Z38 1)⟩,⟨Z1141,(R Z5322 u20 20),Z1141,Z1141⟩,⟨(R (R Z2077 u103 103) u120 120),Z5809,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u49 Z2895 49),Z6658,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z283,Z4332,Z7813,Z283⟩,⟨Z1400,Z5429,Z1400,Z1400⟩,⟨Z2253,Z6074,Z2253,Z2253⟩,⟨(R u124 Z3095 124),Z6856,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4516,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5532,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2490 49),Z6228,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3335,Z7145,Z3335,Z3335⟩⟩,⟨⟨Z923,Z5095,Z923,Z923⟩,⟨Z1850,Z5657,Z1850,Z1850⟩,⟨(R u124 Z2668 124),(R Z6446 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3644,Z7363,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4144,(R Z7668 u88 88),(R u1 Z89 1)⟩,⟨Z1193,(R Z5343 u20 20),Z1193,Z1193⟩,⟨Z2140,Z5956,Z2140,Z2140⟩,⟨(R u124 Z2973 124),Z6694,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4374,Z7844,(R u39 (R u15 Z320 15) 39)⟩,⟨(R (R u28 (R Z1435 u20 20) 28) u60 60),Z5449,(R (R u28 (R Z1435 u20 20) 28) u60 60),(R (R u28 (R Z1435 u20 20) 28) u60 60)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),Z6108,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47)⟩,⟨Z3158,(R Z6882 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4556,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5566,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z6274,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3454,Z7206,Z3454,Z3454⟩⟩,⟨⟨Z962,Z5117,Z962,Z962⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5692,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2748 56),(R Z6486 u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3724,(R Z7394 u64 64),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4256 u20 20),Z7771,(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),(R Z5366 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2191,Z6000,Z2191,Z2191⟩,⟨Z3011,Z6755,Z3011,Z3011⟩⟩,⟨⟨(R u1 Z408 1),Z4422,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1491 93),Z5474,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z6156,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7011,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4620,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u39 Z1770 39),Z5597,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2549 113),Z6370,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3498,Z7267,Z3498,Z3498⟩⟩,⟨⟨Z1018,Z5142,Z1018,Z1018⟩,⟨Z1966,Z5723,Z1966,Z1966⟩,⟨(R Z2786 u120 120),Z6594,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3767,Z7535,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3856,(R Z7576 u88 88),(R u65 Z25 65)⟩,⟨Z1098,Z5182,Z1098,Z1098⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5777,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 Z2844 56),Z6632,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z257,(R Z4296 u20 20),Z7799,Z257⟩,⟨(R Z1356 u92 92),(R Z5407 u20 20),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2237,Z6038,Z2237,Z2237⟩,⟨Z3043,(R Z6820 u88 88),Z3043,Z3043⟩⟩,⟨⟨Z505,Z4474,Z505,Z505⟩,⟨(R u93 Z1527 93),Z5515,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2468 80),Z6206,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u124 Z3309 124),Z7089,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5079 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1825,Z5633,Z1825,Z1825⟩,⟨(R u113 Z2605 113),Z6422,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3614,Z7324,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3885,(R Z7654 u88 88),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1145 u88 88),(R Z5328 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2095 45),Z5841,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2928 113),Z6666,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4342,Z7819,(R u72 Z287 72)⟩,⟨Z1405,Z5433,Z1405,Z1405⟩,⟨Z2269,Z6082,Z2269,Z2269⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z6862 u64 64),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4528,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1566 29),Z5537,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6242,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3351,Z7152,Z3351,Z3351⟩⟩,⟨⟨Z927,Z5101,Z927,Z927⟩,⟨Z1854,Z5666,Z1854,Z1854⟩,⟨Z2681,(R Z6462 u88 88),Z2681,Z2681⟩,⟨Z3675,Z7371,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4152,(R (R Z7672 u64 64) u88 88),(R u1 Z99 1)⟩,⟨(R Z1198 u88 88),(R Z5350 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u34 Z2151 34),Z5964,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2979,Z6702,Z2979,Z2979⟩⟩,⟨⟨(R u72 Z380 72),Z4381,(R Z7848 u64 64),(R u72 Z380 72)⟩,⟨(R u29 Z1473 29),Z5455,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),(R Z6122 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6951,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4570,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6284,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3460,(R Z7230 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z970,Z5125,Z970,Z970⟩,⟨(R u109 Z1917 109),Z5700,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,Z6570,Z2768,Z2768⟩,⟨Z3738,Z7495,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z139,(R Z4262 u20 20),(R Z7775 u64 64),Z139⟩,⟨Z1304,(R Z5372 u20 20),Z1304,Z1304⟩,⟨Z2203,Z6006,Z2203,Z2203⟩,⟨(R Z3021 u60 60),Z6759,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4432,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1495 93),Z5480,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),(R Z6166 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3245,Z7029,Z3245,Z3245⟩⟩,⟨⟨Z722,Z4668,Z722,Z722⟩,⟨(R Z1789 u33 33),Z5602,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2555 113),Z6376,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3505,(R Z7271 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5148,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1975 u98 98),Z5736,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u56 (R u39 Z2793 39) 56),Z6602,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩,⟨Z3794,Z7540,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,Z7599,(R u65 Z29 65)⟩,⟨Z1109,(R Z5313 u20 20),Z1109,Z1109⟩,⟨Z2041,Z5788,Z2041,Z2041⟩,⟨(R u56 Z2852 56),Z6640,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4312 u20 20),Z7803,(R Z268 u8 8)⟩,⟨Z1360,Z5418,Z1360,Z1360⟩,⟨Z2241,Z6050,Z2241,Z2241⟩,⟨(R u124 Z3080 124),(R Z6824 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4492,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1531 93),Z5521,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2474 80),Z6212,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3319,Z7103,Z3319,Z3319⟩⟩,⟨⟨(R Z904 u20 20),(R Z5086 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u34 Z1829 34),Z5641,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2615 113),Z6430,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3620,(R Z7334 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4126 u20 20),(R Z7660 u88 88),(R u65 Z62 65)⟩,⟨Z1155,(R Z5333 u20 20),Z1155,Z1155⟩,⟨(R u109 Z2115 109),Z5856,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,Z6674,Z2946,Z2946⟩⟩,⟨⟨Z291,Z4350,Z7825,Z291⟩,⟨(R Z1409 u92 92),Z5438,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u124 Z2274 124),Z6090,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6866,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4534,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1580 93),Z5544,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z6258,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3359,(R Z7169 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z932,Z5105,Z932,Z932⟩,⟨Z1864,Z5673,Z1864,Z1864⟩,⟨(R u113 Z2708 113),(R Z6470 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3682,(R Z7376 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4164,(R Z7678 u88 88),(R u1 Z103 1)⟩,⟨(R u56 Z1205 56),(R Z5354 u20 20),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2181,Z5976,Z2181,Z2181⟩,⟨(R u124 Z2986 124),(R Z6710 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 Z386 72),Z4388,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5462,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2320 109),Z6138,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3199,(R (R Z6981 u64 64) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4588,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u34 Z1729 34),Z5580,(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u49 (R u34 Z2525 34) 49),(R Z6292 u64 64),(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩,⟨Z3465,(R Z7235 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z980,Z5129,Z980,Z980⟩,⟨(R u34 Z1930 34),Z5710,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2778,Z6578,Z2778,Z2778⟩,⟨Z3758,(R Z7506 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4270 u20 20),Z7779,(R u72 Z174 72)⟩,⟨Z1316,(R Z5377 u20 20),Z1316,Z1316⟩,⟨(R Z2210 u47 47),Z6014,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3026 124),Z6771,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u12 Z460 12),Z4444,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1499 93),Z5493,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),Z6172,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3260,(R Z7052 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4690,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R Z1812 u103 103),Z5608,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2577 49),Z6384,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3531,Z7285,Z3531,Z3531⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z5155,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u39 Z1984 39),Z5742,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u39 Z2801 39),Z6608,(R u39 Z2801 39),(R u39 Z2801 39)⟩,⟨Z3823,Z7544,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3843,Z7553,(R (R u1 Z18 1) u33 33)⟩,⟨(R u93 Z1076 93),Z5163,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u39 Z1998 39) u47 47),Z5759,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R Z2835 u120 120),Z6616,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4278 u20 20),(R Z7786 u64 64),(R Z191 u76 76)⟩,⟨Z1341,(R Z5385 u20 20),Z1341,Z1341⟩,⟨Z2223,Z6024,Z2223,Z2223⟩,⟨(R u124 Z3032 124),(R Z6778 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z478,Z4452,Z478,Z478⟩,⟨(R u29 Z1504 29),Z5502,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6186 u88 88),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3294,Z7064,Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4732,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1818,Z5616,Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R Z6400 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3546,Z7307,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3877,Z7608,Z35⟩,⟨Z1128,(R Z5318 u20 20),Z1128,Z1128⟩,⟨(R u72 Z2069 72),Z5802,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z6652 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u72 Z277 72),Z4326,Z7809,(R u72 Z277 72)⟩,⟨Z1375,Z5424,Z1375,Z1375⟩,⟨Z2247,Z6068,Z2247,Z2247⟩,⟨(R u124 Z3089 124),Z6851,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4512,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1536 93),Z5527,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2480 80),Z6222,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3328,Z7138,Z3328,Z3328⟩⟩,⟨⟨Z920,Z5091,Z920,Z920⟩,⟨(R u34 Z1834 34),Z5653,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6440,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3639,(R Z7341 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4136,(R Z7665 u88 88),(R u65 Z69 65)⟩,⟨Z1174,(R Z5340 u20 20),Z1174,Z1174⟩,⟨Z2133,Z5899,Z2133,Z2133⟩,⟨(R Z2970 u60 60),(R Z6688 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u15 Z314 15),Z4368,Z7835,(R u15 Z314 15)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5445,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u124 Z2285 124),Z6102,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6876,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z567 12),Z4550,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1594 93),Z5553,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),Z6268,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3434,Z7183,Z3434,Z3434⟩⟩,⟨⟨(R Z958 u20 20),Z5113,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1869,Z5687,Z1869,Z1869⟩,⟨Z2731,(R Z6480 u88 88),Z2731,Z2731⟩,⟨Z3715,(R Z7387 u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4184,(R (R Z7687 u64 64) u88 88),(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),(R Z5362 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2187 u98 98),Z5994,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2991,Z6741,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4418,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1488 93),Z5468,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6150,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3209,(R Z7008 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),Z4614,(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5592,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6366,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩,⟨Z3493,(R Z7264 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z985,Z5138,Z985,Z985⟩,⟨(R u34 Z1943 34),Z5718,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R Z2783 u120 120),Z6588,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3763,Z7532,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3852,(R Z7566 u64 64),(R u65 Z22 65)⟩,⟨(R u93 Z1088 93),Z5177,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2030,Z5772,Z2030,Z2030⟩,⟨(R Z2839 u103 103),(R Z6626 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z244,(R Z4292 u20 20),(R Z7795 u64 64),Z244⟩,⟨Z1353,(R Z5401 u20 20),Z1353,Z1353⟩,⟨Z2233,Z6032,Z2233,Z2233⟩,⟨Z3037,(R Z6805 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z502,Z4468,Z502,Z502⟩,⟨(R u29 Z1508 29),Z5511,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z6202,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨(R u124 Z3302 124),Z7086,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5076 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u34 Z1822 34),Z5623,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2602 113),Z6416,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3591,Z7313,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3881,(R Z7629 u64 64),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z1142 u88 88),(R Z5325 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2083,Z5810,Z2083,Z2083⟩,⟨(R u49 Z2907 49),Z6660,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z284 72),Z4333,(R Z7814 u64 64),(R u72 Z284 72)⟩,⟨Z1401,Z5430,Z1401,Z1401⟩,⟨(R u12 Z2255 12),Z6076,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u124 Z3099 124),Z6857,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4518,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1557 29),Z5533,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2492 49),(R Z6230 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3337,Z7146,Z3337,Z3337⟩⟩,⟨⟨Z924,Z5096,Z924,Z924⟩,⟨Z1851,Z5658,Z1851,Z1851⟩,⟨(R u124 Z2669 124),(R Z6448 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3649,Z7364,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4146,(R Z7669 u88 88),(R u1 Z90 1)⟩,⟨(R Z1195 u88 88),(R Z5345 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u34 Z2144 34),Z5958,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u124 Z2975 124),Z6696,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z329 72),Z4376,(R Z7845 u64 64),(R u72 Z329 72)⟩,⟨(R u29 Z1468 29),Z5452,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6114,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6901,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u12 Z574 12),Z4564,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u80 Z1642 80),Z5567,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2518 113),Z6276,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3455,Z7207,Z3455,Z3455⟩⟩,⟨⟨Z967,Z5118,Z967,Z967⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5693,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 Z2749 56),(R Z6488 u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3733,(R Z7489 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4257 u20 20),Z7772,(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),(R Z5367 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,Z6002,Z2197,Z2197⟩,⟨Z3012,Z6756,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z434 65),Z4426,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1492 93),Z5475,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),Z6158,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7015 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u80 Z709 80),Z4652,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u39 Z1771 39),Z5598,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2550 113),Z6371,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3500,Z7268,Z3500,Z3500⟩⟩,⟨⟨Z1019,Z5143,Z1019,Z1019⟩,⟨(R Z1971 u98 98),Z5724,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2787,Z6596,Z2787,Z2787⟩,⟨Z3773,Z7537,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3857,(R (R Z7577 u64 64) u88 88),(R u65 Z26 65)⟩,⟨Z1101,Z5185,Z1101,Z1101⟩,⟨(R u39 Z2035 39),Z5778,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 Z2846 56),Z6634,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z264,(R Z4306 u20 20),Z7800,Z264⟩,⟨(R Z1357 u92 92),(R Z5410 u20 20),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2238,Z6040,Z2238,Z2238⟩,⟨Z3044,(R Z6821 u88 88),Z3044,Z3044⟩⟩,⟨⟨(R Z506 u76 76),Z4476,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1528 93),Z5516,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2469,Z6207,Z2469,Z2469⟩,⟨(R Z3314 u120 120),Z7093,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5081 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1826,Z5636,Z1826,Z1826⟩,⟨(R u113 Z2612 113),Z6424,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3615,Z7325,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R Z7655 u88 88),(R u1 Z43 1)⟩,⟨(R Z1147 u88 88),(R Z5329 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2096 45),Z5842,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2933 113),Z6668,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4344,(R Z7822 u64 64),(R u72 Z288 72)⟩,⟨Z1406,Z5434,Z1406,Z1406⟩,⟨Z2270,Z6084,Z2270,Z2270⟩,⟨(R u124 (R Z3103 u92 92) 124),Z6863,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z554,Z4530,Z554,Z554⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5540,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2506 113),Z6244,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,Z7153,Z3352,Z3352⟩⟩,⟨⟨Z929,Z5102,Z929,Z929⟩,⟨Z1861,Z5667,Z1861,Z1861⟩,⟨(R u49 Z2682 49),(R Z6464 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3677,Z7372,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4154,(R Z7673 u88 88),(R u1 Z100 1)⟩,⟨(R Z1199 u88 88),(R Z5351 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u34 Z2156 34),Z5966,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u124 Z2983 124),Z6704,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4382,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1474 29),Z5457,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),(R Z6124 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,(R Z6958 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4572,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5575,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6286,Z2522,Z2522⟩,⟨Z3462,(R Z7231 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z971,Z5126,Z971,Z971⟩,⟨(R Z1920 u103 103),Z5701,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z6572,Z2769,Z2769⟩,⟨Z3739,(R Z7503 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,(R Z4264 u20 20),Z7776,Z141⟩,⟨Z1307,(R Z5373 u20 20),Z1307,Z1307⟩,⟨Z2204,Z6008,Z2204,Z2204⟩,⟨(R Z3022 u60 60),(R Z6763 u64 64),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4434,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1496 93),Z5488,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),(R Z6168 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3246,(R Z7030 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4672,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1799,Z5603,Z1799,Z1799⟩,⟨(R u113 Z2557 113),Z6378,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,(R Z7277 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5150,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1976 u98 98),Z5737,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6603,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,⟨Z3799,Z7541,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3873,(R Z7604 u64 64),(R u65 Z30 65)⟩,⟨Z1111,(R Z5314 u20 20),Z1111,Z1111⟩,⟨(R u56 Z2042 56),Z5796,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2853 56),Z6644,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z269 u8 8),Z4314,Z7804,(R Z269 u8 8)⟩,⟨(R u28 Z1365 28),Z5419,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2242,Z6052,Z2242,Z2242⟩,⟨(R u124 Z3081 124),(R (R Z6828 u64 64) u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z510,Z4496,Z510,Z510⟩,⟨(R u93 Z1532 93),Z5522,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2476 80),Z6214,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3320,(R Z7106 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R Z905 u20 20),(R Z5087 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u34 Z1830 34),Z5642,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2616 113),Z6432,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3632,(R Z7335 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4128 u20 20),(R Z7661 u88 88),(R u65 Z63 65)⟩,⟨Z1158,(R Z5334 u20 20),Z1158,Z1158⟩,⟨(R u109 Z2116 109),Z5862,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2952,Z6676,Z2952,Z2952⟩⟩,⟨⟨Z292,Z4352,(R Z7826 u64 64),Z292⟩,⟨(R Z1410 u92 92),Z5441,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u124 Z2276 124),Z6092,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6867,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4536,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1581 93),Z5545,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z6260,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3372,Z7175,Z3372,Z3372⟩⟩,⟨⟨Z933,Z5106,Z933,Z933⟩,⟨(R Z1865 u98 98),Z5674,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2713 113),(R Z6472 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3684,Z7378,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4168,(R Z7679 u88 88),(R u1 Z104 1)⟩,⟨(R u56 Z1210 56),(R Z5356 u20 20),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2183 u98 98),Z5978,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u124 Z2987 124),(R Z6712 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4396,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1484 93),Z5463,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6140,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3205,Z7001,Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4596,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u34 Z1730 34),Z5586,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u49 Z2526 49),Z6350,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3467,(R (R Z7237 u64 64) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z981,Z5132,Z981,Z981⟩,⟨(R u34 Z1931 34),Z5711,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2779,Z6580,Z2779,Z2779⟩,⟨Z3759,(R Z7507 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4272 u20 20),Z7780,(R u72 Z179 72)⟩,⟨(R u28 Z1321 28),(R Z5380 u20 20),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R Z2211 u47 47),Z6016,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 Z3028 124),Z6772,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z466,Z4446,Z466,Z466⟩,⟨Z1500,Z5494,Z1500,Z1500⟩,⟨(R u109 Z2365 109),Z6178,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3261,Z7054,Z3261,Z3261⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4692,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R Z1813 u103 103),Z5610,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),Z6386,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3536,(R Z7286 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z5156,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u39 Z1987 39),Z5745,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u39 Z2807 39),Z6610,(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨Z3826,(R Z7545 u64 64),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3847,Z7559,(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),Z5164,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u39 Z1999 39) u47 47),Z5760,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6618,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4280 u20 20),Z7789,(R u1 Z195 1)⟩,⟨Z1342,(R Z5388 u20 20),Z1342,Z1342⟩,⟨Z2224,(R Z6026 u64 64),Z2224,Z2224⟩,⟨(R u124 Z3033 124),(R Z6794 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z491,Z4462,Z491,Z491⟩,⟨(R u29 Z1505 29),Z5508,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R Z6188 u88 88),Z2435,Z2435⟩,⟨(R u124 Z3296 124),(R Z7067 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z5073 u20 20),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u34 Z1819 34),Z5618,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2589 49),(R Z6402 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3547,(R Z7308 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,Z7612,(R u1 Z36 1)⟩,⟨Z1139,(R Z5320 u20 20),Z1139,Z1139⟩,⟨(R u72 Z2071 72),Z5805,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6654,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z281,Z4329,Z7810,Z281⟩,⟨Z1376,Z5425,Z1376,Z1376⟩,⟨(R u12 Z2249 12),Z6070,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z3090 124),Z6853,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4513,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1553,Z5530,Z1553,Z1553⟩,⟨(R u80 Z2481 80),Z6224,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3331,Z7139,Z3331,Z3331⟩⟩,⟨⟨Z921,Z5092,Z921,Z921⟩,⟨Z1837,Z5654,Z1837,Z1837⟩,⟨(R u124 Z2662 124),Z6442,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3641,(R (R Z7342 u64 64) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4138,(R (R Z7666 u64 64) u88 88),(R Z87 u98 98)⟩,⟨Z1187,(R Z5341 u20 20),Z1187,Z1187⟩,⟨Z2136,Z5935,Z2136,Z2136⟩,⟨Z2971,Z6690,Z2971,Z2971⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4370,(R Z7836 u64 64),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5447,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R Z2290 u76 76),Z6104,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6877 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4552,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1606,Z5554,Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z6270,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3451,(R Z7187 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R Z959 u20 20),Z5114,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1870 u98 98),Z5688,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2734,(R Z6482 u88 88),Z2734,Z2734⟩,⟨Z3716,Z7390,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4188,Z7769,(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),(R Z5363 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2188 u98 98),Z5996,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2997,Z6748,Z2997,Z2997⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4420,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1489 93),Z5471,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6152,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3211,Z7009,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z4616,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5593,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 Z2531 49),Z6367,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3495,Z7265,Z3495,Z3495⟩⟩,⟨⟨Z986,Z5139,Z986,Z986⟩,⟨(R Z1948 u46 46),Z5719,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2784 u120 120),Z6590,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3764,Z7533,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R Z7570 u88 88),(R u65 Z23 65)⟩,⟨Z1091,Z5178,Z1091,Z1091⟩,⟨(R u39 Z2031 39),Z5773,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u56 Z2841 56),(R Z6628 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z247,(R Z4293 u20 20),Z7797,Z247⟩,⟨(R Z1354 u92 92),(R Z5403 u20 20),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2235,Z6034,Z2235,Z2235⟩,⟨Z3038,Z6810,Z3038,Z3038⟩⟩,⟨⟨Z503,Z4470,Z503,Z503⟩,⟨(R u29 Z1509 29),Z5512,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6203,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨(R u124 Z3303 124),Z7087,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5077 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1823,Z5624,Z1823,Z1823⟩,⟨(R u113 Z2603 113),Z6418,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3596,Z7318,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R Z7652 u88 88),(R u1 Z40 1)⟩,⟨(R Z1143 u88 88),(R Z5326 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),Z5816,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z6662,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4334,(R Z7816 u64 64),(R u72 Z285 72)⟩,⟨Z1403,Z5431,Z1403,Z1403⟩,⟨(R u12 Z2257 12),Z6078,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6858,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u15 Z525 15),Z4520,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1564 29),Z5535,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2494 49),(R Z6232 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3339,Z7147,Z3339,Z3339⟩⟩,⟨⟨Z925,Z5097,Z925,Z925⟩,⟨Z1852,Z5661,Z1852,Z1852⟩,⟨(R u124 Z2674 124),(R Z6458 u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3651,(R Z7369 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4148,(R Z7670 u88 88),(R u1 Z91 1)⟩,⟨(R Z1196 u88 88),(R Z5346 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u34 Z2145 34),Z5960,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u124 Z2976 124),(R Z6698 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4378,Z7846,(R u72 Z332 72)⟩,⟨(R u29 Z1470 29),Z5453,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z6118,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3180 u64 64),(R Z6947 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4568,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u80 Z1648 80),Z5570,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2519 113),Z6278,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3456,Z7210,Z3456,Z3456⟩⟩,⟨⟨Z968,Z5121,Z968,Z968⟩,⟨(R u109 Z1905 109),Z5696,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2750 56),(R (R Z6490 u64 64) u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3735,Z7492,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4258 u20 20),Z7773,(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),(R Z5368 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,Z6003,Z2198,Z2198⟩,⟨Z3018,Z6757,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4428,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1493 93),Z5476,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z6162,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3237 u47 47),Z7017,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u80 Z710 80),Z4654,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u39 Z1782 39),Z5599,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2552 113),Z6372,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3501,Z7269,Z3501,Z3501⟩⟩,⟨⟨Z1025,Z5146,Z1025,Z1025⟩,⟨(R Z1972 u98 98),Z5732,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u56 Z2789 56),(R Z6598 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3774,(R Z7538 u64 64),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,Z7597,(R u65 Z27 65)⟩,⟨Z1107,Z5186,Z1107,Z1107⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5781,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 Z2847 56),Z6636,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z265,(R Z4308 u20 20),Z7801,Z265⟩,⟨Z1358,(R Z5411 u20 20),Z1358,Z1358⟩,⟨Z2239,Z6046,Z2239,Z2239⟩,⟨Z3051,(R Z6822 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R Z507 u76 76),Z4486,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1529 93),Z5519,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2470 80),Z6208,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3317,(R Z7094 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5082 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1827,Z5637,Z1827,Z1827⟩,⟨(R u113 Z2613 113),Z6426,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3618,Z7328,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3950,(R Z7658 u88 88),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1148,(R Z5330 u20 20),Z1148,Z1148⟩,⟨(R Z2107 u33 33),Z5852,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2939 113),(R Z6670 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4345,Z7823,(R u72 Z289 72)⟩,⟨(R Z1407 u92 92),Z5436,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u124 Z2271 124),Z6086,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z6864,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z558,Z4532,Z558,Z558⟩,⟨(R u29 Z1568 29),Z5541,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),(R Z6246 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3353,(R Z7157 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z930,Z5103,Z930,Z930⟩,⟨Z1862,Z5670,Z1862,Z1862⟩,⟨(R u49 Z2687 49),(R Z6466 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3679,Z7373,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4156,(R Z7674 u88 88),(R u1 Z101 1)⟩,⟨Z1200,(R Z5352 u20 20),Z1200,Z1200⟩,⟨(R Z2159 u46 46),Z5968,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z2984 124),(R Z6706 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u72 Z383 72),Z4384,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1476 29),Z5458,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),Z6134,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3197,(R Z6973 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4582,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5576,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6288,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,(R Z7233 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z972,Z5127,Z972,Z972⟩,⟨Z1924,Z5707,Z1924,Z1924⟩,⟨Z2770,Z6574,Z2770,Z2770⟩,⟨Z3741,(R Z7504 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4265 u20 20),Z7777,(R (R Z164 u8 8) u20 20)⟩,⟨(R u28 Z1309 28),(R Z5375 u20 20),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2205,Z6010,Z2205,Z2205⟩,⟨(R Z3023 u60 60),Z6765,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z455,Z4436,Z455,Z455⟩,⟨(R u93 Z1497 93),Z5489,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),Z6170,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3258,Z7039,Z3258,Z3258⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4676,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1800,Z5606,Z1800,Z1800⟩,⟨Z2575,Z6380,Z2575,Z2575⟩,⟨Z3527,(R Z7282 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R Z1038 u88 88),Z5151,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u39 Z1981 39),Z5738,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u56 Z2796 56),Z6604,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3800,Z7542,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,Z7605,(R u65 Z31 65)⟩,⟨Z1114,(R Z5315 u20 20),Z1114,Z1114⟩,⟨(R u56 Z2044 56),Z5797,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2856 56),Z6646,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z270 u8 8),Z4316,Z7806,(R Z270 u8 8)⟩,⟨(R u28 Z1368 28),Z5420,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2243,(R Z6054 u88 88),Z2243,Z2243⟩,⟨(R u124 Z3083 124),Z6848,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z511 u76 76),Z4506,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1533 93),Z5523,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2477 80),Z6216,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3325,(R Z7110 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z906 u20 20),Z5088,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u34 Z1831 34),Z5645,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2617 113),Z6434,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3633,(R Z7336 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4130,(R Z7662 u88 88),(R u65 Z64 65)⟩,⟨Z1167,(R Z5335 u20 20),Z1167,Z1167⟩,⟨(R u109 Z2121 109),Z5868,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2965,Z6680,Z2965,Z2965⟩⟩,⟨⟨Z293,Z4362,(R Z7829 u64 64),Z293⟩,⟨(R Z1411 u92 92),Z5442,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2279,Z6094,Z2279,Z2279⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6868 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z562 u76 76),Z4545,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1583 93),Z5546,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),Z6262,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3373,(R Z7176 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z934,Z5108,Z934,Z934⟩,⟨(R Z1866 u98 98),Z5675,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2714 113),(R Z6474 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3688,Z7379,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4170,(R Z7680 u88 88),(R u65 Z115 65)⟩,⟨(R u56 Z1216 56),(R Z5357 u20 20),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2184 u98 98),Z5980,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u124 Z2988 124),Z6723,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4398,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1485 93),Z5464,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6142,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3206,Z7002,Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4600,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5587,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u49 Z2527 49),Z6352,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3488,Z7257,Z3488,Z3488⟩⟩,⟨⟨Z982,Z5133,Z982,Z982⟩,⟨(R u34 Z1936 34),Z5712,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2780,Z6582,Z2780,Z2780⟩,⟨Z3760,(R Z7508 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4274 u20 20),(R Z7781 u64 64),(R u72 Z180 72)⟩,⟨(R u28 Z1322 28),(R Z5381 u20 20),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R Z2212 u47 47),Z6018,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3029 124),Z6773,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u12 Z471 12),Z4448,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1501 29),Z5497,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),Z6180,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,Z7055,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4702,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1814 u103 103),Z5611,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2579 49),Z6388,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3538,(R Z7289 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z1042,Z5158,Z1042,Z1042⟩,⟨(R u39 Z1990 39),Z5746,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2828,Z6611,Z2828,Z2828⟩,⟨Z3827,Z7546,Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42017 ok42017)
