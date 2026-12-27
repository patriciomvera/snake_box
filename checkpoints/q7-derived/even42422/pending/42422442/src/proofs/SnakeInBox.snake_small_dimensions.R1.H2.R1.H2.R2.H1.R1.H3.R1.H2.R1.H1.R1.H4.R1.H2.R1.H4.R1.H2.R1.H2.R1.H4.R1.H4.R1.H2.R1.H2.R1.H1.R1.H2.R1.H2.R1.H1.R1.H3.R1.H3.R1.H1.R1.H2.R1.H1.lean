import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s21348 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 98967589650476) (lf 90119) (lf 90119)) (node (lf 26941189365777) (lf 114358739402766) (lf 26941189365777) (lf 26941189365777)) (lf 123159329702032) (lf 140754468897004)) (node (node (lf 13624500363) (lf 138551887888456) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925142) (lf 17181376568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1728715) (lf 3457327)) (node (node (lf 172037) (lf 1071941933532561430) (lf 172037) (lf 172037)) (node (lf 1441187619047669808) (lf 1153049061915164752) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7315693605) (lf 3482023)) (node (node (lf 98967590576260) (lf 6789068426640514777096) (lf 98967590576260) (lf 98967590576260)) (lf 128106595131529) (lf 130307497500845) (lf 94568603549726))) (node (node (node (lf 4630618117) (lf 7896017207143898185774) (lf 4630618117) (lf 4630618117)) (node (lf 12282405043) (lf 6789140490831622602772) (lf 12282405043) (lf 12282405043)) (lf 12544200348022960848916) (lf 141304157438144)) (node (node (lf 87420906365067) (lf 882790748243132424) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416630964) (lf 129756331606096) (lf 12416630964) (lf 12416630964)) (lf 15101305037) (lf 3547567)) (node (node (lf 5838921751) (lf 747687708499165220) (lf 5838921751) (lf 5838921751)) (lf 11953940565911115702276) (lf 7449944167) (lf 86871082516496)) (node (node (lf 1035927981531652230) (lf 8707601867903835865096) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 44535388872717) (lf 16577896691) (lf 109961766567966))) (node (node (node (lf 1543626759) (lf 117659421818926) (lf 1543626759) (lf 1543626759)) (node (lf 99517816152213) (lf 1153035863883120662) (lf 99517816152213) (lf 99517816152213)) (lf 65426780905495) (lf 3293449)) (node (node (lf 44531361898509) (lf 108862053597196) (lf 44531361898509) (lf 44531361898509)) (node (lf 104465551409306) (lf 8707691955289546227748) (lf 104465551409306) (lf 104465551409306)) (lf 1827031) (lf 3244369)) (node (node (lf 7896026205551422750854) (lf 891809493645049904) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12027736550504451858438) (lf 16577781959) (lf 7527046280379342618640)) (node (node (lf 130303739125925) (lf 9003074032256896827400) (lf 130303739125925) (lf 130303739125925)) (lf 1062970472298815690) (lf 139104664461493) (lf 105564793733166))) (node (node (node (lf 1122313) (lf 7527136373262611120182) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855654) (lf 130853024677926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15101239497) (lf 3490077)) (node (node (lf 114358941237384) (lf 1044920335231418382) (lf 114358941237384) (lf 114358941237384)) (node (lf 4228309023) (lf 7674737355146901635140) (lf 4228309023) (lf 4228309023)) (lf 843877) (lf 3473761)) (node (node (lf 1288081174635470870) (lf 1098987171132375110) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 57729796874249) (lf 16040943787) (lf 109960827043856)) (node (node (lf 97318524510351) (lf 16509747212) (lf 97318524510351) (lf 97318524510351)) (lf 6510223437) (lf 1112522164304265398) (lf 117660629778496)))) (node (node (node (node (lf 1204357) (lf 7527136367765052981292) (lf 1204357) (lf 1204357)) (node (lf 106114751783085) (lf 17181032462) (lf 106114751783085) (lf 106114751783085)) (lf 7718215763) (lf 17249001711)) (node (node (lf 3020038157) (lf 117661971955796) (lf 3020038157) (lf 3020038157)) (node (lf 1515577) (lf 129755526299716) (lf 1515577) (lf 1515577)) (lf 1810525) (lf 3309873)) (node (node (lf 117110136283283) (lf 11812429872) (lf 117110136283283) (lf 117110136283283)) (node (lf 141300197744817) (lf 9003074085033454960744) (lf 141300197744817) (lf 141300197744817)) (lf 15906709733) (lf 3424633)) (node (node (lf 1368103) (lf 82472499068936) (lf 1368103) (lf 1368103)) (lf 15638012041) (lf 1067481769849749676) (lf 9297942726354516951070))) (node (node (node (lf 10000343173) (lf 100067235512366) (lf 10000343173) (lf 10000343173)) (node (lf 16308953267) (lf 9076626827968315326484) (lf 16308953267) (lf 16308953267)) (lf 134704470319301) (lf 3219847)) (node (node (lf 96217938927759) (lf 1071941932593037320) (lf 96217938927759) (lf 96217938927759)) (node (lf 499763) (lf 17181573200) (lf 499763) (lf 499763)) (lf 16980353229) (lf 3293509)) (node (node (lf 100615985488019) (lf 1071946881670430756) (lf 100615985488019) (lf 100615985488019)) (lf 125908377247941) (lf 7449927751) (lf 86871082516496)) (node (node (lf 15772000427) (lf 8560172030501967134728) (lf 15772000427) (lf 15772000427)) (lf 100344237589254090412032012) (lf 2007157) (lf 116558836432926))) (node (node (node (lf 4764917767) (lf 100067638165556) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025301) (lf 101166076067876) (lf 134702591025301) (lf 134702591025301)) (lf 16577650899) (lf 3244301)) (node (node (lf 26939175837705) (lf 134150821412876) (lf 26939175837705) (lf 26939175837705)) (node (lf 8389140541) (lf 8707908129171172032550) (lf 8389140541) (lf 8389140541)) (lf 1585320401457348688) (lf 3359063)) (node (node (lf 3825377289) (lf 891813891691561016) (lf 3825377289) (lf 3825377289)) (lf 1035945575462789254) (lf 1908841) (lf 7084333429808762830864)) (node (node (lf 129754184655018) (lf 9529573388) (lf 129754184655018) (lf 129754184655018)) (lf 5436399631) (lf 1135041812513980596) (lf 117659421818926))) (node (node (node (lf 110510650499207) (lf 9298113876334496874550) (lf 110510650499207) (lf 110510650499207)) (node (lf 101717107957927) (lf 129754184122416) (lf 101717107957927) (lf 101717107957927)) (lf 15034138824) (lf 3522847)) (node (node (lf 114361021636744) (lf 738675560972320788) (lf 114361021636744) (lf 114361021636744)) (node (lf 12953575583) (lf 8707800059272789360708) (lf 12953575583) (lf 12953575583)) (lf 1990885) (lf 3162467)) (node (node (lf 999886538786652302) (lf 1071971070926241872) (lf 999886538786652302) (lf 999886538786652302)) (lf 110514274869385) (lf 68726792478797) (lf 138548129792016)) (node (node (lf 131403519221903) (lf 936849882931986444) (lf 131403519221903) (lf 131403519221903)) (lf 6510223377) (lf 7852597305) (lf 1638472)))) (node (node (node (node (lf 80273610948740) (lf 7527172396562072010796) (lf 80273610948740) (lf 80273610948740)) (node (lf 105564995961004) (lf 82473304375316) (lf 105564995961004) (lf 105564995961004)) (lf 16309199059) (lf 140753999085758)) (node (node (lf 5167751181) (lf 91269867986982) (lf 5167751181) (lf 5167751181)) (node (lf 466999) (lf 17181474884) (lf 466999) (lf 466999)) (lf 794717) (lf 3473723)) (node (node (lf 116560313360530) (lf 13959913552) (lf 116560313360530) (lf 116560313360530)) (node (lf 140750441922744) (lf 1153056760912593012) (lf 140750441922744) (lf 140750441922744)) (lf 16443613413) (lf 3219847)) (node (node (lf 1324114368627269638) (lf 107761266884616) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 614411) (lf 1957999) (lf 7896017198347805163550))) (node (node (node (lf 13221666949) (lf 105564793733166) (lf 13221666949) (lf 13221666949)) (node (lf 33538930286629) (lf 1153049057888632852) (lf 33538930286629) (lf 33538930286629)) (lf 16443416773) (lf 3416479)) (node (node (lf 711647915559436422) (lf 85222083428364) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1007679) (lf 17181769832) (lf 1007679) (lf 1007679)) (lf 794719) (lf 3227975)) (node (node (lf 118208171532423) (lf 882796796832153638) (lf 118208171532423) (lf 118208171532423)) (lf 954875284611965060) (lf 6912794663) (lf 100065222246416)) (node (node (lf 1417261) (lf 8560181037701221892104) (lf 1417261) (lf 1417261)) (lf 114912724082885) (lf 8389566565) (lf 95669054717996))) (node (node (node (lf 11208302727) (lf 105565196386356) (lf 11208302727) (lf 11208302727)) (node (lf 1098979476296319124) (lf 127554355527716) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16577650887) (lf 3408145)) (node (node (lf 10035389073414974177288) (lf 698140415144149006) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 499757) (lf 7674728341350577111096) (lf 499757) (lf 499757)) (lf 193520556818512) (lf 3440987)) (node (node (lf 1302683) (lf 1044942876092203076) (lf 1302683) (lf 1302683)) (lf 57729259987013) (lf 128108541542600) (lf 7084360451406527102992)) (node (node (lf 34637904994343) (lf 11811553292) (lf 34637904994343) (lf 34637904994343)) (lf 7449862215) (lf 2023543) (lf 112162266251316))) (node (node (node (lf 900799099506311300) (lf 7822338327135587500096) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101717107859607) (lf 107764488110136) (lf 101717107859607) (lf 101717107859607)) (lf 778315) (lf 3309861)) (node (node (lf 14161191059) (lf 1044920335634071572) (lf 14161191059) (lf 14161191059)) (node (lf 1564855) (lf 9003074065242245660740) (lf 1564855) (lf 1564855)) (lf 133056612319460) (lf 3211625)) (node (node (lf 1351717) (lf 140753058881640) (lf 1351717) (lf 1351717)) (lf 15638012103) (lf 68726792233005) (lf 100066161770526)) (node (node (lf 131403384938639) (lf 1099008059235991564) (lf 131403384938639) (lf 131403384938639)) (lf 12396644407632368042000) (lf 1007731) (lf 1736788)))) (node (node (node (node (lf 2483101701) (lf 117659287601196) (lf 2483101701) (lf 2483101701)) (node (lf 105564995944592) (lf 129752305074196) (lf 105564995944592) (lf 105564995944592)) (lf 1089988771796639890) (lf 17249050849)) (node (node (lf 2080514063) (lf 698136016694919176) (lf 2080514063) (lf 2080514063)) (node (lf 532537) (lf 130855172161606) (lf 532537) (lf 532537)) (lf 8389369933) (lf 3408193)) (node (node (lf 2080563219) (lf 15973179502) (lf 2080563219) (lf 2080563219)) (lf 46734412161093) (lf 16443547813) (lf 3473789)) (node (node (lf 100067236438150) (lf 129751499767816) (lf 100067236438150) (lf 100067236438150)) (lf 1679437) (lf 16040943791) (lf 7527136360068471586846))) (node (node (node (lf 1006706695) (lf 112161863598126) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025198314593337364) (lf 129752439291926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 134704470204565) (lf 3547567)) (node (node (lf 783713206178758790) (lf 91269867290636) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564827) (lf 135255903092846) (lf 1564827) (lf 1564827)) (lf 778271) (lf 3457357)) (node (node (lf 963857191810515078) (lf 1071947981182058534) (lf 963857191810515078) (lf 963857191810515078)) (lf 1630279) (lf 15638257831) (lf 116557896908816)) (node (node (lf 59926403915789) (lf 8707800026287440527368) (lf 59926403915789) (lf 59926403915789)) (lf 130306155323589) (lf 139104664576213) (lf 1409068))) (node (node (node (lf 13355835527) (lf 9298113875234985246772) (lf 13355835527) (lf 13355835527)) (node (lf 34638441930791) (lf 17181212708) (lf 34638441930791) (lf 34638441930791)) (lf 9076798001593970114710) (lf 3424537)) (node (node (lf 114908697059465) (lf 792718756098211854) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362592311) (lf 9002947957855609290808) (lf 4362592311) (lf 4362592311)) (lf 15101305041) (lf 3318163)) (node (node (lf 156136825651220) (lf 140750642962500) (lf 156136825651220) (lf 156136825651220)) (lf 57729259986953) (lf 16040960235) (lf 7379562399781945344016)) (node (node (lf 61027123585063) (lf 13959299084) (lf 61027123585063) (lf 61027123585063)) (lf 12322848423588385046542) (lf 16577880247) (lf 105565330604086))) (node (node (node (lf 1006739467) (lf 117660629778496) (lf 1006739467) (lf 1006739467)) (node (lf 105015642742935) (lf 129754720993336) (lf 105015642742935) (lf 105015642742935)) (lf 1810635) (lf 3227943)) (node (node (lf 1220629) (lf 882790749182656534) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 1153035867104346182) (lf 1581121) (lf 1581121)) (lf 7047258181) (lf 3195245)) (node (node (lf 99517413499013) (lf 9126903816) (lf 99517413499013) (lf 99517413499013)) (lf 128107132035269) (lf 139104127639725) (lf 117658348077086)) (node (node (lf 8781505959783715651726) (lf 96766553096206) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 123709085524113) (lf 14020088513050138345532) (lf 6641611587432091074604))))) (node (node (node (node (node (lf 1161938600137375748) (lf 9297969755648862617644) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 35737416622097) (lf 127552879132686) (lf 35737416622097) (lf 35737416622097)) (lf 1008921229187940496) (lf 140754468896988)) (node (node (lf 909820593553129611) (lf 116561923440716) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 9076626847213796245654) (lf 108864805060676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1728667) (lf 3178801)) (node (node (lf 434197) (lf 1107970730551590934) (lf 434197) (lf 434197)) (node (lf 1441187618913452080) (lf 9003074071839315427408) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 7852564549) (lf 3539315)) (node (node (lf 125355869642884) (lf 7305577260705321746440) (lf 125355869642884) (lf 125355869642884)) (lf 15638077641) (lf 139104127393965) (lf 7084333437505344225310))) (node (node (node (lf 2483200005) (lf 98967723868206) (lf 2483200005) (lf 2483200005)) (node (lf 12148170899) (lf 7305739396888977145876) (lf 12148170899) (lf 12148170899)) (lf 12544308438262509879316) (lf 3162371)) (node (node (lf 96216999387275) (lf 891797947497889800) (lf 96216999387275) (lf 96216999387275)) (node (lf 12886417590) (lf 130855843250256) (lf 12886417590) (lf 12886417590)) (lf 16980386013) (lf 3178821)) (node (node (lf 30238650327059) (lf 882795697320525860) (lf 30238650327059) (lf 30238650327059)) (lf 117111747322053) (lf 7986815079) (lf 6346391609265000529936)) (node (node (lf 3154485291) (lf 8707610875103090622472) (lf 3154485291) (lf 3154485291)) (lf 59928820162573) (lf 16443662547) (lf 7822338308443889827870))) (node (node (node (lf 2617368583) (lf 138550143057966) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573477) (lf 8707908120375079010326) (lf 134702322573477) (lf 134702322573477)) (lf 12618104422856248672278) (lf 3326217)) (node (node (lf 26939175854089) (lf 114359611817996) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362575925) (lf 8707908128071660404772) (lf 4362575925) (lf 4362575925)) (lf 14967038111) (lf 3391829)) (node (node (lf 1543675913) (lf 936845489918836784) (lf 1543675913) (lf 1543675913)) (lf 126458200129735) (lf 16577781927) (lf 7822194185559232315408)) (node (node (lf 130304007577765) (lf 1153051256106614792) (lf 130304007577765) (lf 130304007577765)) (lf 1062970472097464516) (lf 139104664330421) (lf 109962840309806))) (node (node (node (lf 1140924423) (lf 105565330604086) (lf 1140924423) (lf 1140924423)) (node (lf 93696104730989123407855638) (lf 135251071254566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123159665344712) (lf 3522845)) (node (node (lf 936845489248256136) (lf 1071941932995690510) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4228243487) (lf 8560181070686570725444) (lf 4228243487) (lf 4228243487)) (lf 1594336947366314084) (lf 3490145)) (node (node (lf 1288081174635470862) (lf 1107994370387132486) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 114912455614661) (lf 15772246187) (lf 112159850332176)) (node (node (lf 105015240155303) (lf 2097164) (lf 105015240155303) (lf 105015240155303)) (lf 5436448785) (lf 7986913385) (lf 1572928)))) (node (node (node (node (lf 1138823) (lf 7896071249239915102252) (lf 1138823) (lf 1138823)) (node (lf 97318524526737) (lf 1153012773601722382) (lf 97318524526737) (lf 97318524526737)) (lf 7718232147) (lf 17248936159)) (node (node (lf 5167521805) (lf 138552693194836) (lf 5167521805) (lf 5167521805)) (node (lf 3825655861) (lf 130855037943876) (lf 3825655861) (lf 3825655861)) (lf 6510321749) (lf 3424565)) (node (node (lf 117110136283269) (lf 12349300792) (lf 117110136283269) (lf 117110136283269)) (node (lf 141300197695665) (lf 1153051262549065832) (lf 141300197695665) (lf 141300197695665)) (lf 16443580645) (lf 3449251)) (node (node (lf 30239724199943) (lf 8707538817509052563464) (lf 30239724199943) (lf 30239724199943)) (lf 8560226109437932765320) (lf 1135037413930401964) (lf 6715425577628246376478))) (node (node (node (lf 11074084997) (lf 9297978763947629002798) (lf 11074084997) (lf 11074084997)) (node (lf 1089971177462849682) (lf 8707800032884510294036) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 14832804037) (lf 3293443)) (node (node (lf 96217938911371) (lf 1098963530357309448) (lf 96217938911371) (lf 96217938911371)) (node (lf 499755) (lf 129757942218856) (lf 499755) (lf 499755)) (lf 1135030266232471756) (lf 3342661)) (node (node (lf 118208171532435) (lf 1098968479434702884) (lf 118208171532435) (lf 118208171532435)) (lf 117111747289221) (lf 7449927719) (lf 94567664025616)) (node (node (lf 11745452171) (lf 8707745983091911983112) (lf 11745452171) (lf 11745452171)) (lf 100344827885064449117683724) (lf 8389566579) (lf 117658348077086))) (node (node (node (lf 4765048839) (lf 9297978767246163886132) (lf 4765048839) (lf 4765048839)) (node (lf 134702322458773) (lf 107763145932836) (lf 134702322458773) (lf 134702322458773)) (lf 14430134423) (lf 3293453)) (node (node (lf 44531361882121) (lf 135250333057036) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094074925) (lf 1153049059096592422) (lf 4094074925) (lf 4094074925)) (lf 1585320401457348688) (lf 3424599)) (node (node (lf 153935386165268) (lf 1107986673805738040) (lf 153935386165268) (lf 153935386165268)) (lf 126458200121478) (lf 1621353597059760200) (lf 95667175669776)) (node (node (lf 129753983303844) (lf 1098956382188716044) (lf 129753983303844) (lf 129753983303844)) (lf 7449747471) (lf 1135041812513849524) (lf 1425454))) (node (node (node (lf 110510650499205) (lf 9298122883533751631926) (lf 110510650499205) (lf 110510650499205)) (node (lf 101717107957911) (lf 130853695766576) (lf 101717107957911) (lf 101717107957911)) (lf 15034122440) (lf 3178789)) (node (node (lf 1204243) (lf 882790749048438804) (lf 1204243) (lf 1204243)) (node (lf 1581247) (lf 1153035866970128452) (lf 1581247) (lf 1581247)) (lf 1925351) (lf 3309923)) (node (node (lf 999903581552459926) (lf 140751448268880) (lf 999903581552459926) (lf 999903581552459926)) (lf 14027399367) (lf 59930564993069) (lf 94568603549726)) (node (node (lf 131403384971431) (lf 1062950674377408524) (lf 131403384971431) (lf 131403384971431)) (lf 44535388905489) (lf 206716105818168) (lf 138551887888456)))) (node (node (node (node (lf 1089541) (lf 109962706092076) (lf 1089541) (lf 1089541)) (node (lf 97318457409680) (lf 101165002326036) (lf 97318457409680) (lf 97318457409680)) (lf 14295916691) (lf 140753998954686)) (node (node (lf 81000834017446539126980612) (lf 130852286586990) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362543157) (lf 114362497499206) (lf 4362543157) (lf 4362543157)) (lf 6241820749) (lf 3506491)) (node (node (lf 954862087049461892) (lf 13959651408) (lf 954862087049461892) (lf 954862087049461892)) (lf 140750441922736) (lf 15906676933) (lf 3391869)) (node (node (lf 1324114369164140550) (lf 108860778528776) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 15772262603) (lf 7449960495) (lf 98966650126366))) (node (node (node (lf 13221798021) (lf 7527172397661583638574) (lf 13221798021) (lf 13221798021)) (node (lf 31339638464533) (lf 101165136543766) (lf 31339638464533) (lf 31339638464533)) (lf 14295802005) (lf 3449251)) (node (node (lf 783705509597364358) (lf 85222217662476) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11585104751533025017898) (lf 130857722298476) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 6510338079) (lf 3293511)) (node (node (lf 118209782210711) (lf 891803996086911014) (lf 118209782210711) (lf 118209782210711)) (lf 1026932878649892996) (lf 16040927463) (lf 105562780467216)) (node (node (lf 26941055082509) (lf 8707754990291166740488) (lf 26941055082509) (lf 26941055082509)) (lf 130306155323595) (lf 8389566549) (lf 109962706092076))) (node (node (node (lf 13355786375) (lf 7527172400960118521908) (lf 13355786375) (lf 13355786375)) (node (lf 1098977826827436180) (lf 129753378816036) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 14430036119) (lf 3457297)) (node (node (lf 10035389090457605750796) (lf 10403037198) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8389107757) (lf 8707746009480191049784) (lf 8389107757) (lf 8389107757)) (lf 193520556802128) (lf 3473755)) (node (node (lf 1269907) (lf 1071964473856475204) (lf 1269907) (lf 1269907)) (lf 40136939708425) (lf 15638249672) (lf 98965710602256)) (node (node (lf 26941189316623) (lf 12348489740) (lf 26941189316623) (lf 26941189316623)) (lf 6375923727) (lf 7986896951) (lf 116560312827956))) (node (node (node (lf 109960357789828) (lf 112163071557696) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669463) (lf 108863999754296) (lf 135802102669463) (lf 135802102669463)) (lf 12765696389844770111562) (lf 3326245)) (node (node (lf 12013723795) (lf 1071941933398343700) (lf 12013723795) (lf 12013723795)) (node (lf 12819226783) (lf 1153051260133146692) (lf 12819226783) (lf 12819226783)) (lf 1876069) (lf 3309929)) (node (node (lf 1315079681447600132) (lf 1099009161364930670) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 13490512009) (lf 13429788191944845590572) (lf 105563719991326)) (node (node (lf 7010555477762724118670) (lf 6051207674188580175886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 123709085556937) (lf 2072701) (lf 1753174)))) (node (node (node (node (lf 4630585349) (lf 9298122878036193493036) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 134150351650836) (lf 1466419) (lf 1466419)) (lf 1744981) (lf 17249050817)) (node (node (lf 3154255887) (lf 698139315229851656) (lf 3154255887) (lf 3154255887)) (node (lf 106115288719541) (lf 135253218738246) (lf 106115288719541) (lf 106115288719541)) (lf 761933) (lf 3440961)) (node (node (lf 3691175955) (lf 16510050422) (lf 3691175955) (lf 3691175955)) (lf 11953868503918762827780) (lf 15369543845) (lf 3506557)) (node (node (lf 126456052433063) (lf 130851011411976) (lf 126456052433063) (lf 126456052433063)) (lf 42336231399437) (lf 16040911023) (lf 7822284265248361283614))) (node (node (node (lf 1543577607) (lf 7896161322331974303790) (lf 1543577607) (lf 1543577607)) (node (lf 101716973740197) (lf 135249997512726) (lf 101716973740197) (lf 101716973740197)) (lf 9003002017000365523092) (lf 3178761)) (node (node (lf 1187857) (lf 96767425511436) (lf 1187857) (lf 1187857)) (node (lf 1466539) (lf 135256305746036) (lf 1466539) (lf 1466539)) (lf 15101321431) (lf 3359055)) (node (node (lf 963870386419851410) (lf 1107976778201088038) (lf 963870386419851410) (lf 963870386419851410)) (lf 5839069255) (lf 16577847527) (lf 1179664)) (node (node (lf 90673421238059478307651596) (lf 1153035862943596552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 130306960629957) (lf 139104664576181) (lf 138550008840236))) (node (node (node (lf 11208417415) (lf 117659824472116) (lf 11208417415) (lf 11208417415)) (node (lf 31339772698647) (lf 96768163708966) (lf 31339772698647) (lf 31339772698647)) (lf 15101255893) (lf 3375389)) (node (node (lf 114910844559503) (lf 882790748645785614) (lf 114910844559503) (lf 114910844559503)) (node (lf 4362592303) (lf 1153049060304551992) (lf 4362592303) (lf 4362592303)) (lf 17248821469) (lf 3375457)) (node (node (lf 156136825651212) (lf 936857584546742342) (lf 156136825651212) (lf 156136825651212)) (lf 57729796874309) (lf 15906726091) (lf 7822284257551779889168)) (node (node (lf 61026049777679) (lf 15570108428) (lf 61026049777679) (lf 61026049777679)) (lf 12322920488879407054862) (lf 16577781975) (lf 1490998))) (node (node (node (lf 9814001136676590682123) (lf 138551351017536) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 135801968320663) (lf 130854232637496) (lf 135801968320663) (lf 135801968320663)) (lf 1810587) (lf 3309863)) (node (node (lf 172051) (lf 891797948437413910) (lf 172051) (lf 172051)) (node (lf 11806208975238779568176) (lf 8707908146763358076998) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7047258149) (lf 3244397)) (node (node (lf 125906229502117) (lf 1062924286097981448) (lf 125906229502117) (lf 125906229502117)) (lf 114912455598217) (lf 130307900154029) (lf 1294366)) (node (node (lf 8781505959783715618958) (lf 101164599672846) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 123159329734856) (lf 141304224719085) (lf 6715398563727063498796))))) (node (node (node (node (node (lf 1106053) (lf 100067101294636) (lf 1106053) (lf 1106053)) (node (lf 35737416605713) (lf 130851414065166) (lf 35737416605713) (lf 35737416605713)) (lf 1728595) (lf 140754468831452)) (node (node (lf 3020005387) (lf 117661435084876) (lf 3020005387) (lf 3020005387)) (node (lf 9076653869361651826838) (lf 114362363281476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1663131) (lf 3211569)) (node (node (lf 696341) (lf 11007123492) (lf 696341) (lf 696341)) (node (lf 106115691389105) (lf 1153055658985029712) (lf 106115691389105) (lf 106115691389105)) (lf 7852564517) (lf 3252619)) (node (node (lf 125356406513796) (lf 7674512142180183867400) (lf 125356406513796) (lf 125356406513796)) (lf 14027399305) (lf 1135037413930598604) (lf 7822203200455068467230))) (node (node (node (lf 4630683653) (lf 7822239238048180518958) (lf 4630683653) (lf 4630683653)) (node (lf 16308936883) (lf 8560117993903508357140) (lf 16308936883) (lf 16308936883)) (lf 14295916741) (lf 3187075)) (node (node (lf 87420906365063) (lf 936833943771676680) (lf 87420906365063) (lf 87420906365063)) (node (lf 12886417588) (lf 134154378182736) (lf 12886417588) (lf 12886417588)) (lf 14832804045) (lf 3195205)) (node (node (lf 47830836371475) (lf 891802896575283236) (lf 47830836371475) (lf 47830836371475)) (lf 125907840344261) (lf 7047274567) (lf 6641539514444890226704)) (node (node (lf 11745468587) (lf 7305793433487435923464) (lf 11745468587) (lf 11745468587)) (lf 59928551661581) (lf 16443662515) (lf 112160789856286))) (node (node (node (lf 4764852231) (lf 7084369478396991160372) (lf 4764852231) (lf 4764852231)) (node (lf 101716973625493) (lf 1153049058022850582) (lf 101716973625493) (lf 101716973625493)) (lf 12618104422856248573974) (lf 3522827)) (node (node (lf 44531361898505) (lf 127553751547916) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362575917) (lf 1153049058962374692) (lf 4362575917) (lf 4362575917)) (lf 1826975) (lf 3424597)) (node (node (lf 3825393685) (lf 1044931880975925296) (lf 3825393685) (lf 3825393685)) (lf 117661167575174) (lf 15503777959) (lf 94567664025616)) (node (node (lf 96768634470564) (lf 1153055654153191432) (lf 96768634470564) (lf 96768634470564)) (lf 1062970472298815684) (lf 134705544077493) (lf 112161863598126))) (node (node (node (lf 4899086345) (lf 112162400469046) (lf 4899086345) (lf 4899086345)) (node (lf 93696104703966975552176150) (lf 17181229094) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15034138836) (lf 3359007)) (node (node (lf 114361021636750) (lf 1107970730014720014) (lf 114361021636750) (lf 114361021636750)) (node (lf 12953575607) (lf 1153030369411907652) (lf 12953575607) (lf 12953575607)) (lf 1892581) (lf 3514795)) (node (node (lf 105014031999119) (lf 140750777180230) (lf 105014031999119) (lf 105014031999119)) (lf 13490512069) (lf 1071986469458493610) (lf 116557896908816)) (node (node (lf 97318524477583) (lf 936838887815544844) (lf 97318524477583) (lf 97318524477583)) (lf 6510223433) (lf 7986913337) (lf 112163608428616)))) (node (node (node (node (lf 1204359) (lf 105564659515436) (lf 1204359) (lf 1204359)) (node (lf 106114751783057) (lf 1153018271159943182) (lf 106114751783057) (lf 106114751783057)) (lf 5839151123) (lf 17248936127)) (node (node (lf 42334217707533) (lf 123159664394326) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362543159) (lf 134153572876356) (lf 4362543159) (lf 4362543159)) (lf 6510321741) (lf 3359031)) (node (node (lf 98966046916740) (lf 13154607172) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115624272048) (lf 1153055660595642472) (lf 106115624272048) (lf 106115624272048)) (lf 15638241477) (lf 3539321)) (node (node (lf 56628540203047) (lf 96766150443016) (lf 56628540203047) (lf 56628540203047)) (lf 1663051) (lf 9298226494919463764140) (lf 7084360459103108497438))) (node (node (node (lf 13221568645) (lf 7527136368864564609070) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 1153035863748902932) (lf 1482805) (lf 1482805)) (lf 16443482325) (lf 3326211)) (node (node (lf 96217938911367) (lf 140747891343368) (lf 96217938911367) (lf 96217938911367)) (node (lf 1007677) (lf 130857453863016) (lf 1007677) (lf 1007677)) (lf 1826911) (lf 3162439)) (node (node (lf 118209782145171) (lf 1107975678689460260) (lf 118209782145171) (lf 118209782145171)) (lf 125907840311429) (lf 7986798663) (lf 95667175669776)) (node (node (lf 15772016811) (lf 1153029265873731592) (lf 15772016811) (lf 15772016811)) (lf 100344827939109294114947084) (lf 7852679253) (lf 9298122870339612098590))) (node (node (node (lf 9597689991) (lf 7527136372163099492404) (lf 9597689991) (lf 9597689991)) (node (lf 828761849185206420) (lf 108862657576996) (lf 828761849185206420) (lf 828761849185206420)) (lf 14967038151) (lf 3162383)) (node (node (lf 44533509398541) (lf 17181138956) (lf 44533509398541) (lf 44533509398541)) (node (lf 499765) (lf 1153052357631524902) (lf 499765) (lf 499765)) (lf 193520556818524) (lf 3359067)) (node (node (lf 153935386165256) (lf 891820488761327684) (lf 153935386165256) (lf 153935386165256)) (lf 1646665) (lf 128108541542600) (lf 9297942718657935556624)) (node (node (lf 129754184655012) (lf 1062931982679457804) (lf 129754184655012) (lf 129754184655012)) (lf 7449698375) (lf 1103514964915290292) (lf 105565196386356))) (node (node (node (lf 79174032212100) (lf 138550679928886) (lf 79174032212100) (lf 79174032212100)) (node (lf 105015777091751) (lf 135251742343216) (lf 105015777091751) (lf 105015777091751)) (lf 778333) (lf 3195173)) (node (node (lf 1543675923) (lf 891797948303196180) (lf 1543675923) (lf 1543675923)) (node (lf 12819292335) (lf 8707908145663846449220) (lf 12819292335) (lf 12819292335)) (lf 1990887) (lf 3342691)) (node (node (lf 999903581552459918) (lf 1071984265065775208) (lf 999903581552459918) (lf 999903581552459918)) (lf 128107132035271) (lf 68726792429645) (lf 95668115193886)) (node (node (lf 131403384971407) (lf 1062977062656868364) (lf 131403384971407) (lf 131403384971407)) (lf 53331750395921) (lf 206716105719864) (lf 116561923440716)))) (node (node (node (node (lf 872488965) (lf 112161729380396) (lf 872488965) (lf 872488965)) (node (lf 864788446912544912) (lf 114359142055956) (lf 864788446912544912) (lf 864788446912544912)) (lf 16309215443) (lf 140753462083774)) (node (node (lf 1171471) (lf 135250333098102) (lf 1171471) (lf 1171471)) (node (lf 4362543157) (lf 127556637229126) (lf 4362543157) (lf 4362543157)) (lf 8389369941) (lf 3350935)) (node (node (lf 116560313360516) (lf 15570526312) (lf 116560313360516) (lf 116560313360516)) (lf 140750441873584) (lf 15906676901) (lf 3416479)) (node (node (lf 127005875364007) (lf 114358336749576) (lf 127005875364007) (lf 127005875364007)) (lf 13758980235) (lf 7449927727) (lf 7527091324072197799966))) (node (node (node (lf 882795696851320965) (lf 109962840309806) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 64325255864357) (lf 114359276273686) (lf 64325255864357) (lf 64325255864357)) (lf 16443416725) (lf 3482023)) (node (node (lf 783713206245908618) (lf 1269772) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1564851) (lf 135255768875116) (lf 1564851) (lf 1564851)) (lf 778327) (lf 3342663)) (node (node (lf 118209782145159) (lf 936839992360697894) (lf 118209782145159) (lf 118209782145159)) (lf 1026937276696404100) (lf 16577798375) (lf 109960827043856)) (node (node (lf 59926672416805) (lf 1153030365385375752) (lf 59926672416805) (lf 59926672416805)) (lf 130305886871749) (lf 8389566517) (lf 112161729380396))) (node (node (node (lf 10134610055) (lf 112162266251316) (lf 10134610055) (lf 10134610055)) (node (lf 1098979476296204436) (lf 130852890460196) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 16577650839) (lf 3522833)) (node (node (lf 10035389090457605734408) (lf 738675560569667598) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1024061) (lf 9002893914660080746552) (lf 1024061) (lf 1024061)) (lf 15101321425) (lf 3490139)) (node (node (lf 1269899) (lf 1098986071620747332) (lf 1269899) (lf 1269899)) (lf 57729796874311) (lf 15638233288) (lf 7084369458605781860368)) (node (node (lf 61026184060967) (lf 13153894412) (lf 61026184060967) (lf 61026184060967)) (lf 7449665551) (lf 7986667575) (lf 1474612))) (node (node (node (lf 109960827576454) (lf 9298077853035035983936) (lf 109960827576454) (lf 109960827576454)) (node (lf 100617327796375) (lf 114361557975096) (lf 100617327796375) (lf 100617327796375)) (lf 1827037) (lf 3162407)) (node (node (lf 14161207443) (lf 10403102742) (lf 14161207443) (lf 14161207443)) (node (lf 1564847) (lf 8560226107782356140102) (lf 1564847) (lf 1564847)) (lf 7315726437) (lf 3342697)) (node (node (lf 1315106069726666756) (lf 1108016360619688046) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 128106595147913) (lf 13429720636300764741676) (lf 109961766567966)) (node (node (lf 8781505959783715651750) (lf 90169483231246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 114912724066449) (lf 14020088513050675347548) (lf 1835104)))) (node (node (node (node (lf 1409392645) (lf 138550008840236) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 135249863294996) (lf 3691421747) (lf 3691421747)) (lf 64327135158341) (lf 17248821441)) (node (node (lf 3154370575) (lf 10402988040) (lf 3154370575) (lf 3154370575)) (node (lf 105565532897460) (lf 17181491270) (lf 105565532897460) (lf 105565532897460)) (lf 1024093) (lf 3506497)) (node (node (lf 3691241495) (lf 16509788278) (lf 3691241495) (lf 3691241495)) (lf 11953940561512800755716) (lf 9003074085041038983332) (lf 3539325)) (node (node (lf 126455515504774) (lf 135249057988616) (lf 126455515504774) (lf 126455515504774)) (lf 59928551710733) (lf 131407344877742) (lf 105563719991326))) (node (node (node (lf 2617319431) (lf 116559910174766) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740181) (lf 17181098006) (lf 101716973740181) (lf 101716973740181)) (lf 1761367) (lf 3211529)) (node (node (lf 9346855575561) (lf 101165472088076) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466523) (lf 17181868148) (lf 1466523) (lf 1466523)) (lf 1843423) (lf 3408207)) (node (node (lf 963870385950048390) (lf 140748629696550) (lf 963870385950048390) (lf 963870385950048390)) (lf 6912925767) (lf 16040911047) (lf 138548129792016)) (node (node (lf 97318390292645) (lf 8707908112678497615880) (lf 97318390292645) (lf 97318390292645)) (lf 990906280989769924) (lf 134706483601589) (lf 98967723868206))) (node (node (node (lf 13355901063) (lf 9298122882434240004148) (lf 13355901063) (lf 13355901063)) (node (lf 65424767508519) (lf 101166210285606) (lf 65424767508519) (lf 65424767508519)) (lf 14430150857) (lf 3391773)) (node (node (lf 114910844559497) (lf 891797947900542990) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362592287) (lf 1153055657374416952) (lf 4362592287) (lf 4362592287)) (lf 17248821457) (lf 3408225)) (node (node (lf 1302559) (lf 1044943975603830854) (lf 1302559) (lf 1302559)) (lf 44535120437257) (lf 15906726059) (lf 105562780467216)) (node (node (lf 91277957943850287122169870) (lf 15838576652) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1712209) (lf 16577781943) (lf 112163071557696))) (node (node (node (lf 11476787339) (lf 112163608428616) (lf 11476787339) (lf 11476787339)) (node (lf 7010591510958326464662) (lf 134152767569976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1827019) (lf 3326247)) (node (node (lf 3556941843) (lf 936833944711200790) (lf 3556941843) (lf 3556941843)) (node (lf 1441187619047702584) (lf 1153049061244076102) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852630117) (lf 3309933)) (node (node (lf 125905692565637) (lf 78074452492296) (lf 125905692565637) (lf 125905692565637)) (lf 15638012101) (lf 139104127590605) (lf 7527046288075924013086)) (node (node (lf 1450033) (lf 107761669537806) (lf 1450033) (lf 1450033)) (lf 114912656949392) (lf 141304224653533) (lf 7822203208151649861676))))) (node (node (node (node (node (lf 1138821) (lf 9297978762848117375020) (lf 1138821) (lf 1138821)) (node (lf 1369121227842879504) (lf 135249460641806) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 5839167571) (lf 139104597410012)) (node (node (lf 5167489035) (lf 138552156323916) (lf 5167489035) (lf 5167489035)) (node (lf 9076653868811560468630) (lf 127556503011396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 999920077649821850) (lf 3244337)) (node (node (lf 5704687637) (lf 11141341222) (lf 5704687637) (lf 5704687637)) (node (lf 141300197744825) (lf 1153056758496673872) (lf 141300197744825) (lf 141300197744825)) (lf 6778560549) (lf 3408249)) (node (node (lf 1026919682631049348) (lf 8559955857719852957704) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 128107132035209) (lf 1135037413930598572) (lf 95668115193886))) (node (node (node (lf 4630814725) (lf 7896026214343152943150) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 9002839851673342902292) (lf 12282388627) (lf 12282388627)) (lf 16443416787) (lf 3195139)) (node (node (lf 96216999387271) (lf 1044920334828765192) (lf 96216999387271) (lf 96216999387271)) (node (lf 516157) (lf 135253889826896) (lf 516157) (lf 516157)) (lf 16980353237) (lf 3227973)) (node (node (lf 47832446984211) (lf 1044925283906158628) (lf 47832446984211) (lf 47832446984211)) (lf 112713432342661) (lf 7047274535) (lf 7084261372214724771856)) (node (node (lf 11611234443) (lf 7674728314962298044424) (lf 11611234443) (lf 11611234443)) (lf 100344827939109294114947140) (lf 1108019665060905138) (lf 9298077834343338311710))) (node (node (node (lf 2617434119) (lf 7822239241346715402292) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025317) (lf 96768029491236) (lf 134702591025317) (lf 134702591025317)) (lf 14430134471) (lf 3195149)) (node (node (lf 44533509398543) (lf 130852286480396) (lf 44533509398543) (lf 44533509398543)) (node (lf 532541) (lf 1153018272770555942) (lf 532541) (lf 532541)) (lf 1843297) (lf 3539285)) (node (node (lf 3825393673) (lf 1071953478740197424) (lf 3825393673) (lf 3825393673)) (lf 126457260597382) (lf 9076870068535266164902) (lf 9297933711458680799248)) (node (node (lf 1062946280693907620) (lf 1153056753664835592) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 7449747527) (lf 1135041812513980628) (lf 116559910174766))) (node (node (node (lf 9740205138888510980100) (lf 116560447045686) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93696104730989123407757334) (lf 114361021104176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14363033800) (lf 3440927)) (node (node (lf 936845489248256136) (lf 10403086356) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12953575599) (lf 8560226106682844512324) (lf 12953575599) (lf 12953575599)) (lf 1925349) (lf 3539297)) (node (node (lf 122606218043535) (lf 1044949473161969744) (lf 122606218043535) (lf 122606218043535)) (lf 128106595147973) (lf 1941613) (lf 117657408552976)) (node (node (lf 131403519221927) (lf 882806686598234124) (lf 131403519221927) (lf 131403519221927)) (lf 5436416017) (lf 7986815033) (lf 116561655005256)))) (node (node (node (node (lf 1204363) (lf 9298023798844391161900) (lf 1204363) (lf 1204363)) (node (lf 106114751766673) (lf 1153052356020912142) (lf 106114751766673) (lf 106114751766673)) (lf 14430150867) (lf 140753999085790)) (node (node (lf 5167489029) (lf 138552827412566) (lf 5167489029) (lf 5167489029)) (node (lf 4362543159) (lf 135253084520516) (lf 4362543159) (lf 4362543159)) (lf 8389402717) (lf 3359035)) (node (node (lf 116558232961156) (lf 13288824902) (lf 116558232961156) (lf 116558232961156)) (node (lf 1153027620231119024) (lf 1153056760107286632) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15638241445) (lf 3187075)) (node (node (lf 1324087980348203014) (lf 101164197019656) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 630859) (lf 1135037413527748780) (lf 7822230222052832739358))) (node (node (node (lf 11074183301) (lf 7822284274044454305838) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579237) (lf 8707908119275567382548) (lf 31339638579237) (lf 31339638579237)) (lf 14832803989) (lf 3350935)) (node (node (lf 6420178585566483398790) (lf 85221680726028) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 516147) (lf 135255500439656) (lf 516147) (lf 516147)) (lf 6510338135) (lf 3211591)) (node (node (lf 100615985488007) (lf 792724804284579878) (lf 100615985488007) (lf 100615985488007)) (lf 1026937276964864197) (lf 7986798631) (lf 98965710602256)) (node (node (lf 1053937981860438154) (lf 7674737322161552801800) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 100344827939109294114897932) (lf 64329148440629) (lf 138549069316126))) (node (node (node (lf 10134560903) (lf 7896071253637961613364) (lf 10134560903) (lf 10134560903)) (node (lf 1098979476296319140) (lf 114360215797796) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 14967038103) (lf 3244303)) (node (node (lf 44533509398537) (lf 698139315632504846) (lf 44533509398537) (lf 44533509398537)) (node (lf 8389107765) (lf 1153052358302613552) (lf 8389107765) (lf 8389107765)) (lf 1585320401457348688) (lf 3391835)) (node (node (lf 153935386148872) (lf 936856485035114564) (lf 153935386148872) (lf 153935386148872)) (lf 44535120453701) (lf 15638249700) (lf 6715425569931664982032)) (node (node (lf 1433647) (lf 11006148620) (lf 1433647) (lf 1433647)) (lf 5033746447) (lf 1135041811574325428) (lf 109963242962996))) (node (node (node (lf 900799099506311300) (lf 109964048269376) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015777091735) (lf 17181311024) (lf 105015777091735) (lf 105015777091735)) (lf 761931) (lf 3227941)) (node (node (lf 10134659219) (lf 936833944576983060) (lf 10134659219) (lf 10134659219)) (node (lf 12819292319) (lf 1153049061109858372) (lf 12819292319) (lf 12819292319)) (lf 1990891) (lf 3178857)) (node (node (lf 8191210140077751713934) (lf 1108013062084804712) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 114912455614601) (lf 59930162339885) (lf 98966650126366)) (node (node (lf 131404458746023) (lf 140753058463756) (lf 131404458746023) (lf 131404458746023)) (lf 53331750363153) (lf 1024123) (lf 1671244)))) (node (node (node (node (lf 1409359877) (lf 116559775957036) (lf 1409359877) (lf 1409359877)) (node (lf 105564995960976) (lf 127553281785876) (lf 105564995960976) (lf 105564995960976)) (lf 14430134419) (lf 135255903944894)) (node (node (lf 25840603766799) (lf 85221278056456) (lf 25840603766799) (lf 25840603766799)) (node (lf 466997) (lf 129755660517446) (lf 466997) (lf 466997)) (lf 761941) (lf 3375425)) (node (node (lf 1237015) (lf 15838961772) (lf 1237015) (lf 1237015)) (lf 1613893) (lf 16443547845) (lf 3441021)) (node (node (lf 127005875298439) (lf 127552476479496) (lf 127005875298439) (lf 127005875298439)) (lf 128656552321162) (lf 1648378493627318318) (lf 100066161770526))) (node (node (node (lf 1105927) (lf 7896125293534955274286) (lf 1105927) (lf 1105927)) (node (lf 64324987297813) (lf 127553416003606) (lf 64324987297813) (lf 64324987297813)) (lf 134705007206597) (lf 3514795)) (node (node (lf 783713206245908614) (lf 90170355646476) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1564843) (lf 17181802604) (lf 1564843) (lf 1564843)) (lf 6376054815) (lf 3391821)) (node (node (lf 819742003734659206) (lf 1044926383417786406) (lf 819742003734659206) (lf 819742003734659206)) (lf 1026937276964839556) (lf 15638257863) (lf 112159850332176)) (node (node (lf 59926672416781) (lf 8560226073697495678984) (lf 59926672416781) (lf 59926672416781)) (lf 121510062301381) (lf 7852433461) (lf 116559775957036))) (node (node (node (lf 11208351879) (lf 116560312827956) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 135250937036836) (lf 1499191) (lf 1499191)) (lf 135804116066455) (lf 3408153)) (node (node (lf 97316511015049) (lf 747682759824424974) (lf 97316511015049) (lf 97316511015049)) (node (lf 1564735) (lf 8707800052675719594040) (lf 1564735) (lf 1564735)) (lf 17248821471) (lf 3539291)) (node (node (lf 156136825323532) (lf 1107993270875504708) (lf 156136825323532) (lf 156136825323532)) (lf 44535120453641) (lf 7449976939) (lf 100065222246416)) (node (node (lf 61026184060943) (lf 13288128524) (lf 61026184060943) (lf 61026184060943)) (lf 12322920488879407054918) (lf 16577880279) (lf 138550545711156))) (node (node (node (lf 109960827576452) (lf 116561118134336) (lf 109960827576452) (lf 109960827576452)) (node (lf 135801968418967) (lf 127555697705016) (lf 135801968418967) (lf 135801968418967)) (lf 1810643) (lf 3211559)) (node (node (lf 7748434236364146507923) (lf 747682760361295894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564831) (lf 8707800060372300988486) (lf 1564831) (lf 1564831)) (lf 7852597349) (lf 3178861)) (node (node (lf 1315106070263537668) (lf 1108019659154571380) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 14027399365) (lf 139104127639757) (lf 116558836432926)) (node (node (lf 8781442908838841073806) (lf 91268994875406) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 123709085556881) (lf 14020088513050675216444) (lf 2064508)))) (node (node (node (node (lf 2483134469) (lf 7527082325669036064814) (lf 2483134469) (lf 2483134469)) (node (lf 7717953587) (lf 17181081620) (lf 7717953587) (lf 7717953587)) (lf 64327135043605) (lf 141304224555201)) (node (node (lf 81604190059559036492267526) (lf 738675560167014408) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105565532897460) (lf 127557308317776) (lf 105565532897460) (lf 105565532897460)) (lf 15101305045) (lf 3522881)) (node (node (lf 5838725143) (lf 2097307) (lf 5838725143) (lf 5838725143)) (lf 11953940565910847266820) (lf 1892455) (lf 3383707)) (node (node (lf 126456052375686) (lf 17180983304) (lf 126456052375686) (lf 126456052375686)) (lf 59928820162629) (lf 111830139851395719213236274) (lf 7527172388865490616350))) (node (node (node (lf 4764803079) (lf 9298113871936450363438) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025331) (lf 8707800033984021921814) (lf 134702591025331) (lf 134702591025331)) (lf 47834326425623) (lf 3227913)) (node (node (lf 26939175854093) (lf 107762541953036) (lf 26939175854093) (lf 26939175854093)) (node (lf 1400987) (lf 17181884534) (lf 1400987) (lf 1400987)) (lf 15101321375) (lf 3457359)) (node (node (lf 963870386419851398) (lf 882802294390292528) (lf 963870386419851398) (lf 963870386419851398)) (lf 5839052807) (lf 16040911015) (lf 7084324422609508073488)) (node (node (lf 130304007577771) (lf 1153049057083326472) (lf 130304007577771) (lf 130304007577771)) (lf 1062963875027697860) (lf 139104664461525) (lf 100067235512366))) (node (node (node (lf 13356032135) (lf 138550545711156) (lf 13356032135) (lf 13356032135)) (node (lf 65424633159703) (lf 114360350015526) (lf 65424633159703) (lf 65424633159703)) (lf 15101255881) (lf 3440925)) (node (node (lf 96766755192968) (lf 936833944174329870) (lf 96766755192968) (lf 96766755192968)) (node (lf 4228309039) (lf 1153056756886061112) (lf 4228309039) (lf 4228309039)) (lf 1153045214564942032) (lf 3440993)) (node (node (lf 1288081172555022350) (lf 1071965573368102982) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 57729259970569) (lf 16040943819) (lf 9298023783451228373008)) (node (node (lf 97318524510375) (lf 15972810764) (lf 97318524510375) (lf 97318524510375)) (lf 5436448841) (lf 16577650871) (lf 116561118134336))) (node (node (node (lf 13624270987) (lf 117661166649416) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925158) (lf 135252279214136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1826971) (lf 3457325)) (node (node (lf 5704425491) (lf 1044920335768289302) (lf 5704425491) (lf 5704425491)) (node (lf 1441187619047702576) (lf 8707908152260916215888) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7315693637) (lf 3244399)) (node (node (lf 125906229436549) (lf 81372987424776) (lf 125906229436549) (lf 125906229436549)) (lf 13490495625) (lf 139104127590573) (lf 7895981169550786134046)) (node (node (lf 35737416622125) (lf 108861181181966) (lf 35737416622125) (lf 35737416622125)) (lf 123159329734800) (lf 1153060609204256988) (lf 95669054717996))))))
set_option maxRecDepth 524288 in
private def p21348 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30f60e780b29877097c2208c1d180b30143594c3983c206fc61bc07d035d30d6284854e986714d42a74c318a6e0d9c09f437d86fa154a617c43904921732616c5590b1130ae17a82c09853006c18f4c278ab21672612c509183d2f360d682c08d4b2f343524c238a5e097c0c94c218a6e0dc41a34c198062306260fc5390a9d3076298819296fb14e45be4c1b85ee13143094c1986fa0cd260bc1d3032130560e780b898271bbc2a54c1185ee303e262816a981b001428b84310669302e219810e8deb190c34a86f50a9530265a886ae980f178429d846e980b1b6433d444f889e112c2434c0383aa0642600c58709de171a5afc05f16bd2ffe28b84310c612fce12f8bf293cb006400a89e4888314b4220834097fb1b6432042b5809e01ca142c54100a60d22141c283056a0a125fdc5c7044a163a327c1d30322027c33c87050c9d2fe6229834897ef0024002813697eb001409c4bf38a4e011c0c94bf1871201d25a7c059068d2af602f8b4e94b311441a145cf86f204fe286854c827704fc006813a8b972af452c8237143d0436077810c8b1f173c27485ca8b17163c273858a8cff1c0433f41a185de0bcc0d04bef81de04e25f6c6950de92fae00f81b902e92cb60a88b2d090d2fa62a181a0875f0b9c1d74be78166069c0e54be5893e128419b44118822169a5f1c1a700212f86173830c97bf012c1a04bdd84420b025edc2bf03892f6629f84f097af02dc31d4bd581ea112c20c45a586ae16925e9c3810a992f4629f8bcf80a20672336c0670cda2f36388863c8d0f1c143434bcb884a121a5e4c54b03222f1e05b86ee8d071c3c34145a58b4a2f1c03346ad8d5a2f1e387863a978b003400780b0978706940f94707834a1672362c70b0d8918c61bf802d0669169633a86ad032617541a044298a2217ec2c285a50b0e182421484310b9e171c27686310b3a082c0f48911116a234c060873a8c630afc0e282470c1a246c48585e712291836299854e8beb00c408745a58a2217ec2c285870b52159c304860d177a18c40df82c10b4a171c2e4822109e2166c29e85f50c42116c230870717770a64440c29110c51c4e001866b0e1e188a318c5110bf616145de85870b52159c5dd82bb034a07042ce84ed0b8e172421a824d110217d630e87f509621fdc24e85f50e2618c45e0c6dd0999220614487f705aa17d438986310d321f8c17e82db0f951c1e38386310e2617d4440888f10da0cec2ea8a9a8beb12742fa47078d321c1c2f58bc30baa218c5e088289787210443c8bc185b61c5e16382fc8e131c5c2f586338c661c225dfc70f0d592ef623d848507792eee30685110bf6161c0e285110582169412185c897731bc42a54bb7809e01ba399c2990e652ed60a18a129767050c51d45f58bde17d25d8c5330a99239e473889d028623d25d7c4f906b60c72305c6490cdd168e592859c885317ec28883b50776182c24385a30852171a5d6c5a3090d08ce11984fb004605da5d5cbab019a02fc5004bab9392031c4ec4ba98b86180a5d3c0ef021d2e9617b816a87530e3c24683a89747131417b8614972f2e5c2664ba1894a0c8c1de4b9f8982177c3094b9d85c204740b04b9b85c602740b14b9985a615c42fc4b9785fe2e5637186e50d3905ae0a8816a97270bac25e861d0c2614ec2518b918c0a156408a446f897a2e421d7c1a5041207e21d5c3ab08de0eba264c48b09912e4630e8b8f85d618525a5c4431696199a5c6c4a90c09045630186050b42144427841118222002408a4b8b805601de28c8247030901d603b800500e918a601883308c4f000c31486269713157c1cb4b8580ba2e125c3c209061919663858658970b115c2a0834a97070bd430b4b818a1e15425bfc4fb02e92df6138819e886f10a421b848696f714e40ce4b7984520b025bbc4a507812dd6110827e96e7003c09c4b7181de04f25b7c36b068d2db6019801096d7103c2434b69834a0712471c8e3090d2d9e28d803306651aa636c86a896cb1c443364b638b4217825b0c537068d2d76229836b069119ce017862f8496044a0f1c62f0ce5020e0aa808283bf078c0ef82c08cd315140fa46398cd2133c31c86e68ccb2d743324b5f8a8a0d1a5aec71f0db52d365a684ce96b715141a54b59881e10ea324c7050c912d5e30d88728d771c7c35d46fb8e0a1bea5aac5a10b8d2d4e251860496a31c443524b4f8a8a067a364c71f0d911afe32e86dc8c6b18d435f4b4d962e1b725a5c6330d952d2635486d90ce11a2e345870b0cbd2d1e35287110de12d160a8815501612d0e2da82cf0bed2d062ac85868aab14d42a645538aa613942aa4b3f8c6e1c6a59ec56716752cce58b82cd16652cee0d281c896730e542434b378b06181a58fc5ef163d2cd602a80b0966717bc24e85b50bed2cc659082fc965f1a6432ec7150cb92cb607a816a9657101c2114b29880e110a593c221164b06941604b23893a0562590cb170d312c7e24e85f6963b142c2a64b1b8a2e0cd2374c66b016f1c3c33a40b5816a002c05b469f8c721a7a312c6250dd2138a340c7010d012c66077801082db05440b64b178e2a1c4a58ac69716271c7c332466189c61bbc38786e88c6f18dc33046518112056c069865d0e2a1942181c4b1099d0c0618182a70601134e24882c702b1134625982dd02c111b6269846d09a1) (ReplayFast.packedGroup 6 0xb2e21a86728283015462c814083bb13ec00c863d0c762d9405b8b7f02ee2f2416581a303b90ace00c80c90cda341a0eec527007a2f240c9821d05be077434082b29a2b13ec2a54d13897a184a43fc05918f51a4607487368c6b107c43f439196a200f400d84f90c4e0c7c18e839109260f6c31a86908e07015c3814d1189da312267fc51b19fd33be0178cee9a1f130c0b64d0d8a3600cc6614d0b805e1464125818499430d946504d0989ba037c1ff4d0789f6334a682c51b00660cda681c52506b2006427d86f49a0315840d74bed89f62fb25dcc4fb0a422ee4669470b802a00e438546ed88a60d943764cff80660cd267ec0150a42032c37ac6f500cd33ee1d883b719f31134223848699ef076c5e44cf5886618a2647c031191d33ce1d686b90d2133c60d98206980714ac6014cef8a1e33ae1228184846b08d46754ced8a0e0c7266fc53719bd33962958015017a3392675c50502ed2c9e2838b268acb0e4c2b24ce984420a02673c52b032133960ed8ce380ce2f5c0c84ce18706154a66fc36d169d31ae06d80b284db14dc2a841df98d613940c28183047606f40ef82c104da066266ec5450339336e0de82c099b301440394cd786aa152a66ac67716ca33523f2c3a10fc9335614b817699a7007c0d9817499a313742004ccf83a61f0a666c02b00a23312665c5450da9332635581e302ed331e5dc8b7e998b14e42878cc3833e06740c286930305330628d8184823304640014cbf81ba01d265ec51b030532ee027806c830300ac0c04c9389f62ee65b28bb8978f014c623447987320ff21e2c527178d0c1e31083070c2d0efe1df8479078930f605b8c3d183a003c6494c3d8a62012c05b8c3d03211c0e0f88702968f2d1c38f4baf8de22d441f18bae9973133431186dc996f088412645438a860672114c229082132d60d684f0996713ac2c24cb18a66309a4fac5090c190ad615a89f493e7131c23242b593e60ad2526c39f175d0ad615a8373149932be0e781b1042532b617882c099571a4c1514ca9861608622ffc4a30bfd329e32e84d284d709ac09e4c43808e310a652c53d06952f1e5e38c0499470bdc64ec4c502d9324e12b813c81ef042407b471f80421c7a4f9c3c9149d21fe281831e8e2304841a042b5993a0ad44f9871110fe11a464987a090ff047c43f4ca188660cd264ecc8d193a293a64fc02d0a1a0cca388c5530e2132761e48a4c8e2332343888a4e993708841274c0998120d0264cc4810779325e2628168992b014438246c18d821a9a649c4bf02d13246076801d00f2189a647c43916353236029834481070e540414c8b924a121a644c62b0cf52c9e1d0831c856b013c15a8009027204f41778b2702d931963788c66968f2d1c6334bc7978e319a61dcc6709f200943788b51063d30160218c649793149c0c84b998a7a0d225c9cc0518392d0e284854c8e3f0e845d747158a260cca388ca5106aa2932387c4bf02d91c160f387038a7e0672380c4c708d11bb62a283488b4b14bc2d246eb89221332327c0430c9d194616886508dcb149c5e444298ab210a2371c03918c91b6601e8c168daf012c61d425b8096096a369c5ef17311b3e5c9846e87530f841d446a18bde2d0a2fbc5ef0bed17e62f785f880f71a8403d46638d42198a32ac6a10ca91a5637286e28c5b1a5431646438d2a190a315c6d90c551ace36c86b28c971b6432546b98e021ae2329c7010ca5188e38a86228d6f1c5435b46458e3e1912346c71f0d191b0638286c08c8f1c4432340038e1e000a2cfc7030b3d138e37684e28d9b1bac27144738dae11ca348c6d308e5191636684728c471b3c23942b38d220aca03dc64500f5000e31180028c5718ac001462d8c5a000a600c5fb0a223002643c53d068530760258c1c97d714045f54b9b89722e6a5c3c2e7170d2d7602e8b5c81ef054c07b416982a205a20b7c15102dd2c7e16a8b1e88af150422b4b7d80b62df20f2c05703c92e7e1788b9e966f12a459b4c85809e0dcc2298344990702840084c818a8a0dcc1a346d586d20d1a134c473056609a436a4c7f81ae01d263ec05318f714f41a34c7986e611441424c778ab21612593c4bf08d11a4e1768b2684d31b9434941ef80a22f4429f81eb03de09a233ec6950cf931d61ca83c084d3067c13482c098e70084046831c979307545e44c71805a0dfc15a46cb88e61b2c2214c6f80da001c0594c6d8a86066a635c19f033a09a40ef4a598a822962361c7150d8531a659782fa9887149c6214c6789f2152a61cc55d18712fa613882a28e1702f4033427b80b609ec5f446d188e61b2e365870b0da12af61388abc98cb149c60b4c6380b20d2a617c4f917db14842a545a18b42145c617468997da190a320c641040e1b643444bf980ba2fe222bc05d08ae0d22630c53718bf014c1a346f98e221be2326c70f0c991bfe38286fe98bb06dc27f83a5187d19d633a820698b702e40e7820698b3003c05c4c57805201ca62ac43108cd30662868c1898a70d342a64c51897a137a60cc4331831313e29c854c8d1f1c7c34782b28ae7155c2b94c4d8b3a13bc2f04c4b8a1230b2624c4ef0b39096e12d8c1c988f14dc1ba8346988b139c2ce46838712154a33ac6830ce9310e12d819298831154139813a987f155c2ba4bf98a6e0dc45fc4b7b8826121a0f2c1e516f5)) (q (ReplayFast.packedGroup 6 0xc7c033841b007a00ec6d1893311f623b409b81491291188e291815502a623945b686230d7a227448488eb019200546c0851511222dbc47c851f0a7e24cc01e8d6700ce237431d80b70dc523e627c8559002a1674304896311f218f45a8831d0732178c2c285fb12c123e600a870b00ce237401e81f1126522465b789648d7b2dbc4a64623913a242447288eb019200540aa815316da149401f80670c762efc6d2843d0c46054c0a889590c12255c220813911f1188e44e89090a46239447580c9002a149401f80670c762efc6d284b50c7a2d441ee84f9063e0c74249840707320e6c3118d09123d188e2c8815502a2025405c8d6707b607c435e88910c4523ae48488eb1b7924ae2898da691cb148c484889d1b02239400a80c912562ee41b587e89257149401f8d0300ce2ff4379854b18ce13cc27b8923125635c61bb83b9168b10c419748e5921222dc27d801911ca36d4475c0bb168a36c2472cb6f118e36cc29080bb0a961a246dc4523921222746db88eb1ae236f445b84fb003236e45fe86f30a96147c2918dab11c923ae484889d1afa35cc242847b02aa054c6be8b6d077a360428a889d121236dc47585590b1206c46bf863f0d0e242439d820701c625d60e78d6a91d722746be815502a600440178b6d12ea23ac0a18d9d11f135f6484889d1b6e35f45dc8dbf120935f600a815502a2149401f82b3149e0f1c1e4892911aa359c05c81f112412ee6242847f08f6120c64582b3177200f401c895f12661c0c46e4d73802a36dc2a4848502a611ec0aa815116da0ef41c58d73129a253c1e383c912a6236c6be8d869ae700543f2895b0a4a35ca4bac9750de22d446e0871f0286367447e4975985e319c28f85231b5625d26e0c15302aa2db4008802f11de1c7c4754d7f802a1c2c033803d0076367447b8d7f11a136fe0d98d07056619bc01c803b0d0e081c0e78d9d1ad623426dcc067007636e26decd7102a60554008802f1b7722c40a18db99b3a22ca6b8c15302aa23046da8525007e2db445f801b1ae136de06780c9118536d645b88c11a0700fc6814db3968a0dac48487351b63030c06488ae9b5f03a45a24dad80961b926d5c451069536a619380109b4f0ee461648e5919624b41598bb9007a00e44ba893b1afe23926d2c03f0681368e0a9802f021d2f662ac8bd89b43144c6cb4d9f89d616226cec15302a2114c09c4d9b82f207126ccc51306ee365e1dc83329b2b0afc15c815502a214cc29c81f5017136066c089088e8303341d087409b03360448b4d9380f202fc0494d91921e0d4448a4d819b0222d26c7c03f02aa054405c81f1117236362988d669b1700fc27a83591b13149437a494984e225225b7c53d16dd361e4a88931007a149c6b34d85869a0d8443f895c8b9f14cc2e74d83863a1a940334d81836e0afc0e487b89aff05540a88d7d83e202e26bdcb650d0935e64768149129135462598d509aef075c05f82069aeb02e44714d73807e35c60338d6f8d12319a6b6cd6d03ae074c49c4d6d890a11fc23d848311ae07544714d6b82aa054405c4d699262074c46d4d6782aa054405c8b45039e02ec6714d6585ba0bf26b1c15302aa00426b0c11f02bd2ea62538ba89a1b151402f8d0c8cc302440ad45d38abe121a098c491139504ae09581310021092e22c840f08d5061e1258186875b12341d645ad8b761704278456f8ba616b42f5456b8ade15ac3304d5f85de130c099816a9abb13b427285cc95eb124457a4d5b89222bd435f84cc9ab3124457a8d578d7e133a6aac09907d2058c6a9c66508d9034e23680d30caa1b9a6a8c1631a9f19942664af585a202240ad4ae788020efa4dbcae7136e0d4c57a46618cc2152a5a6c55b072d061e28c818683f7130430941f783f60adc0fb46d3891a2d343694d4d85ea18526a5c4a3097a186426f4d3f894634fa350c48f0d413526175861b0625351e02b8198837702440dd4d4585d6186c1884d4389822e3a6a0c5150305347e07c8d1e9a7f187c30247098e122c7a69ec44918a318746284d3b89321b4a1d6c38f075934e627785888d9b12f430b462b8c561b3241ac71d106934de1fd80e89a6b08841284d3388fa0f02698c3bd1a5b144c19a43a7871e0e9a0cdc53f033534a629d81148d8f198c363470d8d3e1c32693c2091a55347e2d482509a330e3c1ed4c4989d2347a603c2f31a512e962a08342889311241078d269397040c0ac44498c3a11224aac4950b6617da41ac5b3163d112668c8d2d089211bc22d82eb097a184c409cc070a763122224c4d908911e8641e8319106911261fc84670d9e1fdc3f883f907ee34b436784bb1a6216cc23782eb0c26176c22483130bae11542ce831901b62e942738813106a1e842e38091013a272a224c4bb08de0bac30985db0bae11242ce84e70abe171c1978955090d34c61fb87ee9a5f10143114d2d841a34ae1738312884f109c243433b86761112131c12104c534a6054870e9a4f0bac30e83129a330b9468c84dd062518de0158072859f0b3c35081030e3618dc0ac4d25872e121a35cc7190d720eb232bc65d0cad348e0e281a90b09348601887149a3f13bc2c24d1d85ca0a6c1864d1b81221e0268cc2e501b61c3c3bd861d041a036c504809d0f95345e02e834498b3141c6694b1980aa2c62340c531032119ce66980c90cd9) (q (ReplayFast.packedGroup 6 0x5c22a6c94d007e0f1c1e4895311b61564299859d03e236344984173810a03fc31383df12121fe46db839901fa1b6418d8d81090a0afc0a9847f08f6120c0aa8b6d038a312c0b8863f1916257c0d9854d0d0a2d940b98011020600c4476463f890a11fc23d848302aa054401f83c7079224a447181b30172019c0e7864082e305c4460462782a605542918b6d0d7903fe0428399121203f43fc86d90636360415f815302aa225c45183a111422db40e28c4b01fd02166c0890901fa1fe436c831b010a27d445180ff878e22a2042cd81121203f43fc86d906361424242815308fe11ec24181551b6e02141a6835706ba23044a68c1916da23b464581b301fe15345d8895e8a9b05540a88d77040e305446e40ff802a1a145b2810302e5021648487f91b6e03f436c831b010a03fc4604171878e231a07fc15302aa03fc45b8b6d0d7a0f1c46381198792363c45740ff807e360428482bf02e200640e280670c7a2d4467688bf078e231c08c8c4a810b1fe404280ff057e05c40e2815302aa1ed43d98da9177903fe48487f901fa1b6418d8d81090a0afc23f847b090603fc0e28c8b0a120f1c2a640ff810a1fe436c848502a611ec0aa8b6d077a03fc0aa81530f6a0044017817911da040c3e840ff8ff2242407e86d90636360461283c7079227d424282bf08fe0ae423d848302aa05440fa8d74810b189c31e8909036606c400a87f91b0203f436c831b0a1218fc07f83c7010a15364948c4b177a0466299815302aa0044193854c810b0f1c5a881b1002a12140a9847b02aa2db41de8c4b12a60c7428189730232021447940ff96a206cc0d8815302aa24945b6894d063a140c4b0811911da021604280fe8c7f24243fc8db70db212140a9847b02aa00fc4928b6d077a1a42313c90903661fe407e86d90636189c01f803d007624cc49288fb1ac62df40178d788c4f242400a87f91b6e019a270c8fb028623b218dc15302aa2314453896712ba00546db8357007e18fc27081b3124e2db44a88085002200bc47880ff0c7a019a07fcb510c4e03fc18d44e1918a229c4b3895d1b6e18fc1ab848502a611ec0aa84e1124e2db41de838b10220044017817911e2040c42948918d4a0c6a270c63f007e0d5c00a815502a20f1c033867312da18f427086471b2623846b380b903e224da31fc03f06ae00540a9815502a20e844a88b6d124e06cc033863f0d0e0f2462d88e08db303f436c8c21114e22440aa8153002200c447886ed113d224648480fd0db2308446288a70ff2259c4a8815502a600440098891124e00bc4788b5b08a6227e0a188fe91230d744488c589137019c5eb8c02913333c449146d998421b62448cb49164d1b6619c87f901fa242415f815302aa23144538967126e0054064803d112225b436c895116da071449381b30e56038c6c2867309c2359a36cc03d019200541d0835d00ce18f431d8b51016e0c7427086d9032225d44704891807a032400a815302aa075460186790cf61a1c5fe820700ce06cc1ae892716da254240fc0df0e591fe607e8ce112291c8e1bb8b448aa324e449983d511ad0db61b685508dc707d46b546bd802a006c45f4623921a0d4c487460b8e961d742dcc1ff0e89163630580928a47006400a88b6830f14245d84119805e061a07ecd81057e054c0aa852301fa04642c68b6d038a24aa2c6c34d18f616341af83590d7916364518351114104666c080fd0ab2148c1a68909057e054c15e848302aa1b8c2898b6d038a046444b889f114a06cc00f8d0706aa19bc45186490a7a21fc5cc889908a2364c1cc84f1065e16342dc85a682330afc0aa81530a461b8c5b681c501fa0d34484815106c20d646db88c313ca293c4ad81b31a0e21fc5cc866b01c6237c229872300f200e408c88fc81fb148c0a9815501fa188c5b686e38dc60d7c1b0894e8dc722941ad88a08c4703f4291890902aa054431188971152227c45281b31a0e033433786871aee081c44c81cf01d202ba311c15302aa0d7c1b083591b6e253c4618969149e256c0d98d070cde1a1c10381d5126a1bb400888fd0062050c47740fd8a460d344848d81057e188c0e286e306be0d6407e88bf11820ee46908dba81fb09ec48c866901fa248c3fc88da81fb19a415e85131b320ee4018832f0862094c07e88e9119e1fe60d98d071af635da07ec2bf057219a40fc80fd036623540eb80910206207a07ec01511222d9468388d500f200e40eb87f901fa189a448c0c90d0a050c6bb820711a21bb46b6427b8192121423f847b0906322c4a6895f0366341c2898d99077200c4197866f11da10c43438961040e050c2f181cf03aa23ec4b1827b12651b8e15f8623038a148c1a689091b020af444b88a9113e06cc683866f0d0e35dc44c866911460d4445085131b320ee4018832f113610c44558253046e2002311c523069a242415f8153057205545b686e3115222841a888a30cd222640fc86228dc705540a98b6d069a24241af8359129a1b8c334c2bf057205540a880b90cd22d3a371c953057e0ae40fc88db0c47075c3e545239212054c0aa889d11ca2db447580150192188c29186e3007e019c5fe86f3123230bc48645238c46227429182bf057205540a8836b1b660d1c2a281f50172037a371c0c9002a05540a98b6d02a2257c4a68c2f09f21bc43798b5117fa) (ReplayFast.packedGroup 6 0x15c0b984830a3e11fc4ae893711fe1b5c3e2896e88ff05cc1598483002600dc002808508fe19ec5fe80670d7a005400b8645116111fe0b982b30a3e245c2ac801300aa015c61387c508fe24cc47d8bf312c511fe00982b300aa015c01b8005010a11fa28fc013014e021439d44838f86259c1ac895a88ff245c15e801508fe1cac49b88ff0dae25ba23fc51f06b2340c033863b17fa2efc379854b18ce13dc23f88f711fa1694481447f888224b44ab8977028e10c44a582471ab90af646288b31172232c1ac86d6822b045423f82b9057a120c2d385fb0c251ec61b0895b069a0d7c44f894c8e6f13e418e427b97b6004c002873704f60d64395c52b06ae259a13dc34d12ba23041b0835f12b62534495827a8a570d641a98d9912a10ace042806101be1cea0b9c0850026018402c817301c61cea0b9c01300be207c15c8059057e07cc01b8005122e0e6c2918173126e248449788b9056624c2291c3631b4105ce009803702e6251c4b68929118e254c159c35f056505ce2918bdb002600dc042852b0cf62ff4033889903b61ec4451817306be1caa451c94506be24fa295c52b180606440ed88d8914324dc49c8c2f12612266470835f11b519b646f88fd118624d444c801500f2074c33648998e1622d240fc01300b20214030881f128a228407188990c81228645d801300b2236402f892f006e245c4508ce51132251a450c34d06be227c49f481f80260ae402c82bf00be07cc0428061113235b440f489f87722d9a44cc2b90026016415f805f03e60e6c48b48978a7a1672429c50913ea204661986168ff302e407047e5806219123e8c53f184d1a464b3869112b91c8e015872284db142413647c58a761672391c1c31a8118be0e78722887310e43174723816e0642336c0030c75193628b8722831f1ba40ba412382a6055402f8010813f141c013866d02e9000e32680b7031e027c09180028f870d5c6c247b7800a02e23dac05701711ece24e82d50bf11dd64a183c712811d0658a82fc8e6f25141ac89408e5b1f0c04e8774879719a41e583c912bd1b8e02f8cdc8d0b0d8427d8cfc8ceb12742fc4669890a11fc23d848311be238c1e388dc8c8b054c605464182a21c8424282bf08fe0ae423d848303f21cb404e88d911be238c6b683c700be2372313cd071af6081a08ac60902290ef60ea867518050e6e29e8c2681fb0e6c32240858026242445a80bf0192234c026889c80273604042801301fe03f20b8c0270a0e1a1462c40ff8a2600b41bd8d9681fb0afc04281710056071407f80fd002624241de88b5121a06cc683866f0d0e0e143d98d9118f619a448c8d7711a50ef6015890482e3004c0b88084863336444864171870a01ca07fc91501fb004c0428091870e154a009c08502a6055407e81711186242407f80130e06237c05f80850c82253c6c08559090a11ec1de82bf090607143138d630f6a00a404887b3063216243db851108751a165a4831c8637324c68341e386aa0d6c4a64171921205c4242847b010a19041de88b5019a0afc0a98155002200ac0e2831b0d0a1c7c35581e31a0e2412342c02b02e602443d9431b86b605cc3dc41719b02121423d80850c820ef400989f5121222d415f815302aa25441d080110056071449381b30f69004e488808502a6055407e8909010a03fc18d8685090a11ec32083bd057e07146b18013005205c42a28cdd039e1b8c06687370e8201ac1a3473792a2248c44c8d7b1a0d1b8e46288bf06b61b8a0b8c48508f60ef40b8873707421d040358811069e0d6c4ae4737929a0f1c4a946858e6e1a1431347378056358a395c8c50366249a342c685190218fa371c8b7118a231c45885070a4230ec61786f116ca1b6608381768d0b0ce40b881b3078e24a2313c8c30366293a0b9c173117d0f7e29c8b42863703fc29c8c351b0103fe1ef862707be0c6c04280ff121e15361b4887e81ff2424042891101fe0afc0e2854d090a11ec1de88b5121a24541ad86848c7f121423f847b090623040d98c8a8a9b18fc1efc2bf01fe244404289091b020ae40f9854d07be35b465886d90dc6341c33886a90c821c7c6b446e391c2074c49b46d99242074c46a43df922224242a680cd05720afc0f983df0109153615c82bf03e624440428909117222bc06381d307bf054c0aa8011090a11ec01683bd0e5a01ac3e183df0f890c6e488831b0a9a0f24457454d857e0c6c24280ff038a2444042890908f6153432083bd0db20e846b186e30366204403587408dc70f2446a454d82a605541a7854d0db30f2446d431b857e03fc0e28911010a24246c0848508f60c6c313863f0c820ef434283550d230d3c4a84685819a358c04887e512190246035873701221caa320c02d1ac518fe6c082bf01fe071404285091b2a312c5e98bbc8c4f0afc15c86e28637054c0aa88b9063615345de431b82a6055418d88bf0a9b00b4008431b8a62012c0aa8151069e0f1c4638c4b118a319c37780b7182a06420b9c1b3124503fe0aa8153010a03f60158010810b0afc15c815502a21fe436c808512b603fc4b480fd03ea02e41ea88de81fb24243fc80fd0db20c6c29c80ff057e0ae40ce8daf03f10466477814311f903fe6c0890901fa1fe436c89f50635021607f8627010a242407e87f90db20c6c6c083df02e615341d088c10232)))) (q (q (ReplayFast.packedGroup 6 0x72c2fd825491e70adc0e548f18b221744449447788ee12041e148ef874a2b42476cb17093a2cf42fc447588ea34ca475c1a9058122fe16488bf05fd23a6026807091cb1a6417f48e385ee025464e468f8906086c34748e185c6058a46fc15304462c92464c0ad1191237614889fa91b7016c0ce48d982da01f445548d78b8e094246ac5a90bd51d0616e82990e820e42469cb1502c52346095816a838f15640e348cf89ca3112466c1210295232e16081a90b3923260558010918f05ac596813c8b4f08942d348c5849e094401781829187088c00848bd964a089427847b18b52094a2eec5dd0f6107d60fa88bd03f123061c98395035d22fe34c8b1706d922f602b819e91772cbc18048b99756274453380c113f122de06589d0916b0b0411d81c49167089416048b189d213942f048af8dd6094a455c16b02da015405942fb962a0bea454c23b19b5229e007813c914b1f1460d48a387fe2aa2450c04d192d227e60d87c51745226e0bc81cc9133071c44ac23b0581224e26282f70c2d207e2cd84f08f8708ec0e547b18bb213c23bac1a90ac91cb634f82fc8e5716642b246ed85de0b02375c2bb03951b5e0e681cb034a085a35ec21b04a11a462588d548d03149466b466d86b62d1a1e2c35b078914161748378846f141411b45b9840616e20f1c1e30d210eb61f083ac8cd312dc6b04661859a272a322c03d19ed190600f8b2684d703cc13545f18086305a2cfc5f10b3d14ae168852a86cf0b541b3463f804e33b231ac04b0d0118be01286348c4700c465045a580ba1bb22d0c2e90e1d165e0198cbc8aa30e0464f452b8936198228fc49109c30b3426686bf0261120e16a849d0cba2c5c0ac8d1f163d11fe24a810505aa0562157c49b055d11063108ba2879712bc37543bb969605821c8c4b7023e05821bcc20f06250db6164895486cf12740ad43398b062e32157c08b02b5099e1da83bb090d099613382af04c90c662ab8596857b00f45e442b987023182159c0270a0e0c7a11bc23702ed09ee606834684db144c6b8420783622dfa0c3c0550171049e283826c81c7049c07180530025038e071889d030e004a0f1c1e312b60d444a74187830e0acc15e827b122e0afc15c815100a201340f98319067224cc4ad88dd180a074c06386790e5a1a1c0f182070a2606c40c1863e86730134469827b057a061c18c82b900a20afc02681f3009e00dc0a8872d122e0d441aa894f126a23f42898631180a10cc4618677192223ba18cc2b900a20afc02681f302a225044a188d906aa1cb20c3c27b030e245c15f82b901fe004c028804d03e60ce418c890886730134469431980a20c646678906857b061c48a427b824e004c04280690e7509b60138390830f038c2a983891139049e071889c822b009c283817481c7245c08a812701c6046629c82bc81c7245c0938115069a061c48b82b3022a09b419c82bf057207d4093806106ce09ec60c801306da038c02a811906ae13821b6c151016a0f2c33483d512b50d9e48b82b3022a09b409383790c450ce64af835306ae254c6cc896884db04541a6891704da049a08ac917024e142408a83390a6e0db219cc339121d045623f82b312120ce4009808508820d9c01b8917024e1424460801500ce18ec05b848300ae24cc601895f0ab214cc08a448393ea0f2a23fc013024e018402c80e30026021448b89f50c81110601b895b0246017402c866c86cf2ef409383671862004c01b80850672242409389171182061c00a80670c7602dc2204367977a004c01b808506722424093891706ce230400a80670c7602dc4fa8441806e257c601893300ae0f2a19cc1270672005400b86bd183222c208ac58509e2156408a4339922e049c4fa8441007e0214033863b016e242448b81270a1211fc60f833888ff004c02b8151057e0ae40fa80b500c20e0c0744441922e049c0c3803f010a019c31d80b7121214242208c4f06730ce42a88d6d0d01110601f808500ce18ec05b801300ae2464601890687230c745a4817486f30de46d042bd8a12314a159c0050025045623d811484f709ec1a9835d12b509ee4a68357129d05ce0618066824f245c0098085000a00dc0b982b300ae110413d8127117224cc49c8015078e019c49a8bfd0de63664450412780260acc02b8441122e05cc13d847f00aa049c35e8015002e22ec46088b3057a231c4588dad028e13dc45e85a11191049e2938013006e0014042891700ce18ec5fe80b70de62f2409381d50eea3664633893e824f004c01b8527010a019c31d80b703262efc31e82bf0572015c0fa8055012a0014030891702a2257c4808893068212d421f8127016a03a41ee8d990722254a23fc013006e02144a288c5126e25b400a889a84f7004c002827b08fe1cac4ae447f86b21ec2220c1730026001448b847f088209ec29587b112b9110615989170ab2004c02a805702e600dc04284830882230449988fb002a019c31d80b717922fcc0e787c512c511060428013006e05cc159805700aa245c2ac847f0906001422082bd0c122332220c095002a019c31e863b016e2efc47a8525068212d41ee89170ab21644220843f0a3e2f2460e81cf024e1f1444a83911b32255a28fc93b0c1224f2241c95d118a24dc47f80150a621b5c033896f0c7618bc3e2447f922e156400982b300aa) (q (ReplayFast.packedGroup 6 0xd4c4cb4d0f859223f213ec22105360b9413e4c3b820a30ea686c117028605bc04a80d09a13082459d4d0185d2343a5e1c2e71785322e2808c8a99fb13042434c0998121cda67bc2f302d933c626d848692330d7c48c4b3f967e14aa676c20d1a3933ae110829b090525de32e86dd08d91c6e4bb871a89330e8c544441f85aa197458b849906cd0c8620f832099af13e41af8cd7185115762ac855d03f133962728d9e8fa704143e94ce380a2315a649c039018a0d840334171874205c2389c4ff192503b6076871299bb13ec3404c35804e0c7a37bc4a31869048e01981231a19189631286f696630b5459887b28d13149c067868899b7075415e4cd78d4a313a667c0c9007a338a660c0790125324e0108c92997b0e3c24986ca995b00bc6754ca189f20d7c6144c9f8bc62ad2344c54b0d12313a5c9cb9317bd10e601984389933005406580668e2302dc5df87111839324e1d2831c9923114c68b46e98a6217c43748114991706d40ba457589b233e22abc557037215d2644cc9908753206082893f125d31be1768b4a964302641f48b2098c3041449086bf0795316e25f82e902d52c9600d84ff063d232e59288ca8cf317c46c986490cf1314e00c8066989f00f40334bdf8a622f7a625c8170ae2220a4afc00d12bd30f661e87e8988b083c0e64c3d80ca1cea61dcd5702ad0b8617488d0823b04741708b5a986b187c30147c385761f0a619c61f0625309617e8b9508d916fe29b83428acb15dc2b242c38afa16fc303429585860a52610c61b173d249624d89248e5706b43954237804608da098c2cd026124f615f80e30ace0722020c0551879000e02080028ccb114c33245f785a617da04bc09712792cfe59f8d3a954b0b741c8471785ba1c5a470c09711c1199602e834882c7199426740c78966196c32e8b130dba058c06384ce92c32584552897d019e2802457c8af06612db65b6843a982f11b45ca8300982b08942084bdb874a27625e9c0f1021d2f261c5832509e101f603e82c088270024111810912a503de20980f6885b089421646ed82a21bb25dcc2c702b51dae3b9876b0e412eae5b3832f0c52145c12a450d8a1a0cd2457c033115d2e362d68606916f22cc2e340cd819a22da5b6cb6704a903de11180f696d70b8c3e04aa592c2030c06389948b7b2a7c55285e914e910b62de8410815f001c00280ae884f10b4213445791260bdc22b816a91df23bc56b49f98a260cba147c773051e1dc24e4c013090d25e64e4897913b202f44ca4979818203144bc46658cca05824e4ca011392032c4be496193f225845334b5b8966353c0b048d385ba234a5a5c5dd0c2d2d261108cac968f12bc266498d88aa05aa457c031115d033606689d901922652066c0cd019e25e245bca67116e26325a2c4ed0831245602a805712291dae102876a90eb123c2468874967b230c1604b3380a6039a597c1d703a62982593c4ed09ca171a46ac28911a92c8e101876c964312cc16e8b15899e19940b1493d85c6354246bc93d11ad25de34a846c914f002c45349438a562cbc4a1437985d60de233ac2d5162e25dc33a42398b6e08e2568c11f12820e424b1c5190b9104de56881369293001c4a440b1800e0014058490392c6240a568c00f001a02ba563c5331889234626188d0853b0a745404a6b83b62b1a2fcc2c90bf11a661668698935f12941e189af0781296e0e285590a2a161211cc2cd047225a24fac5d50bd527962bc857f0bb9272e007800d016526be191840092ef159c0e642938526195c3304975871e0f8c1ed4239820e08e24b9c111020a284a4b7c11f029525b604c866891f30bc447c493385de24ca4a3c04b191218d249fc93f0cbd1a665998699052b0a5417e449d83da251a167c49d059d25a61668497020e05624b3c2d905f9259627285c88d1700cc66042398d1608e24b1c009001a01b24b0c0c51319207e2cc881e92bf001408748c5918a181a128cba712a5093e128802f049d25762e184a70c0d256e25283c3090210ea4acc34d0c7d255e27784eb0bc1161e288858692ab130430b4953849a24f40c1412f825e04a4008495180b607ca4a7c61b05d609fe1098312842b085413f494d894a2daa4a5c00700dd252600280b2928f01f4680492d89522e342bb892c8c4b16ac3124945809e01ba131c5d504c5250e16282fe9283199c49fc659029524f6126851904a124ee32a80d48ddb088437648c5849e1454462418d91820b020c5c18d031618aa09bc055026d24e6026806c926f2c8458f493585d205b241ac105106924ce261813302dd195e59782fc8777101c25b83ba829f195c0a7492f892e24ba498c497058e24be0828158925b306c6948ba292570414595492985d20c42493c5c10afe1802492c08b02ad248e16a82ae92430b54591491986a226ba476c2d511d92456110827c914301940a6404f809e22823d8c2d50f6107060e082c0921f1314408c16b00aa05b2308ca5b13f2076c535454f8c1a204229ac54f0c1a14d4308483585aa2c8c331883492131064243490784460b02482c04d18dd240e027813c9203016c38248ff80a2067a45ec2f51179126624c83a30bf123f616c828d05f91ec65918b1f01f21ec213fc62114dd079e0f3827e91f70b242fb48f98bbe185a375c6eb049922f62cd8599117923de2e1825291eb) (ReplayFast.packedGroup 6 0xe09f8a9b000626740b88a8f05722abc1c08a070a9a2ae40ea806f0176189c4f0406f82e22a3c001899d027e2a6c016836900a601ba1c0c003133a04fc54d8171151e0ae455781d306070c0c4f0417182e20e045534171873605c44f0439b827e2a6c001899d00a60d341ad8b61155d0e061c08a07004e000c4ce813f1536337c1b78aaf07362dfc33580b7148e14de6428a3a873706cc4f0438193c2010c2838003133a04fc54d81b318b202fc03c866b02ea02dc1d08c03154e0c6e1b78ab8800704fc54d8381151e0c6c557853707360d745538b5d19be28ec50380c3000627821cdc381151e141c01e853286370e045478507007a04fc54d852706be239418d86e5156a073c1cd8ab88703006401e813f15360e0455784fb0b9e300c6028ab9140e21fc1a683630d122a9a2e7c6770aa32d941decd0713c10e0609f8c3115350c6e293835f057a02dc1c04003804e074c62c8079000619aa09fc04b063604fc2a8899d06ae0d4c5538a8f13c206cc06485cf077a2ae22a8c13f063617c4547834f0aa117c609f834d063614c40168bff18322aec50e82370cd602dc2f88a070ce70134039413f863619cc4ce813f0aa32a9c2a88bf08ce70c6c298804b0032278433980c9199e14045eb81cf156a32c455c45338ce6278218dcaaf0a6614c418d4533955e14c41a6835906aa0d444ce8aa7151e15444f0802d00de341c026866b140e02dc2f8438189f6304a09fc531027e2abc18dc31b13c104fe4f083c7157205c454783810a620c6c557853302e204fc54745518a6203644f08a070366007c2f886790dd219dc1cc8a8f16ca15445bf8aae97af314c5eb8dc88d4b1a944f04dd186660cd46e7c3b707622f2a231c48719f2135423140098012001409e4b818a662e026e6c2dd0529364617681a5127a2de46c8465187d219426d7c4c51b5d21f61f0887c82af125c0ab4321804a0c826e5c4f5187d24661ad89189b9300f46014a6b85ca29aa6e3c38919c50b0e25482c28eeb0b1c157457b8af61dd21b7c36f18f9231e40888c683bb00f40ee48af93f222ba131c29104c5233614888cc8ce7007c3394457898a115a6b5c5530a39353e2608b830aca2caa607c4c11656184a5f9c2eb16d52e5617584c116d7186c5ca8d7e9633303c58c8ca2965f123c3fb4acd9ad61332507c2dd16d5186630c8d4e9417160c0e449f783fa282c50781d31599163625984cc82eb007c2c681748c232cbc3088a0503aa27da523c04718062ae45f98aac93a30a2418046518402026c32842cd859a0aba4e7c2c7093605620dbc4bf02d506d652389dd036e273c0da89d09b8b12cc5ce48fb891e23ea49bc93705f9195e16386569b8712c42664dc1896636fe24784cc8e1b0bf438685ec91c312cc4704a0b8b2228340eb81d514150a4e166829287230e441804a47836e294c0d98a68836f06e40db8a468823177c2608411103e2e0a5ecc3e50ec107e60fc8bd903e524fe49f89209b7b0ba425f881118b616840a88d3f0c3e30cc1888c3919ed250e25f8dac83ff0b6c0ff89428acb06b42b24db985b636e26ddc11f16b536e66ba88289b2b0a646b24b959722184a58cc0a116312cae2ed85d709e10e465ca84cc83272cac0c983909b2306946c8820b03e62cec6ca81c49b6f0a646404db5897a187417586128c1f13043074941870a267a0b0c94102c1353e25e84a30c262e4430a4667858e0a6432bc657125d041e24b81071a9d0eee08f83ba83271b14333418f803200f40c781928d5b14c46d286ad189d36ce010831e9b07006c1ae803d1b0530d60db8092972314ec5c846d980462d445b286d9186905ce01c81729b6301641a240c5954e281c062899c8917122c2664daf85ee2cb26d6c4a107ee137a0b1c4b302c516be281811502ee16bc2b54dab9692178266ac527007a3354148819299ab13ec00c8cd49b5300f40ee8c52998b036447446d580a61b5262ac02f19892ebe2988baf1a29150e1bb864d18aa0edc1d8844e850300b419841998a860a040cc4da790be20042b888548d4b19043528c9898a700f46294da38962147a6d0c5251a29367e0678d02998f005466748e589fe009c0da8cc6860702fc313415b87d20c0a063c2dd058e12440ad865d018e23920abc10502ad367617589549b2f0aec12646278366189a5daca33176a263a3e6c29705321f323e9c1030fa5365628a8bd89123006c448806697eb00245fa487d87ca21f26c9c2c711f9329e65386dc9b23069410581f89b1f130c56f4d8d897a183a6c3c14714752cbe04a8b2e9af713146bf4acf85ca35ea535c29b16e928365068a6b159d36165318ab903b6281a597cb2f0c21360614d8d449aff186c5c74d7d85a224ba6bdc29b19d133de13582c0934b0d541b089a48da31b445944b1180de25e217dc2fb15492c364bb813095bf02a467b4add87420e7c4ee4adb95ba2b7c58785e515b52b7e2f185e915bd2b7656e8b110bce2c325edc2db05fd0ce630d833897872a145ed8aa083df2f0c0f78b869af304144924d758152328a6b9c4911ac135c608f8a3c9adb0b1c64049a786b2269a0a7c92f020a053a6b5cb9505f935a61f084ce8ca312443284d67813625d26b0c4cb1aaf1afc0984d5585360c426a7c9690d8e108a18ac61b062934ce30d8ba89a5313142434d2194e6263c1ac8a769a3f))) (q (ReplayFast.packedGroup 6 0x134503807901222a9c1d080c100de29b464a8ab900e2024c0dc8ab507be0dd41ea8a9a80e30e84283864b0c921bf435385570c82046455a406f83fa03945f8404d93c20074547891b199a295c28380510a72008c50e81e50e0629b455c804d154e0e1c5a18ab5074a317437e86a9163a0c8455d404d878e311c54d40238aa6008c1b88a9a8047371c4ce803f069a0074547891b0046015c0f28c5514da295c283853280470e0c0378a06803b0074038804d00460dfc4ce4023803a008c038cc19155d008e0388aa7004605c452b40238046298c0598a9b0792281c02b80ff1b3e29b2038c3770099008e0268071064a067c00e8023195a295a011c02317fa1bcc293804d069a3452038c04d003a10cc1b283771a0a2a6c55382b914ad008e026834d00c2008c52b8c5306ee2a9c03880c48047067c011801c833f013453f8cd514ae07740cf89e083bb007431d80b7188617a451d8abb01de10e20cfc03d069a32641bb8aa682e3007428d8cad14fe361c00e8165806210cc5d340ff81fe1c1455c40ff81662a6c0268377078e2a9a059c365009b00740268a57086633fa026c04d133a02cc531816506b203fa0b2c01d191e2aec01884330c520cd469687e709ca139c23584a10b6616dc3f58b8d0f9d02ce0b2804d133a0074018891b086618a419a84e501660d641b08a9b154e33ec1a440b3803a00c42198d2d156a18a4026899d007a149c48d817101660ec41db80f113c2118c5f58a9b0cd61c440778a3a82e3267401e8527003200746478abb09ee2a9c038817082cb0074018800d181502ce0188c0a809b00746718c5714c601340298003140e2a6c5368cbf00df0f2455340238a3632b200ec01d14fe0df4557806f003a29fc50e8bff0292267200ec01d14da0df45578023006f14940b28a9a804700745368a1d1236008c53180b3133a00dc52b803303be016c5d940b3805a0dfc66c4037943a008c531801d14da00dc4ce8143157e28ec1858be8804728740cf8a5704de00dc4ce803d03ba001c00289e100462aec11b866b0ce202dc5fe819118a61c2c0e780bb0166281a011c9e1033e295c1378037133a00f450e891b004632640a18aa70a8628ea011c43106fa2abc50e80230c7a2d945bf8beb03622ad46008abe83bb067c52b837d155e09bc01b899d007a007448e89e1060a2aec28b8431066a0d941bb8a9b154e0f1c1e481dd19310c1601e8a1d046e19c45fe8c53193202ec55383770607334455f42b980e203b61e48a06806f2874011801d14da00b41bf8bff18fe31c40398abb140e28ec01b89e1046e01e4076426f833e295c00e8a6d06fa2abc15c899d005a09ba15cc34d06fa2abc0c4801d14da00f41ac836115362a9c15c8007000a2dbc4f083030cd602dc0c881cf18d63612181ca1d046e2fac55d826d15690ae62918ab5057206e44f042bd99f20d2215cc523156a0df45578a1d0046062448d8b7f0cd619bc05b86fb0322073c15c8ab91b0a372c181839909ca0cca15cc53d0b3a0d0c273844d1ba1067e00e8a6d06fa2abc50e8033033e0d34137899d06b22a6c6488bb284df0d340398cbf00a62a9c1aa8a9a833f007453680330a36060c48d818511520c1450e819f133a0dfc3f4419f82860a8c1378a3a82e3031437a41658a4e14845318ab900be1c12091cb5f14c500760918a5702e20dfc00e8a07009a00cc039407d8166059403e41718246295c00e8a0706fa2abc50e891b133a005c0b882b91536067c1a6836119fe2d9c553842b076233e46d8419f94c6267455782bd0606067c29e8ab8857b01644ce8a63007a2abc28d81fd154e1a2406784f709ea019c55d8ab50c7602dc66d82bd01d22ae40e784290a7a15641a580b505ee303a15cc99d02e2298c1be8aaf143a005c1ac82b9154e0f1c3448ab909ee13d455d8ab508522afa15cc37d155e287400b812314ae0ae41b48ab4833f149c0ea8ccf13c105c61be8aaf143a005c0b88ab5033e2a6c1b4cd8b06c703244f0419f86c62ae400e8a07143a1514181819f154d0d8e00e8703140d0c0e1b18b4e82e300745038171157207c60f887d0857300cc6cc41718246295c0198a1d02e2067e1e38143153628ec0a48abd14fd048e00e8a0706fa2abc50e819f06d22ad409185510de1048e4ce8aaf02460ae454d41238006298c55785450606048c2a281f1184d0da64ce800314c62abc0118c8b16ca1bc415c8a9b0a8a0c0c68a85210e062ae2181c34d169d0ae61ac8da0833f000c5318aaf005a0ef45b286f1033e2a6c2928cdd1a2a2a9c1a68cc4833f015c665412397da2ae200ec01d14ae000c531837d155e0c0c0e781d715722f444ce80c306fa2abc00e8a57143a000c53181431a0628ec2d28a9a81ff2d7c54d401d943a03fc00e89e081ff146c019891b033e267407f805102460ae466140ff833e267404a837d155e298c0e98c050cee191c1b48a9b07922a9c1bd80ff16ce2ad41cc89e1017e01e461a436983fa1b5429e81f70f95067e28d803306fa2abc50e891b018605240a18a7f1476067c5318c050cf62ff46498c4f154e0d341ac8dd11536113468b419f84e22af402d819f05732a6c29f83d5157105c66cc8aa6827f114c51d40cb82862872038c9e1012a000c48e8071133a00f41b080cb0d0a36a2038c00314da013406b837f005a01c2037c5e91575) (q (ReplayFast.packedGroup 6 0x25545fa40518382060a026c2b30a0e3322023c0471845011624f84668087035c651404195ba275201bc07902e900ae5e18add09310096247815a804705e4461401d84f209d4160400380462abc00e8a8f004a0d7c4ce835b154e0d4454d836f1572014c1a684f9197e29b44f0863714ae334c00181b30cde298c34385451aee2d3c5034025804600740128aa7151e2abc01580510de100ae011801d008229b401b8a8f18ce2aba012c04114da0074547802b133a006c48d8043153600fc022806701762afc012805f14fd0096015899d00862a6c0118aaf0a4a015c3518bbf1b4a10f4012804d07e611940a485e9143a10d455d405f861632a41528cab042d015e0118aaf0056267400e8a8f00361cdc1cc804d805626740218a9b007e0074547801b008a019c05d80b707fd01160118aaf00862a6c292801d1ade2a3a021c36b004901060208a630056267400e8a8f003601143798bfd02e6281c02b80250046010c553838b019e15140264043803a2a3c02286f116a205c455a83dd0082298c015899d003a2a3c00d80450de62ff40b98a0700462abc3788b510e6e32843778bbf004a24740f88ab90a42010c249801b007e369403383d1079a101c0648cf2808b01045318023155e00745478c2f157214fc015899d0036009427c854b0a4a2a6c1b5805f154e033c02280670c7a01465a880b2809b019c022c03b027e0d2a020c01d151e00ac4ce801b004a008c55784f90d122a9c020804386d62a6a020c02b133a0d8c0118aaf0056267400e8a8f003613e43448aa7157e137466b86ad083610f4232402b804a008c55780410a4a00aa020c01d151e008c557804100de2a9a020c385004900ae1b98a9a804b01040118aaf004a267400e8a8f00562d44650841b157e13742354041804a267400e8a8f00462abc00d802b16a21cdc55383a113c100ae0158abe806f008c01b8aae80571bc431e801d151e008c55784f90a9614942908a9b157200745478025133a006c0118aaf10fe281c01c8c9300ce01c45534025803a2a3c0118aaf09f2010453180431536149401286af0de21a046178aa715721c0c55f8a0709ba01141a0843d08d1009600e8a8f0082298c0288c57143a00940118aaf09f21be45a88b65063e18bc20d8abb005629fc5c586d914ad00ae028801d151e008c55784f9123608cc52b8abf005614640c18cc3036214fc5938ab90be617ec2b98ab48087048c020c04114ae00745478023155e24740268ab50e4629b40218a9b0122281c4f084f9180a012c293867b0d660d0433b8b51079e0f4c0e9802100f202fc6d98737128e193c2498407024a1b2a048c091154e036418140b789ba2afa048c023155e149c00e8a8f00df19b44f040438082295c0268ab50e4629b4021806f140d010e00e8a8f00462abc27c83c500862a9c372831a80df010452b804d156a1c8c5368023155e007454784f910fe2ae437280470a6d01360118aaf0a4e007454784f90a961bc45a881708083008c5578527003a2a3c632804115360074547802700462abc5a88b650e6e2dfc1cc81b1009a1bbc05b806f156a33940488aa701671c7c4f0409183120dbc5a78a0700860462037c023155e007454784f9004e2d940bb8b7f16a20acc39b800314da149c0308a4d0ad60e942d78aa70812087c2cf80dd0caa03543b0404d80462abc293801d18ce2a3a020c00314da0074547802700462abc030891d00822a9c06e8735009a2f7c03786770c6a073c1098091040d01be25a802709f22d445b2873705662dfc1c78493080e31cc49d8472809b009c35786b516ca19f45bf8caf0c6901060018a6d003a2a3c0138023155e2ebc39a80d701d9008e01186831339008e00e8a8f00460d7402640238046298c01e801d151e01040378a56808302cc51d804114fe33bc06540b397f22a6c0598a570a1e3384553860d078e2ae2059c02314c600f400e8a8f00df3384060404d99c22a9a020c02314c60074547801b123a02cc52b806f008219dc33d8b510d6605240a38a1d147603bc5fc82cb15362aec5ef8503096a0c74614838f0926107436840418046298c01e801d151e006c02686a30d562efc3218067028e02ec0628a3b17f22a6c5ef843d0081013602680b314ae008c531803d003a2a3c00d891b04b618d460e8a3b039e095c07f86b50c8605240338a1d017600bc07782cb1576140c614841b0226090403e80c58166295c0118a63007a0184062811907062e0203ec05500fa04da07fc02314c6307412b8635039e096c51d8bdf087a03fc55a8cb11b0a224c0a040ff896a0074547801b123a13fc592831d080e32f2059c02314c600f400e8a8f00362474283806f016618f431d8b5116ca02dc5df863f056604540bb8235092608bc11880ff154e067c66f8a9b0c6a30745ef81a304b2101c25a838f04d1067e55d850b03620074547863f073202dc0118119185a2ad40b8c71313c104665318ab91b0a339a07fc01d151e008c531803d0d4902ce0118a63007a0074547806f0292287400d8067017602cc060c6a5154d02ce00e8a8f0a0e0e0c0488177046a08b455d8b1d086a3572048c6710d5211e431f406f803a01bc547407189ba02ec200406f86a6013654d8bf91b0d008e026899d004628740a4814314fe2df451d404d803a2a3c0118a1d004a246c6668a5713c2) (ReplayFast.packedGroup 6 0x1d74260801b039e01bc21e84c70c4210741f483ff00fa0d3448883411542084c45e831880fb131c01183db08021884260801b00de0c044888a85068201f445e8b830aaa114454f8a9306a221ba03ec17b0b8235aa01fc48b0d7e11fa00dc0230eba131c260862100de006c20785c312ba129c59b857907d211742018911090e0e5c003800b00fe2c4200dc4c70c42008c037843d05060e642c18b370b8201f405a83cd031e000c235801b07d2280200dc34d070a0dac1bb838312fa27fc4fe8a03007e14b400d8c088507008c26383e908da1b6c36e8b130cba0a0c1ef88e1105e35e441643df8f3635e43cc43db87de21ba1e6c09901361e0a1bdc8bd034a05ec2c081ca868313042bc857f117a2cac5c1431997062a8c22a8451146a2a4c024852906821ac437f831885070544141402380461cea141c4c10c420bdc6518c11102222ac4e5894908962f8c03f84870bfa0a0a03ec4c11abe01f46514301865e145c457418f8c120f6a011c02300de063c091845d07bd063e011806f031e0dec2e1895d0af215fc2608b2b1706077c40f418f898e063c05a83e907fe0e320c7c4c302a2008c207806f19460c044ae84a70af215fc4a48487165601fc0c74301898e188460d8ba30bb6085c1e64023886a008c2488b2100de10e41f4846d0dba2c5c20e83008873008c2488b2108721b7432e877509a604143d1443989222c843d283ed08d910d62488b2100462c8c1638435052a0a2c3c244358d3a1a541f4846c86031ea41b687ae804712440ad86dd0cba134c21a806f01f2131c0d2815119460f1405680ab004607140fe81e917460c043104435858e12440ad86e70d3e0a546af88fd105101f617b81511822204403e824317cd0c06373869f06020a2447a441d966e17042dd83e4881312a45c643db8af62caa1ecc4b1071e0f841ec406f87b601bc204841d0dba19744b48764883b12c4245876488131d4c037c41d00de214214ac20317b501be0378295081210762488d5702b510262488b21058e056c36e865d08ba24bc3c743e5903e353a14ac29507b7117403742958922056c36e865d026212440ad86dd0cba1b9c34f82c71b26357c497884680df01bc24882950eb21d441f284b11ac10a560378bd900de12441ed84b305ba133c373869f052a1cba1edcb0d00de1c9423686e70d3e364c6af874e80df0fa420484b30922133c36e865d0cc2102425984c707b610740378491099e1b7432e8691054e0abc4268583166e10c4573441d883a10262048423961a1e4a20ec491164110561a88a9c8813131c20083e908110ede22883b68813357c14f43df87d201be263840100dd0f6e263846a87a700b438a43cf879e0f461e883511a3d0f4654a835f13250f3e5418a8706b226421e6c7c5184e0f1e0d481c8878b0694615422b8bae0f1411588eb16550f1627284e909ce08ac2d143bd89662c521dbc89310fe325a1cdc617058214fc383429f86e20a7c53a438d818228021c3c07f072d0a765cf829d06e30a64148837087031f1430a41358bce2a7a096c135025a004214ecb9f05390dee26383e906dd0dd6381828686e30a5c422436f8c42228a143c221050d0da612182c086c716cc211434b870a0ddc01a4349936e24644d38ae08643174c2bd431f801e105c692431d856e20445f1419b833631b46ce431b87c21d8a182c4b107c21322181c4e91a71044e006800502250a2e14c88bb126108e62bf857909e1087610e828b04710ae62b3847685670c9c1df409785b6025a130c18b04c10a36259863911c10a0e10b81c884b71f0c465402b80562f0a12cc4dd1521009601287f4812f0b644134025911e1d9c04b8151098a0bdc608881104b60964012827991be1a4c09e42758bba224a12cc4b104b1096e12d888e804b009406ac6dd0cba035212dc767004a1b7432e8b1708fe24844918b1f0f6603e42d4856704b620ec134883684b71d9c01286dd162e2c7c3d984fd0ace1974491847f04b606c413a85930b2a189461f42758ece026c01286db0d760fa425883db071a22244d7888484df197458b8921163e1ecc07c85a90ace09a64ad825f864611a212dc7670ca220620ebc8b31b550356098885a81a303540eb80d0812f1fd43b3888f091e1eac5908879111a025c3d587670966096c104825f091e23b45e0425f8966124408e851f10d6347442e425b896609666ad8818812f1d9c44787ab1082123c04b42578532305a120c2a5050508d614c8acc8467016c09e42318a761f14465822112ad08be29d8c4c83e315040f8421f9656063a109c17b0dad081e2ef8ace83e30d2c5c28059192d05b60ba816c83cb0bc42ec861683bf10542d3416f898604ac0b741dd9656303c30782f5112d06ce3048b90833f0bdc58c418f8982103c17b812b112605bc22c845d10fd06266088455183505d60528c8282e7129c5f94171898a017a0a0c117182104fe1078d1c826f328c43f8456824b23c41eb41238b862cda08cc343068a13940028332822b0a3432b41078b6e041a07fc6c7125d03b632e8922819f117c6de40cb84163642062c1fd13a1030604d80990f0d02fe12f818e816f16a42fb40b394e229dc1a88a728083128c303402b80560102048c4bf025e05aa026c3b913f1009e013804c80e325dc23f406f8c422aa202fc2eb09522daa02bc89305e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d32076c0d3017e006c3ff40d3899202fc1de80ed011a080404d80d281db0ef400d881d08da03b436e43bd877a1da41fdc71b1a750ef600d8744870b1da469d874484bb022c4f141638db616440b141d58f5e34ec3c041638d7608aa05fc163017e132408d84c709820bac3bd81511a0202840b5845d095611542278b891b39074e098882282c7058c24684b3099e1b7458b84c902360754107825d03a634ec08e87fa84bb046c0b183db0bbe0fec28c41d582c607540ecc48d09e907561ed8591091a12cc26786db0d7602fc115809501be0e140724163891a12cc267815d02c5074e08e882a817f02fc28a41d18a060e5a05fc46d0db61aec08d82eb098202fc680816b012a11540cdc893026b164411540bf8aa6046c0ea8609017e0c2c00181d9026a29d205fc1d508da046c0ec80bf0336123452f8a670ef609740e881d30779058e36d8b1317361dea05fc609091a0fec28c80bf14be299c3bd81d103a6354205fc4c1091a02fc37181630a410fee175829b06e633a40edc53f11b5076626383fa83ab11b436e865d0236131c1ed819b0a46075410783fb091a2a8c52f81db03b20ef428341d58a46131c08d83db03360fec0ea452387b611b412ec6db162609720eaca671546075452f452188da146e36e865d0a0d146658688228a2b131c1fd8aa88a2314ac402417d847207240e681a917c605f4278416385c6058a285c52b0e89141e295878089270ba424945038ac60b0227ec4b1038d13d608e882886f3186c1bc44c982361266260861b05d6184c2eb8b9508f62e3c29d817303de309c27385610c021734160823f1a890c5630d820f04720c5446a860089272aa418980db1a01115e0a28ca680a3145402841c7891a35a2024c04908ad06760e380bb033908ae1f0822a88f30fa45ec43b788a60eda18dc3e9063511de1728bdc81230bbc048447380361fca238cb87034a0b9c104893d1169118e163893688af14c4388444d852227d221cc2db05ba1e1a21ac2d91b710e0e2478382885f0a6416e848f05922b32162c2c504690c3e248830e87070b2411a430f8962098208dc11b070612c4187411b87c2046a20ec09d1aa10e0e08d83e110e5023e1b387b3011e021c2b4856d0c550dae16384d3028a359208dc36b02360b741c1441585b60c7618e87ae8237046c3bd4403834e06a41cb43ef973a21821b5c36b10610ebe304892716550dae08d836b0f32354c5cd436b82361234258836b099d0e6e330878c86d71b6c5898b9b0f3907ee3698d3b0ae211c435c411b86d607ec08d431d85920a6461241fb891a12c46b486db0d7607ec373869f063a364c4144383853211b437382c70e590dae258811b061f20e4248830e863b12c4246830f85b6098614c82c71599046e439811b10ea09820fdc4c311f224cc2c881fa84c312c42638621174635a42c8830e823721cc41882f7091a130c0a884b11ad21b7432e851f0a562144406811b0266177c3768221050e06a41cd411b891a12c46b486dd0cba14ac406851f10a21b7c31986590db61a3443182df05220c742c88593112617442ed85d70bd617b411c84f712ba21dc0828c3b125e15bc0a5808f010e0aa408d8260863b12c42468d69061f1b6c35d88e304550816440814a83f7025411541c790620804406419d8b7208143ff418585ca355200dc01b0e7502fe260819b11f2177c29f88db033a02fc2ce8acf000a061205fc1c70b3901b629780be8037006c0368d2703f50c264dd8a41028628b212dc9f7141907ee00d806d03f6350a115c4b11a3107ee0fd801b016a0ba42618151139601b40f78b9f0c26176c2ac822b05d2054412d831085c31444129428d91320c3a125c5e31609071e0d481c682c7131c125811702c507ee00d806d1a020e0a0f7c7c503f502162fe85791a4901b600d806d0412021400d806d04120a3426088f905ce06940f7428d803601b4104808504120b9c5c381a5116a0a845c341ef96f201bc40f407d84120ebc0f7896080db006c146806d016a272c4a4815109860ba41e6831d116a0c32036c01b1a0201b41ee861b165e01f2146c06d098e0ffc00d830907ba0a3405a8151098622ac03f894d07ba186c1b5428d86163404248846d09821b6c5898b0d05c20a342ef88f906e62404567428d84ba0a343b8809b11b90dce2ef8a6a84bb1db46e287be80db01b41a6801b06e602d426182e9120a05ac6af80cd1a8e0c2c21e83e914ea297c22984551526000c12e8b9286e70fa400d806d11720c2c4bc8a75069a10f4148861b08ba0dcc1c48a930b7a2e4c5938bcf14bd0f1e61383c687bf160c59b8d0b03990f6e26088f880db131c200807500da03321e6c2e91abe0e36150830c85c31ef4146876e80db006c263830b061210041f48a75071a02d44a484c3102201b44ca82e108d610bc0a48a14871b131c00d840107d234041c643c7878e16720c2c4e703090e0e0608a0886f7051c4bf42e185d2130c0a8816b05c201fc227436b8fe201c43fb431989ca32ca141c2e7034a3424037855d0b09084e69181cc80fb1f2c146877a80df072428a81c480471054558401b80461d74109801b00de01f448f84c106f63532109c0230eba006c0118189016a0f34504407d8036131c1f488a28037008c3ae807d003601bc2638621083a25741f4834108ba100c488407d8046) (ReplayFast.packedGroup 6 0x1a3432e8b170cb202fc26285051aea186c608830d1022045c144813d0296053407580170fb61fdc3e587b3163e0d9c2ea856d0ad216ac043818b04c902fe1b5820f017e352424681d9023a1dea0ecc48d095e133436d8b1305061e5a05fc36b017e1dea0cdc61b05c5055e02d8157091a0b9c25784cd0dba19740cd415780b604fc06a8201041e0bac1c641318262217a05fc48d017e076209fc157027e08e43ae81c18d26082c49e419780b627ca09fc13f02ae0884246805b10f212bc26686db0dba197436181970e9203f405f875b0e4e1bb40bd8c11034e0c6c097875f021623da0cbc48d095e133436e86c30cba1b6c18a81970dda05ec0d381c101fa21da0e0c2210b860a741294197862a123425784cd0dbe196436e86c30cba1b6c178805b01fa0dc42e1895d0afe15e44f2822909e2070469a8b7519d2065c5f741c18b86088414481c10682094a0e0c95d038607021b8c79b017e20ba0e0c95d127a070218ac22105e2131c18a815111d6110431088a486372c5c32e87b0862b123441880bf0f390a760858109025e05d464b417b8dda069c178822102a223ac0bd81790bba04bc4498375192d04fe0ab829b053a04fc6a2829b091a12bc26686dd0442120c3b4429d82ae016c09f876682af055c246805b062a0b9c25784cd0dba197418d848d095e133436e865d0db62c4c14e8095015219a41cd429d83620a7210ec65d04390c560ab805b01aa0c546ba8200862b08246a4848d095e133436d8b1304120c54141c669012a0a0a06ac4b101aa071a1b5c05b0fe50d0607c896f0f39055e02d87f302ae080218dc6610ea109ce0b984648403123425784cd0dba19740988752833704c442841578402123425784cd0db61aec0cd827310a103f6203892f02ae041407e4273891a12bc270419b85e2083c6518c11061a0254139819a85cf213c1f08b0c84030804173831587c2108a182c6610f250b9e24684af099a02fc36e865d03a5080627e86db0dba2c4c32e820102621e42100c3e109662e6c10042e39752119207ec421055a03f2162c1210baa110a14ec0cb101908ae4a88278840335cc4104135911e2cfc40c40bf85c636ea02dc05b017e04d20bfc2c7092212cc16e84cd159a115c5ad40bf845602fa0bec43505f902fe05f805b003a0a740be87a500b612cc0bf84910b1905fe36d8b13173a21920bec4c702fa1e94248858d0db61b743738b130cba1a7c100880905a235f4330815910e2213407c85c312ba0884129841102fe350214ec01d00b6131c2488621173e0a742c687a4853b007402d86e70d3e0b14373869f0db62c4c00e805b09660a741f742c58f32364c3ca429d858e365200ec0bf003a016c6c78135803612c414e401d80b61e9400e8134853b1d8c6ad8814826b016c18d8134803b02fc106805b0f4a124408e886500b61e9425980bf0a3e007442a41358966124426786db0dba2c4c5ce8865026a308414d82210906221a09acb0d10a9016e02d829d0635016e05f805b09860bcc651816b012a11b436d84550d7604d45c1416381161cfc23681631af50a7602d822b89862b7c05f421d8dba13f208dc7810ae21eba02dc21d0236016c00d83ed0a41087608d805b0e51046e10e805b0036123425983ed099e1b6c35d811b07b6164404c822a843b016c18d848d00b6006c14e84b30e8a08743ae429d89661234267801b0dba2c5c08d8c2107090a3e1768bdc843b0b7416242078146029c00841eb8f3a364c3cb405b83d6016c28d84fc80b707ac02d84b3038e1b9c34f86dd0cba1b6c589852b101a08061b584d083d7016c263848d017e07ac10382010c4208741b884fd0dba1b9c32e869f07360b1c33089670f15089e151828f1501081e263848d09660804310821d040e133210ec20b127a082c1a08b3a840f12cc36d8b13173a1b9c34f88631b9a2122100c4c10416069448f829d1a9a01bc45e41eb817e016c263817d85da082c0d28b9f07b618842cd80cb014e24f41e28b79044e05f208dc6db0dba2c4c32e8b9d0a21016e10e805b02361ebc283865d098205cc36e83050f51046e0f587af0982186c0b9811b040107ae61087ae80b712cc10e80bf041a1234173805b023a133436e865d0a21016e61084b3091a0fec26686dd0cba14ac401801d87b6081c1b9805b03d6004c00e42e7896602fc24683bd099a1b7c31982e70982186c6bf86130b3617442eb8314877b02fc1de848d023a21b21dec23918420ef21fdc4b30a3d0ef6259848d099a1b7432e866110bd0ebe59f8781051b0b3c59f848d1b82047436e880119d6201211cc29b170d087605f821d041a13f436d86dd1626197458b86a10be60d9c3d98d1b1b4e12cc5ce8d1d0a21087610684fd11da1b72100c7a90f2608743cb411b89820bac30985db0bae2e5423d8b8f041e0ebc11c81a9051902fe05f8839017e046c00d87630ca2205208dc0bf107202fc08d82010912123c5ca88868403046c05f81fb04020ef426182e905f2221c5ab80ec877b02fc08d84990f4d08063d2820110fa20d422e8882840312c426686df0cb2131c68082e9098605ac08b8d5f10ca0a440a6849300c220d4441820101b60c2c53a420188ba34da0fdc2e3083902fe1f080be81db263430940d380d603a205fc4c901a603b405f808d108612340fd40bf81da034c05f84c907f6)) (q (ReplayFast.packedGroup 6 0x16ec0cd881f16ea15940ca85ac833712a40d985650bb9065e2bb857d0bb905f624d829282e70aec11281f882c70bc45ba8ce903b6185a0abcb2b03bd041e2038106827f128c30f84de826b101c1b140b1816223a2098c22104a5049668281ca81fb0d1c5a78b3281f70a9414782a281ab084c15d82e081970a640be4087810e06ba025c04b1b11005e00b87ee8153124402d801701522212060c299072102a65a386dd0cba12443308854811f129c2e188c4811b196c3648b2880af080c3b44027833a182a00bc01700ae009c02d808f095e0f2c36e865d139e03e4498848d0cc214ac35b82c7102e200411a838f07c22ea44ae82b11a5e0232047c0d51031009e00b805700b6009c09a848d095e133436e865d139e03ec1f0848d095e133436e865d162e1b6c35d84c505ee14ac25782f9098e188440e861511f616ac1c78591011e0f5a013c057002e123402d8027095e133436d86dd162619745528506804f009c25883e10da610bc3bf408d894e159c2fd813f074d015e02d8017011a1fcc02b848d095e1334373869f0dba1b0c32e86db019603040a882c70eea03f44e788fd01f2049405486930ead049641e88290b8603ae110817b04a5030624684af099a1b7432e81d30dce1a7c36e865d058e1dd433088fd0ea6030442440cb8fe6123425784cd0db62c4c55286e70d3e1b7432e82f907c21e1c211877503d60704394405785b6015a054c2f702a2069446f820b01521a4c64b823303e5030605480ca811b016c00b87f3091a12bc26686db16262a94373869f05f2131c310808d01d6054417b8ba3183614ec09281a503ae0302092c01705f2131c310805b0fe6123425784cd0dba1b9c34f86db16262a9404680eb18362e8c29d81510cba34443e285e103522d2409840eb85f2131c31083e10846247c20a8d930f121a4c3cb408d85f2131c31087f3091a12bc26686db16262a94373869f0dba197468780eb1746164424684af099a1b7458b85f911f6197436d86bb083e134c5dc80fb073a02341eb40eb85f2131c310848d07c20c741828797123e1a4c21c408d8b56023a02bc48d095e0982013c17f0f59005e02d80eb002e02ec3f9802700ae0fb42638ca3012a04941ff89d9011a058a075c057098a016c2638273004e005c246836b07da12bc26586dd0cba3564491881c816b1f142ce853f14d5026e26282f711b1009e246801707da02ec23984af09961b6c013809b098e015c35d83ff098a0bdc0a883ed0176016c2638c111022244c23284a7016a080414f40b59946025405a8c1081a3018c45540b5817611cc25784c505ee0544246838f12ea32e42c884051126121c13b84030581026e0138017098e0fb405d836e80c7069c5a488a6804f015c01384c502e6065a013c05702a2018c1e2821b002e02ec26383ff091a11cc1f684af09961b7c32c86e10ca61b7436186b70cba1b6c26282f7013608240d2868d02a2022c157892512460b3407e8d0d054e02d45c38289113222544508567149e009c1d540b584c6212a04dc48d017611cc1f684af09961b7432e823912460b343eb4063802e015c05d8473016a0ab4257838f091a32e4206840b05520a9c15583ed09961b7432e86db0d1a249449180f901d6018c131882b02f601ee14d8cb680c712341f684af09961b7435b808b07520eb427f865d124a04041c786e10ca61b6c35d86e71ace026c2c9859501a201ec27180630c5903ae24683ed095e132c060c6dd0cba04c205ac48d017611cc1f684af09961b7432e82ae80fb05ec14d8c9a80af005c02b836b00fa1e7202bc0570c36097202bc057091a016c3f983ed095e132c36e8b1703aa01f624683ed095e132c36d8b1312d9015e02b80bb07da131c1ff8911016a280403e80c0816b11c405a40578176123423983ed095e132c36e865d084636ec15382ae802f005c02d805701d6123425784cd0dba1974295880c827f0c5c21d4125891a12bc26686dd0cba14ac24684af099a1b7458b865d0db61b2435d880f0bde1ecc4908367083e0e7407d8cb9081604fc04781250889023e19f833d011d04fe08b843f192e02541ec40eb9016035610e852a80af035400b805b027e03ac0ab84af00b6015c24684cd0dba19742854057898a05441758d751946304440880a100ae002459e8c37010f12740434057994602842c58c111aea13140a8822105361bb468e812f186e127406d824f00ae139c2b1802b086e2d520abc05b01d604d209fc0d5002e016c09f8157098e066a0abc157075e1eba0abc48d095e133436e865d0a560a3440e413f81aa005c09f861b1752065a09fc05b0962071c36e865d027e14ac146881a827f14ac3bf40eb898a0bdc4088c11194605446bd8d45093a33da06ac01700b6035424684af099a1b7432e852b0cc2200200bc13f02ae005c246805b01d61d5408e872702a20bdc2628c11102208064538279115507660de8d9681d7123402d80eb04160a8c43c84af099a1b6c36f88630d1a196431981210f820b7c22681d9040903ae07582f702a2016c10081a5015208ac64b420180b621e424684af099a1b7c31986590db61a3415188630f820b7c466844d03b3098c07c85a90d79062e5b1889281d712343ec811d0ee502fe1188c1a802f005c39d408792ae224a00bc2eb091a016c107836b095e133436d86dd0dbe) (q (ReplayFast.packedGroup 6 0x1ecc58f80f90ace16a413487c680fb12bc262805f05d20544263849107961b6c36e86df0d921b0c32c8633015202dc415822100fa23ac2e280b504e902de25282c5119a113420280f90b52026c24340a9907e097449588cd0b5201f441540978e96131c01284af1086123c5a38c611ab61b7413787fc80ef006c3a583e908da1b7432e8af50ffd015e00e80511061009e11a832710a60e2a00ec01d0152007405f80771946304408b84c500be025c10780b705ee0c3414480a1098e217c42d8057079624fc25280ef0dba03e40d9812f162e19d4195802712c610ea05bc20f0799025e05f84c500be01dc00e8097016d03be2528c11098a0bdc0f988c701960e4c0c584ed12c902de24884c710be216c5a380570dba04541fa8468812f007403b80bf098a017c60881171946028417b8d5f11a2124442f8849100212c414884cd127e025c36e80f9094a103c1958b17016e10ea065c4c505ee129404d88c680ef01dc00e80bf08e6005c19c83cb0dba2c5c32e885f002e006c26389210f662c7c07c85670b5209a404b4077803a1d4c00e8076817f0074028885080af015c42f40778ca2200201ac1f1194a224a00ec2f700a2007401a8029017e083c68e830d18220bdc2628811027a03d45b882890012083c08b8151098e005c4f984a5090e026c03b8c45076603a40308491029a12c432c86df099902fe01a8029098e02fc3108017010f2cdc2e184648053328c05084c505ee054402d818901de234402f820f02f2226c0e285810576063c4498d110052253408583b30852094a014c4c70b8e094c01480e9007f0fd423540359946028460884c505ee054401a8017007e017c0318221053611dc68e812f031a093c0b181af042630e42738b7716a9018e65180a105ee13144088c110012021c0cf88c312a500fe01a80171946028460884c505ee054403180cb007e25740e08b488197005c6088ca3098e18845d181a7043a04a411a870080c700d400b8ca30142304426282f702a2032c254803f044206cc094818d121100fe254881102a2002446388c1167900d665180a105ee13140a8805b11a2056c01f84a5129a103c085832b031a10ec121823f006a010c186403f80b6131402f82f7046212c43f8803f00c5056e118805b098e05bc0ad8621034d05be248816e81df131c02d80ef04ad069e26282f702a22e8c60d81ef045d05be40684b1099a1b7432e8d7d10ed032e065887a822b129432e8b1712422c7c3d980f90b52159c1e0809b8902026a068c12b192e03dc0ba40cb82de21da031c06310da222c14880ca804f0ae43d9401d804e131417b8151003a006c068409b894a097c21d401d898a0bdc0a8894f1946304404d88ab08ee01fc453801d129a087c08a82f702a2026c23b8c11042a069c1858895036a087422a8892843f0bdc13f42158e8620d43a341a789221d143ab876903460b4c16f85ef0962133436d868f0db904563288063903a20d440b4027898a0bdc0a884c719463044408809b1156272c031807f004e08545a48233027902fe17b8151017e2e8a031c01b00c5032e1688d7d1902197408b86dd02d612b4245405180a2069c41140c586560ca410f409782de215a02bc85b18c2215a028c057034e005c163811504c2098c36e86e70cba1a7c26980f900a2032c2c1809702f6073406286ea819712a42628151019606cc5a48c11118204a4484405185ee05442e1895d166e15dc06582211692094c0d7800700a1098617c84c70c42098413186dd0cba2c5c269825d06da20f2130cba3183614ec2628151094a1f14613855f0ba610941e1425d820a20fa08ac11502b620f412e865d1261045611882f709860be40a884c70c422e8c0f78115106a20f208ac83f10560b643334097812e0f2c36e86e70cba1a7c13084d2812f209c04b81151075098e2488dc284c304146c9882484bb12440ecc6dd1b85056e26282f702a22574161894d03b211742bb839502160edc595815a84af18840c441d98952095a0d3c2db061d03be59b85c301de170449684c505ee08c40c782a3034e224a077c58307be304410980ef077d069e2c18b3702a21bac0ec817914160f1c0d3853d02b5095e2e1895d081e099c5ac41ef929a0e4c0f7423587ea0acc0ba423185ee24cc1ed85df02660dd20b7c4b1007d056e0b7812b08b2105c0ba405780ae208c0ad80570e95056e11882f9004e0fa412b405780ae056c3a9405780ae054417b84c50136304465188ab0dda01fc4538233889e12a402d423180360544118405780ae0b6c1198473095e0e0a119c5b900ae0b2416d82ff0d3a1a542588dbe80af124416d82c70962015c5cb423185ee1314068c0d11821056e24882c7052a1a7434a815a845700a406f408782a209ac04382c084530b7417d421d984e13945a0421b958e2ec2109c0db1945015602a8b73030d082600380050ff1081600387b6840701ac034801083b31bac0ec836881df03bc2fa4201858e053a0fccd05005507ce004810c824b27e409241eb8806121a0f2c2db0cad062e2ce818a83bf28a451285e3144d076e3048c15103d075652a8bb114a1074e25485c302160cac64441c78952181c20485c10b3631ba0cdc2f50b82066a0e0c577035d06ce68881e4833b06742bb857d07ca2cac2dd81de833b12a4303872b081217042cd8d4e8337) (ReplayFast.packedGroup 6 0x348400c808313f5006652e898f14ee0d7c538836114ea348400e80190ced0076293803d1216064432281cf14f614f463d83430b3a001426084e700390066485864716ca02245248019010e2dfc53c81b1077201346cc851319ca162421580050ab60af2044c59716ce274c0d88399017a0054660408797d6274a041cb4f09ca32443118bb480b30164652407180221fd2037c303083100460088da30fa901a6646834500c7016406f405d9b5e106202bc4b5067500fe24a81348077125c495402582a60c7a00ec3771ba1006e2db888a802f022c044877c802300ec116801d002e004400d84c7004a1a4c11c891f010e1882008c2f511be082c008893d07890096116801d098e00fc02b862100760bd446f8017004a247c1e2801108e6006c09d8a3d023e089a008c1a50416020c02f81c900de018c0084057807608b4238801c807f00ec116801d002e131c09180b48077005c01d822d003a00fc106802500ad00fe01f8025045a007469580578ef605fc3f1403f80760094116801d098e00fc02b82ed044233b4310895d0b860b0c0ce8577032e076c2168b8309e211f40ca828717ea060c1298bef00ba151c034855280af00fc116801d0076009426380570c42067409d80f708d2020c1fa8071014e074c00840718106080c1fa80e080af00fc116801d0076020c01284c7041a015c09d80f700e211a2041c1ab0146020a038c3f500d7080c074406987ea2e82031c0a702e5015e01f840f094a00ec116801d098e0674310820d17c2015c22e85c50652154c5ac810b0212091428e856701c633f41ca83b30022029c072405780c601c421680b6807f131c23284c708d600ec01f8057064a01a428483be80d3015c012803b045a00740ce84c70c4208345f08d1d00c600fc27384e9051212440348d9d0136025403580610fe21dec6a882a7029d01ae2288bc880d300ec116801d033a131c310820d007e0bd4074806b00d2358c05480a3093a2cf2054c4c70c420834072403f898e00fa02bc22d003a131c0ce862100c600ec1068d1d17c2124401280711b3a166440f822502ae091c3bd84b3099a1b7418d80568137039c47f81f680e30bd430485d70151018e2cd85db1b3900ee031807101360c8c5488ba9073202fc01d8219045a007417a80251aaa032a01dc22d003a0bd401d408f947a01f6090811f0f2d00ee116801d1a5629bc5d487f3083600940e7876b0186032c01d8d710ed6026c1a68cbb04e231044cf8a65000614bc01e8cc70fc6031c448403b845a00746958a6f01360d340128a81015a28245e28915127204e44cf89e3147a00ec064889080c7018c10c84c700c61884038895d0aee159c16185c3045a007417a802501c601f40cb8b49085a076c0d584f1032a0a1c59a81f680fb131c031862100e20b0c06287f312ba12bc116801d05ea0094151808f02e6025403e846d0db62c4c33484910ed603043b94063818a1fcc2578071004a34cc068830b0156088459780631781034601280c51a3a01c469980cb81561fca062c07108ba01d4263840108f230f44ca40c397ea35c205fc45d013502de40f8d9c80e308b400e84c700e202d60ce8464815712bc59784cd0db62c4c055877b023e12cc04c815e815b01f43998aa901862502055c731173a1c82054ccb503e9026e263840108f22aa204bc4350cad01f61f4873a80b705141bd4025845a00740128ca300b610f417981511746306c0f6859b03ad009600b84c7004a1314310805b087a0544116801d194601f415180fb035a07b40e3857d18dd01f660880ad01560bcc0a88279012e002409e841300f9025e25482210336231203ec8c304a10096608805b087a08b400e82f302a2009465180ab015a078459e847700110096116801d194602b40b380ab00b610f41798151098e0c3468e828916e209ac004813d179a009403e80cb078a2cf42d482470b0e07b40da83070f761744384407d894a170c04d8b2c804b009402d4077898a24d2031c4830e7a197457a84830f75016e116801d1aea0dac3f98473045a0074031805b00ee01c422e84790156117403e813700ea154c1a487e880fb103c0a884a519fa0e4c062407180e20fa43b488350ec9016e02d8077045a0074263840100fa3042038c46d0dba197403887f115ea11fc3dd407d81560bcc0a8812b08aa224c0f681e905820c3411e823b069501c639e80710e7101de680805a80c705c402d405f841606946cd403580ba00d202dc22d003a1fcc263805b0c42130c17980ec80b708b400e819d00b5009621e89f2803b009400e40578966124426686dd0cba04744348d7d100d007600e877a80a303a433980e4804b009424881fa804b208c00e80250f0e014400b84c7108612a430d8b9505c501462478dc1023a1b7467588288053066413e4025803a20c40bf8786803b007402880251046005c41882e902a21314608811700ae083c0148d1d061a0a2426382630db61b7c36486590c66052c08284b10f7e1f1c05b87c880af1ffc24880570cba076202bc17105a2124465182e902a235f40ac883d01f2129402b806304422d2468e818d1872084c1e04057894a328c05084c505d205444a680d1072606341958b590b0e08fc1df82130619009600e882300ae007400b84c5098e017c03b8025012e01f42478b470dba197458b8c611242)))) (q (q (ReplayFast.packedGroup 6 0x1524010835b09f2015400c899b0fd211841c586e314c200f46c1809f0732032452a405586b61fa42a483dd1a96003c1078461019e00e601c8ca3041607f4024c45f008b0a64065403981ae0e2c29e845f18c500de1df87ee804300041ee8d4b001e082c54588cf1a22008423085c7151a00e44c880d713aa01144fe84f7001e083c0fe81b1017600dc52581c3077e034201cc3dd004211842a48d4b001e082c10781fd00c20e2c067853d08be318c65184390189008600787e906c20d544c88c7d1505000625e800f041600044868a8b150a233c06e83f917621fa41e784dd190e111c26c85d303b90006007820b0092233c01c8d4b00420d34000860d153d008610588cf00422ec454f402180020d7c1a8899518fa2a4a000c20b119e06c405d89d90042011439b86a70d5619243218093000201e450080d700ce2652022c39918ee00aa01cc04907ee0fe4109820b119e344406e8bb10176036c01c87e906be0f4444e8c870a7a15d42af84f080732ec44cb89db140600e402a83d080732ec44cb8039036201141d28aab0386027c0ea4055990e31ec648845b12be03aa024c20b01762a8c06e80db07ee0fe4109899b13be2814024835f0aa62ab2024c039036201141d28ab30386027c52a4045906602743cf403386ba049a00ec3a113bd006606e8aa30176035c4ef8a0500420e8403c80930c921a9c38f8aad178e0f2454c400f841e015400e846106fe003c08882a500f9003e00e837f08c201540198019041e01146a5800f176a0a64067400f8416003a022c01d06fe1184019801904160114007c5f512be003c3fc4045841e007415184610066082c02285171a9612f40d985c6808b007410782a306fe01544738131037a03ea00ec0550066083c02280d7005a2ffc66c809b093e116c219801d05460a9409881c3037a2d9c1e0848501f50076219802d00e6014c5ff801d1a6a2eec53a8a73079227ea00ec553005a01cc029868b0f9a0ad453a8a7714e6297400e8a3306aa0124335409b808a00b40398bff0416083c67f863112be233c23383db0546095404d404580aa00cc00c820b041e011467f80a3094203841028335163634b44678c750172257c23383db05462ed412a87cc808b0154107849f086610c4212804516ce02b41518131054902b65b6807d8f9a2ed2022c425086600cc22d849f00aa0064105820f0652038402288e709ae121c19083950f6a01f41518bb501230a643f1407d85e21774143824080ab00cc00c820b18e2024403e84db015a116c02a40ad8146038410281871a5a31d2048cc7100660064105845f00ab0154070407d98e200cc00c820b012201f4051c2090661024622d8044806713541fc83f70c9a136406e8019041e00cc180809a806733d45b384250066144c077825504a6088415140338146072a00cc4bf0032036c1fb83f90e1e05a45b382b711e60bbc092871508b6002200cc0ad003200cc25f8151041e030415182a501220bbc110803111d6094c1cb85171a9603dc4658437164d02b6651820f01ae030400c8033041602ec6a58c1102ca02b4230849f086210942a9813716da0422056cc1102ca0bdc25f80a5065e153c08583650f9a1f4c08040a5897e054427484e717aa0e5c678889e803300cc25f80f901c2028400c858106520c9419688f311a2119a00cc4bf01f20384050820f003202b41514019982205946a584bf01f2250c1be80330416083c0528d110c12042c3e685c90032077a085c24d04aa10c45fd40198f9a1f4c230810300321f3a052cc1105ee128425f80f901c202944a1837d0066083c05d88930af6063c5c285dd16e2231c1da86eb02131f3408081030fa9040651289811446340c5104033897e05440de80330d1603e407080a1014a0bdc59e40fb85462d2415240ad81220cac05640f981ae31c40b440f785e22d2a04dc111013503be15280ef0f9a118422f8111066e2fd45da40ef854a33d419783330f9a2ed422d8bf4816f02dc1a48919134903b651c899902862862075ca370286285a068c7dd05161fb2067c7df106a21ea065c2c701961db40f28776819708a43f940c9838607e2063cad315ae0e844f5403f807e2222020c517008103163fb88bf0fe102f64cb8a9f06ba2a1a03ec3f712860384102807c816f0d2405b835d069e26c205bc9a906ae2b8a05aca59190e3632051c2bf03d501f62508dad08ea11f46984057897e04fc05e80cf07f9012e25e82b7034a06a41c08d12807f028c038804b0f5202d4498810500fa197c17886c50c3200fc3d7404b887a02ec60380c5107a0a6416382db016e30444458117096a1a64231893f16620bf43ea85a90b6203e408086970d361a343648659029a031c43385d504ca1c3402b804b0889031e07580ad189503160a080b48187128c30140c18142328a05fc46f102636d205ec2e90b4212fc61980db027d02de6a583f908cd02d61638db6815b0bbc38784bf02d6357c1fb802708cd02ae0a881e1120e2322054cbb51312052450840a782361e92051c2c70e81004600883f081370a943e687d3142502564cf8143143d02262348045897a011426f4035834a296c59d4027814200d417b8129025e080c0134087896e047c1dd81930bca0582041c2c718d224c2026c2f51a2500765098237086229f200ccd2116be263c53b835f14e2) (q (ReplayFast.packedGroup 6 0x5b6000811b00b601a4091814102a604a4070813b01121fbc0abc139153a02cc54840fd82a6050407e412989d613941978333084a03f60038005072e2722063c1a11939022608d8552810b04dc02d8088801f018418480ab001d019603280e1010a061409d85530cca03e2042c065192203840638075152626540618553153d019e177812902d9019604280c700ce038451a806507a6154c07c406580ca26545428cf502862852052c001014a2d32042c55300ce03840c280f880cf038407e80e1010a0d0c0338318810b031c070805b13f20214029855301e1021602d89f9088e031c0ab80e116c20d1c18c8ce5122203c44a5808480bb1204624805c830b04bc38a401180221b044ac40cb81961cea0aac04102aa2ce20c1c0010399042e06b810a81fb000409d80fc80e32d4c0384045808a01c205fc0bf00e101360268070827f04fc038417f84b201c20bccdb500e105ce4a1807082e336b4038416f98b601c20b4c6f700e1059e69f807082c731440384161889201c20afcbe500e1056e237807082b312ec038415789ae01c20a9c4d500e1053624f8070829712fc038414989be01c20a2c4db00e1050626c8070827733940108318807b00f403841399556276c1d28a86826f118403841358a7a04c61a380638002014c031412f800200b407440c7818e1cea093c2f7013d015e1ea8a8b01662ab2017c001005d00e601c8056824b35d43e5412387ee01c2090c0e115e5047603884dd1615046e1fc8070822b2a2455580b3152d034600080e8818f03443f740b797ea2eda041c5ff00e101964ca80b71525000600081150fe50006032807108b6031c00081fd01061f8a08bc987017a260a041c7f10ef60b74041406585320a2408a800100ca2eec3e687e105da08842ef81e707b5045608a80c70ef504560fe811505320b1c114411580021f8a087caff019226f2086c0c501aa26e2085cc87174a185a05ac0b500e100e601c8486818f00046ba80648127030c4ca408d818e024c046410989ce0ca41cb40f181e22652081c103020a2162057c1e9015d04065488ab1018a2aa207cc0f902022a1c0568a948203031405e8a8281f7234c38b40f995262a140598a9e81ef29cc53a80c1131d03c654f80d5150903be0778991132e02cc4c940ef81de2a1c05b8a9481df030c06a8a8281d70fcc03840e788be01c2070c4dd00e103760028334809332346d880e6800300040758070800301243f780e103fa00040d185711a761c6433f80dc800301c430e8071000236d41758d3d0ba2127c40b85b30e120a2418840eb8d9e1fda071c1850fa9038610687ca81bb0b440dd40db89de30da06bc4bd00e100461a6801081ab0d7c3f440d187d61fa2065c3e70fd103261ae87e8818b0d6c3f440c386b21fa2060c3570fd102f61aa87e8816f0d4c3f440b386a21fa2056c34f0fd102ae1b087e880530a6c014402786b6009a054c0c300e1027e30c8070810b160c042407f97ea0432032c2110002085a02bc1d1090d012e03287e880831284038402180e2019c1fc80210082317c27284ed191a014c000893d07ee00cc26e8cf908b6180c20185cd1b3601ca020c07100ce0fdc01083f900820fe434184dd004501060168040805f081c0fb40218042012c038806707ee00cc00084dd09aa181430185670af2038c03f8487084e2eb45ea841901e2015a010c04b00e2019c1fb8033000212ec26e845b0c0a180c2b3857901c6009403f802100ae0b2c087802f038a0adc0db402f800200bc04f822a80ff0e5c03f80de809701c403384dd009600cc30280010ace038c1bc80fa814b01fc07240a39aba0d1a04fc00116d2081204ec79d023e21e201fc03f10ed026e3ce8879054e2b42049c3a311dd010638a80410665008e3f480231521023606389e7073e27a200ec38b00390206046892e80930124038407d8d9e01c203cc61d00e1019e6a5807080b7116c0384057976a016c0544055815607843768008809312841fb8c50808b12fc0a884a318b636f469f861f09be00841d980568087033439d403d85ea1b32014c22105ca00a200dc01b0fa900e604082c0803716d400d4033894601c2015c7ef0f7215c43fb402787421c7c3608010804313642274019839a03540e2400f948a26fc0a18a30800301c4007855308c200046a58019041e082c0fe8026801f0064107820b03fa003c23080490fc5003e01080011a96083c00787e90fc600cc3f78299005606fc18c8c5f03c603ec05940338002083c00783bf177a06fc07d829914ea29dc1ad8a708043083c105800f0002352c00c81fd00421184013c45f008a033a010c7e9017a0f3c52c877b0006283c3f187f70bc6179c2314001801e00042c880dd07f2154c3f483cf09ba29646c640198426082c00780010b22010c6088893170a00642a9801d816e1fa200ccc111126328c05082f7097e118400c854f08be22c401380a48033010c6088893170a0e2a000c00f0416000400c801d069a0084545821b150d00861a6835d069e008446780331762265a019cbb118fa2a52010caad13362f1c54c401d8002003c010801d15150086107820b07ba352c3f48461019e003c467860d0071007600087e9003202ec556801d0712266a00ec01d036200cc52a81c30a1e2acc60f84ff1b06298200cc00107ba003c10581b10176) (ReplayFast.packedGroup 6 0x4dc048800e800f039c0094001801a05cc03c87e3001a05cc03c8013000200ac0738137007e2eec04b40018026001c00080d2801b00340038001028a002c074400d8026006c0068019000e004c00d800d014a36ba00dc01b1b5e006c111814b02a2120417b80388037001c0098001194602840354019800e004c0738137014a0064010815100ba34a200cc007014a004c0738137029605440378486802b018400840138aa6004400380191822004c00d805318f221fc039803d0409004e0038014801f00fc03182010139002e0038aa900160dfc1c489e315622a4405d8026801700140058013001e02b418b80070aa60122007c013000a002c2a9800f0049004e0038aa88017114c01b40058016001c002855302010016002800b001f00dc0ac805b02e20a02005c075000b0014005800f0aa62ac2007c005133e03540bf400b8016025451e4005800a1524009800f00ca26ec06289ad0a92004c019846708a2271c1a38c0d0061019606a80ab15d6296458385e304f62c12019c05b0685003e00285490026150401980d501562bac4b58b07001e092a019c549002615044dd88ad138e03144d6800f0063178c4e2400f89ca13b421885c708ce0cbc0198071076a33e2002c0050aa626fa002c0050aa62c02002c553019200c40028cf5001d00160648031002628f405a89710026056402d8451088e33fc587826713de2b145af8005159614040dc806c805b00b44a2403b81fe00ea011c02301f100de01b84668057052c0154063807e35b464081050135017e09387a880af0104028c0d7029100de0038084805f00bc01b404d8fde0f8c39d404995f22bf40628ae4805f00bc06080ab1529010e16a814e806f2a4c0498a9e806326b40558aee80171f94005402b85de019c0b540198032035c01b802b18e2007c023844b02660f6c018812d02aa0cc2018c73b12f202bc0664019805631c402384530026011c2258159006e00ac638801f00320cc40aa812b00622cd44bc4031806e1cea00cc04708a600dc0158c71003e2fdc00c82a30616010a00cc03102b2012439d87d300960062024c151006233fc5d582551b2e0cb40248bbb01ed012609f82e9116d011e00f8466806f00ac63880d08057324407c401f8056007c39d402b826e154c09b801f00ea012c015899100b603bc4cb80c501e2038405a403581c2267a015c01f026e30f400f81370aa601d44cb802b003e04dc07080750e76016c09b8995017a25e46d88992805700ac042402f932e02f44c9402b826e007c03a81530056373c61e88ac8057007c09b83fc802700bc009802b018226fa017cb0115f2030c4dd402b817a004a012cae5017a2bba00fc007026e007c2a98015802a04bc07c401f800e04dc000805b0091006e003800101c90056003800100a100363ea8297026e039c008801502ce006c2c7837f001a007c15082e5000201e4189401f800e2b5456c839f006d005615287cd12e600fa006c00d0023001c068400d800e02ec1bf800d02ce008415287cd03022b5c5698ac1011a0042006c13707120dfc2c7801b000e02ec5818b0915e2009c4f84005801a001400a89b3137202f44de4015802a02ac0608afa802b2bfc0618af6801705040a98cf508660ec40058486801b038455b400b80622f4a002c0050aa6002c07089c301aa0472005c553000a043408740058016007c012800516be2b246488a5914862ad4023867716ca003402d814319fe28bc4f68ac30c46005427984e502ee0d1c1168112801b3244521800d0866050c5174005804a16fc5b0800500b61432012c00b0aa62bb200fc00b135630c44de400b801626ac012805b19fe268427d84531316114455a897b16be007c4d180470cee2d940bb822d0bc6270460680a2804b0034218802b1381002e0558025005e046448b800b001a10cc5158143192228fa017c0ab122e114c017800b154100be67a80ec8057296464f400d868a0d0c27280dc801705040a983b10016121c2238345068600345a24025815604845744019822e2612009cafd015626d2005c14d02a62f2a003c1230236002c00380010282054c07081290026233c2ce832f084a247c2e940138002048c08d800b16ce022407080130c9a020c0e680bb039e00ac53489dd14a6189c555400b8236154c00380130236048c3f780e10016055a009c007024604ec61380130b16046c032804d00662e42009c123000e04ec6138001004200d2005c11b0269001e017812302362d9c00080130032001c3dc81b500ca162c13680a8800f000401680df000e002c05c80310246046c5b3805f03061f54032826d0b95006601780130062000408d812316ce05843f787e3024a0b6c0ff817d0f721f5401080188027000401780250016004c091811b16ce0ccc198871509ce05340e681b500ae1e040a58d750ffe018c1c38b7b02e9018e063861080af0004091811b005e2d9c38a81cd036a0cc40b0880d058e1d0402d88188017046c09180050662053400583330212054c0708425123e121a017c0250112046c017802381c2008a017c11b0261009609187ef02360004275814102a60384094816d00ae2d7c0348063088e009400980fd090e00bc1c3825b0f422a4202bc141024604ec000811b02a604a404487ef0272046c077811501b2015c4eb83a51505015e059805713f9))) (q (ReplayFast.packedGroup 4 0xa405f40178022011c09b80131252257c5f7807d000e000400b80a70b1627344bd814713d50046003801300220924494877a8023039c00d855300222b6a00dc01302d2039c02d82890033002c3fb80430fe1000600081370031000600080130032016c015807900090066009807d000e00043d480070002005641a87ae8003004c0b7804500f205e422a8001001a038c00c4001826e154c000804f00462e64142889280270054009801f019d0056009801f0fe224c4331871d06da1fda009c0070026049c3ce4013803e004c33382d7013d004e02f8007805a004c00a8007026e21da003c013000e00c200ac01509720a6407d4013802600940058033002600540ae8025003600da016c0790025009e020802c802700ec01380eb0fde004c4f1402780ae009c3f7801313b100ee005801502ba267c00d8a088073154c0858022806f0384500403381c22652018c0e70fe500b6075805080030004016402b800202da013c0010099009600080ca8043035c01c400b8096002a00dc0010161005e00b800a8033000448140158132002a009c08b0015004622a8004801f0bcc02a400d801a08b416781030b1e04442db8a1a801b0b3c445400b80021cea003c4b7023e041424b8087054e00ec64085e50101000600380150002004c008800b00f2) (q (ReplayFast.packedGroup 3 0x4c00380770002002c0018db10aa600d401740038026001c0b7845500b601142a98003001a179c00c400d801600044cb4007800e1dea002c01f000a00440098045001a1f52002c0130022357c0b78077008a0544002829b00f6088468e8477001e05ec06d88d68023001c3d48011000e0414002800112fe002c073876f020e1de2008c0111b02004a008c007002a1ea2002c01300f2004c0088111000a05bc174813700b6059401c40058022044409b8011002e01fc00240178022016c08840118022011c09b8011002e1fcc009829b12be2dc40b7808e802f00440238027002624a40088047026e257c5f78017170e) (ReplayFast.packedGroup 2 0x24000800301ce004c00382e9000a002c0a28179116214d2004c013000e05bc00282e9121e000c073813d01e603d40a8814101d60082000c013000e000c07380770002002400e805902b50026009800702de001400180e70012002c0af88b102f1002e0b180128007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21348 : (runProg 6 (evenMask 217) (s21348,get4 s21348 0) p21348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h20 h56 h60 h64 h70 h76 h80 h84 h94 h103 h108 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4297 u20 20) u56 56) u84 84) u120 120)
  have u81 := (R (R (R (R Z4298 u20 20) u56 56) u84 84) u120 120)
  have u33 := (R (R (R (R Z4299 u20 20) u56 56) u84 84) u120 120)
  have u97 := (R (R (R (R Z4300 u20 20) u56 56) u84 84) u120 120)
  have u39 := (R (R (R (R (R Z5393 u20 20) u56 56) u84 84) u103 103) u120 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s21348 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5439 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1204,(R (R Z7074 u16 16) u80 80),Z1204,Z1204⟩,(R (R Z2081 u103 103) u120 120),(R (R Z3206 u94 94) u125 125)⟩,⟨⟨(R u65 Z239 65),(R (R Z5784 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1409,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1409,Z1409⟩,(R u109 Z2322 109),Z3540⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z6278,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z7807 u64 64),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u49 Z2529 49),Z3830⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6753,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,Z1860,Z2779,(R (R Z5218 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5515,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),Z7204,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2158 u44 44),(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z328,Z5990,Z328,Z328⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z7463 u16 16) u80 80),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,(R u109 Z2357 109),Z3620⟩,⟨⟨(R u12 Z522 12),Z6350,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1737 u33 33),(R u49 Z2576 49),(R (R Z4768 u20 20) u84 84)⟩,⟨⟨(R Z988 u81 81),Z6801,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1937,(R u113 Z2921 113),(R (R Z5273 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5573 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1341,(R Z7376 u64 64),Z1341,Z1341⟩,Z2209,Z3357⟩,⟨⟨Z357,(R Z6066 u70 70),Z357,Z357⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),Z7517,(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,(R u127 (R u109 Z2420 109) 127),Z3691⟩,⟨⟨Z564,Z6458,Z564,Z564⟩,(R Z1789 u33 33),(R u113 Z2615 113),Z4804⟩,⟨⟨Z1128,Z6875,Z1128,Z1128⟩,(R Z1974 u70 70),Z2990,(R (R Z5329 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,Z5654,Z141,Z141⟩,⟨Z1382,(R (R Z7419 u16 16) u80 80),Z1382,Z1382⟩,(R u108 Z2279 108),Z3456⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z6146,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u29 Z1565 29),Z7733,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2490 49),Z3761⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z6590,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,Z1837,(R u113 Z2720 113),(R (R Z4864 u56 56) u120 120)⟩,⟨⟨Z1177,(R (R (R Z6944 u16 16) u70 70) u80 80),Z1177,Z1177⟩,(R u39 Z2032 39),(R Z3049 u124 124),(R (R Z5367 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5455,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1229,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1229,Z1229⟩,(R u45 Z2089 45),(R u127 Z3242 127)⟩,⟨⟨(R u14 Z261 14),(R (R Z5839 u56 56) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1413,(R (R Z7448 u16 16) u80 80),Z1413,Z1413⟩,Z2329,Z3550⟩,⟨⟨Z495,(R (R Z6302 u16 16) u80 80),Z495,Z495⟩,⟨Z1641,Z7834,Z1641,Z1641⟩,(R u113 Z2549 113),Z3860⟩,⟨⟨Z936,(R (R Z6764 u16 16) u80 80),Z936,Z936⟩,(R u108 Z1864 108),(R Z2783 u120 120),Z5233⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5528 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1293 93),Z7246,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2170,Z3320⟩,⟨⟨Z334,Z6014,Z334,Z334⟩,⟨(R u29 Z1469 29),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2363 109),Z3639⟩,⟨⟨Z550,Z6386,Z550,Z550⟩,Z1755,(R u49 Z2587 49),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨(R u93 Z1077 93),Z6842,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1946,Z2946,(R (R Z5294 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5594 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1349,(R (R Z7400 u16 16) u80 80),Z1349,Z1349⟩,(R u108 Z2218 108),Z3375⟩,⟨⟨Z365,(R Z6090 u70 70),Z365,Z365⟩,⟨(R u29 Z1504 29),Z7618,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R Z2456 u44 44) u64 64),Z3716⟩,⟨⟨(R u12 Z579 12),Z6498,(R u12 Z579 12),(R u12 Z579 12)⟩,(R Z1815 u97 97),Z2628,Z4815⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R (R (R Z6886 u16 16) u70 70) u80 80),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,(R u39 Z1984 39),(R Z2994 u124 124),(R (R Z5334 u20 20) u84 84)⟩⟩,⟨⟨⟨Z174,Z5691,Z174,Z174⟩,⟨Z1388,(R (R Z7429 u16 16) u80 80),Z1388,Z1388⟩,(R (R u108 (R Z2293 u76 76) 108) u124 124),Z3467⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z6178,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u93 Z1582 93),Z7743,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2508 113),Z3765⟩,⟨⟨(R Z772 u80 80),Z6614,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1848,Z2742,(R (R Z4899 u56 56) u120 120)⟩,⟨⟨Z1184,(R Z6984 u70 70),Z1184,Z1184⟩,(R u39 Z2039 39),(R u60 Z3067 60),(R (R (R (R Z5378 u20 20) u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5464,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z7173 u16 16) u80 80),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,(R u109 Z2115 109),(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u14 Z267 14),Z5903,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,(R u45 (R u14 Z2333 14) 45),Z3594⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z6318 u16 16) u80 80),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z7852 u64 64),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u113 Z2553 113),Z3868⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z6783 u16 16) u80 80),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R u45 (R u39 Z1886 39) 45),Z2787,Z5241⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5538 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1318,(R Z7282 u64 64),Z1318,Z1318⟩,(R u108 Z2176 108),Z3331⟩,⟨⟨(R Z348 u103 103),(R Z6034 u70 70),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1476 29),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3645⟩,⟨⟨Z556,Z6410,Z556,Z556⟩,(R Z1760 u97 97),(R u49 Z2591 49),(R (R Z4787 u20 20) u84 84)⟩,⟨⟨Z1095,Z6850,Z1095,Z1095⟩,Z1951,(R u60 Z2957 60),(R (R Z5313 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5604 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1356 u94 94),(R (R Z7405 u16 16) u80 80),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u108 Z2223 108),Z3393⟩,⟨⟨(R Z375 u16 16),Z6106,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z7689,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3737⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6546,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1821,(R (R Z2677 u84 84) u120 120),Z4827⟩,⟨⟨Z1153,(R (R (R Z6934 u16 16) u70 70) u80 80),Z1153,Z1153⟩,(R u39 Z1994 39),Z2999,(R (R Z5343 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5718,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1394,(R (R Z7434 u16 16) u80 80),Z1394,Z1394⟩,(R u45 Z2303 45),Z3495⟩,⟨⟨(R u65 Z441 65),Z6210,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7760,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3794⟩,⟨⟨Z883,(R Z6670 u64 64),Z883,Z883⟩,(R u108 Z1852 108),Z2754,(R (R Z5196 u20 20) u84 84)⟩,⟨⟨Z1193,(R Z7028 u70 70),Z1193,Z1193⟩,(R Z2056 u56 56),(R u45 (R u29 Z3124 29) 45),(R (R (R (R Z5399 u20 20) u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5495 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z7197 u16 16) u80 80),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,(R Z2133 u97 97),(R u127 Z3293 127)⟩,⟨⟨(R u39 Z309 39),Z5958,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z7457 u16 16) u80 80),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,(R u45 Z2337 45),Z3615⟩,⟨⟨(R u12 Z513 12),(R (R Z6334 u16 16) u80 80),(R u12 Z513 12),(R u12 Z513 12)⟩,Z1723,(R u113 Z2557 113),Z3877⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z6788 u16 16) u80 80),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z1924,(R u127 Z2828 127),Z5259⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5555 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1330,(R (R Z7302 u16 16) u80 80),Z1330,Z1330⟩,Z2182,Z3339⟩,⟨⟨(R Z352 u103 103),(R Z6050 u70 70),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1491 93),(R (R Z7484 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3675⟩,⟨⟨(R Z560 u76 76),Z6434,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1765,(R u113 Z2605 113),(R (R Z4792 u20 20) u84 84)⟩,⟨⟨Z1114,Z6858,Z1114,Z1114⟩,Z1962,Z2978,(R (R (R (R Z5323 u20 20) u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5636,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1365,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1365,Z1365⟩,Z2241,Z3434⟩,⟨⟨Z386,Z6122,Z386,Z386⟩,⟨(R u29 Z1554 29),Z7709,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u108 Z2472 108),Z3756⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z6566 u64 64),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,Z1828,(R u113 Z2708 113),Z4849⟩,⟨⟨Z1166,(R (R (R Z6938 u16 16) u70 70) u80 80),Z1166,Z1166⟩,(R u39 Z1999 39),(R u127 Z3038 127),(R (R Z5352 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5739 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1403,(R (R Z7439 u16 16) u80 80),Z1403,Z1403⟩,(R u109 Z2315 109),Z3501⟩,⟨⟨Z459,Z6254,Z459,Z459⟩,⟨Z1606,(R Z7775 u64 64),Z1606,Z1606⟩,(R u49 Z2525 49),Z3811⟩,⟨⟨Z926,(R (R (R Z6716 u16 16) u70 70) u80 80),Z926,Z926⟩,Z1856,Z2769,(R (R Z5202 u20 20) u84 84)⟩,⟨⟨Z1198,(R (R Z7070 u16 16) u80 80),Z1198,Z1198⟩,Z2074,(R Z3182 u64 64),Z5418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5441,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1209,(R (R Z7076 u16 16) u80 80),Z1209,Z1209⟩,(R Z2082 u120 120),(R (R Z3207 u94 94) u125 125)⟩,⟨⟨(R Z244 u70 70),(R (R Z5798 u56 56) u120 120),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1410,(R (R Z7444 u16 16) u80 80),Z1410,Z1410⟩,(R u109 Z2324 109),Z3545⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z6286,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R (R Z1632 u16 16) u64 64),Z7809,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u49 Z2530 49),Z3841⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6755,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,(R u108 Z1861 108),Z2780,Z5224⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5517 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1286 93),Z7239,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2159 u44 44),Z3317⟩,⟨⟨Z329,Z5994,Z329,Z329⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z7464 u16 16) u80 80),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,(R u109 Z2358 109),Z3632⟩,⟨⟨Z524,Z6362,Z524,Z524⟩,Z1749,(R u49 Z2577 49),Z4769⟩,⟨⟨(R u29 Z1044 29),Z6813,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1940,(R u113 Z2927 113),Z5278⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5582 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1342,Z7383,Z1342,Z1342⟩,(R Z2212 u44 44),Z3359⟩,⟨⟨Z359,(R Z6070 u70 70),Z359,Z359⟩,⟨(R u29 Z1501 29),Z7552,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2421 109),Z3708⟩,⟨⟨(R u12 Z567 12),Z6462,(R u12 Z567 12),(R u12 Z567 12)⟩,(R (R Z1812 u97 97) u103 103),(R u113 Z2616 113),Z4806⟩,⟨⟨Z1134,(R Z6877 u64 64),Z1134,Z1134⟩,(R Z1975 u70 70),Z2991,(R (R Z5330 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5659 u56 56) u120 120),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1383,(R (R Z7421 u16 16) u80 80),Z1383,Z1383⟩,(R u108 (R Z2290 u76 76) 108),Z3458⟩,⟨⟨(R Z402 u70 70),Z6154,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u29 Z1567 29),Z7735,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3762⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z6594,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,Z1845,(R u113 Z2726 113),(R (R Z4872 u56 56) u120 120)⟩,⟨⟨Z1179,(R (R (R (R Z6945 u16 16) u64 64) u70 70) u80 80),Z1179,Z1179⟩,(R u39 Z2034 39),(R u60 Z3054 60),(R (R (R (R Z5369 u20 20) u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5458,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1230,(R Z7106 u64 64),Z1230,Z1230⟩,(R u45 Z2095 45),(R u127 Z3245 127)⟩,⟨⟨(R u14 Z262 14),(R (R Z5848 u56 56) u120 120),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u60 Z1417 60),(R (R Z7449 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2330 45),Z3566⟩,⟨⟨Z505,(R (R Z6306 u16 16) u80 80),Z505,Z505⟩,⟨Z1650,(R Z7836 u64 64),Z1650,Z1650⟩,(R u113 Z2550 113),Z3861⟩,⟨⟨Z953,Z6774,Z953,Z953⟩,Z1867,(R Z2784 u120 120),Z5235⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5530,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1304 u81 81),Z7267,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u108 Z2173 108),Z3325⟩,⟨⟨Z340,Z6018,Z340,Z340⟩,⟨(R u29 Z1470 29),(R (R Z7474 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R Z2381 u78 78),Z3641⟩,⟨⟨Z551,Z6390,Z551,Z551⟩,Z1756,(R u49 Z2588 49),(R (R Z4784 u20 20) u84 84)⟩,⟨⟨(R u93 Z1082 93),Z6843,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1947,(R u60 Z2947 60),(R (R Z5299 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5596,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1353,(R (R Z7401 u16 16) u80 80),Z1353,Z1353⟩,(R u108 Z2219 108),Z3378⟩,⟨⟨Z366,(R Z6094 u70 70),Z366,Z366⟩,⟨(R u29 Z1505 29),(R Z7622 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2457 u16 16) u44 44),Z3719⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z6526,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,(R (R Z1817 u97 97) u103 103),(R (R Z2651 u20 20) u56 56),(R (R Z4822 u56 56) u120 120)⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R Z6898 u70 70),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,(R u39 Z1987 39),(R Z2995 u124 124),(R (R (R (R Z5336 u20 20) u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z180,Z5696,Z180,Z180⟩,⟨Z1389,(R (R Z7430 u16 16) u80 80),Z1389,Z1389⟩,(R (R u108 (R Z2294 u76 76) 108) u124 124),Z3488⟩,⟨⟨Z406,Z6194,Z406,Z406⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z7747 u64 64),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2511 113),Z3773⟩,⟨⟨(R Z773 u80 80),(R Z6626 u64 64),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u108 Z1849 108),Z2744,(R (R Z5193 u20 20) u84 84)⟩,⟨⟨Z1187,(R Z6987 u70 70),Z1187,Z1187⟩,Z2043,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z5380 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5469 u56 56) u120 120),Z35,Z35⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z7191 u16 16) u80 80),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,(R u109 Z2116 109),(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z270,Z5939,Z270,Z270⟩,⟨(R u12 Z1425 12),(R (R Z7453 u16 16) u80 80),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u45 Z2334 45),Z3595⟩,⟨⟨(R Z509 u76 76),(R (R Z6319 u16 16) u80 80),(R Z509 u76 76),(R Z509 u76 76)⟩,(R (R Z1656 u80 80) u94 94),(R u113 Z2554 113),Z3874⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z6784 u16 16) u80 80),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R u109 Z1905 109),(R u39 Z2803 39),(R (R Z5243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5542,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1321,(R (R Z7296 u16 16) u80 80),Z1321,Z1321⟩,(R u108 Z2177 108),Z3333⟩,⟨⟨(R Z349 u103 103),(R Z6038 u70 70),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z7479 u16 16) u80 80),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u45 Z2386 45),Z3649⟩,⟨⟨Z557,Z6414,Z557,Z557⟩,(R Z1761 u97 97),(R u113 Z2602 113),(R (R Z4788 u20 20) u84 84)⟩,⟨⟨Z1107,Z6851,Z1107,Z1107⟩,Z1953,(R u60 Z2958 60),(R (R Z5317 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5608,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1358 u94 94),(R (R Z7406 u16 16) u80 80),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u108 Z2224 108),Z3395⟩,⟨⟨(R Z377 u16 16),(R (R Z6110 u16 16) u80 80),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1509 29),Z7692,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3738⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6554,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1822,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z4834 u56 56) u120 120)⟩,⟨⟨Z1154,(R (R (R Z6935 u16 16) u70 70) u80 80),Z1154,Z1154⟩,(R u39 Z1995 39),(R u60 Z3003 60),(R (R Z5345 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5721 u56 56) u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1396,(R (R Z7435 u16 16) u80 80),Z1396,Z1396⟩,(R u45 (R Z2312 u13 13) 45),Z3496⟩,⟨⟨(R u65 Z446 65),Z6218,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1593 93),(R Z7762 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2522,Z3799⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6690,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,(R u108 Z1853 108),(R Z2756 u56 56),(R (R Z5197 u20 20) u84 84)⟩,⟨⟨Z1195,Z7054,Z1195,Z1195⟩,Z2067,Z3158,(R (R (R (R Z5404 u20 20) u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5497,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,(R (R Z7199 u16 16) u80 80),Z1254,Z1254⟩,Z2136,(R u127 Z3294 127)⟩,⟨⟨(R u39 Z310 39),Z5962,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1440,(R (R Z7459 u16 16) u80 80),Z1440,Z1440⟩,(R u45 (R u14 Z2338 14) 45),Z3616⟩,⟨⟨(R u12 Z515 12),(R (R Z6342 u16 16) u80 80),(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1734 u33 33),(R u113 Z2558 113),Z3878⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z6789 u16 16) u80 80),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,Z1931,(R u127 Z2831 127),Z5261⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5566,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1335,(R (R Z7305 u16 16) u80 80),Z1335,Z1335⟩,Z2187,Z3351⟩,⟨⟨Z353,(R Z6054 u70 70),Z353,Z353⟩,⟨(R u93 Z1493 93),(R (R Z7486 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2409 109),Z3680⟩,⟨⟨(R Z561 u76 76),Z6442,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u39 Z1770 39),(R u113 Z2612 113),(R (R (R (R Z4795 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨Z1119,(R Z6862 u64 64),Z1119,Z1119⟩,Z1967,Z2979,(R (R Z5325 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5639 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1368,(R (R Z7411 u16 16) u80 80),Z1368,Z1368⟩,(R u108 Z2269 108),Z3451⟩,⟨⟨Z389,Z6130,Z389,Z389⟩,⟨(R u29 Z1555 29),(R Z7722 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u108 Z2473 108),Z3758⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z6570,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,Z1830,(R u113 Z2713 113),Z4852⟩,⟨⟨Z1167,(R (R (R Z6940 u16 16) u70 70) u80 80),Z1167,Z1167⟩,(R u39 Z2001 39),(R u127 Z3042 127),(R (R (R (R Z5359 u20 20) u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z218 u13 13),(R (R Z5748 u56 56) u120 120),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1406,(R (R Z7440 u16 16) u80 80),Z1406,Z1406⟩,(R u109 Z2317 109),Z3505⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z6258,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R Z1627 u16 16),Z7782,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2526 49),Z3813⟩,⟨⟨Z927,(R Z6726 u70 70),Z927,Z927⟩,Z1857,Z2770,(R (R (R (R Z5204 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨Z1199,(R (R Z7071 u16 16) u80 80),Z1199,Z1199⟩,(R (R Z2077 u103 103) u120 120),Z3195,Z5419⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5450 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1215,(R (R Z7078 u16 16) u80 80),Z1215,Z1215⟩,Z2083,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R u14 Z255 14),(R (R Z5803 u56 56) u120 120),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1411,(R (R Z7445 u16 16) u80 80),Z1411,Z1411⟩,(R u109 Z2326 109),Z3546⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R Z6294 u16 16) u80 80),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1637,(R Z7816 u64 64),Z1637,Z1637⟩,(R u49 Z2531 49),Z3854⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6756,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,(R u108 Z1862 108),(R Z2781 u120 120),Z5228⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5525,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1287 93),Z7242,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u108 Z2164 108),Z3318⟩,⟨⟨Z331,Z5998,Z331,Z331⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z7465 u16 16) u80 80),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,(R u109 Z2360 109),Z3633⟩,⟨⟨Z525,Z6366,Z525,Z525⟩,Z1750,(R u49 Z2578 49),Z4771⟩,⟨⟨(R u93 Z1070 93),Z6839,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1943,(R u113 Z2928 113),(R (R Z5281 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5587,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1347,(R Z7387 u64 64),Z1347,Z1347⟩,(R Z2214 u44 44),Z3370⟩,⟨⟨Z360,(R Z6078 u70 70),Z360,Z360⟩,⟨(R u29 Z1502 29),(R Z7556 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u127 (R u109 Z2424 109) 127),Z3710⟩,⟨⟨(R u12 Z568 12),Z6470,(R u12 Z568 12),(R u12 Z568 12)⟩,(R (R Z1813 u97 97) u103 103),(R u113 Z2617 113),(R (R Z4809 u56 56) u120 120)⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R Z6882 u64 64),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,(R Z1976 u70 70),Z2992,(R (R Z5331 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5676 u56 56) u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1384,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1384,Z1384⟩,(R (R u108 (R Z2291 u76 76) 108) u124 124),Z3460⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z6162,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u93 Z1580 93),(R Z7740 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2506 113),Z3763⟩,⟨⟨Z767,(R Z6598 u64 64),Z767,Z767⟩,(R u108 Z1846 108),(R Z2731 u125 125),(R (R Z4885 u56 56) u120 120)⟩,⟨⟨Z1180,(R Z6951 u70 70),Z1180,Z1180⟩,(R u39 Z2035 39),(R u60 Z3056 60),(R (R Z5373 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5460 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,(R Z7117 u64 64),Z1235,Z1235⟩,(R u45 Z2096 45),(R u127 Z3246 127)⟩,⟨⟨Z263,(R (R Z5853 u56 56) u120 120),Z263,Z263⟩,⟨(R u12 Z1419 12),(R (R Z7450 u16 16) u80 80),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u45 Z2331 45),Z3572⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z6310 u16 16) u80 80),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z7841 u64 64),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u113 Z2551 113),Z3864⟩,⟨⟨Z954,(R (R Z6781 u16 16) u80 80),Z954,Z954⟩,Z1871,Z2785,Z5236⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5533,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,(R Z7271 u64 64),Z1307,Z1307⟩,(R u108 Z2174 108),Z3327⟩,⟨⟨Z343,(R Z6026 u64 64),Z343,Z343⟩,⟨(R u29 Z1472 29),(R (R Z7475 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,Z2382,Z3642⟩,⟨⟨Z554,Z6394,Z554,Z554⟩,Z1757,(R u49 Z2589 49),(R (R Z4785 u20 20) u84 84)⟩,⟨⟨(R u93 Z1083 93),(R Z6847 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1948,(R u60 Z2949 60),Z5301⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5599,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1354 u94 94),(R (R Z7402 u16 16) u80 80),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u108 Z2220 108),Z3382⟩,⟨⟨Z369,(R (R Z6098 u64 64) u70 70),Z369,Z369⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z7629 u64 64),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3733⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z6534,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,Z1818,(R (R Z2675 u120 120) u124 124),Z4824⟩,⟨⟨(R (R Z1147 u70 70) u94 94),(R Z6927 u70 70),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,(R u39 Z1989 39),(R Z2996 u124 124),(R (R Z5341 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5703 u56 56) u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1391,(R (R Z7432 u16 16) u80 80),Z1391,Z1391⟩,(R u45 Z2297 45),Z3489⟩,⟨⟨(R u1 Z408 1),Z6198,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1590 93),Z7754,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2512 113),Z3774⟩,⟨⟨(R Z774 u80 80),Z6658,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1850,Z2751,(R (R Z5194 u20 20) u84 84)⟩,⟨⟨Z1190,(R Z7022 u70 70),Z1190,Z1190⟩,Z2045,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z5383 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5477 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1251 u120 120),(R (R Z7194 u16 16) u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u109 Z2121 109),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z300,Z5947,Z300,Z300⟩,⟨(R u60 Z1426 60),(R (R Z7455 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2335 45),Z3613⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z6326 u16 16) u80 80),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,(R (R Z1658 u80 80) u94 94),(R u113 Z2555 113),Z3875⟩,⟨⟨Z980,(R (R Z6785 u16 16) u80 80),Z980,Z980⟩,(R u109 Z1906 109),(R u39 Z2806 39),Z5249⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z5547 u56 56) u120 120),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1322,(R (R Z7299 u16 16) u80 80),Z1322,Z1322⟩,(R u108 Z2178 108),Z3335⟩,⟨⟨(R Z350 u103 103),(R (R (R Z6042 u16 16) u70 70) u80 80),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1489 93),(R (R Z7481 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3651⟩,⟨⟨Z558,Z6418,Z558,Z558⟩,(R Z1762 u97 97),(R u113 Z2603 113),(R (R Z4789 u20 20) u84 84)⟩,⟨⟨Z1108,(R Z6855 u64 64),Z1108,Z1108⟩,Z1956,(R u60 Z2959 60),(R (R Z5318 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5621 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1359 u94 94),(R (R Z7407 u16 16) u80 80),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u108 Z2225 108),Z3399⟩,⟨⟨(R Z379 u16 16),Z6114,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z7694,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u108 Z2466 108),Z3739⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6558,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1824,(R (R (R Z2680 u84 84) u120 120) u124 124),Z4838⟩,⟨⟨Z1155,(R (R (R Z6936 u16 16) u70 70) u80 80),Z1155,Z1155⟩,(R u39 Z1996 39),(R u60 Z3009 60),(R (R (R (R Z5348 u20 20) u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5723,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1400,(R (R Z7436 u16 16) u80 80),Z1400,Z1400⟩,(R u109 Z2313 109),Z3498⟩,⟨⟨(R u65 Z447 65),(R (R Z6234 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7770,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2523 49),Z3800⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6694,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,Z1854,(R Z2757 u56 56),(R (R Z5198 u20 20) u84 84)⟩,⟨⟨Z1196,(R (R Z7068 u16 16) u80 80),Z1196,Z1196⟩,Z2069,(R Z3179 u64 64),(R (R (R (R Z5408 u20 20) u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5504 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1255 29),(R (R Z7200 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2144,(R u127 Z3300 127)⟩,⟨⟨(R u39 Z320 39),(R (R Z5970 u16 16) u80 80),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u45 (R u14 Z2339 14) 45),Z3618⟩,⟨⟨(R u12 Z518 12),(R (R Z6343 u16 16) u80 80),(R u12 Z518 12),(R u12 Z518 12)⟩,(R Z1735 u33 33),Z2574,Z3879⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z6791 u16 16) u80 80),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,Z1934,(R (R Z2836 u103 103) u120 120),(R (R Z5264 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5568 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1336,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1336,Z1336⟩,Z2189,Z3352⟩,⟨⟨Z354,(R Z6058 u70 70),Z354,Z354⟩,⟨(R u93 Z1494 93),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u127 (R u109 Z2411 109) 127),Z3682⟩,⟨⟨(R Z562 u76 76),(R Z6446 u64 64),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u39 Z1782 39),(R u113 Z2613 113),(R (R Z4797 u20 20) u84 84)⟩,⟨⟨Z1122,Z6869,Z1122,Z1122⟩,(R Z1972 u70 70),Z2982,(R (R Z5327 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1369,(R (R Z7412 u16 16) u80 80),Z1369,Z1369⟩,(R u108 Z2270 108),Z3452⟩,⟨⟨Z398,Z6134,Z398,Z398⟩,⟨(R u29 Z1556 29),(R Z7731 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u108 Z2478 108),Z3759⟩,⟨⟨Z724,Z6578,Z724,Z724⟩,Z1831,(R u113 Z2714 113),(R (R Z4855 u56 56) u120 120)⟩,⟨⟨Z1172,(R (R (R Z6941 u16 16) u70 70) u80 80),Z1172,Z1172⟩,Z2030,(R u127 Z3043 127),(R (R Z5364 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5757 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1407,(R (R Z7441 u16 16) u80 80),Z1407,Z1407⟩,(R u109 Z2319 109),Z3506⟩,⟨⟨(R u14 Z465 14),Z6262,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7786 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2527 49),Z3816⟩,⟨⟨Z928,(R (R Z6733 u16 16) u80 80),Z928,Z928⟩,(R u108 Z1858 108),Z2777,Z5213⟩,⟨⟨Z1201,(R (R Z7072 u16 16) u80 80),Z1201,Z1201⟩,(R (R Z2079 u103 103) u120 120),Z3198,Z5424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5452,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z7080 u16 16) u80 80),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R u45 Z2084 45),(R (R Z3209 u94 94) u125 125)⟩,⟨⟨(R u14 Z256 14),(R (R Z5812 u56 56) u120 120),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1412,(R (R Z7447 u16 16) u80 80),Z1412,Z1412⟩,(R (R u109 Z2328 109) u125 125),Z3547⟩,⟨⟨(R u14 Z478 14),(R (R Z6298 u16 16) u80 80),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1639,(R Z7817 u64 64),Z1639,Z1639⟩,(R u49 Z2532 49),Z3859⟩,⟨⟨(R Z934 u81 81),Z6758,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1863,(R Z2782 u120 120),(R (R Z5231 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5526,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),Z7245,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u108 Z2165 108),Z3319⟩,⟨⟨Z332,Z6006,Z332,Z332⟩,⟨(R u29 Z1468 29),(R (R Z7466 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2361 109),Z3635⟩,⟨⟨Z528,Z6378,Z528,Z528⟩,Z1751,(R u49 Z2579 49),Z4773⟩,⟨⟨(R u93 Z1076 93),Z6840,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1945,(R Z2942 u125 125),Z5283⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5591,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1348,(R (R Z7399 u16 16) u80 80),Z1348,Z1348⟩,(R u108 Z2217 108),Z3373⟩,⟨⟨Z363,(R Z6086 u70 70),Z363,Z363⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z7577 u64 64),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,Z2435,Z3715⟩,⟨⟨(R u12 Z573 12),Z6478,(R u12 Z573 12),(R u12 Z573 12)⟩,(R (R Z1814 u97 97) u103 103),Z2626,Z4811⟩,⟨⟨(R Z1143 u94 94),(R Z6883 u64 64),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u39 Z1983 39),(R Z2993 u124 124),(R (R Z5333 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5689 u56 56) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1385,(R (R Z7426 u16 16) u80 80),Z1385,Z1385⟩,(R (R u108 (R Z2292 u76 76) 108) u124 124),Z3463⟩,⟨⟨(R Z404 u80 80),(R (R Z6174 u16 16) u80 80),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1581 93),Z7742,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2507 113),Z3764⟩,⟨⟨Z768,Z6606,Z768,Z768⟩,Z1847,Z2734,(R (R Z4890 u56 56) u120 120)⟩,⟨⟨Z1181,(R Z6982 u70 70),Z1181,Z1181⟩,(R u39 Z2037 39),(R u60 Z3061 60),(R (R Z5375 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5462,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1241,(R Z7169 u64 64),Z1241,Z1241⟩,(R u109 Z2110 109),(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u14 Z265 14),(R (R Z5858 u56 56) u120 120),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u60 Z1420 60),(R (R Z7451 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2332 45),Z3589⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z6314 u16 16) u80 80),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1654 u94 94),(R Z7842 u64 64),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u113 Z2552 113),Z3866⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z6782 u16 16) u80 80),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,(R u45 (R u39 Z1873 39) 45),(R Z2786 u120 120),Z5240⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5535,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1309,Z7278,Z1309,Z1309⟩,(R u108 Z2175 108),Z3328⟩,⟨⟨Z347,(R Z6030 u70 70),Z347,Z347⟩,⟨(R u29 Z1473 29),(R (R Z7477 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2383 45),Z3644⟩,⟨⟨Z555,Z6402,Z555,Z555⟩,(R Z1759 u97 97),(R u49 Z2590 49),(R (R Z4786 u20 20) u84 84)⟩,⟨⟨(R Z1091 u81 81),Z6848,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1950,Z2956,(R (R Z5308 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5602,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1355 u94 94),(R (R Z7403 u16 16) u80 80),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u108 Z2222 108),Z3385⟩,⟨⟨Z372,Z6102,Z372,Z372⟩,⟨(R u29 Z1507 29),(R Z7684 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z2459 u16 16) u64 64),Z3735⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z6538,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,Z1819,(R (R (R Z2676 u84 84) u120 120) u124 124),Z4826⟩,⟨⟨Z1148,(R (R (R Z6932 u16 16) u70 70) u80 80),Z1148,Z1148⟩,(R u39 Z1990 39),(R Z2998 u124 124),(R (R Z5342 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5713 u56 56) u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1392,(R (R (R Z7433 u16 16) u64 64) u80 80),Z1392,Z1392⟩,(R u45 Z2299 45),Z3491⟩,⟨⟨(R u65 Z434 65),Z6202,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1591 93),(R Z7758 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2515 113),Z3793⟩,⟨⟨Z776,Z6666,Z776,Z776⟩,Z1851,Z2753,(R (R Z5195 u20 20) u84 84)⟩,⟨⟨Z1192,(R (R Z7026 u64 64) u70 70),Z1192,Z1192⟩,Z2048,(R u45 (R u29 Z3115 29) 45),(R (R (R (R Z5386 u20 20) u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5490 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z7196 u16 16) u80 80),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,(R u109 Z2122 109),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z308,(R Z5954 u70 70),Z308,Z308⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z7456 u16 16) u80 80),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,(R u45 (R u14 Z2336 14) 45),Z3614⟩,⟨⟨Z512,(R (R Z6330 u16 16) u80 80),Z512,Z512⟩,Z1712,(R u113 Z2556 113),Z3876⟩,⟨⟨Z982,(R (R Z6787 u16 16) u80 80),Z982,Z982⟩,(R (R Z1920 u97 97) u103 103),(R (R Z2809 u56 56) u63 63),(R (R Z5254 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,Z5553,Z88,Z88⟩,⟨Z1327,(R (R Z7301 u16 16) u80 80),Z1327,Z1327⟩,Z2179,Z3337⟩,⟨⟨(R Z351 u103 103),(R Z6046 u70 70),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1490 93),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2395 45),Z3672⟩,⟨⟨(R Z559 u76 76),Z6426,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1763 u97 97),(R u113 Z2604 113),(R (R Z4790 u20 20) u84 84)⟩,⟨⟨Z1111,Z6857,Z1111,Z1111⟩,Z1961,(R u60 Z2962 60),(R (R Z5320 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5634 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1360,(R (R Z7409 u16 16) u80 80),Z1360,Z1360⟩,Z2235,Z3433⟩,⟨⟨Z385,Z6118,Z385,Z385⟩,⟨Z1553,Z7707,Z1553,Z1553⟩,(R u108 Z2467 108),Z3741⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z6562,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,Z1825,(R u49 Z2682 49),(R (R Z4845 u56 56) u120 120)⟩,⟨⟨Z1158,(R (R (R Z6937 u16 16) u70 70) u80 80),Z1158,Z1158⟩,(R u39 Z1998 39),(R u127 Z3037 127),(R (R Z5350 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5734 u56 56) u120 120),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1402,(R (R Z7438 u16 16) u80 80),Z1402,Z1402⟩,(R u109 Z2314 109),Z3500⟩,⟨⟨Z455,Z6242,Z455,Z455⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7771,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2524 49),Z3810⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6702,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R u108 Z1855 108),Z2768,(R (R Z5201 u20 20) u84 84)⟩,⟨⟨Z1197,(R (R Z7069 u16 16) u80 80),Z1197,Z1197⟩,Z2071,(R Z3181 u64 64),(R (R (R (R Z5413 u20 20) u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5512,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1261 29),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2156,Z3306⟩,⟨⟨Z321,Z5974,Z321,Z321⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z7462 u16 16) u80 80),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u109 Z2356 109),Z3619⟩,⟨⟨(R u12 Z519 12),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u12 Z519 12),(R u12 Z519 12)⟩,(R Z1736 u33 33),Z2575,Z3881⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1936,Z2916,Z5268⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5570,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1337,Z7372,Z1337,Z1337⟩,Z2204,Z3353⟩,⟨⟨Z356,(R Z6062 u70 70),Z356,Z356⟩,⟨(R u93 Z1496 93),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2412 109),Z3684⟩,⟨⟨(R Z563 u76 76),Z6454,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u39 Z1783 39),(R u113 Z2614 113),Z4802⟩,⟨⟨Z1125,(R Z6873 u64 64),Z1125,Z1125⟩,(R Z1973 u70 70),Z2989,(R (R Z5328 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5648 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1380,(R (R Z7415 u16 16) u80 80),Z1380,Z1380⟩,(R u108 Z2273 108),Z3454⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z6138,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u29 Z1564 29),(R Z7732 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2485 u80 80),Z3760⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z6586,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z1834,(R u113 Z2719 113),Z4857⟩,⟨⟨Z1175,(R (R (R Z6942 u16 16) u70 70) u80 80),Z1175,Z1175⟩,(R u39 Z2031 39),(R u127 Z3044 127),(R (R Z5366 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5775 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1408,(R (R Z7442 u16 16) u80 80),Z1408,Z1408⟩,(R u109 Z2321 109),Z3531⟩,⟨⟨(R u14 Z466 14),Z6270,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R Z1630 u16 16) u64 64),Z7803,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u49 Z2528 49),Z3821⟩,⟨⟨Z929,(R (R Z6749 u16 16) u80 80),Z929,Z929⟩,(R u108 Z1859 108),Z2778,Z5216⟩,⟨⟨Z1203,(R (R Z7073 u16 16) u80 80),Z1203,Z1203⟩,(R (R Z2080 u103 103) u120 120),(R Z3205 u125 125),(R (R Z5427 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21348 ok21348)
