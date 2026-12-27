import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s22077 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 900827140743299136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468967) (lf 900825483422728236) (lf 7449468967) (lf 7449468967)) (node (lf 102762089264516544363790356) (lf 127555697705016) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 135805928128694)) (node (node (lf 5033287691) (lf 7379409277394614468624) (lf 5033287691) (lf 5033287691)) (node (lf 105015777091735) (lf 864790089736650804) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311374647496) (lf 135253218738246) (lf 119311374647496) (lf 119311374647496)) (lf 3359007)) (node (node (lf 945853788350218387) (lf 9298113855443775946768) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4228309039) (lf 8265105220901695832128) (lf 4228309039) (lf 4228309039)) (lf 1925351) (lf 3440987)) (node (node (lf 319523) (lf 100059182366760) (lf 319523) (lf 319523)) (node (lf 57730333745161) (lf 82472767504396) (lf 57730333745161) (lf 57730333745161)) (lf 68726792233005) (lf 864777994370547742))) (node (node (node (lf 872488965) (lf 954873077803057219) (lf 872488965) (lf 872488965)) (node (lf 4362461229) (lf 116553870327852) (lf 4362461229) (lf 4362461229)) (node (lf 48934106488855) (lf 1998964) (lf 48934106488855) (lf 48934106488855)) (lf 1711436585663037532)) (node (node (lf 5167751181) (lf 900799095143497744) (lf 5167751181) (lf 5167751181)) (node (lf 4362543159) (lf 9298113875234985246772) (lf 4362543159) (lf 4362543159)) (lf 6510321749) (lf 3375413)) (node (node (lf 3691241495) (lf 918821190502809630) (lf 3691241495) (lf 3691241495)) (node (lf 1597507) (lf 1008922871206674510) (lf 1597507) (lf 1597507)) (lf 6778560549) (lf 3342691)) (node (node (lf 1368103) (lf 954862082686615592) (lf 1368103) (lf 1368103)) (node (lf 1044953874296242312) (lf 82473304375316) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 13503516619794991923246) (lf 105564055535656))) (node (node (node (lf 13221798021) (lf 1008918473160097859) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 7084369475098456277038) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 118758396592166) (lf 135804250415255) (lf 135804250415255)) (lf 3162371)) (node (node (lf 43433863667727) (lf 7527082309176361648144) (lf 43433863667727) (lf 43433863667727)) (node (lf 12886417590) (lf 9298059833138968330294) (lf 12886417590) (lf 12886417590)) (lf 1135030266232471756) (lf 3178821)) (node (node (lf 1543675913) (lf 810734799580200990) (lf 1543675913) (lf 1543675913)) (node (lf 125907571875973) (lf 6789077433839769534472) (lf 125907571875973) (lf 125907571875973)) (lf 7449927719) (lf 3391869)) (node (node (lf 3825541159) (lf 117653516173352) (lf 3825541159) (lf 3825541159)) (node (lf 130306960629957) (lf 8781623037976501747732) (lf 130306960629957) (lf 130306960629957)) (lf 16309182643) (lf 138549404860460))) (node (node (node (lf 13356032135) (lf 1008922877850550356) (lf 13356032135) (lf 13356032135)) (node (lf 6936804533563976614036) (lf 918829986730311726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 9003056044246666379320) (lf 5973401673) (lf 5973401673)) (lf 3211529)) (node (node (lf 1140957193) (lf 8265006115321614434320) (lf 1140957193) (lf 1140957193)) (node (lf 532541) (lf 7822320312737077985344) (lf 532541) (lf 532541)) (lf 1843297) (lf 3539279)) (node (node (lf 156136825323532) (lf 8265006123018195828766) (lf 156136825323532) (lf 156136825323532)) (node (lf 127008023044231) (lf 7969741112153366380552) (lf 127008023044231) (lf 127008023044231)) (lf 15638257865) (lf 89619861700624)) (node (node (lf 1400875) (lf 819754091852234796) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 101166076067876) (lf 5839167571) (lf 5839167571)) (lf 1135041812513849524) (lf 1135002771931029550)))) (node (node (node (node (lf 1335429) (lf 954868679756505152) (lf 1335429) (lf 1335429)) (node (lf 131403384971431) (lf 963875879145439276) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007239381) (lf 1605700) (lf 134705007239381) (lf 134705007239381)) (lf 7986913337)) (node (node (lf 13624254603) (lf 9297870661063897497616) (lf 13624254603) (lf 13624254603)) (node (lf 100617327796375) (lf 9298023803242437673012) (lf 100617327796375) (lf 100617327796375)) (node (lf 761939) (lf 134154915053656) (lf 761939) (lf 761939)) (lf 3522847)) (node (node (lf 434197) (lf 86864371712030) (lf 434197) (lf 434197)) (node (lf 516143) (lf 1008916274136858696) (lf 516143) (lf 516143)) (lf 1990891) (lf 3375457)) (node (node (lf 1368227) (lf 116553870049320) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 1146892) (lf 110514274869385) (lf 110514274869385)) (lf 139104127639757) (lf 918841536971112478))) (node (node (node (lf 4630618117) (lf 963880284506996808) (lf 4630618117) (lf 4630618117)) (node (lf 4362461201) (lf 1008922871206674476) (lf 4362461201) (lf 4362461201)) (node (lf 65426781003799) (lf 134154915053656) (lf 65426781003799) (lf 65426781003799)) (lf 16980549869)) (node (node (lf 79174300680324) (lf 1008885487811002384) (lf 79174300680324) (lf 79174300680324)) (node (lf 4362543157) (lf 7379562420672666271798) (lf 4362543157) (lf 4362543157)) (lf 6241820749) (lf 3424567)) (node (node (lf 100615985488019) (lf 1008893184392396830) (lf 100615985488019) (lf 100615985488019)) (node (lf 680003) (lf 1135030259721961550) (lf 680003) (lf 680003)) (lf 15638241445) (lf 3309933)) (node (node (lf 100617059360903) (lf 954863182198259752) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291179273090748661770) (lf 101165002326036) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040960233) (lf 95668450738220))) (node (node (node (lf 4764852231) (lf 116553870327843) (lf 4764852231) (lf 4764852231)) (node (lf 93089501971846011145191444) (lf 7896026214343152943150) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116066455) (lf 107764488110136) (lf 135804116066455) (lf 135804116066455)) (lf 3227907)) (node (node (lf 87420906365063) (lf 8264952072126085890064) (lf 87420906365063) (lf 87420906365063)) (node (lf 417835) (lf 9298077847537477845046) (lf 417835) (lf 417835)) (lf 794719) (lf 3342661)) (node (node (lf 5972877321) (lf 9297969747952281223198) (lf 5972877321) (lf 5972877321)) (node (lf 8412670172896167502018) (lf 91268592222216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638257863) (lf 3506557)) (node (node (lf 57728185999399) (lf 1135023662652096552) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062970472097464516) (lf 108861718052886) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8389566565) (lf 819750793317302307))) (node (node (node (lf 4899086345) (lf 1008923977362178134) (lf 4899086345) (lf 4899086345)) (node (lf 9002857884217955877012) (lf 963865983540903982) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385289) (lf 118760409858116) (lf 5973385289) (lf 5973385289)) (lf 3244303)) (node (node (lf 79724123619464) (lf 8265042144118633463824) (lf 79724123619464) (lf 79724123619464)) (node (lf 8389107765) (lf 918839882334961728) (lf 8389107765) (lf 8389107765)) (lf 193520556818524) (lf 3293523)) (node (node (lf 1302559) (lf 8265042151815214858270) (lf 1302559) (lf 1302559)) (node (lf 8486466154191170060422) (lf 7969822176946659196936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449960523) (lf 918841536031588368)) (node (node (lf 11745452171) (lf 98961281417260) (lf 11745452171) (lf 11745452171)) (node (lf 14295916691) (lf 129753378816036) (lf 14295916691) (lf 14295916691)) (lf 974951) (lf 1008913530995081268)))) (node (node (node (node (lf 1335431) (lf 1008911876090257472) (lf 1335431) (lf 1335431)) (node (lf 131404458745999) (lf 954873077803057196) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002018649834406084) (lf 1622086) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7852597337)) (node (node (lf 909820592747806859) (lf 864770297587630096) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9076653869361651925142) (lf 918833285265195060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 9076843038133824847960) (lf 1827037) (lf 1827037)) (lf 3162407)) (node (node (lf 117110136283269) (lf 954849988058611742) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575583) (lf 9298122893429356281928) (lf 12953575583) (lf 12953575583)) (lf 8929278100447367282850) (lf 3490145)) (node (node (lf 88255274378863047984037892) (lf 819750793317302312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906181) (lf 9002749775282748817420) (lf 128107668906181) (lf 128107668906181)) (lf 139104127590605) (lf 1008893184392585246))) (node (node (node (lf 10000343173) (lf 1135017070347386952) (lf 10000343173) (lf 10000343173)) (node (lf 4362412049) (lf 6715425586424339398702) (lf 4362412049) (lf 4362412049)) (node (lf 103367511432038939215151126) (lf 7969741127546529169444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 210014640521278)) (node (node (lf 112159850864772) (lf 7084333429808762830864) (lf 112159850864772) (lf 112159850864772)) (node (lf 4362543145) (lf 7896071254737473241142) (lf 4362543145) (lf 4362543145)) (lf 761933) (lf 3522875)) (node (node (lf 118208171532423) (lf 7084333437505344225310) (lf 118208171532423) (lf 118208171532423)) (node (lf 1728707) (lf 9298167937122211463254) (lf 1728707) (lf 1728707)) (lf 16443547845) (lf 3309935)) (node (node (lf 1035927981531652258) (lf 105558351282216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679437) (lf 129752305074196) (lf 1679437) (lf 1679437)) (lf 15973843176) (lf 105564055535660))) (node (node (node (lf 10134560903) (lf 117660831105102) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025331) (lf 7527136368864564609070) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076770979996205891734) (lf 118759604551736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3350935)) (node (node (lf 96217938911367) (lf 7896026197850478526480) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548459) (lf 1135007169977630774) (lf 1548459) (lf 1548459)) (lf 6376054815) (lf 3424585)) (node (node (lf 5973155861) (lf 7822239229252087496734) (lf 5973155861) (lf 5973155861)) (node (lf 8412670172895966150788) (lf 1114120) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040911015) (lf 3408255)) (node (node (lf 7046766629) (lf 810743593928343596) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 9076536757075279380502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664576213) (lf 878307492130979886))) (node (node (node (lf 110510650499205) (lf 1135030259721961539) (lf 110510650499205) (lf 110510650499205)) (node (lf 65424633258007) (lf 9298122879135705120814) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510288969) (lf 134153572876356) (lf 6510288969) (lf 6510288969)) (lf 3408153)) (node (node (lf 1204243) (lf 8265060158517142978576) (lf 1204243) (lf 1204243)) (node (lf 12953559221) (lf 9298077853035035983936) (lf 12953559221) (lf 12953559221)) (lf 15101305049) (lf 3424597)) (node (node (lf 10551960982613777367054) (lf 963857187447881758) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729259987013) (lf 118756383326216) (lf 57729259987013) (lf 57729259987013)) (lf 16040943819) (lf 1008885487811190800)) (node (node (lf 3020251149) (lf 1135006070465789996) (lf 3020251149) (lf 3020251149)) (node (lf 8929188018558074372242) (lf 127554489745446) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7986667575) (lf 918834384642424867)))) (node (node (node (node (lf 1335443) (lf 918844280247222339) (lf 1335443) (lf 1335443)) (node (lf 1071961176664260750) (lf 954875276826345516) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002017000365523092) (lf 1769560) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1693418338862694456)) (node (node (lf 5167489035) (lf 783705503087034384) (lf 5167489035) (lf 5167489035)) (node (lf 1515577) (lf 954862082686828596) (lf 1515577) (lf 1515577)) (lf 1827019) (lf 3457327)) (node (node (lf 116560313360516) (lf 783713199668428830) (lf 116560313360516) (lf 116560313360516)) (node (lf 1581121) (lf 1135019264605536332) (lf 1581121) (lf 1581121)) (lf 7315693637) (lf 3195235)) (node (node (lf 125356406513826) (lf 1008901980485435432) (lf 125356406513826) (lf 125356406513826)) (node (lf 1044953874296258756) (lf 91268994875406) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7449960495) (lf 10939105320))) (node (node (node (lf 11074117765) (lf 954875284275494988) (lf 11074117765) (lf 11074117765)) (node (lf 92487031301390908245950482) (lf 7822230230848925761582) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 122610110881991) (lf 8707691955289546227748) (lf 122610110881991) (lf 122610110881991)) (lf 2072769)) (node (node (lf 25840603750411) (lf 9297942718657935556624) (lf 25840603750411) (lf 25840603750411)) (node (lf 106115288719541) (lf 900819986267308086) (lf 106115288719541) (lf 106115288719541)) (lf 16980386013) (lf 3440961)) (node (node (lf 963857191810515078) (lf 9297942726354516951070) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 117111747322053) (lf 6789068426640514777096) (lf 117111747322053) (lf 117111747322053)) (lf 1892455) (lf 3449251)) (node (node (lf 2751782949) (lf 1135012667535654952) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939107644646129676) (lf 9002839851673342902292) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7986896979) (lf 117653515894819))) (node (node (node (lf 11208351879) (lf 138551552344142) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025317) (lf 8265006131814288850990) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 135252279214136) (lf 5973401685) (lf 5973401685)) (lf 3514795)) (node (node (lf 1187857) (lf 7527136352371890192400) (lf 1187857) (lf 1187857)) (node (lf 104466222563498) (lf 9298122883533751631926) (lf 104466222563498) (lf 104466222563498)) (lf 15101321431) (lf 3457357)) (node (node (lf 10330573028832359645192) (lf 7527136360068471586846) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 98531217785703672605851654) (lf 7969732104954111623176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9076870068535266164902) (lf 3539327)) (node (node (lf 3825541129) (lf 954858784151683116) (lf 3825541129) (lf 3825541129)) (node (lf 12322920488879339946054) (lf 7969822184643240591382) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 139104664461493) (lf 963865983540813870))) (node (node (node (lf 109960827576454) (lf 6420178585559972954128) (lf 109960827576454) (lf 109960827576454)) (node (lf 93696104730989123407757334) (lf 8264961099116549947444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441764553) (lf 118760544075846) (lf 119311441764553) (lf 119311441764553)) (lf 3440925)) (node (node (lf 10134659219) (lf 1008885487811280912) (lf 10134659219) (lf 10134659219)) (node (lf 4362592311) (lf 1135012667535769664) (lf 4362592311) (lf 4362592311)) (lf 1925349) (lf 3424599)) (node (node (lf 122058542669974) (lf 8265096195010743402526) (lf 122058542669974) (lf 122058542669974)) (node (lf 57729259986953) (lf 135249057988616) (lf 57729259986953) (lf 57729259986953)) (lf 68726792478797) (lf 107212987269150)) (node (node (lf 7315234829) (lf 100060793061420) (lf 7315234829) (lf 7315234829)) (node (lf 48933972254741) (lf 107764488110136) (lf 48933972254741) (lf 48933972254741)) (lf 135805995245751) (lf 1008913531129298998))))) (node (node (node (node (node (lf 1106053) (lf 918841539252813888) (lf 1106053) (lf 1106053)) (node (lf 7449468943) (lf 918839882200645676) (lf 7449468943) (lf 7449468943)) (node (lf 102762974726248130400632852) (lf 129754720993336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 135805122822326)) (node (node (lf 9814001136676590682123) (lf 7526983229984559317008) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 101717107859607) (lf 7822284277342989189172) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687688) (lf 127557845188696) (lf 123159866687688) (lf 123159866687688)) (lf 3408159)) (node (node (lf 1220629) (lf 8265105194513416765456) (lf 1220629) (lf 1220629)) (node (lf 4228309023) (lf 9298122889031309770816) (lf 4228309023) (lf 4228309023)) (lf 1990887) (lf 3490139)) (node (node (lf 352291) (lf 105557411594280) (lf 352291) (lf 352291)) (node (lf 12101460469257547055112) (lf 90169349013516) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 13429720636300764741676) (lf 878307491057238046))) (node (node (node (lf 1409359877) (lf 954873085252239432) (lf 1409359877) (lf 1409359877)) (node (lf 3154485265) (lf 117653516173356) (lf 3154485265) (lf 3154485265)) (node (lf 65426915254295) (lf 2015350) (lf 65426915254295) (lf 65426915254295)) (lf 1711436585662906428)) (node (node (lf 81000834017446539126980612) (lf 79170072051728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825655849) (lf 8265105214304626065460) (lf 3825655849) (lf 3825655849)) (lf 6510321741) (lf 3391797)) (node (node (lf 5838725143) (lf 86866653446174) (lf 5838725143) (lf 5838725143)) (node (lf 565315) (lf 1135023662652096590) (lf 565315) (lf 565315)) (lf 15906709733) (lf 3178857)) (node (node (lf 30239724216359) (lf 1008905279020367912) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 6789077440436839301140) (lf 1663051) (lf 1663051)) (lf 16040943791) (lf 112163272884264))) (node (node (node (lf 4764803079) (lf 1008918479804039244) (lf 4764803079) (lf 4764803079)) (node (lf 16308953267) (lf 7379517380278345973806) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 127554489745446) (lf 135804116164807) (lf 135804116164807)) (lf 3187075)) (node (node (lf 81605370723237347941498886) (lf 810727102998806544) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12886417588) (lf 918834384776822838) (lf 12886417588) (lf 12886417588)) (lf 1826911) (lf 3195205)) (node (node (lf 3825393685) (lf 7822230222052832739358) (lf 3825393685) (lf 3825393685)) (node (lf 125908377247941) (lf 82472499068936) (lf 125908377247941) (lf 125908377247941)) (lf 7986798663) (lf 3416479)) (node (node (lf 2751782921) (lf 123151745400872) (lf 2751782921) (lf 2751782921)) (node (lf 121509793800333) (lf 9002983966861419020308) (lf 121509793800333) (lf 121509793800333)) (lf 1108019665060905138) (lf 138551552344108))) (node (node (node (lf 7305658333200028598407) (lf 1135023662652096579) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857885867424759972) (lf 8265060175009817395246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 729175) (lf 9076843020541638803512) (lf 729175) (lf 729175)) (lf 3293449)) (node (node (lf 1224988445433233416) (lf 9298023783451228373008) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8389140541) (lf 7896107289032050409536) (lf 8389140541) (lf 8389140541)) (lf 1585320401457348696) (lf 3195219)) (node (node (lf 156136825651220) (lf 9298023791147809767454) (lf 156136825651220) (lf 156136825651220)) (node (lf 1035945575462789314) (lf 8560036922513145774088) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15638241481) (lf 864780748316999696)) (node (node (lf 3154485291) (lf 864790088797028396) (lf 3154485291) (lf 3154485291)) (node (lf 102158438002440724053245970) (lf 1343524) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1135041811574325428) (lf 954862082686615587)))) (node (node (node (node (lf 1597573) (lf 963875884313002048) (lf 1597573) (lf 1597573)) (node (lf 131403384971407) (lf 1008911876090232876) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704738771141) (lf 118760409858116) (lf 134704738771141) (lf 134704738771141)) (lf 7986815065)) (node (node (lf 11476787339) (lf 79167790317584) (lf 11476787339) (lf 11476787339)) (node (lf 135801968320663) (lf 7822320306140008218676) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 135254426697816) (lf 761931) (lf 761931)) (lf 3178789)) (node (node (lf 696341) (lf 783713199668396062) (lf 696341) (lf 696341)) (node (lf 516127) (lf 8265096218100487585864) (lf 516127) (lf 516127)) (lf 1925315) (lf 3408225)) (node (node (lf 1400995) (lf 117653515894824) (lf 1400995) (lf 1400995)) (node (lf 128107668906183) (lf 118756651761676) (lf 128107668906183) (lf 128107668906183)) (lf 16980484325) (lf 86866653634590))) (node (node (node (lf 4630683653) (lf 1008916274136809507) (lf 4630683653) (lf 4630683653)) (node (lf 4362444841) (lf 1008923970718318636) (lf 4362444841) (lf 4362444841)) (node (lf 65426780905495) (lf 134155988795496) (lf 65426780905495) (lf 65426780905495)) (lf 16980484317)) (node (node (lf 918813498284261508) (lf 1134986279256424464) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3825639465) (lf 7527136373262611120182) (lf 3825639465) (lf 3825639465)) (lf 8389369941) (lf 3359035)) (node (node (lf 118208171532435) (lf 1134993975837818910) (lf 118208171532435) (lf 118208171532435)) (node (lf 1614019) (lf 8265105231896812109908) (lf 1614019) (lf 1614019)) (lf 16443613413) (lf 3342701)) (node (node (lf 127005875364007) (lf 963870381587218472) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772262603) (lf 107762072190996) (lf 15772262603) (lf 15772262603)) (lf 1958125) (lf 98959536521251))) (node (node (node (lf 4764917767) (lf 116553870327875) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337364) (lf 8264961095818015064110) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 108863999754296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260675)) (node (node (lf 96216999387271) (lf 9297969740255699828752) (lf 96216999387271) (lf 96216999387271)) (node (lf 1414164371881738282) (lf 954863182198456374) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 6510338079) (lf 3162439)) (node (node (lf 5973155863) (lf 7379517371482252951582) (lf 5973155863) (lf 5973155863)) (node (lf 7822338331541218279556) (lf 101164197019656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257831) (lf 3539325)) (node (node (lf 57727112241161) (lf 1008923970718318632) (lf 57727112241161) (lf 57727112241161)) (node (lf 990904631520952460) (lf 1228822) (lf 990904631520952460) (lf 990904631520952460)) (lf 8389566549) (lf 819750800632234030))) (node (node (node (lf 4899282953) (lf 1135024762163740739) (lf 4899282953) (lf 4899282953)) (node (lf 9002857885867424645268) (lf 7896161322331974303790) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385289) (lf 127556503011396) (lf 5973385289) (lf 5973385289)) (lf 3375377)) (node (node (lf 9731948684) (lf 9298059812248247402512) (lf 9731948684) (lf 9731948684)) (node (lf 499757) (lf 7822338327135587500096) (lf 499757) (lf 499757)) (lf 193520556818520) (lf 3342675)) (node (node (lf 1288081172555022350) (lf 918821190637289502) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1035945575395639430) (lf 9076626821371245559816) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040960235) (lf 79170071978000)) (node (node (lf 15772016811) (lf 954862082686615596) (lf 15772016811) (lf 15772016811)) (node (lf 16309215443) (lf 134151425392676) (lf 16309215443) (lf 16309215443)) (lf 974935) (lf 1135006073083625524)))) (node (node (node (node (lf 1597575) (lf 1008913531800387648) (lf 1597575) (lf 1597575)) (node (lf 855780147877691534) (lf 1008916274136809516) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8117540287063797563540) (lf 118760544075846) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7852597305)) (node (node (lf 1155085) (lf 954842291477217296) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 7896125296833490157620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 9076897081329353392216) (lf 1810643) (lf 1810643)) (lf 3211559)) (node (node (lf 98966046916740) (lf 963857187447570462) (lf 98966046916740) (lf 98966046916740)) (node (lf 12819292335) (lf 9298167929425630068808) (lf 12819292335) (lf 12819292335)) (lf 7047258181) (lf 3514795)) (node (node (lf 88255274414891845003001860) (lf 864786790262095912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119310502109321) (lf 101164465455116) (lf 119310502109321) (lf 119310502109321)) (lf 1135037413930598604) (lf 1008913529518686238))) (node (node (node (lf 11074084997) (lf 112155421147171) (lf 11074084997) (lf 11074084997)) (node (lf 1369129474180087824) (lf 7084360467899201519662) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 103367511432038939215052822) (lf 8560036937906308562980) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 210014103650366)) (node (node (lf 1171471) (lf 7379481334988652527632) (lf 1171471) (lf 1171471)) (node (lf 4362543145) (lf 8265006136212335362102) (lf 4362543145) (lf 4362543145)) (lf 1024093) (lf 3350935)) (node (node (lf 118209782210711) (lf 7527055295275178770462) (lf 118209782210711) (lf 118209782210711)) (node (lf 1613893) (lf 76974940848136) (lf 1613893) (lf 1613893)) (lf 16443547813) (lf 3482023)) (node (node (lf 1035923583015338118) (lf 954868679756480552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710733) (lf 134150351650836) (lf 59928551710733) (lf 59928551710733)) (lf 1990771) (lf 107215269134380))) (node (node (node (lf 11208302727) (lf 123151745400899) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573461) (lf 864786791201767470) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061472918) (lf 127555697705016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3416479)) (node (node (lf 711647915559436422) (lf 8264961079325340647440) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1564851) (lf 7896161326730020814902) (lf 1564851) (lf 1564851)) (lf 778319) (lf 3457353)) (node (node (lf 5973155849) (lf 8264961087021922041886) (lf 5973155849) (lf 5973155849)) (node (lf 1630279) (lf 118756383326216) (lf 1630279) (lf 1630279)) (lf 16577781959) (lf 3441023)) (node (node (lf 31338833158153) (lf 819750793317302316) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062970472097415308) (lf 9076545764274534137878) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 139104664576181) (lf 900827139535339566))) (node (node (node (lf 79174032212100) (lf 1135030264486920288) (lf 79174032212100) (lf 79174032212100)) (node (lf 93696104730989123407855654) (lf 9298167915131978907694) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794713) (lf 135253084520516) (lf 794713) (lf 794713)) (lf 3424537)) (node (node (lf 1543675923) (lf 9298077826646756917264) (lf 1543675923) (lf 1543675923)) (node (lf 16980123837) (lf 954868679756595264) (lf 16980123837) (lf 16980123837)) (lf 123709958095064) (lf 3539285)) (node (node (lf 122606218043535) (lf 1008893184392675358) (lf 122606218043535) (lf 122606218043535)) (node (lf 40136939708425) (lf 127552476479496) (lf 40136939708425) (lf 40136939708425)) (lf 15772246187) (lf 1134986279256612880)) (node (node (lf 7315234859) (lf 864791188308672556) (lf 7315234859) (lf 7315234859)) (node (lf 1744981) (lf 129753513033766) (lf 1744981) (lf 1744981)) (lf 7986896983) (lf 100060793061411)))) (node (node (node (node (lf 1597587) (lf 918844288233209928) (lf 1597587) (lf 1597587)) (node (lf 1071961176664227982) (lf 963882476215304236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002018649834291348) (lf 1900648) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1693418338057388088)) (node (node (lf 3020038157) (lf 810727101253910544) (lf 3020038157) (lf 3020038157)) (node (lf 3825655861) (lf 963869282075787316) (lf 3825655861) (lf 3825655861)) (lf 1728715) (lf 3211569)) (node (node (lf 1237015) (lf 810734797835304990) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 8265105227498765598796) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315693605) (lf 3228003)) (node (node (lf 125355399856260) (lf 1135002771930857512) (lf 125355399856260) (lf 125355399856260)) (node (lf 972888033719779464) (lf 1163278) (lf 972888033719779464) (lf 972888033719779464)) (lf 7449927759) (lf 95668450738216))) (node (node (node (lf 13221601413) (lf 963882476215304259) (lf 13221601413) (lf 13221601413)) (node (lf 12282405043) (lf 7896017207143898185774) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 8560262117887677497380) (lf 122610110881943) (lf 122610110881943)) (lf 16980385985)) (node (node (lf 43432789794827) (lf 6715425569931664982032) (lf 43432789794827) (lf 43432789794827)) (node (lf 105565532897460) (lf 7822320307239519846454) (lf 105565532897460) (lf 105565532897460)) (lf 14832804045) (lf 3506497)) (node (node (lf 963870386419851410) (lf 7084360459103108497438) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 125907840344261) (lf 81372987424776) (lf 125907840344261) (lf 125907840344261)) (lf 7047274567) (lf 3187075)) (node (node (lf 31338833174565) (lf 963880277192015912) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871749) (lf 108861583835156) (lf 130305886871749) (lf 130305886871749)) (lf 16577896691) (lf 123156241842220))) (node (node (node (lf 13355835527) (lf 963886874261880867) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025301) (lf 9298023799943902789678) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 8560262128882793775160) (lf 5973401685) (lf 5973401685)) (lf 3547567)) (node (node (lf 9346855575561) (lf 864770298527350800) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548349) (lf 9298167919530025418806) (lf 1548349) (lf 1548349)) (lf 15101321375) (lf 3359055)) (node (node (lf 1261056277933637640) (lf 864777995108745246) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 98531217821732469624815622) (lf 8560027915313891016712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1908841) (lf 112163272884259)) (node (node (lf 7046897705) (lf 963865983540641836) (lf 7046897705) (lf 7046897705)) (node (lf 12322920488879339945998) (lf 9076626829067826954262) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 139104664330421) (lf 963877534318641198))) (node (node (node (lf 109960827576452) (lf 6641539514444890226704) (lf 109960827576452) (lf 109960827576452)) (node (lf 101717107957927) (lf 9297978767246163886132) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509769) (lf 127556637229126) (lf 123709622509769) (lf 123709622509769)) (lf 3473693)) (node (node (lf 14161191059) (lf 1134986279256702992) (lf 14161191059) (lf 14161191059)) (node (lf 4362592303) (lf 7896161332227578953792) (lf 4362592303) (lf 4362592303)) (lf 1990885) (lf 3490135)) (node (node (lf 122058542669966) (lf 9298122870339612098590) (lf 122058542669966) (lf 122058542669966)) (node (lf 57730333745221) (lf 8560262102494514708488) (lf 57730333745221) (lf 57730333745221)) (lf 68726792478765) (lf 783715955963707422)) (node (node (lf 59926403915789) (lf 963870381587218476) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327403610133) (lf 108863999754296) (lf 64327403610133) (lf 64327403610133)) (lf 135805189939383) (lf 1135007169977434147))))) (node (node (node (node (node (lf 1138821) (lf 105558351282211) (lf 1138821) (lf 1138821)) (node (lf 91277957943849737030778894) (lf 105558351282220) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311307530437) (lf 135252279214136) (lf 119311307530437) (lf 119311307530437)) (lf 7986913385)) (node (node (lf 9597722763) (lf 7822131135164449013776) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669479) (lf 7896071253637961613364) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866671304) (lf 129756868477016) (lf 123159866671304) (lf 123159866671304)) (lf 3440927)) (node (node (lf 172051) (lf 9298122862643030704144) (lf 172051) (lf 172051)) (node (lf 516151) (lf 9298167925027583557696) (lf 516151) (lf 516151)) (lf 1892547) (lf 3539291)) (node (node (lf 417827) (lf 109955994976296) (lf 417827) (lf 417827)) (node (lf 12101532535098123517960) (lf 91268860657676) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 16980484331) (lf 900806791725080606))) (node (node (node (lf 2483101701) (lf 963880277192015907) (lf 2483101701) (lf 2483101701)) (node (lf 4362461225) (lf 123151745400876) (lf 4362461225) (lf 4362461225)) (node (lf 65426781003847) (lf 127557845188696) (lf 65426781003847) (lf 65426781003847)) (lf 1711436585126035516)) (node (node (lf 112709673787531) (lf 954842291477250064) (lf 112709673787531) (lf 112709673787531)) (node (lf 466999) (lf 9298122882434240004148) (lf 466999) (lf 466999)) (lf 8389402717) (lf 3424565)) (node (node (lf 5838659591) (lf 954849988058644510) (lf 5838659591) (lf 5838659591)) (node (lf 581699) (lf 1008923970718318670) (lf 581699) (lf 581699)) (lf 16443580645) (lf 3211625)) (node (node (lf 88859811084653856798556166) (lf 1135006070465789992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 7969669061156398088212) (lf 5302231115) (lf 5302231115)) (lf 16040911023) (lf 138549404860456))) (node (node (node (lf 1543626759) (lf 1135019264605519939) (lf 1543626759) (lf 1543626759)) (node (lf 8929043885775664726162) (lf 7527091332868290822190) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804653068487) (lf 135251071254566) (lf 135804653068487) (lf 135804653068487)) (lf 3195139)) (node (node (lf 87420906365067) (lf 7822230214356251344912) (lf 87420906365067) (lf 87420906365067)) (node (lf 516157) (lf 7896125297933001785398) (lf 516157) (lf 516157)) (lf 6510338135) (lf 3227973)) (node (node (lf 5972877333) (lf 7896017198347805163550) (lf 5972877333) (lf 5972877333)) (node (lf 117111747289221) (lf 7969669054559328321544) (lf 117111747289221) (lf 117111747289221)) (lf 6912794663) (lf 3441021)) (node (node (lf 7046766631) (lf 138546787237928) (lf 7046766631) (lf 7046766631)) (node (lf 130305886822541) (lf 9076770943156391444500) (lf 130305886822541) (lf 130305886822541)) (lf 2007157) (lf 810743593928343587))) (node (node (node (lf 1122313) (lf 1135023667417153620) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759956) (lf 9298077843139431333934) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288981) (lf 9076897063737167347768) (lf 6510288981) (lf 6510288981)) (lf 3522827)) (node (node (lf 79724190736521) (lf 900799095546380304) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074925) (lf 8265042170506912530496) (lf 4094074925) (lf 4094074925)) (lf 1585320401457348696) (lf 3227987)) (node (node (lf 156136825651212) (lf 7822320294045380313118) (lf 156136825651212) (lf 156136825651212)) (node (lf 963880284776317062) (lf 9002758780282980319240) (lf 963880284776317062) (lf 963880284776317062)) (lf 128108541542600) (lf 878307490117713936)) (node (node (lf 3154468875) (lf 900818886352863276) (lf 3154468875) (lf 3154468875)) (node (lf 14430150867) (lf 118758262374436) (lf 14430150867) (lf 14430150867)) (lf 2023543) (lf 963869282075574307)))) (node (node (node (node (lf 1138823) (lf 963875879145463872) (lf 1138823) (lf 1138823)) (node (lf 131404458746023) (lf 1135012667535654956) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311307415701) (lf 127556503011396) (lf 119311307415701) (lf 119311307415701)) (lf 7986815033)) (node (node (lf 13624270987) (lf 783705503087001616) (lf 13624270987) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 8265042163909842763828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 134155988795496) (lf 680011) (lf 680011)) (lf 3195173)) (node (node (lf 5704687637) (lf 864777994169024542) (lf 5704687637) (lf 5704687637)) (node (lf 12953575607) (lf 9298113886230101524552) (lf 12953575607) (lf 12953575607)) (lf 1990851) (lf 3440993)) (node (node (lf 1466531) (lf 123151745122344) (lf 1466531) (lf 1466531)) (node (lf 119310502125705) (lf 129751768203276) (lf 119310502125705) (lf 119310502125705)) (lf 15906676941) (lf 954849988058832926))) (node (node (node (lf 4630814725) (lf 1008916274136809539) (lf 4630814725) (lf 4630814725)) (node (lf 3020234769) (lf 1135024762163740716) (lf 3020234769) (lf 3020234769)) (node (lf 103367511432038939215151174) (lf 135256305746036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1139544861982818492)) (node (node (lf 112159850864778) (lf 6641611572038928285712) (lf 112159850864778) (lf 112159850864778)) (node (lf 3825639465) (lf 864791189248278582) (lf 3825639465) (lf 3825639465)) (lf 761941) (lf 3391803)) (node (node (lf 118209782145171) (lf 6641611579735509680158) (lf 118209782145171) (lf 118209782145171)) (node (lf 1630403) (lf 9298122900026426048596) (lf 1630403) (lf 1630403)) (lf 15906676933) (lf 3211631)) (node (node (lf 127005338427527) (lf 1008906378532012072) (lf 127005338427527) (lf 127005338427527)) (node (lf 13758980235) (lf 1212436) (lf 13758980235) (lf 13758980235)) (lf 1958121) (lf 98966985670700))) (node (node (node (lf 4765048839) (lf 117653516173347) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593222676) (lf 9297978763947629002798) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8191327264458147414166) (lf 7969885253729721565240) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293443)) (node (node (lf 96217938927759) (lf 7379517363785671557136) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564861) (lf 963870381587415094) (lf 1564861) (lf 1564861)) (lf 6376054863) (lf 3211591)) (node (node (lf 3825377289) (lf 7527091324072197799966) (lf 3825377289) (lf 3825377289)) (node (lf 8412634141899923931268) (lf 107761266884616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577847527) (lf 3359103)) (node (node (lf 3825541157) (lf 1135024762163740712) (lf 3825541157) (lf 3825541157)) (node (lf 1062962225558880396) (lf 118757322850326) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8389566517) (lf 819750794189783086))) (node (node (node (lf 79791760605864921497911300) (lf 1135024766928781398) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1499191) (lf 8265096203806836424750) (lf 1499191) (lf 1499191)) (node (lf 729173) (lf 129755526299716) (lf 729173) (lf 729173)) (lf 3408145)) (node (node (lf 9731948680) (lf 7822338300747308433424) (lf 9731948680) (lf 9731948680)) (node (lf 8389107757) (lf 7896125303430559924288) (lf 8389107757) (lf 8389107757)) (lf 193520556802136) (lf 3375445)) (node (node (lf 1288081174635470870) (lf 7896125284738862252062) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1646665) (lf 107761266884616) (lf 1646665) (lf 1646665)) (lf 15906726091) (lf 954842291477438480)) (node (node (lf 1053937981793255562) (lf 963869282075574316) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430134419) (lf 101166210285606) (lf 14430134419) (lf 14430134419)) (lf 974903) (lf 864791194952532022)))) (node (node (node (node (lf 1204363) (lf 1135012667535679552) (lf 1204363) (lf 1204363)) (node (lf 1071961176664260774) (lf 1135017065582231596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406036) (lf 127556637229126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7852466233)) (node (node (lf 1140957195) (lf 1008885487810969616) (lf 1140957195) (lf 1140957195)) (node (lf 9076653869361651826838) (lf 8265060178308352278580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 9076897090125446414440) (lf 1810635) (lf 1810635)) (lf 3309863)) (node (node (lf 116558232961156) (lf 1008893184392364062) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819292319) (lf 954875276826361932) (lf 12819292319) (lf 12819292319)) (lf 7047258149) (lf 3539297)) (node (node (lf 88255274414894044026257412) (lf 954858784151683112) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595131529) (lf 8707691942095406694412) (lf 128106595131529) (lf 128106595131529)) (lf 1957999) (lf 1134993975838007326))) (node (node (node (lf 13221568645) (lf 112163272900684) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 7527082325669036064814) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 9002758795676143108132) (lf 119311441748167) (lf 119311441748167)) (lf 1720439936224313406)) (node (node (lf 43432789811215) (lf 7822203192758487072784) (lf 43432789811215) (lf 43432789811215)) (node (lf 532537) (lf 9298023804341949300790) (lf 532537) (lf 532537)) (lf 15101305045) (lf 3375425)) (node (node (lf 118209782145159) (lf 7895990176750040891422) (lf 118209782145159) (lf 118209782145159)) (node (lf 97926681079912863791333380) (lf 5534689829625983565832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15369543845) (lf 3252619)) (node (node (lf 1035927981061849222) (lf 963875879145439272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 101165002326036) (lf 59928551661581) (lf 59928551661581)) (lf 7986913395) (lf 109964249595948))) (node (node (node (lf 13355786375) (lf 123158389325902) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447589) (lf 7822284274044454305838) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 129754720993336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3449251)) (node (node (lf 783705509597364358) (lf 9297978747454954586128) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564843) (lf 8265096208204882935862) (lf 1564843) (lf 1564843)) (lf 6375989279) (lf 3244363)) (node (node (lf 1261038683465875464) (lf 9297978755151535980574) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 47834058006599) (lf 127552476479496) (lf 47834058006599) (lf 47834058006599)) (lf 16577781927) (lf 3473791)) (node (node (lf 57728185999397) (lf 864786790262095916) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028197556239) (lf 7305739397988488773654) (lf 61028197556239) (lf 61028197556239)) (lf 134706483601589) (lf 954858784151855150))) (node (node (node (lf 900799099506311300) (lf 711647908646338576) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93696104730989123407855638) (lf 7527091336166825705524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729161) (lf 8781623064364780814404) (lf 729161) (lf 729161)) (lf 3375389)) (node (node (lf 3422724115) (lf 954842291477528592) (lf 3422724115) (lf 3422724115)) (node (lf 16980091061) (lf 963875879145553984) (lf 16980091061) (lf 16980091061)) (lf 106994141370981130044981282) (lf 3359063)) (node (node (lf 104464276177038) (lf 1134993975838097438) (lf 104464276177038) (lf 104464276177038)) (node (lf 57730333745223) (lf 130851011411976) (lf 57730333745223) (lf 57730333745223)) (lf 1071986469458493610) (lf 89620801191966)) (node (node (lf 3020201997) (lf 900819985864507436) (lf 3020201997) (lf 3020201997)) (node (lf 64327135158341) (lf 130853024677926) (lf 64327135158341) (lf 64327135158341)) (lf 7986798679) (lf 954863182198366262)))) (node (node (node (node (lf 7158066364012550996100) (lf 109964249645128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 1008918473160097836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 1933420) (lf 1761367) (lf 1761367)) (lf 1693417238545760312)) (node (node (lf 5167521805) (lf 819734300642869264) (lf 5167521805) (lf 5167521805)) (node (lf 3825655861) (lf 1008905279020580916) (lf 3825655861) (lf 3825655861)) (lf 122060556353738) (lf 3277107)) (node (node (lf 2080563219) (lf 819741997224263710) (lf 2080563219) (lf 2080563219)) (node (lf 12953559225) (lf 9298122895628379537484) (lf 12953559225) (lf 12953559225)) (lf 7852564549) (lf 3260771)) (node (node (lf 1026919682161262724) (lf 864790088797028392) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1044945627757707400) (lf 130851414065166) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7449927727) (lf 98966985670696))) (node (node (node (lf 11074183301) (lf 963882483530252364) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 8264952088618760306734) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 101166210285606) (lf 135804250415303) (lf 135804250415303)) (lf 1843393)) (node (node (lf 25840603750407) (lf 7084360451406527102992) (lf 25840603750407) (lf 25840603750407)) (node (lf 105565532897460) (lf 7896107283534492270646) (lf 105565532897460) (lf 105565532897460)) (lf 16980353237) (lf 3522881)) (node (node (lf 963870385950048390) (lf 7379508364282998194206) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 112713432342661) (lf 7969660047360073564168) (lf 112713432342661) (lf 112713432342661)) (lf 7986864231) (lf 3219847)) (node (node (lf 22542605918217) (lf 1008916274136809512) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 127553281785876) (lf 112713566560397) (lf 112713566560397)) (lf 16443662547) (lf 123151745310764))) (node (node (node (lf 11208417415) (lf 963886874261880899) (lf 11208417415) (lf 11208417415)) (node (lf 134702859460757) (lf 7822320302841473335342) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288983) (lf 9002983986652628320312) (lf 6510288983) (lf 6510288983)) (lf 3383707)) (node (node (lf 1140973581) (lf 7822284257551779889168) (lf 1140973581) (lf 1140973581)) (node (lf 4362575925) (lf 7527172407557188288576) (lf 4362575925) (lf 4362575925)) (lf 14967038111) (lf 3408207)) (node (node (lf 1261056277933621256) (lf 7822284265248361283614) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 127008023060679) (lf 9002749773083725561864) (lf 127008023060679) (lf 127008023060679)) (lf 7047028777) (lf 711647910458277904)) (node (node (lf 7046766601) (lf 1008901980485435436) (lf 7046766601) (lf 7046766601)) (node (lf 100949364644899552838074382) (lf 118757322850326) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1135041812513980628) (lf 1008901980485607470))) (node (node (node (lf 1006739467) (lf 6715326490739862650896) (lf 1006739467) (lf 1006739467)) (node (lf 101717107957911) (lf 7379562419573154644020) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622493385) (lf 130855172161606) (lf 123709622493385) (lf 123709622493385)) (lf 3490077)) (node (node (lf 12013723795) (lf 7896161305839299887120) (lf 12013723795) (lf 12013723795)) (node (lf 4362592287) (lf 8265096213702441074752) (lf 4362592287) (lf 4362592287)) (lf 1876163) (lf 3359067)) (node (node (lf 999903581552427150) (lf 9298167906335885885470) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 48933166948361) (lf 81373255860236) (lf 48933166948361) (lf 48933166948361)) (lf 68726792429645) (lf 819741997224189982)) (node (node (lf 1433647) (lf 1008906378532012076) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 1507384) (lf 64327135043605) (lf 64327135043605)) (lf 135805928259798) (lf 1135007169977540662))))) (node (node (node (node (node (lf 1204357) (lf 107215269249088) (lf 1204357) (lf 1204357)) (node (lf 96218744414351) (lf 954868679756480556) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771155) (lf 108864805060676) (lf 134704738771155) (lf 134704738771155)) (lf 7986913369)) (node (node (lf 11476770955) (lf 8264852992934283558928) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669463) (lf 8265006135112823734324) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 130856380121176) (lf 778333) (lf 778333)) (lf 3490079)) (node (node (lf 172037) (lf 9298167898639304491024) (lf 172037) (lf 172037)) (node (lf 4228243487) (lf 963880277192065096) (lf 4228243487) (lf 4228243487)) (lf 1892515) (lf 3318163)) (node (node (lf 1351843) (lf 112155286667304) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 101164465455116) (lf 128106595147973) (lf 128106595147973)) (lf 15906726093) (lf 900827138461597726))) (node (node (node (lf 1409392645) (lf 963880277192015939) (lf 1409392645) (lf 1409392645)) (node (lf 3154452497) (lf 138546787237932) (lf 3154452497) (lf 3154452497)) (node (lf 47834326425623) (lf 129756868477016) (lf 47834326425623) (lf 47834326425623)) (lf 14020088509751603462204)) (node (node (lf 112709673787525) (lf 963849490866208784) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362543157) (lf 9298167918430513791028) (lf 4362543157) (lf 4362543157)) (lf 794717) (lf 3408183)) (node (node (lf 5838921751) (lf 963857187447603230) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 1135024762163740750) (lf 614467) (lf 614467)) (lf 15638241477) (lf 3244397)) (node (node (lf 88859811120682653817520134) (lf 864791188308672552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214667) (lf 90169885884436) (lf 5302214667) (lf 5302214667)) (lf 131407344877742) (lf 138551552344104))) (node (node (node (lf 2617368583) (lf 1135019269370642508) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 819750794927980590) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 8560262118987189125158) (lf 122609976533143) (lf 122609976533143)) (lf 3219847)) (node (node (lf 96216999387275) (lf 7896017190651223769104) (lf 96216999387275) (lf 96216999387275)) (node (lf 516147) (lf 8265060179407863906358) (lf 516147) (lf 516147)) (lf 6510338127) (lf 3293509)) (node (node (lf 3825393673) (lf 8264952079822667284510) (lf 3825393673) (lf 3825393673)) (node (lf 125908377182341) (lf 90169080578056) (lf 125908377182341) (lf 125908377182341)) (lf 16577798375) (lf 3473789)) (node (node (lf 31338833174537) (lf 963886874261880872) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629901) (lf 101165136543766) (lf 130306960629901) (lf 130306960629901)) (lf 8389566579) (lf 810743601377476654))) (node (node (node (lf 2751602697) (lf 1008923970718318659) (lf 2751602697) (lf 2751602697)) (node (lf 9002839869819446395028) (lf 954858784151945262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288981) (lf 108864805060676) (lf 6510288981) (lf 6510288981)) (lf 3244301)) (node (node (lf 79724123619464) (lf 7896107262643771342864) (lf 79724123619464) (lf 79724123619464)) (node (lf 499765) (lf 9298059838636526469184) (lf 499765) (lf 499765)) (lf 1585320401457348696) (lf 3277139)) (node (node (lf 1279072875734794252) (lf 7896107270340352737310) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1035937878814244998) (lf 101164197019656) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7449976939) (lf 900827137522073616)) (node (node (lf 90068884478223274941366282) (lf 918833285130780716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16309199059) (lf 127554355527716) (lf 16309199059) (lf 16309199059)) (lf 974963) (lf 1008905279020490804)))) (node (node (node (node (lf 1204359) (lf 963877535526600768) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 109956397858860) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 134153572876356) (lf 134704470204565) (lf 134704470204565)) (lf 7986683961)) (node (node (lf 13624500363) (lf 819734300642836496) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925158) (lf 9298059832039456702516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154291384394) (lf 9003056061838852423768) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3326245)) (node (node (lf 117110136283283) (lf 86866653413406) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953575599) (lf 8265105225299742343240) (lf 12953575599) (lf 12953575599)) (lf 1990819) (lf 3473761)) (node (node (lf 29140078370853) (lf 138546786959400) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147913) (lf 6789140486433576091660) (lf 128106595147913) (lf 128106595147913)) (lf 16980484301) (lf 963857187447791646))) (node (node (node (lf 9463472261) (lf 1008916280780783688) (lf 9463472261) (lf 9463472261)) (node (lf 4362444817) (lf 1135030259721961516) (lf 4362444817) (lf 4362444817)) (node (lf 103366625961301253300994070) (lf 6789149506826970382372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 210014640652382)) (node (node (lf 112159649513604) (lf 6715398548333900709904) (lf 112159649513604) (lf 112159649513604)) (node (lf 466997) (lf 7822284278442500816950) (lf 466997) (lf 466997)) (lf 8389369933) (lf 3506491)) (node (node (lf 100615985488007) (lf 6715398556030482104350) (lf 100615985488007) (lf 100615985488007)) (node (lf 1663171) (lf 9298167936022699835476) (lf 1663171) (lf 1663171)) (lf 15906676901) (lf 3285391)) (node (node (lf 819750800901554310) (lf 918839882200645672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053954476615417994) (lf 118757188632596) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1941737) (lf 100066497314860))) (node (node (node (lf 9597689991) (lf 117653516173379) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740197) (lf 7379562416274619760686) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 9076689898154307928120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326211)) (node (node (lf 96217938911371) (lf 7527091316375616405520) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548467) (lf 1008906378532208694) (lf 1548467) (lf 1548467)) (lf 778327) (lf 3293511)) (node (node (lf 5972860937) (lf 819741998834958366) (lf 5972860937) (lf 5972860937)) (node (lf 8412670170696942895236) (lf 108860778528776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040911047) (lf 3383707)) (node (node (lf 2751766537) (lf 1135030259721961512) (lf 2751766537) (lf 2751766537)) (node (lf 1062970472097464460) (lf 135249997512726) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7852433461) (lf 864786796906020910))) (node (node (node (lf 110510650499207) (lf 1135030262339436640) (lf 110510650499207) (lf 110510650499207)) (node (lf 65424767508503) (lf 8265105211006091182126) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288969) (lf 130855037943876) (lf 6510288969) (lf 6510288969)) (lf 3375385)) (node (node (lf 9731932296) (lf 7896125277042280857616) (lf 9731932296) (lf 9731932296)) (node (lf 1024061) (lf 8265060184905422045248) (lf 1024061) (lf 1024061)) (lf 15101321433) (lf 3391829)) (node (node (lf 1288081174635470862) (lf 9298077834343338311710) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 48933166964805) (lf 108860778528776) (lf 48933166964805) (lf 48933166964805)) (lf 15906726059) (lf 963849490866135056)) (node (node (lf 3020251173) (lf 1008905279020367916) (lf 3020251173) (lf 3020251173)) (node (lf 16309182611) (lf 1359910) (lf 16309182611) (lf 16309182611)) (lf 7986798679) (lf 878307492667850806)))) (node (node (node (node (lf 1597579) (lf 1135014321366990912) (lf 1597579) (lf 1597579)) (node (lf 1071952929991475342) (lf 112155421147180) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9002984002601856041108) (lf 135253218738246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7047159865)) (node (node (lf 3020005387) (lf 1134986279256391696) (lf 3020005387) (lf 3020005387)) (node (lf 9076653868811560468630) (lf 9298077846437966217268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827027) (lf 3244331)) (node (node (lf 116560313360530) (lf 1134993975837786142) (lf 116560313360530) (lf 116560313360530)) (node (lf 12819226783) (lf 1008918473160114252) (lf 12819226783) (lf 12819226783)) (lf 7852630117) (lf 3162467)) (node (node (lf 98967120789636) (lf 963865983540641832) (lf 98967120789636) (lf 98967120789636)) (node (lf 128107668906121) (lf 118756651761676) (lf 128107668906121) (lf 128107668906121)) (lf 7449960527) (lf 1135014319085289502))) (node (node (node (lf 10000375941) (lf 954875276826345539) (lf 10000375941) (lf 10000375941)) (node (lf 3691421747) (lf 810743595673223214) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 8560118002699601379364) (lf 119311441748119) (lf 119311441748119)) (lf 2072801)) (node (node (lf 43433863553039) (lf 8264925050528321617936) (lf 43433863553039) (lf 43433863553039)) (node (lf 466985) (lf 7527172402059630149686) (lf 466985) (lf 466985)) (lf 15101305037) (lf 3408193)) (node (node (lf 819742003734659206) (lf 8264925058224903012382) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97926681115941660810297348) (lf 81372987424776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9003074085041038983332) (lf 3424633)) (node (node (lf 8486322024707295297670) (lf 1008911876090232872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249052438445024641036) (lf 7969822183543728963604) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 7852679251) (lf 116553870237740))) (node (node (node (lf 10134610055) (lf 138546787237955) (lf 10134610055) (lf 10134610055)) (node (lf 101716973625493) (lf 7896071250339426730030) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 134152767569976) (lf 1777753) (lf 1777753)) (lf 3482023)) (node (node (lf 783713206178758790) (lf 7379562399781945344016) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466539) (lf 8265105215404137693238) (lf 1466539) (lf 1466539)) (lf 778271) (lf 3293515)) (node (node (lf 1261056277933637652) (lf 7379562407478526738462) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 47834057990151) (lf 129751499767816) (lf 47834057990151) (lf 47834057990151)) (lf 15503777959) (lf 3506559)) (node (node (lf 57727112224777) (lf 900815587817930796) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197523471) (lf 101165136543766) (lf 61028197523471) (lf 61028197523471)) (lf 139104664461525) (lf 963865983540641827))) (node (node (node (lf 109960357789828) (lf 711647908914774032) (lf 109960357789828) (lf 109960357789828)) (node (lf 93696104703966975552176150) (lf 7896026217641687826484) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622509781) (lf 9076770969544670511172) (lf 123709622509781) (lf 123709622509781)) (lf 3391773)) (node (node (lf 3422740499) (lf 963849490866487312) (lf 3422740499) (lf 3422740499)) (node (lf 1564735) (lf 1008911876090347584) (lf 1564735) (lf 1564735)) (lf 1892581) (lf 3408215)) (node (node (lf 122056462221454) (lf 7896161313535881281566) (lf 122056462221454) (lf 122056462221454)) (node (lf 48933166964745) (lf 134149546344456) (lf 48933166964745) (lf 48933166964745)) (lf 1941613) (lf 89620801224734)) (node (node (lf 7315234853) (lf 918834384642424876) (lf 7315234853) (lf 7315234853)) (node (lf 64327403610181) (lf 134151559610406) (lf 64327403610181) (lf 64327403610181)) (lf 7986667575) (lf 1008906378532118582)))) (node (node (node (node (lf 1089541) (lf 954873077803057187) (lf 1089541) (lf 1089541)) (node (lf 3154485289) (lf 1135019264605519916) (lf 3154485289) (lf 3154485289)) (node (lf 65426915254343) (lf 1949806) (lf 65426915254343) (lf 65426915254343)) (lf 2072701)) (node (node (lf 5167489029) (lf 864770297587662864) (lf 5167489029) (lf 5167489029)) (node (lf 4362543159) (lf 8265096207105371308084) (lf 4362543159) (lf 4362543159)) (lf 1810525) (lf 3326259)) (node (node (lf 2080563207) (lf 864777994169057310) (lf 2080563207) (lf 2080563207)) (node (lf 106115624304824) (lf 9298167931624653324364) (lf 106115624304824) (lf 106115624304824)) (lf 7852564517) (lf 3309923)) (node (node (lf 1026919682161262724) (lf 98961281417256) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1044953874296258696) (lf 101164599672846) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7449731119) (lf 100066497314856))) (node (node (node (lf 13221666949) (lf 1008918477656555596) (lf 13221666949) (lf 13221666949)) (node (lf 16308936883) (lf 9297969756748374245422) (lf 16308936883) (lf 16308936883)) (node (lf 119311441649815) (lf 8560118003799113007142) (lf 119311441649815) (lf 119311441649815)) (lf 16913268928)) (node (node (lf 43432789794823) (lf 7379508356586416799760) (lf 43432789794823) (lf 43432789794823)) (node (lf 12416630964) (lf 8265042165009354391606) (lf 12416630964) (lf 12416630964)) (lf 16980353229) (lf 3547567)) (node (node (lf 963870386419851398) (lf 7527082316872943042590) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 117111478853765) (lf 82472499068936) (lf 117111478853765) (lf 117111478853765)) (lf 7449927751) (lf 3375485)) (node (node (lf 57727112241189) (lf 1008918473160097832) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 134150351650836) (lf 130305886871693) (lf 130305886871693)) (lf 16577880243) (lf 123158389325868))) (node (node (node (lf 13355901063) (lf 1008922871206674499) (lf 13355901063) (lf 13355901063)) (node (lf 134702322458773) (lf 7896107279136445759534) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 9076770962947600744504) (lf 6510288983) (lf 6510288983)) (lf 3178761)) (node (node (lf 1140973577) (lf 7896071233846752313360) (lf 1140973577) (lf 1140973577)) (node (lf 4362575917) (lf 900825483825446976) (lf 4362575917) (lf 4362575917)) (lf 123160269340830) (lf 3457359)) (node (node (lf 156134677839884) (lf 7896071241543333707806) (lf 156134677839884) (lf 156134677839884)) (node (lf 118210990497927) (lf 91268592222216) (lf 118210990497927) (lf 118210990497927)) (lf 13282128667113555558440) (lf 89619861667856)) (node (node (lf 57728185999369) (lf 1135002771930857516) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 91270471270436) (lf 1728595) (lf 1728595)) (lf 1135041812513980596) (lf 1135002774548742190))) (node (node (node (lf 5033271307) (lf 7084261372214724771856) (lf 5033271307) (lf 5033271307)) (node (lf 105015777091751) (lf 7527136372163099492404) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866687700) (lf 134153707094086) (lf 123159866687700) (lf 123159866687700)) (lf 3522845)) (node (node (lf 14161207443) (lf 8265096187314162008080) (lf 14161207443) (lf 14161207443)) (node (lf 532543) (lf 9298113881832055013440) (lf 532543) (lf 532543)) (lf 1876131) (lf 3391835)) (node (node (lf 303139) (lf 95660598984744) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 81373255860236) (lf 57729259970569) (lf 57729259970569)) (lf 68726792429613) (lf 864780749256523806)) (node (node (lf 3154436111) (lf 1135007169977434156) (lf 3154436111) (lf 3154436111)) (node (lf 102762974726248130400632900) (lf 118759604551736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 135805928259766) (lf 900825483422752832))))))
set_option maxRecDepth 524288 in
private def p22077 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6240d7434b86560d2a1a8c32b06a10da61968368848b063412243f186620fc20cbc187032d1c5e1778716869b0cac1a6434986560d22683c05d1a0d35c602e8d7099ef018467b4d0f8656343a6d8c2d705aa0a3a6d7c189027603340d7425384a60b626d6c05519f536ae2a78d0a9aff01cc01a8398841b14b46bf41b580a606246a28551041208340da4d7580a635d26d4c3ad079d06d60da8da784f60b622a6c54d0876337a6d2c54d0bf9368e01a83930529368604680d49a4f13246934d9f80e6001406a4d0783120a2c6834d9d83120a142aa81b09aeb06246ba443d8aa610f2377c7430ddd33e60308cf8866f0c8c19b4d5980ba06241458d5899e306246784d6b830235aa678c28319e1366e02d8cfa9aeb15546ba472d8aaa17f2222c03f0161110e22284428e33168427a872d0e7a1c626ccc4bb0829365e2b385a09b2b07e428c83b50b05364e01880768d571d3c35582ca9b23151c2b284fb0bfd363e29f83d706b10d9e1968549071e0d9a6c6c18919e1106e0188072882f105c249841a869f0cac1a74d8b85ae084a6c4c2d10425361e2b284fb0bf936162a583951aed35fe195803b1afd360e2208d81850e04ea2c1c5670b0535fe1e2834c9afb0f0c1de849c8887110c24e4d6f808635ba6bdc189036935e62a483871aef149c2b24d75850a06d26b9c1eb05b1069e0c08545034d35c62a58d1e9adf0c942a1841f06b5102e00180130a62102c1a746cd8d861b326b6c499079110ee28485a6886f10ec21b849c9ad708040d244538a121772228c451092e114a680c0611a0134f6298840b1a79198e3838662852b014403b429385260b4c14a4d698a4a1592334c7350cd1359e0038003026d3596001813886c70cb41b1426b80b60d9a133c26b059e099a6b1c4b51ac313642794cf180c233c221ec43d06c504fe09f8ba9029e2ffa09fc14d02a62eba09dc13f001e04ea0eac1d51ac22f9c0e98c009ac3075c0ef8be083ab2d545a581d5168d357e0c38039032d35766ae8baf17fe050c5e64d5d9aba2ea40a58ba09abb05440a28bc69ab703e408945e3896a11f427945e18bc613ec2f0419f8a6a067a672c0850151338e2d385b09913136c0bd41b7862a0c5c0db4c5786260a3230bc0f90271180e3018ce31919180e3018ce51911180e30b861118ad180630085030c05330e661849c9ab315540db4d57865612d425b83508d630b2c35f86b09aab09d43a986a98e721aa26a9c4db09e535461f385c29a9f02140694c93861e0c7a632c0110a210d6619283588c273194309861118bd319663286171925353611d82d898b718243038c5a9a9700fc08a4d49831215442884d4781fe10dc1f84d458aa2014c0d94d439a86232c2e588c49a8717342e789008e9b101469e46cb80da1b2c39d865e8ddb1d343a786ec9a83003c00a80d287ff0ffc69fc7450de31ce43784d3d86560e4c01a834e9a77308c3028c208e830a9415a8aa88ca71d043298d398e16139a39bc7450c32195632a8736866b0c8c19a4d378e761b2a69acd3517e206e45f34d3583a207145ef419182fe064203ac05100e934ce15a88908b7b16f424e4d31971203745cd40b181f20452056c0ad000a02c2697c4bb06720f2a696c303024205b22ebc307018205ba2e8c5d70ba21442695c5eb0c5d1c4617685810c491aee38887130d75046637c8684822f045c003811880f7061c019853304b2067203cc07b000601e2323c03f0695191600086470c8934a62b883ae86d7017c1b54d2789d234963198d23993e1c22339c7390ce50dae19684490aa60daa690c5270691347e0c482830369347612182d89a3712ec1e74d19802a04e268bc0f902793456195818700820072689c3e50939344629683c106a1343e29a804106991b1e38386c68d1b1cf4346468f8a92342a328c6510d1d343604680d286cb0cb41b24d0b865a0d9a684c54f0aae0852680c32d1a111a066808680996b165410c46df996a1b7a684c55706cd341e2aa81b49a0b03f409b4d0381f204da680c74f0e1133fe25d841299fb154c67dc32d06d533e6196855706d533de0c48557036d33d61f284188ccf1cd433346db8e9e1b6a393c7350e4d33ce25b83ca8d871cf43614cf18aae06d237ac74f0de933be33b870a8caf195c36f4ced995a1c2a37dc7130df51be632a86f899d71a9439c86788e4b1b0c39e8724949f0bfc1848a4e99d31734174862299cf13dc2ff4ce58c262ffa671cc010c2a3092670c6590e91337e2a685fe99bb0c2c4a54cdb993e1cfa66cccad19970b9c6654cd7852e087616b821c99ab062c0c682d899a70c6c64d863299a30eb424e4ccf8c0e18146124ccd80ae034a665c4b30b9a188a664ccb70635331e35b86778e8619da662c0d102f5330e07f81788d471d0c3514cc1865e0cc424e4cbf846e092a65ec45907c2100a65dc1630c46040c2e28414997312cc0b14cb7995a1ada32ec65d0dea10c238bc4b30c451af634586918e761a4232dc65b0d79190e321871709e932d639987548d331ccc34c4cb389ae18ca658c0f9003932be1f28414995b1d0c3a04cab809e034a654c16f194f1ad4652c74f0d01328e0b78ca18eae1a1e3898686993f1d3c3a64c9d85e20c7a64dc74d0e9e1ad233ec1650cb3196433e4c99898e13a264bc4a705c2058a276c3ab079113ae276848709d5) (ReplayFast.packedGroup 6 0x9da0dbc1b702f1103e01f840e9dbb00b429083369a2f014468b4edb8006342a76cc05701ad06460168521032131960098c649daf144c19a4ed580723b4e297819a9d7f3afc6dc4ed1806e02a2767c02f015d3b3626b816e9d97000c06b4ec980b2035a719c4b31c653b1e2eb8ec5994e0c6a6e6c0611b99390e26b8e43194234b26b7c10d03251b2e02186cb1add3b0e28485929d8315ac6a447298a02164a363c7290d8e0cd2367c6cf0e613afe1418d669d13132c7444ebd8a9606ca75dc1b917c53ae617e831a9d6f02840b24eb58b0e16342884eb386620cb42264eb18a5a14ac2084eaf894e389a756c12b026200722e8c58f097e0f9423c83391d16104427685d09d57132425386d49d53114422a83e509093a9e1f2847908253a960f482189d470cac19783c88b17162c2c285109d43174c2ec85109d3f13247288d2309cd3a7618a84dd026605e274dc3a10736152467d4e99894e3a1274bc315025e05d274ac4a71d0a3a4e67784e69d23131c747c4a71d0a3a3667784e89d1715841ae83989d1305bc743c68109cd3a16175809b02c93a0e27b85011d03164c2d84e7f812602cc075421b8ada0eba10bc21b05aa085a388c4a30ca61c4273ec58f079139362688e4c9cf717941474db19b62085273cc6f7195a387a73bc4a519d139d61f681009ce701640d74cb3861632ca738c2e5031e0ab41264e37820638da737c1a9057d39b60f782489cd71cdc38b4e698c6a32840b84cb5816632d20ccc52f0331399e66d8e209cc7398c67081669ccb17341264e638b0212bc3134e61895e1c42218c3e108b210c272fc1a918ad397617f8e3b899e38ea72dc5c50e2d39662f58e5785fe18c272ac74b1c3d394e37d84309ca313247024e4f8bda1862726c30b1c75392e25b84f29c930ccc2084e4789320f3a722c52d069d390e26b8e049c8314c41a64e3f87d2040271ec67f0de538ee2f586309c730f942264e378b8a0992139c1a304e52af62f585ed157938d639983ce9c670bbc3124e3180b20072717c04f01ad38b612d85e09c030c5c7004e2b8616328c3184e298b3e18ca713c10902c538966568ce88dbf18cc36f83da9c47024c0b34e218956172c3114e1f8b961c5a70ec3330206104a70dc6fb0c69386666d86229c2f186470ac6550ea5384e1f086351c231acc3ab4e0f861e0862203c407093938362fb86309c1717b409382749c13327c7024e0789a6381618285ed0c6137f66fe83b69c0704340b34e01819a32226ffc0cd043106c62a581b09bfb1b6433d46fb8df61d5a6fdc533033137e63a28df78caa18726fac2e919d204243a4865902c537ce18682b9193937c601e81969bdf046c2f282909bdb14a40cc4deb80be0d926f4c03303351c061c787009963015c65841a58a8a06926f3c085015d379626e81789bc700dc0574dd784ae045a34ac5351bad198e34a836d0cc601b26eac03d1ba9378626e817a9bbf14d46eec0410335347e02e8d1e9bb700ec1a54dd98a6a01041a84d29811234a26ebc041069d10e621c84350939191e20686469ad701046dd45418a8235aa6eac5291ba7095c0ce4dd1875615d26e7c23b052137362ab81b29b97091c0ca4dc980a601da372c6f10dc9371e299819c9b8b08ec18982909b8712442274dc1806636ea6dfc49709e51b263648651032536f61fc83369b7714a40cd4db980a201ca6dbc033032d0d9e02a836687a71a9c13a43cd879a12541e94db58ade021a6d7c4e70daa1c2a6c3c5550365090e1218d509a5707ac288440f881e0d42043c08703d9335e13e813c998b1b8c33a4c5b8a9e33ea61bc4b7079130ce0878100985f07fc0d24649806a01da061c64901851d3e01a852706991d0e2a385648e7b0c440ba46698a8e361a0e0c1c1186e071461746498cd21922366c6cd06b51cee25d873988261cd624d83ca8e671264279472f89b605da390c05506c91c0602a87008e3f0c4c66b471d81120ef4694471b8a26157a389c52d06991c1e189828e8e0b0c5464441c183b6070461947038aa206ca1b4c55706d11c062a483688dff01746d746fd8c0a316a36bc4cf1a5506560bf8194832705fc0c9435b864a0d6a0d2c18103491afe18b8cc481071afc04146898d7e1a2233fc6bf0cfd1ace38986d684731acc11c464f8d66193a34fc7070d3d1a5e38386968c9b1c1c32646cf8e0e1b3a36cc7330db11b4e39986d28da31ce436846a58e721a9236ac7430da919963a186648dc71d3c371469d8e5e1a72325c72f0c950ea639a83a883cf1cd40f346ad8e7a1ab2320c73b0c8113d639084f48dd71c7c27a46e98e3a13d2373c71b09e9123e382848e8dcb1c0424746e38dfa123a36bc703091d1b5637f848e87c71bac1f146af8dca0f8a356c6e307c51a7e37483e28d3b1b9c1f143a98daa0ea234bc6d707510b2e35782ca8ccb1ab416542398d3e08e2325c69d0471079e34b81e68107199404140018c960002324c6490001190632080008c9b1934000464f8c9e00026c7c54f06c501260248d8e9b6711dc6b141a7809a069a6b7c3771add09ae196826a836f06240db419f830e067a6a2c1891a89351e1988d469a530cbc69445d789aa175a323c32b0c8d34461958d109a430cac69041ed831607b20d9c189036506c60c481b0875f0cbc1d7419d830e06720ccc1870331066e0c3819a835f)) (q (ReplayFast.packedGroup 6 0x3fce019819c9fe3329464f8def05ae32d27f7c57707993fb617384ad021a058a65ac30b19693fae11b87510ea61a8c3548655049609d40a286189fd300c40894fe78b9a3cf27f2c4f70bbd3f8e675824a9fc3001c00780728c4f12cc17786270c2d3f7e01c8dc69fa312641e54385870a18e47e84fc9856a204a7b7c5ed1edd3ec64b0812115653e5e7cb86b49f0f327c72b4f4f95fa2bdc559846d1c0e17b470b4f4b80060452766c017001602a267fc4d7061605b265cc2f50bb612f431649c386163b321c2cfc9070a3f42368c345022233fa1c2c3851f0e0ae44e143859f0e289415c89fd1c0e1d4c3688751195a19dc7d8898d1e9612cc1778e1f1972185c7a785c50c4a28a408180930aee0f4419983391426157423a838487a312ec1e8849b08313e1e7c38fd09fbb3f0c01982609fb711d42368b0a9fb3390c4b04f879f0e3f5e1788c929fab0d741cf4fd385fe134c18d8c9b1c093f4678f8fc714153f3e2ca80b3042d3f3623c83e51f970ce467f4fc9945e08b44e749c3845a270a097c12f1cbd3f1e11689b69f8b062c0c48214994732cc18584d719453f0e130853303353f062fb86349f7f0f9423c84bb067210427dec12f025200727dccfb900ba084a138c30509ae365c138816c9387270c7b98eb69c13134c7044f4b945e27f438b873f193e3d2c7024fbb806e00e41334fb98432084c7dbc5511af5344e25d8d12968f2d545a481bf168d3ed600280729f673954017800d01513ec6033898c9f5f11b45954fad8b76339c2ee4fab87ca106420a847904193ea637d842c9f4f0fb424e4fa58d0a210e3398156907f20fc421801c9bdf135c1858ca5193e37ba299c2610a66099227ac6ab047213d277dc23b1df53e8e131852f1e550556342867302a93e863ab86349f3f0c2c7824f9d806204527cdc4bf0b1e18b27ccc7570d0e3b927cbcc9f1b2d3e5602780729f2700ec6724f9189ba05f265bccb70e2d3e3e188817a879312ec1e44f8d8216074a7c5c2b702b53e2626e813302f932761888c9c9ee719643ab4f3d9e7a3ada313c67f0c4d07260e48f7316953e1e7c38223044e26327c3c999045a27727c2c4d315ed331e663831a9f0312b47c04f7d8ac216c236fc4d30dbd3cd679a8f7c9f0712b41708f818216058a7bfc2b51efb0adc4db4f7b821632f27bcc00d035d3dde04e81609eeb0bbc1e04f7383ba070c61f4f7185de32e27b7c5eb15ad3db611d828c9ed719cc0ad4f3f85de3cfa7a1c0931e85189e3a586269ed306e45a34f6782f2015c0bd4e55805e01ca0efc051026d074e1778cb90cfe39520ddc1bb03a6071c5ef41bb969206ec5a341c983be07240e38b5483bf2fc40ef8b489ecb0c2471d4d9f809e367a7b1c05102793d860298d869ebf014c6bd4f5d8062099a7adc06908ea05727acc4d71a593d5e00181ae9eab0be414f831a82ef049c2fb8276826304c40bb4f5385c6188a7a8c5e51c4d3d3e1e08e8514393d363188f4b89a628927a4c2e1078138a62698e28938726b470389c29e8f0bf47824f459e061d626f7cd971bde05b2137c2ff04dd32d66598cb51d993cfe2598f3e9e87196430b4f41876a312279fc62519c2185a723c4911c8d09be39f874b04de3c0a796c4b305de3cf40b14e2b81a23cb22c6c58d1c553cf6670871681ab05ec04280d49e770a4402e81b29e73130424e4f378bba099279ac2b3054226b2783c4bb1e0d3cce19c83cc9e63024c30b4d2b85ae0b446954f2f85ae0b441314f2d819e0072661c179198604f22e1c23f0b853cae1318265007a066a3dfc7bb0f7e1442794c4d510a93c9e11e801c9e4b12ec19c8ee108213c8e17684b31d6e33843124f219b5a000c01a8cfb073d3c7e118822f13193c4e10a8f1304313c761d583ad03d93c6e01d83a09a57335469582d89e330bf417c89529e2f00e46dd4f1580723392789c0591af53c4611f82d89e1f0cac196839881ab05e40bd805701a93c3601d83509e17005409e4dad874236b41cc4f0980a606ba783c3390791022e04581ec9e0b02d426a816e849f093c16c4f038cb60c6a780c7170206171420b4eff85fa05ba77ec67707813bee18a82d89de30ad418d4ee189360f2275bc4b31d0938ae19d85368b47168c2d285108d970ddc3654e2789ae38aa6dec2e71c4d335e0158dbc985f03f466b4047808e30ba34fc3290d3d1abe19486ae8d3b0ca434e46ad86521ab21f1c32907c508e60c282388c97061432541e78306079a1d4c32707511a5e19386969c1b0bac75b4d9789ae3bc262ec3051c19185e1778ee0834b01340d2461380a2185a21ec32d087914fe1eb853f0406365a302c6130c0a18343058c5c858f14bc163440f8a62103a3a7c3950e9d0da60308368833f01040cf4ef98616329464f84d71de205b42f2811b089d3ade2588eb69def12c418d8cc71d6d3bd62538ef385ce11cc2738cef1d5d3bc618586309c6f0bbc2598677195a058c71b87169ddf12ac08582ef02c538362678e0c9ddb0f241e6849b01261064081815e84df135c6528c9f02da09bc31843c189620f02775c4c909cd3ba638484e69dcf131425384e69dcb1344091816c99bb0c1466e4d2389ce348c3184e31842a08640428e309dc70b8c7104ee18966059276fc09d15b90f0604e81648777109436a42c78072067213cc3bb0782127213bc279058e) (q (ReplayFast.packedGroup 6 0x17f42e585eb18591e1e40e87b5096a20a43a88f991eca1e1c70087d290530cac1988677195a3dc438b81030b8a106240ec7b5083a120a3dac4571e36206c40e84b3105242a441784e70e1619dc70687b4903b207441490a9214d2076266881ca15311dc7c688229e373c6c6d3cda7096e429e41790a1898e207278dc4b30656369c25b882f1fde139a6d3c32f06563a8c1e5857718cf024c79f43fb995a19dc19587171ee2171408183fb082e208a60bc37718cd15be0178f1a84ff09fc6d3456b8ad615bc10c4be5821626825e7c0531b252f265f281cf16a500a628c80289767428460c4bab97562f242118c169757108420f8bce87ef303c5d583f71765303e1fd83f9181d429660c90a38c16308a720c4131c821052850cc1b06ea304284fc4b509e542760e881cd18a533261778cc91c65426e1c48720866b3dcc714402980520cd2847c3e10dca32f26e9c03d1ba52f7e019805500ed0cd61da83348e6b17ac5244191887e37aa023c5450372011c35e81908a6314c465741b7850606da0ebc4bb0e6a10620e5cb4703ae072c5ef4fa18d0e3e827efc10b10863e026cac2ff094a423a367c4db062205e2363c2591fbd14fe1da80290d8e3652024c0490d9e14fa84ccbe117da06f45a55097896a10427a5c49b092a10420d9c05303653a4e0078f4a82c33a4c0b0509588e613aa181c12106062d82657c4b508ee32ba849c4b309c633b438b4fef8e1619dc65686171c66024c7f75091846e3552847c2e31dd6348c3858715195a196c7a98609063537462a483628b1316246e84ff785ba3fda846c4c508ba139a845c0591d7905c61858170a11317ac21950878612348a7bbc4b11eed417e170905ea01713248054e29861238a2757c2e71d5d00960128be29c633f14718433f867e30cc00e5085860a290283cc2e120f1310e0e881b9188534962648d2509cd420684080aea0b70cb40c4905aa1070bb43115081802a045283fc2eb02c907660ed81d9039a2d6a82fc2eb20bd41f60068003015d41ee70689f2a0f3331c0b248998a4e226283bc53106a141d66708e60a0e70bf47725071801a000c0544e87878a3a1a837cd070895037e06f8b9aa0db126c24a8414a0d70bd431650698992395a131c2d3059a098a833c3b5171103ee07d8114a0cb06e40e78b5ea0c70bfc693506185ae08ec789505f85de283282ec3b5103530ce1f48c328bab08fc2ea503f86fe31a277bc2eb1ded3b5e198850d0a0a17fc22549199c6e1c2a44cc03b069d21d617081648e4b24643928231207d1c9644c88748e371c6c3928ed6a0b7155c75a50598bba3caa82bce9f119d114e29584530b254156292852904c5414e293834ea0a3119c22f8afaa09f1e6411787a0a09b0bd4750862c9a4713246914ec389f63b0a825c30716c135662aa8d59036d41261c680eca08f383448f5045814e0072619c23d1865410e2978de88e5313dc3945041933608844c74d0f84ae343a06fc0df16a140fe43b822b123117562ea8d509d630444039425f9bbe104c12f841088133ac42c944078812101a7a0cf4118a940f633b8164a06f02bc0754c7998f2320c1bc8b709e1b14b41a44e878a5a3c32654c03104d12236446903696f70b3413040db97362e2406d8b5096c3132c743816c96b30bf4654424f84aa093a0dfcb7b16b206fc0eb8b6096b32d640e58c3096f730ec5bd81bd188d40ee29885dca0732e240708b5092130b5c1688268913308bc484488b91162262687cd0f04b2105a817c4a509462bc2793ccd51e4e0b625fac05501d925fe10181ff17e922664bf902f1132260a4bfc9d5132608b4458488b92fe222a485c50309ee1772113d039044e08a4118890aa07321e443f822510e9089e4988227121940de4868931043e247a81acee305c6332279bccad1cc105be274868102dd2466486891f045a21fa139c30104e5226610f822311212236446890b04422422446c22504562462299c5331e6d222e4458899045622324bfc22f045208c44bf503388e6186a818c55b0b610e0e238806907053c2e0068f0a91170884112888aa05f089c10f889ea05b377c0cc8d5f079940ae1ef84549fc7173c7f1502987ca3be2125c5c50495409e11b9014a0370b6413d82129f63406c7d88aa6a037173480d502580ae04e25bfc2af056a2a1a599cb33172e053c5bf4fb5809e3ed40695023800a000c06950219fc23d8a80fc03300e5380e17384ad1c0540762f689ac9c2b385430d4fc1860a3f027f8c3131fe137ee6fd81991abe067c6f883d0a037172c54f415582aa05b280cc2dd05be27ba80bce150c5d40560f182e50cc9404e032815a8877140c21d424b8206092a7ccc30b1f3238ea7f1c2e71fc63fb2808c29b04e9403e25d849d077a10627d8c5cf165d170601b8112848b17041f682449ab73ec40848bc71752359c6ad4cd385fe334a806c015000e02aa65acca5193e32d2805c4cf09a62c92124c29b0491402616e90029f83133c7e04cd985c23362803c2a7198e36f27f1c10d1fc5401608b810b175135560938d549beb12cc6fa500385fe3fda800c6b5193e38ea7ffc10902bd3ff601c80a89ff733ac0af4ff987c210027c4c3151f11210e421867899b30bfc66c86b71fef0aa418d4ff585a20c7a6aac3050bee355462e42cb83de0b2a7f9c52f1fe5067601c85290339) (ReplayFast.packedGroup 6 0x2eb21e5c14717f90f26196832b073603bc1e4847b0c6e141428685fd10690f26014800b002e18fc3df80ae878f0bbc0b3432f861a0cba1dac4c909d10cbe15c8dce83830c2c77240ab838207340e881b9187d00a6055863900521f0a055c3c7015618f4009832f06560ed41e583cd1a5e127c25f857709921f6c23284e70e1619dc6568e330d990ed67668639078e1b1400584fd03360cc41e483b5183e0f5e1eb8b9a87930cb419580e5073a2f8c2d781f718390f1e285851d0c7a02ac197832b078e0f2424243c78aee142c28e84570c7a004c05586390f12024c1e38cc10986138c25286531c65138e22b87c3094e0bac61a84e28f13142c28e84570c7a004c0558639065e0cac1e5849f09761324271870b0cee32b471987c310ca1de61758f808a1718e43d140ab8156141427e85650a1502ae31e80130016005c05780ab0a1616bc3bc800b002e02bc1b6847306620cac6348c85190e1e245cb4803839a2d9a3c4c5190a7d1de61cb80ee8dbf1e2470687788a170cc428584fd0b6218e42c940b78612167c05b86de8fdf194c31247d3a0ca2f8a3e8ccdb1cc11e5e0e781b903a22d8a320c6370c821e8a3c1c09d0ed30bfc15a907886630cc4333c01307771f4c33343318b2a129c831859510720cc41dd8769094e200c2648d2709d20b145d247698ed2369c3b243bb866220e4055c50b09fa18e42c98017001602ac01488468663165441c83bb0f2e142c282800b002e349c18583310b4e033481b43bb8b2a129c31c90631072129c26485951a4e13a418583090fde0eec3c187d1100f03347c447ef85fe0c143f743bb8b2a1c243858c9f0db618cc31782ff1006203c40383a507760f626f0c4c91de9369e251906299c32144757416188ce058241cc7bf0b2a0cbc19584c9094e349c27482c50e1619dc0b2816301260f2c25d883899af02cc65146c1819a1b02653c7b31c1a200a423c32b108e311e6049067183930d681e870a97f73a347064bf985d607e40b24ba59dfa1c2a41fc14d174920f68398ca71d710fee196832b18120fec60846bb8d760c6a409ce250e151e5e25284a3108d1bd625d8418866300a43cb401b895a173c65e4013802620f47e44013866220f440982e10016006c00b80130dea1efc41f84b11767058c33b86b7181d1efe25f87be88d73fb471e840282bb11ac035815c96bb0ab45f048738bca373a430c3f7175d20f6014863910e51fa617f886086630cc408487e88663040c41e83310de90996178826486630cac19885db097a1062436c37316a921a65a58bf906e62fea430c2dd2002400a42ccc3503862d72132c23b0572099242ace0d10a333bc275483d8216218241cc0290216219240bc3091a491f6e014886482d732940b541bb837642620b0c10b02c11efe197832b1cf91e9e71d86330fb6167c42846678f7e18f42d786370cce00a43d38817108e0bfc1598ef70f8520d6014886d105317ac611481d89b2112a3dfc6371e1e1efa3fcce2919b63b8a3dfc51d0f4700a4418479397562f323c3c1d10372311a3b3c4d908991d6e1888de08deb00a4439462783ea189a023c1f7008d1bc66058c1306e62d4a366cf8105d61f0a362c02910b11b0618b817a8ccf12dc7514641865e0cc428e84ef09e2127228ec32d06ae2eca014c32b181200a41ab83b507f70dc460d43b5865a30421abc36d0a0a13f42b2432196da0dbc5b741d399c23dc2092d0751c1902560c181850cc900ae64f8e28805300ac014809510c2215430f81d310c213f428683fd0bba308204ac7d30056006c00583fb065a0cac08a839910aa30641968bad182205440a28bfd179616bc6b88c1d17de1464026854508c61b3466b402b87f600ac23e878680ff0c5c0bc402b8052006c009800b002e00ac25d883f00520252015c02900560fec414807f0ea211e470288690ff237d42f587e91cae37cc40940a385e208ec15c8e36812b142c28284fd0a1a02543a486591c1a1efa04ac50b0a0a13f42868e610f7d01fe1958331103900ae015802907f611e423e807e805700a43c3802b00ff1bc4434402b898600ac794879280573acc19681331dad00a684a802b00520cac7f7402b90aa42543858677195a185c1da8e32805342543ad885507f60c8419587090e161c3436d86f50cee32b478d86731ee2185c38b8e33107200ac014851d0ece1b04362845708f21c9c33385c7107a04142628095106a0d5c051807d00fe160c1ed40959ee2041430b875b0642025432080e1024a3e2c3d14c2d813a37f242ac32b18111bc626688548bdf19e4378840086af025c2bd86410c8604941ab85ef0865303e17f831a905f12cc411c47309cd1d9e33b8cad1e023dc21fdcc0f105e1d9c2598c2d1046369c1fd870b214213a240ec81d082133866708e329b4f1d9c1958c0b1b4e1c2c33b8cad1052185c71984bb20b9369e60784eb105d30b6607882f0ece12cc30f832b07e630b46058f1b0e16139c2618da70982330278dc677195a3dc41fe8716985b303c232882e981f1d9c3c388230b961d9c3c388230c3e13f4286832b0e2e1d2432c8f710bba303c614478786560cc425a8787103b104c3dac5c502063cb23c3c32b0662425a3b3c2ef08ae3c6c40d87b50f0e1d9c1e086770e163b9c41787d389e213bc66047878f6a1e1c411841d0c3e141427e850d0bba)))) (q (q (ReplayFast.packedGroup 6 0x3f2a3b1c75f04561d820c5c75f0ec208ac116821f0ec61f3c3ce877f05820c4c0c5479b8ebe0ac415187ec8f33371c405477585c20c6c35b86771ffd17c62f88c228ebf00243af87990eea0624170876104421e6c5c1818b06261e7a3ccc0090f411d7e3cc87a1174e08843af879d0f3507ee0fd8be29933129464c4e258bda308a70acee30e7e327c72e4e0b9a8e1272227c3e508ee113a6e9cd8d20dd18b625f862c9ac311ec6b04dc78bd638ec2318e148187011403e80c29a93090473a4cd78a6a374a66ac04f00ed330e12c8dc6996f001c001813c992f0a0c13d810098773abc6778ca6987342745f14c31894e2ede17e84cb08e6139c5b0870b0cee2edc17086ba976f050c64b4b69976e05045b44c17899e42225e3c4bd178d190625886408037043400d4bf7853642421f6c4dd07d92f3e1cb8bce82e3135c0b8483185aa20c25b1c3bf16c50a7614e8fea97e73d9c6614bf189763bb25f5c31320352fa6169906097cf0a947054bd39fe21ad23d8c3e908251aee35d84e68ecb1d9466547a9896636f23bbc2ff19911d8600487b10f322e9c11287610f5200243d887990f3a0b843bb818905662e0e5c18eb8831706240c58bd28f5f1ddc0c4818b0f5e0c4c5e9c2150426165466b4b999386080c659497f92fe2e625e8c4b120f12e760c4818721312e665cc820117392e9e8278231045a1ec23cfc2a10f3d2e561898296972312e46a947ad8b8a1eb25c6c4db02f12e1625b8d5297071ad46528c9f0f8d2d96676908c968f37fc5c681f903ee2e0a437c4a51ea5216681486b4905f32dc18d47eb88e63a7a3e5c2e1182d1f1e4e18fcf19651ebe3d78e430eed1f06265882e8f77129427347ad820632ba3cec18903160c5c3ef467d890e3e1a333c46717350b2e32c82ca8b53110424140098a1e002418685070bfe16a4187831105ee06240088019026e199c26b867d0f3617b40908bd303fe0804734467d8312061c2f6812117a206e45e945a980120c343d7879f061a0c3c10f87ca831b10146be40098316063400482f305b10026004831d19a9002618f800905e21eb43e085a90312061c6a445a98312062c0c6863d0b5a1eec66582150e7e13243d48c9f061239443188e7b0f5d002618f82f10b5206240c581870cfa02ac2d682150012087c3e3467d8b5213fc287818705b60bc43f5879d0966177c7128ccb0cfa2d1a004c0090032044c0c388588fd71fac31e8de110dd2d1e0fc81f71721216608481f7174d19f6049867d0e911bc637888588fbf033410945a98b5233523d2cc31038a30ea313cc3903ea2e522d4c2f10c4e06240c581871a6a1e943d687df17d216a410f82150f8d1f7e3d68187031234d4004818b003206e40fa821f17e62e143e385a910351e960c381891a6a13fc0c5850f0bbe1e942e68e2b031e2fa42d4821f042a1f7a3d2c189030e2fdc0dc8bea8c4f0bc427f850f030e1e743d287990bbe17343138bea8de3073c0dc8b6486430c8437841cb896e38d20dec1cb168e2fc40de8be68e0f06240c687069bfb17dc6fe4e3185ce401a715c7ad0b9a1f02712c79d0b9a1e926ffc1f903ea2fa25f6cbe103722fb26fec2372021373e2a48d9a9b4f17b44694d878432203c1094d65870a23a26a4c0ab0f3134ae762816c99b708ec72f4c05896a0ce4679847d0936104a600c4b1013a41e25ffcc0517fe182c6004cc1862e32222c4c1eb0b1106b60d682169977048c22f8b6099630c5c06681748d033e7c3408c9887db0fb4095844e994f117c7734ca185fe0ad471d8c87993601225d9c2e117651afe26d86be990b3e940b64c69856a0b8c41e4c3f8cee32b465d4c3585c20ad460bccc71f0111ae256810d08d5303e6b88cf107312f961418f088017021401b800a978f176c7d58cb8974b016c1b24b9b8942139a5b1c56d16ab02241d7400b801632c219fc00b067d2196005904c908f002c793483980163ef241ac00b1c5520c60058d2a9037002c718480f80163b022d1c00b0b4520060058eac8b17002c2c545d1801617423f7c00b1d691f6e0058ea08f87002c6a445118016144200ec00b00391efe68587b38a020eba190c32106fa305a3d3c4a509921fba3d1ce9d09011e2601a834a8ef7361c14881ae8ecb00ac39f46df8a963d7a366cf370d6d1b1625990788ccf1dd43bd821f0eed194e01780768c830bbc0508e6284c30b5c16882608c57002c05290448a7f2f1c5a581411751147615782b5133914660848be488b7414422d450d800e359222dcafd08b62c02285c50b16aa070c5f8450b83ba07145a443fb9c5232842eb43d78856304a1e4c4a71dd61c2464f8e5887770b847aa4331847637ba005c00b0ccd00a660f83d71821002e253800b08e613ac38586771d0a00a419887b2801700a4005876506af11cc198c2b5065b129c196432b862e37fa00bc4dd0d81004e6778f808017002c014801700260cac4008473056a365441887bf1036128c196ceeb0e2a196c024432b86ae0fea024c2e1181d005e320800b87760f2400980290c7e01241cb84570f7e129c01483310016005c2d8862b198202bc26180eb09ce02cc384870b194a327c33b8ca705fe270c36f84dd019a1e9a024c36d065a0cac1cc85af06620cb41958c1f1822302460e85190a7e2e2407280491735141605780ee89fb2d44271cbfd029a) (q (ReplayFast.packedGroup 6 0x1ef236ec1190f010c9608c8325064e1d6c00b80b310a61f74269859f0db91f8608c8329064e1e123ecc76d02f51f5605983dc8f9b0bf483c45c387d6170a3dbc2ef0966046433a873f10ea18940fc87bc8f5b181c311479582120abc65f4773862213743b9875a82fb137427f817c8f17204c27347858dc61e0626988528ee700240bc46dd90161b741ee476d8192031400e475d81923a5a320c29910e513462528b6519d107fe0d182768233046431e81ff09663862150c10304c907fe150811903fe1ffc406846106520c9419384cf0fdd10be2e58640854318f408c82a108ee202431b8c2d10290a8631e811909b218dc40a84f3023207fc3ff84b5054220221ffc3ab00810c8e7b884b319890a8623483fe82330464194832705420bfc3b686f70c6e1ad443584b30f010a8626c842f096e0c8c279845708ee1d7431b878d05410c8e74e84d909a2115c23b83230dee1fd44258e090d691346725842f8232134417f876d107618dc422842f096638d441b442f88d22e0a08cc1ff09a2206408c878509b6392c22b8773085e1e2a08cc11903fe134440c8e4b09b22e9c413478f995a19dc7b887ad0e2d113e26c844e8f1b135c2598cc28f170c8c41045ef86c60d9427b8003069913462f784d11b6607fc200882708ea30623b6c4611cb117be2f7878b0c6e218c2578a8b0eda38043ea884b06520c9c715478b8f1a18dc3c5478d88da1e3a2f7c78d0bde1e3e0ff8475104117be0ff85ef08d21e122f7c4a90bdd1e363c7878d09ae0ca419384b10dc619d470687b68f1f2e0c25486370f2a17be26b85ee8f172e0c15044d189a211dc2008329064e1bdc35a84b10f031b8c269884e8be309b42f847698c02308a3aec3230f19134631b845705420bfc22b82e317060ad418d86b7195a39843db411988ae07fc1918119104210be23b882682331344217811920e51b961948327099e384462e46b38d6a40222f7c329064e1b8c33a8f828803118c3b942a18646218a0ffc6e503fe1e2c0ff878109b618dc2f18857109611b45c141ff8c6e17bc20084db0d821e04192832709a61acc3f08e290b3e1d4c3aa86a90cae0f740598c890e5e0c5408d87fd0bda0a840ff82768d67134c20084db0bc61b043598e9d0966202c3a88e291c0e1f32359c4d30f020bfc19483270d662e6471d46b38fb21fe442e45ef8c6e1b943ca84d30f020bfc3728329064e12cc36a86b30ea21d2471d8ee30f1e36cc3c6440188021b942f786370f2917be2f784010dca1d742f78b910f0217bc2008769170a21123b4c09d09621da23b9c2ff1cb11d763ae8b910ee517be3c0845708f611f417f8e5906462172235c5cf08d50c8e1918329095a042c2f78f828be318042f84e5986520c942f58e3b099e3ea2633c6771e61100672c84008e730ce439c85c51e4a3d2c2bb8c671a5d331e36a8cc69cb339643c08e5d85fe0b8c15a9001063539663c082ff1cb20ad46009035199212cc3b4883b10ba15dc0498f329cb31e0472c84b31f1a0ca419386f70d6a1b8c269884a9cb312cc3c08e35856a0bfc1718bb30f5a20ba200c6e50eba136c2f184010ed938ae71484d31c211e0631e87811c3318dc40a47818dca1e0426d85e31012100608584ad06460ca42368e1f1a7e10026b2c5c50c4a15dc7924d4d8cee3dd2616c45707ff12cc19183291c3e172c1ff4a8b86460c9c7a484b11859216627680408def0ad402446e58c6e2a2c37286f710d51b9654586e50c7a2052372ca8b09b21b9415a830b0f96012442c8862974f134483984630d0a1be42174a8b89ae2e9a37bc32508c62a2c37b4cc386520c9c37186b51985331e3a88e3a99870ad45eac2e31d712e9e3728329064e12cc37186d50cea1a0c7b88cff06460c940a281411816304c1c48b528def0ca419384d108c61b5437b842e973b0ad481a4b99896638425c1c3230652172c25583ff1dc52a2e5c188008fdf1b543f746e588f611f437286ef1516115c268842f17071be43a98e4c951721742568a8a8dcb11f423d84570dee1b94243842f095a2172372c47d08f61b9426a84d1109d1b9637b845706520c9c217885d0dca2a2e22b83230652042c200442f86520c94091842e8fdf1bdc3f747a585e235323c3c7870f492196287817c90a30e144834839856e1472245cca5193e2e6205bc7a1091602da41ac4af0769202e19383290da9200624484870fdf17ac21647ed998e057a39cc4bb1e5a1c5c08187491e861ce23edc4db0f9f14440bc4019805a00623d7c2ff05c63654252831b0c1e185470c90688f430c243cfc59f1a4d1e76777846710a11e6e73f89c28f3332dc14a47638846107c5ea47619aca2a323afc1e901210876169821c8e0f033410b46c997aa2f6c20f8bd88c5704240858a8a8ba3039472a400b83a2064a004c0090015168e004862a867f002419f458b80122192288c0091071143e00488348a0f00242d144ff8012200217bc0090b15062e00485d0831300243f7418780121f6a020c0090a210076004801c80333b7429086c8802301046614009802200240c540118a1e06243af81870156156c28384ff002200642b287610b5a1c1c7e282f7061e0c5c3cd81370f5e2e74115838f072e11443cc450f83121d7c0c380ab0a0e143c2d687611f8a0c4c2ff476180121d8c3e7875f043e1d823bfcf070936) (ReplayFast.packedGroup 6 0x1c2438a8a35193e196c3204cc585be0bfc7784cc389460ca265fc4a310ce0ca6264832899370bec23982b509d61c541708f029933238c40c889e991f1a7c3754c898d3a0f64374486790ce2944574802b898e129c015416181420582433c4a3191213965298473098e13943848c9f1d3a219a015c4730055322674e847309463224263802a90d713fc0bc48678992219c4354c898fd62ab2643c3410a6d03860708b4a98cb417c0b2417d9ce605f2461c59f1185302e605850a985b18146474c15806a0d420e2cc1b038a2fba5cacb91172a01ca0becf891ef205f22ffc5ff08a1303625387ea9817407c69a49a99d3e26a25eec14717b90d761ae854708a1301e2488d6c9803014c03940dd973e03745c941c396a2070c5f74ba786223a7415f831e973313ec6734a479d3e291a0becf891eae05f22ffc3eb0bfd2e5601a803108252e4602880551c712e0e49c8e7712592d960968d4890c300d483b413f827e2cdc5a5815116a5071e5fe8b51038e2fba1fec86118520ff46054b4d96be07145b94245848a0b6256cc38106f62db2558cf05136100ae273802b0e112a2e3338cef1ddd269e1cc8035073d24162498ee08c830b84482804920d20c5409986409317394456549059eaa2912481c485183123f625f858a91ef19dc385866691df3abc473c67711bf1adc80447b59f7e1ed47e648d1806a1c4a436c8d111be0dc443648df982a0dfc5a748d1980e30341bc8b4c918f042c08488c482df132c0b748a7811a0eba43ac135025a0072439c2a5134d21c62498dc290df08ec14b45f98bf617e463244038b96100a435c63310c6167c7288a4090cf0c248424865862e21923dfc7bf0939218e7288aac90bf3944568485d89ba0c5c0bd81790256143a42bc46512b9214e39386390ee9213e13f8d1d0a0e0852425c4731f5d21162398c188eeb1dd431b8726908308ec41dc1ab1729202e19c847d07351dd64058b0106460e145518a2b05fe026c154c2a90ee920de120829687773e5c1dd48358bda2ac2416c5ed1355209e28b8118904338a457a41198232160a326c64d0dd5206625284e919da398240ac5ed13f51cd62f68734902720d46a6870a8e4f0c8c3938a2d045a27323dcc4db0bc51c9e39387f5064608bc1d887b905fe1bdc35a86b7193e32b471987171446145c26986331cae165c2cd85830b6a0462393c7f5064608bc3938a1a90230a7c600478389a6334a393c4b30f05046639386e681870464061400182320002327c1190c9d1b9e08c86e68dd7046437546e982321ba2321c1190c85193608c864c8c8b046432247f98bda2b323fac7f90fe920364ed8e2914451fe631e85428feb0c8c504822d136918be1cc85531b59150e3fc87f487b3166c317854307b11fe63fc880b8646202c748822f15e9202e504823113151fe63fc87f58fea2cc23fec5e118511fd63fa83228ff31fe4191880b0ffa3a446fa89ec901712943fe84c71d223264239870b1d3e424c33b89fb0b8a0a861508f709013132474747ff8672120c83647fd89923a3c51147f98ff2132425387fd1de62a923fec4a708e63a7c1928ad88ff30c8c53880b7164d10062008ad88fef3594311471982320bb4384870b193e32b46598d97210618942da853d0a2e15ec38c47f594560e147f38aa28fdf11cc77447e7847638da3f0c7090f811f767f887088f7b11b42e58df91c3d1e3673981af00ba1cf23b7c3150fb6021464444f5821239c2191c32309a623da191c4f5064618dc48144f5920a1e3446f88a7023223dc25982ff05de1dbc66c86e50dee0ad435a882f19922ecc66985c90b8e15ec0f981050b3613d23c6c3230c7a240a144c28901fa1e323ddc59f19a50a4e16182928d770ad435d47b79c4233b4333478d80ba04f2191c323094e18e446f832990461c5432d86f68647229c47b8905024a23bc270863f06521c243858c9f0cee32b47038f710e2e332c46881030b8a0c8a3c2c2f10f0308ec15c89188ee31ad4384873f06361eec30a886e84e30c2c6528c9f04e21aaa372c2e31c0a326c7aa46dd896619d439f846f97f238ca200c6011c490cc62f2811b065d0ca625984c90cce139c47e845708de1ce44734327861a0ae4198432384ca231a08cc1190992129c194832708e636ba08cc1190646217c3c086dc86470464191881106520c9c200887109661e143db440182320c8c40886f70f7a121c08c878d10821b94191881105fe1ad435c8c9f0ce6395c3f087e702120a9c3ba80930b1e3ccc429882d080217b47ad8e2910ce1fdc3b888070fb91f8608c878d0f2221023dec1190f1a2104191881105fe38c43f387918b1e32e23c6c4b102320ca4193878d0f0a1ad23c6c11906461bdc40846e582320ca4193879109ae1b9442084b10dc619d470687bc8dcb04643c884d70dba217c19188110f1a21c415a858f19720b0c5fe46dd82320c8c40882e106520c9c2568cc51f011a266438e56864b0ae47eb432382320c8c43387ef09661f8439f8119064a332c3f34325823237cc37243238232214c26986dd06520c9c191810302121f9c178863910e212cc3f0848f064a19d434487910c2e270c7ac809301661fdc15c823b1fba03a2191c11910a6134c3f78329064e0c8a36ec1190ee21b7425987ef8c7221c2372c6e50fed1b7608c832706521b7437186751d0a))) (q (ReplayFast.packedGroup 6 0x36f453f44e994062bac264832e82c31fac5554045808a16dc0668f89094e027c84a87150cb605bc0b08cc509d116de04f84e1008a05bc26490950b6e0f643848715194a196c696858b0dee2aaa2c5c58b1fe116de270816f0c7d0f661ab8958865b36f4460416f894e13241ec832d013e05bc74e8e8f09d31fac4fb43d9813e18e402281fd07b2132404f832d094e05bc3408e8f124105be0b78328865b011400b832c87b32c644b58833142e129438c87c0865b027c02284c90c72107425384e90e121c2c6528c9f195a0cb42db85c31a5a270c6598ac90fe20f543ce871708e617241ec45c38fd625322dbc4c9094e13a43848ca5061e37cc2db8cb5138607a405989e68b6f378449f448b9dea24fa196c09f008a2c64561896b1cee3fc415c8a9083cf0f7c371409f86ae079c04f863902c1079e0f3809f06590ed66de889a865b132425184e90e1619dc706832d08e62642196c4a30fd6227204fce9d013d079e04f84dd0d8201120b0c473197d027e1da870b0cee32b40b0832d0992128c31c8473013e37cc74f85b682c3132c0b082fd09460b84320416183ce05843848ca5099634b43858677008a41ec2458709193e32cc2ca8d970bca329467f811b138602cc38f81ab062613843ee8cb5058607ac0c385c305ee41ac65c8493092221c422a8485071616c2245cc9910262fea0b0c70903ce02b4022869b08e60c3c3848cb5193e32943e38207061618e42658d2d0e1619dc356848b1e0a0582356cdf319a61f9a34dc30f196a329464f87c7040e132c69684730c721a6c23c8c188d371a6c245807901b51a6e6f9807901b61f9a1dac4a3076916de48e881912a915f606380cb00390cb682382b50659079e0f385b70afa079c26584a310461c2c33b84731c8641ec15a84cb09460c0c273870b0e2a19dc32d804920f515f60f3857d0b6f128c264832d1d1a0ad4823432d88e6132425184e70e1619dc19690468afb01142be84cb09461f74411457d8afa079c23980450996128c27084e70e12162e1618c9f194a0c4c65a8cff1b2e1f1c0f5811b0bca081c0d581870b860bdc2c58cb9092612444388485209211522bec1e70af3138431f42339d3e25420f3c23303ce13243fa870b0cee3834186c639125508e66de8e0d1235079e11984cb047232940f38d2d0946208c38586771c1a18e44ff42398996128c3f741e7808a132c7f882b90946208c251870b0cee36f4706863913e102666fa8f8d05de049423984a309961f0418187090e1619dc656861702c61c5c7198099076604142e385791b5e1abc1f181e704720c2c355423388e6011418c80d9094607f420e812505de3e346fa857d1be60c3426383a50fea36bc849870b0b6e19dc0b181050d5a1a6c119430d861a248a2bec4a313d21eac48d87a7074a15f41ec4a459d4a279e0758ecf01d923567d3801c85470a8c0ff479f8612409a3c2cdbd13cd0cbe3338cef0ef10ca631c88f282df11cc26490571bea139c3c288c0808b0114194816f065e18e4532432f82de0114194832f0c723a746068ac8865f18e458c83fb12dd05be02283290f3e298426384a50c3e11cc2738e9f0e121c2c5228ca5193e32b40b78cff1b2e39dc08d85e5065e28d23cfc04511aa3a7418484a50f3e2b0e3f58ac291ab0ca40228309094a23543cf896a91ab0c2425283fb08e6390c3e0908716c22b0c38585e5023632b41978e7715211f9e275870b0cee38343f34711913a1c4446a49918946204c74f89fe8fcf338444d448b913a049446a430d860627e20b7ccad1d3a37cc5c1409f991e39843f3404588e60c341948cd909d61c343398045013e339c17884a302de0c4426e875b02f20c7c08d82990916404c661448b9d3e26420b7ce9f125d027e1948cd9061a01142758709193e128c1848d251c52165404f831109ba3d9c0d78c1e813f3a7c4a74045894605bc24584eb0e12329467f89c3008a128c1858d251a4614f43858cad0cee0c0c08e87c9013d122e1818a4c82df128c183816f017a13ac3848ca50bae412c3858cad0cee327c8438d250a7a217c181811d0fe6027a186c473061a0ca42458df31d3a13ac3848c9f1c5233844a0448b861a122c27547e79bc2246a186ce9d06520c3415c8ce6861b13ac3858cad19b20ca43f384eb0e120ca41868def0476339a3f3cb8312720bc43f34ce789d61c2c33b8e0d19c227422b9c573075d307e60f820184022fba647cce1129105862648c8f1eb22b2c0b089f899b318e41944c8f9c1a248a1ecc4eb0e121b6c64f84c907b20c2c6598d9716c236bc2cb85b9023a323a669c0ad1a6115ce2b982d8998739cc0e147f5894613a23cac2e70f29145630f87f48017145400547a5861a1e923edc3150fb517c620e85f092670c1449945d1809e1742417c2e1105d2ede17e8d2a9267049c6fe46bb894a0b8c320c4730d750ca62538cd3176e334c1948641198624ca04fc5e70c2e38cc04f80990af215f43264cd38652332652884c9094613a438586771c1a2752194c4a70652190466484a312b20fec5744cc999921324274848b89161c22664c641099213a43848c9f1c52256a64ccc9911b12fee8178af1141a13245fd41618946058265fc4a709d61c243858c9f0cee326c74f8aaa9937394483d48679c1a36f44f1464190ce32fc64d8a61098e129c17f84e91c62) (q (ReplayFast.packedGroup 6 0x282c4fe82f913de40242f686b50cfa38c2086c185021a2a1c53c86f70bda1ad464f8e5709a62a72086c10d0212061455981ef0316296400b8156831717b41828109046e0a6c17281e30f3e1aac35386750d422f9c13a846b0f2a2c0408d8aef0b8a13740bc82cd1f35055e5598305046e0a6c580893303e21a9a086c1ef030a043415482a702120cc4066831705fe1ebc3f4900915ae1ae40c58f910ce62afc08d847502ad04361538109021a0be411b81f111bd043656a8fe3021a0f820f8c2e50d4639b433241ef830a3cd415e8d5b030a3cd415e81ef03e2163c60181f903ee2e1c6af8be083e33c6417287af046e1aac35941ef83e207cc0f78b8718060b1c5f047af9dee2b1a198c2211495061631c87f1030a1fb417f89ef05ba0a9c16183310f5e201c49447ed830a1fb40668f89045632844e547ed85863dfc16f82ff0f5e1fb23f8ca0b150e26dc15582c30fe12006115822113311fb648a87f1128d116e049845b1bfd1f560fc8b7c830b2dfc0c247ab8b461fd231ac3150eba05d441080ea88d711ac2588166830b18d45058a59030a3a743ea46358f563a7419882210c691eae17f82e10f5628f449b900902121ad43f6879b994a1e6a3d5c2210f5518d651e87e914dd0cc64f787e914550616543810906120b945808185099e17ac2318af70b3e18d43a887530cee1be47068dbd02be2004577809306aa163c7998ae4865b04240ab832d06611f564b083fb15ed061654381851601116e0cf83cc81cf357c6db80e687c3268c11b89ac861b2bf4580845b07c20c32337c4630fa90cb6196866e904304a42d147ab8f5624a2086c5cf021a3fb46758e70903338344df481388c6212a154c23705fe0b7c37b82a90d6a07c435547f18212063c3f88ba8901b063c48a47f5879a0f3c1a283ad00391fc66f88be08fdf181c73845918b2223f23f3c2b51ded1f766c582968fab17ac70b8f64847f0b4c16b823f1b0d1f463008f6f18451ebe5e9831a8f570fec512401b9c0638f400d4185830a2bf2235c0a1141506161f0845908d5060e0c181850d5512a61d2859f09511e2e26785eb1cf210c2254c4a90bd6384a376c3a509a60c2c3c5440387c2100a246c7d11c7500063258000885b0d542cf8c17085a046c24687d50e5d16de71d86ed0b6d1e2e254860a8f0b040c711465d89ba21aa20ac4b5082912261778c3e86c712241b1465b8a96085a305c3e1198d170e7a28e568b6f11647fc43bb8bda0eea2a7cc1b03b62ff2274cc23199e30a43058c2a86fb31ac641837d16e5122e685826b17e912265d283d98a9e340410b43b58236113a198c7ab1b790cb6244865c864b129c32d430d98ba049c1da423988e61e2a04cc357094e02620b0c309210e1ac42f985f50145026604c833107b208e4022832505ea4234384870b193e19dc31c81611c763d9411d82c514a2058c0b28a0309d2040c0498e851972176c13488d9019a0c32192c23909c218fc846870b0e12327c656867718ba17ac71d8f65058a058c081832d15920c94532432d8e2e17141328768847308e4846870b0cee18e42db4239a11a1c243858c9f0cee36f462e8f650dae165453f8dbd152e29d451a87851d6e08e419643d9813201145768045013213242398e9f1dea139c5628a930e1608ec15c82f11c6e18e458e4331894e122c19880990c720f62245c3310132129c245865b0b85122e04c84c9094e1ebc24543d98cb60f623d7c23b211a1c2c270863f05e20ae471b865b12dd122e8468709194a07042454331808a132404c84a715da011404c896d061611cc74f8ef51a462d84562833115251eb601b90808f5704244214771824e17dc218471983d2279a388c51110c91ab60338f8a8947049c091887c8147192c374409986ae128c022809901461dd422f84c909ce1c243858c9f0cee1ab4706889e8d5f0b141e043b58bee394a051c63901321abc25184c908be139c3848c9f18ba028c25184c908be1c6427340a38946139c38586770e2221541da80a311551c663848c9f0e1619dc35646af808a214a356c3c1058a38ea320c287105118660668fb9196108e6658832b0e0e0b441418c928133190402280990472128c264847309ce1c2c33b8e0d0e1a19543848c9f019a28244338c9b0bd638ec36b823b058a16540b181650656040c04982d113060adc81986190ab6171413485b1061b410c07442398132190465880cd008a08e4186869b8c0220a2186cca70e12327c2f586d718461654145821684731b0426184a3008a11cc77a84e70e1619dc706869b1fae27b204cc64109460114264809908e6139c38586771c1a19dc2518a090cb6411a04cc099194e1c2c33b8e0d0e12327c251865b18ba247411c823b05e20ae471b830c8133011431c80988d37128c6de8e0d08e627b474f82b913f5026626481fd094611cc273870b0cee383449380991459196e1858cba8c8319042518045099211cc27387090e16327c33b8e0d0c72196c7b289d48cb718e44108a568c8301143208601094611cc2648e9f09ce1c2464f8829149238a45664641808a11cc25184c91dea139c384870b193e19dc706880d1eca277c4e880a313a909c62f5908684df1b74171826f04e207cc719416f85c60bfc2648d950f5e1dc435b8c9f195a1eb4834404586ae05bc022809f11b2280c7488ae88b6f) (ReplayFast.packedGroup 6 0x332423981d714b612943e083030e16290433b8cad1c3e185c71987171ee2295404985770b8a040c25d86671e66346c1e88e4716ca0eac1a187f50bf204d41218ea906c20ffa0ebccc90b1e32e44988a5503ae132c47b41d793aa1de452a40b783122162015c02b09c202dc16d863903ae28fc04c84c9094a2a2c51c84730fd6139c518870b1d3a199a0ebc0990c7237cc0eb8c0d1499075e6f985db1be60c443c682f1063e138426e875b02f23d9c062812b09fe168c07782bd1b2600cc01a8473079a161c2d781ed05b209440eb84850f0e1e744ca42db80560d5c519809905b6295c25384c9211a1c2c37784c714b60bd42c7862d0f2217147bd8a54898f129c52b908d0e161384545866714a90b6e25384e4816f00ac05b82db005622b42ac89d085b70264270863905b6150c26284c71172117c74a89de898f138431c82db0a861294846870b195a19dc22f84c51ee21c5c08185c504ca131c74a869c85b718e426e82db117220244ef42db894a0b6c2398d131e3a1e94263869d1d22291a34ec7eb13a5131e3f588ae85b70b6c34e84c71d222a2c4ec469d8f3a22d216dc79d14cd02de015835708e613244588e9513a9025e2818fe48057025c0158223094e1e8454d402b816e00ac31c8311012e13740228e9d0eb605e47b380c5025613fc2d180ef1e1200d45d382bf079a0b6c25385770b5e1a744cf8e290ea232b431289f1043e2692015c09706ae00ac54046a19d222a021c1c355070502de04b80b7094e0c244618d26816f132405b86a08d4f3a544f846a19d1e27a234ec0ab1b6e072232ec65d15f119f64f98779155d199e25d8677195a3dc430b87171c66040c04985c50aee0f3c25ec49b0979004e00986668cbb3e3457944bd89761ffc20c44678ed211762f5883484e3168c0774223894e11720b0c2a51c9d025e015809681eb12ec78383391e66126c3c28418812f0d5c04b84c90132129c31c879108e6139c384870b193e19dc57988631eca1de474e8a22812f02641ab8097094e2be42398a050fd603d45568e9d15e9025e04b84c9094e0c446f9878d02c211cc27387090e16327c33b885f1dde262a0b0c4a702c20c2425387eb1a4e16544bf8ad10192031417784bb094e11cc3f580f50f4e2b342bb865d000e1eaa0b0c7eb13f1025e015809906ae132404b863911b611cc74a8a04812f0ec4270809708be150c0b0822311f6119c23888f50f6a23920b0ca2708ce11c40b08a20812f0c2426484a71a4a421c27385990b3a1c2c33b8cad04e212f43b588fb11460bbc3d38a8b0c2e3dc4311857f012e04142da86e90dce1a741d48dae897b132425384e70e1632b433b8e95097a0bbc31185b50bed09c625382708bef132425384e70e1632b469282ef0f4e188c04a882682c31ed450740f58612078c17584a71dce349484387a70e121c2c38a85990bee15fc3558677012a058407a816288bb1174138466588e2139a2edc6010e6a308a2ebcc9f0db9162e0948c328b0b03d435545599d2228da1e4c45d098a0f2225fc4c70d7512f674c8a268233159c08c43d388e213aa180c237060240541e944a9862a1f3a1ffc3cd1a360d0c1ff446b96e210ce56c837c87c3309c5ab814f17610f6602b8d191db10d4e5d78ba102922cda198cb7318f20dd45b7430d807e0d3217bc929101a251a163c0051d950af6038806f00390aa624c8178824f049c37d8fc0851b1dec146410d85fe1f2a045c10d011618e42c78cb90552282c0e08a288553043417a808b1f3617142c78cb90c720aa479a8f4f021a022c2c7863905523cd465c82df05fe1f2c18d8ad50d6a17b464f8e5709a62c82154c10d05ea022c7cd85c50b1e32e425f863905522bf415e8e9d16020bac08584ad099e32f484786f3074619fc71183ce857b022c31c810d0b1e32e41548afd12c23e6458087790cea32942c589c315ee030452c42a9821a022c2c78cb9057a3a7415442bd857a022c31c810d05fe163c65c82b50dee1f2c35a8979194a162c4e18a6d01822c8215ec10d0116163c65c82a985fe0ad465087cb165509d605380ee811718e40458a0b04ea27f42f682ff0dee1ad464f8f4c84eb022c505810d05fe0ad450e82f5047609d42588ca10f962ecc5158a2902063e2425e85db07ca2d9420c8269018a032468a42758116282c17f82b5143a24a437b8bd10f361ad20e0c2ff1869049e2678770811718e413a810d03822bbc0458ab3060a17b409384dd05d60aa4235810302162bf425e8cb907ca2f1c2c2849d114e03aa154c675193e3e143184127956617b41828f350c022c0426784631aaa049c62e8dc7061a08d43a9855b0bb632e46a886a90df216ac17b8177086606841a985588117070474e82750382043417a8efb15de2c0457b808b14b2033438c408b899e04340fe830909522bf465c85851b6a022c075427584ea3cd416f82ff06361ad464f87af0bda395c26982a884eb070417f822104ea03347c482ff05be0ad418d86b50d6e327c33b8e3b1c1a2c6a154cef7162d0a9e36f80ec83830a9c0e08fd9156507061538aef12c2383433a8ca503822c04154858b14b10aa6153896115de383433a8ca50bae2bda153c2ff05be3dfc18d86b70cee08ac40c42758fce298a0f8c3d91a1507be0638ea483173e5c024418591ce3fb20abcfa70b45043631c8185021a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc84141e397d23e8a0f0c2e1176d06a6202827881b7097412940a38d361dd2000c001013102562738709194a1c2c1858d251a46270c67f80950ace14f42f984290dce36bc1ea80810751000623980a30001006630f863e80030064721800118620062063c313035221ba000c00109c2036c00c830b09960004123809f05b6129c2c784e716c23494691870b023616542f286770b1219f442088fc817306ac43740198032028e000861f0af10066000801901461e441ab89628147132425384e70e1619dc1ab80b8800311cc123809f061e000406384cb094a139c3848c9f1b2e32cc29e8ca519fe047465a81e106161c2c18185e7195a0bbc7198717012a1aac28b85670145031e2398df30002031c25284e1046613240f142338002031c25284c909ce1c243858c9f0db600642648001195a19dc20e83f31ca224743be894f1ee2185c7198717020a024c2bb857f0af6171c68d83a319123aaa063c0c704760ae425282f10992246427340c780323e3411940019be6031c31c84a7000211cc2004001848e027c31c84a7061e11cc265830309ce2b443fd87090e160bac65a830b0cee07845b08e891a4609642c286ab023e02ec2f381070001031e31c8019094e11cc74f82a0812307a406383ad014a0242212c2bd01da03bc06585a2830f061c4164401860627fa1ffc5a3079908ce2538232865f13dc27c859085f7350481242a99a12366a12fc3c501d5088e0198ca88387415479541ad80e6407c7ae4019803202620c3c41d0d3505ce2d281ac8033088c27080191be6036a00cc22309c2006406dc7910c7d006611184bb048e027c00c84c5083a0c5c178831f0532180461180db019a03440c381c308e60d8c609842b084a2f340b98bf30746129c6d741c386723a6c7d98eb10e75061e123809f04460c5c178831f0532036c0668019083a138424181871f6640841548d2e830f006420e84e10906115c123809f04460c5c178831f0532036c06880cf019a131412f8ce50a1e40e47998c33094e16bc0c384e7040e1c242858c9f0385097e1118019083a1384241833906da091c04f83170c0217541d8801f196e05e460385af03120e7429c8cf90a16306c38d8c0881b7006420e8247013e0c5c0bd8175092e126408d8cb701b603b403280511a2e01dc7e584571dce3dac38641d183a2306a06dc41d1e1632dc25d84c509c2408405480db08e6129c2738709193e070c12f8d2f0905097e12f8bc88447006420e822284b30bac253816284a3120c39d422389c211fc42241c398ba223a0c3c2f1108e1e9465b40198032061c123809f0c72214c06686c11be6130c253840108e6011627380eb18ce1c2a00cc04505f61374123809f065e033c06883ff030e005c18b807902f2033c25d83f305e20c5c12384ff19260444111834519ea10fc128825905b2081c5a881c3181230445f183730031113630b907f11550bee123809f030e01141978e9d08e6138417d89031d3a005c60c80d1089a16bc2b08391072e0f346bd8f150fa5113606882f1062e324c6058c1b03a2081c1278be287ff11e47e6822307fd0bee275870b0cee129c17d43ff821e0072197c75b030d0c9e2ff844c85f70bec08589a885f7058c17587eb1301061e04c8247013e0bec06684e10c7e0bd42c78f9b0bb2174c2838589042e16c42a5818685f71dd4270863f08e6011417a8f9b048e027c2ec85d30a0e16240c384e10f22163c60c8f7d0909088e1f286d081ef20fc5a24063887a018a04fc09f0446075a05cc91f0ef2257204fc09f0056075c05c84c90c720bec07b809885f718e4253897b05f6026207bc3b101ed0bee545897709c211cc0f1c6671a71027e0f183b1013d078e0eb80b903c618e407bc473060e132c17d84a51d12139c18180c10e121c2c65683270fe603dc38b8817210e16d42cc859d0bed0bee253830709963a24273830301821c241938ad081ef0bb407b41e38172075c01581e2854337cc4aa41e388e618e425381e305420c2484388170bd2179c2cc85f685431324273870b195a19dc3848c9f2106171474f8e290542253a0f1c7a112e902e605c809881ef078c18384cb09ce2d8474f8d231a4a1e9c38485e90bce16642bf86ab0dd203dc32540b9817230c417d40bd810a007205cc2fb03ae0cbc0eb8473094e0c1c2658e8909ce2d8405c80bd01821c24385811d15f220145028c9f0cee32b430b8f711c66365c84180270a2e15ec2f485e70c990cbe18384cb0f220cbc250846517363a2438580c10cee1de4502432f87f62bca17dc1d700560ffc19782fa897f03bc66a80ea85f70bec110892b097e248a1ffc32f12c611cc1ff44c781d638bc07743ff923e0bbc25284c909ce1c2c33b8cad17f21892197c3570b1e32e44ae88570942205c2cf895a85b728341978afe83db040c7e541d783ae00ac49681ed1f3228ea0f6c1d7005624b40f68639147e1f0438586770e12329423984a509961f1420e830b1a4e348c67f89c30bce047c08e8a3701760f546d78a8b1ee20f8c083864e83db075c015892d186228ca0ebc02b03ae11cc31c84a703da132c18184e70e121c2c6528c9f0cee32b41938a4d0f92270c67f8cb31b2e185c7b887171c6601f408f811d0ace179c2f480270b9219320f6c4a708e60bc449c84c90fd6139c3c0892e83af00ac1ab84e11262) (ReplayFast.packedGroup 6 0x1d443418d9702da17941da43a38586147428c8ba8870b017c028839c86670bfc362415d8d5e3c1201fc001160a0ccc1c28b0308ee2bfc01f8779141900fe0008b0506660e14581847715fe00fc573810b0cf219cc0ae89b8870b000458283a312c6380452d833308ae00fc57384cf0bd63d943a9875515f21be432b842c86670e144b1833316060e8e57c803f15ce0d5418584611c761d4c37c83d2870b000457c833316062c1426d8e4b15e20f5c0008b0509b6427a0aec2b702b90cce01f8ae706662bfc2348c18866700046b18b04824f11ec26c8e4a807f000457c803f160a0ee44b184db1aa638042f1847b14b62bfc256810b1606167c26783090c160e142db812707462bc41998ab519e6029c3b743b98772000401f8d611609086628381619062086201fc00115f22c1425b84b515e22bfc01f8385160500fe0008b05007e258c23d84b515fe12442498ef90cea417c7c0403f80022be45828e0108062c0c23d8e9d00022be452d8e290ea6195458284b715e20e94269849f0ea21b542cf8ab50bda12d457f810b08da05841fa83ed0a9a2e645e08c75007e355a1f6c3ed18ee352c5e2440380022c1425b8af1096a0f5e1c28afe87a7048c60b43b99f322c0a1c2c001099e2c14376896309b6380452d83090b3e049c55a831502f2046c2f58e1b08610e0e04d809d130d03860708b8686fb00041c2435780021f4219ac62703ee07e45c74081899e12cc36e8125194a327c67f89c31b2e32cc2fa84290dc602041ea8464860f12cc0508e610b020e943a387490db219641dc8e1d02cd0bde02d8c5a85d72eac1eb8c2285b7399c714425985fa3b1a125c24b185a1814630860f1929092e2e286fd0c0a324430a8c62846712ac119423980023c7a0fdc46b086640fc1be41d780020bda0cfc0012031060e0008a0b1f8e23820b7c00116fd058e0b189c90b9a26820b1c5cb0b9e2692061c0012039026626987ba812b116469f8402808b00047b7402b88b2100a009caf7000300040158de10306026425380450026005c04a87eb14ed004e04c84a71bc2004c17784c902de067c3da8163123624f423884e70f4e424c38585770b8a19dc5f880c30c2d058e01581830992004c54582ef094e03640fe8e8d02c6185c083810501761f820cfc1830992004c5458045094e37844a18a9913d61f8c0eb416f8026060c02284a71bc225143f289ed03ae2a6a061c19f03f5004e01581830132030c31c8045094e03646f081fd12922a944f884cb05d6004c7468aa102c641fc0818107020a3f3405d8425151d030e0c1802b0186378400b804506ae2a12061c4a7018605bc6f081830992030c54582ef005602640228239094e03640fe893b15063a343da81630c2e29f4083810508e202ec77440c386ae02646f084c9094e030c2c78e8d13c6116c83f4239928a30c454241d785da0c2c26484730f82349c3db8d2316c23a243d387090b36165c2f3811d07aa15fc375869f0dc5060e264824b1d1e08e40c1831904b214542648a8b0132092c17784a71bc200ac4f587b513ca11c41e987a70e16424c2bb86770b8a058c30b89e90206024c34087eb07a2246c4f0834503ad096626482391516026412582ef094e378422f8ca71d2a1e9c385870f13d615dc33b8cad0da627a40b186170e2e040c04985c507a23ccc199838313c9092e11c82ef0c3e129c26481830632378401581fd1136026454588c5049614543da88bf08e2139c3d387090e1615dc33b8cad089a096438b8093004e040c08285c50fd60f4405d88bb068a0c1c0ebc1d71f11092e6f0823911360bbc253845f194e1e9c385867717f108e626481831bc208e431c84730d4d08e60c18de10c72232a0c1c3570306378416d41839bc20d5c45e40bb993e329418589c319fe32cc6cb81830175080e7e6824b1f7d075e5b2850e80571324015409f855e3d6a015c09f1dea00aa04fc09f1bc2075a04fc203013e0cd4252845d04720cd6101809f066a252431c835712750cd6101833511de131219ac2030c720cd44ba44c592b60cd619a8eae88bb1e844a044258e121992183c4c9094a21ec04c8eaf151630ec33b888506461c2c3da84e708e2220211cc4a5099208e2101c4cb04063bd40eb4203860e129c2398e89040634921f1c189079d0f2604e8a02865b014409c4325862237920bac2af065905961b28deb00b605d2061c001151102560668634808b011422f84c501861294273870b195a000404c841d076213843338a8b05de1c5c719845d0b920252061cc3b008a00040618639064a2522061cc3b008a00041e483251275011661d802b019a117c26280c3094a0112061c099187600ac00080cd018618e431a85f114f5030e1e48099187600ac00080cd1512278c2c78ca7094e0bac384870b193e19dc36b81650b2a024c2128706817f032439e805101d902ee06183d5017e02ec371864f085216e41f145698c3a15dc818455989761fd22a1c4bb0f5514e61898db0880712ac201443388ae10ca275c4731fb513960eb8a3c813f091c04f44d18626213a250cf731b2d1226076800901dd11962b485a10d2e1cc222ec4d112850b6e00082da83cf079c24444258b620f346c280e88803154c6cd43a988ba308a181c69b06450b6e35089e285433a743ba4279906215d212ec3af1e71094e04884248467)) (q (ReplayFast.packedGroup 6 0x5a40da81991c8617dc332866706fa17fc7fb86b5194a3d1c22d4199811606620dac6390333390c2fa415f860a0924165815e820b172c22c8e6a81eb0e941db40e7921613a204bc63d020e039c04b85e51be606642ce8d970ea232b40b880e71be6025c2f281070b3a365c3a88cad1c6615dc38b85c51c3e15fc3a986550cee12cc17784a5020a03d41dc855d08ea186a0ccc107020a039c6f982e90332075c2e68ccb0e8a1a94084824c8333025c2f28d970ea232b466580e6820f025c18781071fea32c468387de82e31624730858682d742745f041059be6040615782b70949039e04584711be6022c28e80970bca0c3c07382d109c2063c080845f09a62d7414282910426085420180b30b2a0c2c7d089c28203022c6f9851d012e37b46f88db70a160a2c14282ab0a7d039e0458df30a3a025c187831f050a0a1c0848cb10806039c6f68db70a15039e28e82e70bca34d42d784e11bfe12840af40978c7a025c6f9808b0a3a042427080e7033237c46af87d51761039e0458471031e2f8a04bc0e70202032c059817104ba041c1f98df3062607f406c82d7040e082c14b811b02d6025c2bb8104812f12ec30f82990b62156c2a180f907d204b426f849d097a171404b8d690e2e1dfc3a284571bed05ae30f870f0f521cc433a84d702d504060b8831d0626040413e82d8820305c418e83131a3a040413f82148203097407380cb1be60c4c10785ab0b5a141c14b8197048215f42a183470486396c29b40e79be605c4073861f04ba0ab4386827b03de0c4c18e8101036a2912121c4b30c3e1d2432c8dbd0e1d06d618e81b501d9040638684b305de0c4c07580ed0126029c2d1807707d20ce46b981010206059c33f874b1c661c5c3fb85770b8a2f3c12185370f8616c2156cdf30506085c07385ad1a6a1c52083c0cd052218d438c410589660bbc3128f3f03a61cfc0848107020a02ec2ce42918626033439e82830fbd09760b8863d1be6187c34087170e8a19542f0811705320a4412e825316ca181212ecdf302e218f40cb861f0532178434087170e8a195418e8291062609745f5827f05b2134410a82410ac616ac643857c84bb37cc0b8863d032e0ab430f84c10532178434087170e8a195408b829106260b5c0f481eb13ce0ebc0598207052e0bcc12e80ff057a1bc424884a485e7137c5b2843710ea111c15e80ef00760e6a156c31d019a279c0f48bea8523045c24284eb0c3a2f0c28c855d0c55065e0cb8d5f006603ba0f7c1711be639bc065870c82e31c6c64982d11c1e02cc18982cf0522046c19582f303de15ec31e84710806138426b830b02e21a0c34386a30eae0ab46cb81090fde32122bdc63d0e36324c168832b06260b3c1488e0f016607bc248c11b0b9a332c39f8745194a1a940b8849109ea132a0f7c63d0e36324c1688e0f01660c4c167829102360cac17981ef1be614742ce858902e21a0c3438cad0eae1c5c7198e611b2e393430486810aee161c2bd8dfb066a029c43a47319bea100a38dc3131be6324c16782f3051e083c31e871501ce16b461c471588e237d4252470f8a3a162409285868e1b0c4c3ee470b8a923a0a384c5e1022e231c6a18bb88e0f0bfc184842c8dfb17b42fc46cd821615fa16fc2df0d9a0c6a05dc4d701750f3e5eb8b67029231421c0c571079d0cc61988c7907020ddc63d46fb871a1c8237cc4931b7d1bce486899307f626c2376c2b510e50a4e43782928dd709a411d82c08dd3103422246e79b6635841a746db8ec6313a1d1c11707451b4e4d98f8d007d1b46300818718450d4e1a986d10282053c5e646d196a6051459f46c59b9a422c1cf46c18eda1cba24ac4950e651aee25b8fd11c95079e25986b503ce1ada2e1c2ff0b851ae635a83e508ee3be2359c5eb0ff11abe74d86ab807603ba217c10b085d1a9e270808b0a2909260848ffb04911a865d48b4b1fc23fa20a6c53f167e05345d040f78d4203dc0a9815116691a865a08bd9029e2e8a302c47f10261a043fe4249846e042412440c18b420304302469f9fce12b21ffc18907fd17ee1ca8035069d02e618985fb01710006000880081170004045469d8002214234dc0010ec11a5e0008da68d0300047d8467d80023dfa333c0011e31199600088d28c9f000445b464b80022772316c00114e5189e0008b1e8c2b0004470460b800223c2302c001149517fe0008a788bf3000455f45f780022aca2fac00115b517ce0008b0a8be3000447f45e7800225e22edc00115a917660008afc8bab000453645d380022cba2e7c001164917260008b0e8b73000459845b7800225a22d0c00112a5167600089468b370004443459980022c122cbc00115dd16460008ae48b1300044f7458780022a522c2c001119115fe0008a9e8af70004551457980022a1a28ec001154d145600088a889cf00044fe44e1800228ba265c001125113260008a24898b000450e44ad8002282a253c0011395129600089a2893f00044c6449180022452239c001136d11c600089ce88d700044df446980022252232c0011379117e0008b2888bb0004590445b80022b3a226c00111f110ce000890688630004531442d80022962214c00112e510960008a9c880700044be43f580022c4a1f6c00116110f5e000882a87a7000447443b980022a321dac001142505b618584d70f1e) (q (ReplayFast.packedGroup 6 0x9241e6840d04850926768900e848b1014482424387a236a41a287108427047404082130b9a081207ac4d3096608142e28081023a16440da84b5033e235c56e8edf1eea0e9433d867f091e1b641ef8e4901e90816040811d040a084e1098ae6840b0474040819f11ae3cf450041b5810204742c88637023a02040da419f8486067c1024243833e077c040811d0b2218dc6d98ae715c2387c39f8c9f1c0e2b7a0cfc081023a16440cf895704262b9c1218ae302da06d2121c081023a067c7cc89568427047404086370b21067e040811d0b22136c70083151d3a1d740bc8a4f0c6e2b8c08d8129023a02045738e3b0f161d445708cad1c6615dc2a18a01091a2b7208ec63d023905f680685c0823b18e41fa8df51f1a0ee434d85f305e2047433b8cad1ee21c5c08185c504ca077c37e8e430b6e0c4418f83571846119400b83e5064a05f45cc87430b5234d46cc8d0e823b18e41fa8df507721d446f983ed1c0e077a04cc08b033d020608e809905fe020410988a111ca134c2eb863081030204109c22f04622612040c2430bca047404c82ff04260c6445088e51102134c11088b309661b74040826f194a327c3ba81df138633fc31984d901660f5408d85950e3e1b8c680902a8487091404c88a10442090c4594245845e08a44eb8243862e084c26d8099063205e42f685eb03be04cc3ba411d823a0264475822f142908e60fc8774846f32843ba42358bd61dd204cc099023b18dc10940998426026417f811d1b6630d4586411d823a026417f82b5206a084c6d989651c0228441108a5c823b0474109809902da0bfc15a8c35103e01f208ec0990426136417f8c350dee1ae45864099823a02647cc89ba8133084c11a82e31942259c70082b514be0264583423599422c42109c21307a608bc1da421381160fd41f684d304261b940ef4213846a3a74109423581160fd417181f90b91084e04583f50b6e0f5c18c867d00f9081e26b830b194a327c67f86311c9a046c2f2844f0ee9062e2b58592823f38ec3ba411d85660c6417f82070eea2c4441282e306361ad464f821312ce01f617182ff06361ad464f8cb309ae329477f8bb70d6e32b433b8f711c661c5c30b85170b8e009c0c5811f023a01f42f485670c99084e2e48e0114be38a458342078bd6133c15986888243048c09089aa8407042436641f9899e17ac15a85c283bf08142fc8203155207e44a582fd03be2b046d98741206a2aea0fccab904062aa40ef8ac103f217e47008a4305c608146d982db1575080e31e85f883f307e455482030c722b02101c2ef119a080c55b83c10cfe1d2c73089f48407080c4a584b3119a337455c8f050d0619dc74289f4840717e426d8e4b040a11dc7c68aba83f327d411788cc83bf18dc2fc41b595c23e3457340d58506017406a8d7a83430bfc16f4137869a14c41a540d583be07e46b8828300ba068414c8fd50aae15542a88331026e1374095844b09260f9410180d51f1e1be40da876d01de022c0538e8281ab036418884dd1f1e0c7437c903901aa081c0f982448407137427985f9060a16443e585f2826f046c14c813701fe112c26184d90b6e17e469686850d521bf413b41df83f20a0c02e8be51a3e080c6e984d909ba077c75f8d671a0a340c14a8c0f057e0b04045801509ee0c3c17882d91bd2081c484890b0672279a101c28300ba07e45f280ff026e080c141805d01fe04dc0fc83e51a3e13dc5f28cf11ae2269c60784ff180202441a84203802e01e20fcccf91ae2080c1cf81f90506081655e8768840735c4141805d1ec63d7c5f2813b1fc23edc3cc86ff1c020e6404585b104be1ca20fccd7105060db43cc833083e70df40bb41ef8e6216720ebc4e51bea18b20d1c5ff0eca116a0cfc17706fa068c0cf85fe834705dc0cf837d013e109470387510cee3adc2c4419f9bea027a0bbc1d7034605dc6f9866482ef05dc721859a82ef06d40bb861505c219f40cf85c30bd60a820dac1b502ef05dc0d1c5850c7210cc2598ce90b9a1d14352851509ea11a20bbcdf302ee0bc4649809f033e19947028751195a38cc17784b30c4617143ac830502ee07e417881a304d208d428a81f30d61068e719857705de12cc31185c51c3e17c40fc8311049e07a428a8ddf1cc2182c7fe83d082ef0c44327830903de1d4c3aa86a90d32327414c82b90cca1a5c23481a3054609cc0bb811b05920c8c7c880b3089a167c10241f9993a067c08182b90cca1a5c04f83050c6212cc17787510cee32b40b38e3303f214520ffc5c51cd507be714844c83af145430a822b08d105a6187861882bf17b42ed409f813e05a40af808b036b18541708665053e185434b85c3033f134c226415f813e0df40da81d7053608dc0cf84ad05ca026c084815e833f0df4117819f1fa613220ebc579045e1622047c08f05b106d62fb822f09cd060e11c818282d3027c2fa81690b320a7c34e851d05ba117c2698599033317b42e14169813e16640b48ca10b7104c626e80c9026105a60b48403002e18b404f859905c2117c2fa829f0131027e0b48639080617d418285ed013e117c26986310ea61aa41528357002e0c94316811b03fe11c204fc5ed054a0c14219869d0a3a0424173823717ee16e422f84d30c621d443a9829d0cee1a8c339809f1eee189a04fc51d0d02027c10183f482d3) (ReplayFast.packedGroup 6 0x51a118c4f70462003468543658dd60b0a1aec2ad18f90d0e19c847d0d750a3e1b58cf9051d0c9e30086b318450bf618e890d1226385448b42ed98fe2ddc1568c7085b716044c1408f811e1272155c51b0a4231b2150cbe3004a00b45b6427d828e111409f427385962d42124cf41172508e65038095141108c627c8343075d02060408b50845f02e406b422d8a92122a109c2db18350006000842d095a087c239404996b201220fac08b02ed07b608482048387314c62482ab189505f61d684c682e71734337416d9c86139a0b4c16908bd05566088c090556306a097c3d901d9038e1668d88813b038c0f98177013a08140848bad02fa2e22071c1770b2e08bc071411f842611c2071c3470b2d02d60b9812f024a0364392816d045a038c50384ab056e11b42e58a05016a3e7c65186830d0a165465686550ad21882071c12501b21c940c1817302da08b4033811f01c609ca08fca05061603647cf86870eae047c7cf86850ce602d426b830b00ce11dc1f282b71c4e1794227811b0d5a05540f680f482db049406c872502e604bc0c18f990eea070c0b689b283870364092872502e604bc185898305da388439f8ca5156105ce09780d9024a1c940c1822f04620bf415a8bd5206a1ad4103898882df0ad403e412f830604bc11782310c6e263a097c18303ea060c1168172824b0494097816f046208b47c681738c6e28320b7c1c3025e07d47c68124825f03640f9812507e605bc1619004824b03640928231025e07cc0b7857900ce08e2097c249024a08b4118817301ba036450380671bea278c097877504fa11f439c80ad0792118c5cb427d81b21dd418a807902ca0d945024249824a08b411880d9141a091403389e3107208e616181090d4104960928183038607d631b89b883870b8406c81c30471049606e80d9024a0a820e1ce9d01b904be09980b91f12033c06884dd096a11dc71c827d04d60cfc28781111d4d049672e89b301ba05cc4c185eb0c3e118c18a809b1e4612cc6fa8c651e7a049436e8577133a19e42e28273193e08ec2c586550dae16542d8855b0c360a6409781c30ab20b447dd881a82e7036444540dd83060b0406c837f04920de406c847b09b20b0431b81731b3e041c06e8e5500a22e4402a8451064e3eb41ae860282e70b0426c837908f6092406c810702e601cc72a901f083600d47458f5f18922f8c6288c3d176a2e4c0dc83f9070607d4602898882e7013c028817300aa0c9a124c379073a11ec16080df049204fc004903886ff1dd4083837e873b041c16080d90eea0dfe30085eb18b10de61608379020e01a45a5437b820e2ff21bcc0d900f1038e0718a0486ef16bc0a343758666245a1b9cc2317fe183c3068c2486e331cc64082ad16f1020660d808118110dbe0428cf2815307a4054436d8b7e17f21b2c243169d0d6e3908ba501d90ace159807c86b3081c35a43558f1e1ada1a3c4c5056a0bfc37b8ca10f961adc50d8a190f1e18dc50f40958216025219bc6c9066e31342158c5e866f108436d40f781ee103c0a34331863a2224441842f10ed0cae6ef8c371daa33ca190cd3705bd00ae085802a8183030422d431d924a179c31e895d0456244204ac0951c410c3e2ea8e2908b90c160bb84db10fe13647cc832285e70fdc1fe4235846a308a16dcc0905b6306209bc035026d05761218c1281c7027405a80e30cd619b4652867702b90bc625a8e4085d7133c2f585c280db0db403642e986da157a172c36d066d0b7e1b6835a85bb0db41ac408186fe020216dc37b01010b66230808085970de404042c986ee0202157c37501010ab61b9808085570dc404042a586de0202151c55d0101060e06c8182853b00fc47142458c6e091214dc5270bf50a5631b808a85231c846e88146800300043258225093d0936163824d0229092612483ce8133026431f428b85d61e4a13fc573093901a6034808084fb04b4619427b9aae1b9a030c55700c2136467d4277856a2362139c273130e08bc4d74273845a08c4501414d80a23d8c3828138828715f410b40f781ee050c0a6426f800e003c03b4269811a03aa07bc0f716d205140a48b38849309240a9c15317b909961cd83210101097e2ab854b033d09764348080849b005400780d683f718ec045414783f60e8404041438286052c0a38b3c84932dc40a58b42848b022c0f9424386aa0202109c22d09c108161be8589045a12920bdc17b06c907fe2f5832282f7316c7be8cfa82d337d42124107856e1bb2035c06b010103361cf83310101011602f8c5a802f380400b8205020e011430080cd08fe204c64540cd819a03b40b482991c020814083809f002e0334022831702f6125c6588d171e161e644f38fcb0672115c0ff86f482d308140838317063e0b440b442059c02077e045863e836b377c78b819f873a21b4040418f9bc6106208ec18f08e103d623a8081810204742c8863715ce077c0cf80f515bd067e040811d0b2206d431b8ae703be12d40cf82050126185c33a82071aa6255a102c081023a077c10281cb0b21081608e80810b2218dc573819f11ae15dc7918a0083bf020408e859103be18dc57341df823a02045008591036a11dc57184cf033e084c53e82050b8a12d446b81251e463adc7cc8add0aee19d44ab8c9f09b638ec7028a4f03be162c122849d075a)))) (q (q (ReplayFast.packedGroup 6 0x51c1488f0c85e33e3414e423185b217bc1f281c903321274118834d061a000c17842d99a420d243c4834b09ee3b6c066415d85b20572194c5af07990a460f685ef052109e6020850704f10c966238b47068d0c8e293827a85e3066417880050f7d0c7e0b88cd085eb086c24e416d82da306216dc2f51f85023616d89ae80030234000431987060002187c34300010c261be8000826f04dc00043018656000217cc76700010bc6178800080c301840004127824e00020a6c14d00010bde61b800085cf105400042cf8d82000215fc6bb000109ee13d8000855f1be400042a7892a0002152c7b900010a7e5c68000851b2e1400042778fb60002128c78f000109067258000846f358400041cb83960002103c6bf0001081666080008407427c00041f58d9e00020f9c63b000107be397800083db36cc00041df9aa600020ebc5e30001074e67980008393136400041b189de00020d7c477000106a623e8000834711ec0004199896a00020cbc6370001061626d8000830718f4000417789e600020bac4f1000105ce25c800082e312dc000416d98220a94604416998220abc60d41678df6057e17b80ec82b700042a884b7101e0e0402041598a923404135821682a706a4722412b903a000208fc165033d040605a81030142027201bc001006e002407c814d1b6602c2079c25b08223e72061c00109b215542ab84548183015462d40bb8eea04ec3008336813f17ac2518bda8137202c000409999f2067a013cf1701dd006e0558ff30391000600d809f0002009c2d084291c0e1d44000809b0995009e00d809f023e0bbc259816d01361d4434180991966270c67f81fd0f8e165405980c10aee074c79f8e3301e6009c39f87490176196477740c1823e05dc15385b0813712cc33b8cad08dd026626b87510d06270c70280010181006e0808df30002047c0fa801b03de05dc04b81d707f605a200dc01b023e07d414e8df50af1006e18c81008033410c69a401383620562000c01b08ae000408f81770026027c00b809b02a6026405f8c9d06ae0a642d78479064a1d6c6c8811b0256308c3b6854301860594035815b0ce219dc30b8093188e006421841538132026c00d811f02ee004c1ab8479064a1d6c095843f0eda05940aa411182ca414a04dc01b08ae0004009809f06ae0bbc04d8c9d064a0a6408d844118463f7c0af409b823e05dc009809f05de005c383867d061e026a00dc01b022213ac60c41118222006c08f81770132004c1ab875b018a02fc192812b003a059415e839b01de0dac3b98c2305e6057a088c01b0026047c04f81f50b8a3eb47968c230216057a00dc11f02ee0264009800106ae1d6c06280bf064a04ac00e81650236054c14c809f0222105c2e287170e8a1d2433986590c2e024c077806500e2006a0b2c0350d55056667b8f090199054e0008c9d0203047c0fa863e8003047c0bb80170002047c0bb81970026005c05f81af013e07d40eb835702020afc0d1832517da046c24f84a501860c0208fc1830c72047c6fa82048133004c04c411d80ca054c1e7408d811a0dba084c52d1829040e08188830212390c46741098212230408e8df311b1047618c82770206220c170831902ee3ae435a86b7040e19dc7c088ec8213042446c811d030a23b208ec1770206220c084811d11b104266fa83288207040c08488d882070c6411b8e9d119e040c0ac88c08207040c12288f282070c6430f827711e612cc17f82e102ee2ecc3e5882f020623b42e28caf05d61c9a0acc29f05f20b847188487033102760bb809d0c6e22aa04ec109113e0bfc15a8177013a0c8c171903506360d54452411d86b24022084c63d02ed02760bb8ca10c7a227a045c8f3014222aa00dc0f502b50066262821f08d5004e00d81f3002604040bb820503da0b9c31c8019023e1ea433c86a51cc900661028df5023a1382009c01b02ee006418a82051d3a1dd42678ca108c617ac0ba811b02f21264009808b013a3c1c2c7869f0b31022e0b2848302b9006e0ef8017011637cc0eb8e9d00360a640b98171011616e422f851d0c4e402c101859f08c60b9c08484b1074a1d443a987550daa19dc339865702ce024c07580ef016601941ee842702b105ce0458e9d1be6005c0eb801b053205cc3ae80190c6a0314128876d0952144412084991c7e040c14680ef01260b3c06c821f0d4d0b3e25983c7061219d20b9c4a508e205cc253428d9b2603946974251800e094200dc017011637cc0eb875d1d3a006418a831f059e006c0b88635018a0a34094851104a3168c13882bd068a00c41284309993e080a0b8c4b304061d44656817084070c248058e290c6217ac2e7417199d205c200dc017011637cc0eb80d90d4e087c23840198032006c30f8e9d0c09006600d8df30031026e7c685d88037006c0bb8295013616640e085d28137006c0bb82951d3a37cc302401b8036138406c86390405006e04d80d9040637cc74e86390b72174c00d851c86fb0c543ae8635171a031409482bd04e10c3e18d86b5193e1f2c187420382ee0df433e8203022e0b0c5d443a185ee1c2c6cd439f80b6067a1cec0ef1d0e051a13fc26710c204fa047c08f04fd0e0e25b8da882af0f0c0ab42ad855a30221aecb7506ba31ba1bfc4f709150ab65a882ad18210d1e1a38a0285b70b6c14e4379888a) (q (ReplayFast.packedGroup 6 0x100406b85b1107606c41df8e0a816f05c405b422f80d60e1c2a48171016e0e2c1c38523180e09020eec1c906be23520dfcddf00d606fc0ee84f7045e37a40a3422f8aae0e342854169850205a416041dd80d605c40c880410a5e0f3460381770346366c67d838d01da41c20c8c171032106fe0b88549070e14a40208191875613b476a81d2821f17ac5b540f5854e0c02035cd0103ba01ac5ef850a80d7077468080f5021e060c0c8807900d5064621a81910392340405582c105863a7418f807504d6016c117410f82ba01e408781dd028d03d60fb87211a0203d40df41dd8a92159429483671a021f4a087cd79021e14b46ee8d01045201ae3cb81dd00d62d6a087c5b11a0208a408785350379043e6d58003001e363c0e4834f021e344a0eec1dd169908a602a83890c9107f61d080cc838311b45c5416f9bb209fa03ec07d032e060c0b7807d05d6070461185eb10a60bb451141c180fa0c9c18a818502f20a1c17582b517f901f603e8197083a0b1c0e082ea80fb0bac17f8b9d05d60bfc0f681c9032e07f4533807d063a3a7400b807f15960d142f68c2308820904155407d83da0ad4424807c83fb0bac0f682b5109207f403e831c83fb07f40f681c91d3a2b2c2f68c230a9a08a447a81311ab2307a1a3c2ff17390d1647a8b9d11f508a611482eb8306065c32e819903da05bc00f81de82df0bac4268af5164e05bc4b842eb85d63e644ad42eb856a3e6417582e312e90b1e59181ed164d094e1f583e7090108c60e48362835f051c11880cc81e706641ca80f30825055e19a8346825f04bc0d181af1132055a106ce87035208320abc1a3035e055a097c01f04a600ec240812f067602be057907d1a31094e01d818501da02143b680ff1afa02ba097c50d03520d440d8812f04a603fc6be4157890210fc0cf81571bb503a60848d111d0e0b1c074434382c614645df43379e4234446d6405f80c233ec02f829684f3062413c431995f60eec569408b820602742c0808b11120a7425887cc862303bc0768e8700b605ea176c0171942088453442ab85fe2c544088aca84e730441398c1a833b0c541a2817882d30c4409d410f87560eb402083610039034e0cc810f0f61016602c80d280d301a40ce8da316a101a60ce8da303ee10fc374816900d6070c00f80690216224a0b4c16917790a46148902306950a468118d4f01a6391418c416982d22eea0ffc183058107de00f8480838706746d1801f01de00ec1a784fb1a8e376c0dac1b11af9055e1de81c901da015c0ab419d832205520cac01f0f460b020c6c2b71a6505fe03481fe803f06a400f8079035e214c0c18b5100d601a419b41198582041c0e1401f835206bc0ca8119003e06c4075818d030603ac076802f04de0534167807700a605542d68217179625fc446812313b6295c1158996823305fc00f81a9032a0464072804f097e15640b285af02a9046600f81b101de06340ca81a9003e03bc0da8295076206bc0cf85af0b5a04620bfc1950352007c1d881b1035e0664003826f07d212fc24e81b505220efc0cf85ad052a04663348371183a067c5f182a106ba05fc15581f70a7a04642c185b30b6a1cac17686510a4a372c2ef41958352063e0d7835a803f06bc0d4835b003d01d607680eb00aa194a00fc34d035201d40c1801f01de011e25f803305e9007e1a681a902aa063c0c1834d035201d40d881af0b5a19a40238247033a007c0178039183a0d741b88be303ee14f42b3817f0556065434586430b6a101c176419d833a379c076419d83520d62023c343033a0b0c41c80e5005e37245f18c4918aa30f45cf80471895063e0d4819906d2022424d834d031e1ecc6b44369835201d469485b0869b06a40b284bf033206c4202834d09f22d5424e435980ee0034057434784920d1a1abc9c51362243c63489c0844b4104112822b13bd0d0e161883904b90c9635e800a861b26d4091890c84e30014006801500ee09c217ac3cd06490b2e0b2834e8593060c161821390722ff20b4c2cb1675057610982c90e4205740b48c18839726d44e682ff105d05b6161886f058105762d68183042605b43a781cb061a0bd4164828d0e02065c0ae430d842605b401a8dc912fd0bd60b682130e9e00d46e48217039703942d781ca8593084c0b681c903da09043c4415d82ba1f5c52b893502de29c20aec15d1942294a148c3e91af9084e60c816d01de084c1488b5105923042109c19902e2376a0b6c213045a05b2148c17703920d6a10dc49d086e03fc1aa4075861a0a440ba85af06860bd40d784371e1a067c1348075000a086a1aac14d0eda0cb21a4c6131a2e00c41a2c31502521f6217ac5af068605541488481036205d417a871286870c340c88290866f3284448430d861a0a440ba85af066e0d0c0aa826908710d0e2d78337061a0d6c0aa430d866e16ac0cb85af03060a440d8817502aa0c341a2834910a60da44bf82170e42037c1a1434982aa10e42bb8d0116c625fc10b8d31116222e415a8776868b0a440ba81b10b5e0cdc186815500b60d146868438868b16bc19b8ba502a90c361868154868721e44588c6911710cde0cb8291036205d4786852d080a1274195c56d0b250bd6202800505e909a65b1826904350c360f7817900b62e9418b8da108710a4614885af04250a4646885af019a) (ReplayFast.packedGroup 6 0x7c04b80d7074602e404dc10705822ff204bc15d012b07dc74e819506f501ce040802f805e05743238095026e07da017c15d012e05940a980730b62026c0b2815d080a03ec04a874d0a6a13e427b8253000234f42d38295030600bc13383428137025c0b28d7d097d025604a807304e5025e0d8815c812b05740c7837f059501ce053811080c311246c04053822a03cc089404f9bbe0992020c04f073d00ae2218cfc8037083c7644013852a060c009803f00360b140158959095e247c73080a100821d2418e865902160f1a020c199055e0c1c03e402b8306004c0ae801b058a00fc015895f012a1ce44ae402b824e057200dc183002600fc00d895f00563e3418e402b8392080a00dc15d0306004c71d8751195a1bbc01f84b300560bbc4ae87f712b2123448f401380260bfc17081f9186a25ec0f6831c8027004c1a3831c80270b8c17f815d03320ad40fc831b0d6e12cc39c90790eee09444b683b303ce134c03e4001803605c40bb80610002006c00980cd0082151c0ae807d0392214c1218c2302fe2d3a020c0cd1aee0992009c00100360184066856104ca149c0df83bd04f201040c4833d0136060c0b882370bfa16b40cb8575033640ec16b82d505a2004c1b28053016205b2029c0cd1d263af2009c1bb1e76004a00dc00100c2014c0cf818300a600046ef81bd1bbe006c029800100e616c40ea8189058206ac445407380e60cec0d1801f0a0e056c381800f07e206d200dc07300a6060c04b83090582006a04bc00100e6014c0c1807d0676068c0cb80ef078a16c42838096814b06140ce407380a60004030827280a7060c02980a51aee152c03980010fa5029602981f7039201cc00080610fa6097c0c48905014a0b041428d7108a9029612e81cd17c501ce03985af183901ce2bb801f00a61a5478b83cc80a70e44029401b800201840cf8ddf03a900060b8801b00e601e47f080011b3e08dc0a681ee81230d54167407382e2006c0ef800100c2060c039826f03ee3a7409880770b4600d41e685af023101ce0c1817103be0c241cb83931e120b0405581911bd2410c27b8ce280b3036408682f080670c7457d8b2d10b60aca00dc033003602440378073000205c40cb80a50ba2035c02c830f1b520e4c19d90430bba34d47b084e8814b00cc00d8091032e01cc03e800100c203ac0c18097073203d41e285b11a8a34d204bc0c3003e036c15882ff012e0c7441e8ec714d5025e158810c81230004019818310a63e64113407382c2014a02cc17d03a5006e0fb801a806705c40e4803302ed014e2b08563016d00ce019800100c20e5c03c807d04e216b426385d1005100ce019801f034601840aa86950c92014c69a40338392090200dc15d00f100060008183003600cc02c8393005d016601980010036377c0c180a502ba0cec28382c10b6206240d58d34806700046ef8035014a02ac029807707260ce419d8507032e16c42ee81890aaa092a017c03504de057403b8dc90afa007c20580e31f3a1a541b2401b800200d403c8c011f2a0cec28382168003060c048803300c202941cc81a300020f3401785d11caa08146008217070a006c6d2870c80370b04083877501ba128c5eb4001812201640398001062e006c16885ab0429006e03080a500660e6402c809100e6013c80f80ab0036106c00f814306c901ce03080a500660e6402c801b0122007c0718097058208ec0b58073044614ac31485dc82d700cc03080a50732068c02c80970582085c00d83851b4a031a04bc059014a410c055401b8586006a02cc09100b2025c052809100a60b0c80f8c38812f014c20d901f012e099c130852b1b0e08fc5bd4097858206ac0c440598122014c72a81d309323004002841b203e00cc03080a50732007c02c809702d60b040d581b682d7099c0a1c52b048a177204bc2c3107205aa048c18300660184052839903460244233809100c202940198399020e005c0d1801f05c2043418e883d06310246019801700e2018405283990346007c04b80911da60b246f4832f00fa16c42ca80c301b60ac43c140db807e3e3418e8f9915f5030e17782e1007d02460528d35062600cc04882bd00c202941cc801f0356030c2e88be3043216340c481970bc224142d8820901b6325c84e40c3835606241e64033814a01e4137815d038607dc01980530b46074c24d80c307fd00ce03c815d03ee072422b8061014a070c1378d35006601dc0a18595060240b424d84550bca337c66d807d05320a8c30d84d3202d02960528161872a0a6c03c80a7803e0572052c0a50a0e029c10b86df0a960c4c0b040a78ba20ca2052c523180e0f342e880a500a616b410b40a5805e01dc1cb824080030004655406b842e0c4c10a82d703d2333441d406180c201ac052838706510296030806b014a0cec0df8557014d06fe0b8804107560f8a053c0a5045206fc0de40a580d601840df83cd20b606f40e9838d054d01860df806b045e02941c6824117c6018462140a5814a01ac0c1822f037e07540ec82c3048a029c22b801f03461dd405a809d0456059e46e829d0b9617ac11940a7814a060c117806b028e0cec1e285b10a0e222a052c22f00d605c405280a702ce051c19c83bd03ba0c420b3c06b030608bc0df81d505820b0c11d801f0346029c052817101da059c13b805b1b36))) (q (ReplayFast.packedGroup 6 0x2140078005005e008406681470ade016c743852d04f6007406b8183067e33f400d82bb0239008600a800900ca03bc0768085001e001401781a3041a01040cf80d719fa0084189829705ae0aa2010c06501da03bc007820d008200bc0d1819f19fa308c00a850b030d006e1898836802b0194077800f005e005400d81a3041a026200dc0ef005e03340a3856f19f214b413d40158b5e003a004c06501da015c002802f001e00240d1813901fe03bc5b1801502e206c424e401581de002401781a3000a1434057400981de00240f68e8706ed002615780ed01de015c004802f1d360f1474382e70c5216bc0fe400f802a03bc076800f18322d440a4814f179600245d64015801e0a9c017806f002a03ac0058c19071e306c00d8bfd00422f2c0a28bad214a33f401581ed02e638b43088c20804300bc005838f1836001403090a28037052c0a88bcb006e2eb200bc0d51aea21c200ac015001e02cc00285b1002616546514015805e0e3c1ca80e5001e060c01282f4801f003c017800b071a2d42007c065001e005403280ed01de021400280210036142c01781a30da1003e00a80ed01de021400280210036142c00b871d005e04bc16481a9034606c40cb81750046003c065843b07e21272011c23b1be6001400d80b301ae084417e8f51052d008600a85b0802f03b400a802f0346067c020817a802b00bc1c5800a800f0ad47cc805900450016002802f024e001c0528601184617ac0028015005e049c00380a50c02005c61187350442205200ac005005e049c00380a50c02060c1d44007805e01c413a4005830600140ba809b005e1d740528e9d00e21aba002c2c9000a001c00a8505000a00540ef802f072e008413483af0ae216c2010c021000e029411e802f054a061414f81f5059a0b0424e80fb07de0b6c299402183be001c0c2821a800b00bc11b800500e20242002c005032e00bc11b802d004e005c152818501da03bc064876d02f6047c2ad849d07e216f40108fba800b065c0178237005a0a94002829f03de0b4c1668315114e142427c82c120b100160178237000a32dc7b1876d01d900160cb802f046e00b40138017054a1d74052817b000a01c41d780ef023e142427c87ad0072156c2ee826700430a640198c1d007e030c06c808d00421ef410f8a54806703bc049801706660892016c1f51be602fc09e402783be00bc11b81970b5e16ac3948047018a366c3b682bd023d00966e0804e804308e4506400b801600845a840238066271a010c02f032e01c4010818318220abc1648c1900462ff416080a50026009417c8bcb0246051402c8bad04ae096c5f18c210c0e18446118c1b050a0e540298bef01a606e44e3402597fa30641578197050e03540958c2317de107c3038c21039601ec75d4023805e01c40838151029602945d68bcb0c2607b4058402180162d440108025004e008c01781a903462ff45e582c1024207d40f9831d1226245c0c38104804700940118027805e068c3008c23056e061a012c02f03620e5c03880210346067401281831796306c0ed82b5061900960178071036206741c98397004206a40d18c110306008c5e58c091836012c289853b032e0ba417e872302460c82011c02f17fa0e5c0e88c1b038a2f8c6ba807b1a7500860108bfd005e0084012807103460d5407e81b10692008c0138183020d009e01781a9004e07ec6f98042804f00bc0d4883905b60ad43694025891213f2011c021001600bc0118be318720e5c40140238042153c01781a3072e071c02e8dbb1d7a005c2864021805e002c6088021072e35c401180270fa5008e0178397004e00bc1cb8d7116be01341c88b6d17c60a8407780ed00122cec01186930a8216b45ba40238a421b0c3468d6f05c900860178c1100422f8c0d481a3004601c41c9835501f2009409d826d050634d403682c318122fbc60d8247005a0c940d3406d83e60ae4021c51902c617845df4025814a07fa011c00b16a1008601781a302d20084077806f00e20e4c1aa81b102ea30bc76983cd01fe0b2412a808e804300bc0d1816905921b1c01c824f033613e404380171b0634ec60d400b98220194039802101de002c011812f033d008e03280ef005e068c6b88f1700ca03bc0768bef0a8a060402b80930166010c01780d9004a1f4c03680230cc2197c13686911a6e04f40d282df05ba03c42668645074e079404186e104020f6a005c00b179500860058bcb00e601940668265182207fc06a806504da0a1c03b8075004a00846ea8f17166501de06a8ddf0fa501d606c802318821b2c6224023808600bc06c802280e7002c5e5806501da03bc00484e28017002c1e540238cc6069a005c02f004606a400581cf17c6050403940238016073c5f1811b00ca01da005c11b00ca002c012802300ea01de0668dd506a501d601781a900e7375c5d6400b829230640a08c11175a00bc0d4804301b201b4330868d022e00bc123825b04ae2f8c00581930a42147c646839118e101a60758093015625fc02acf3f1335011e01781a901da279c00a80eb011206c40ba8397093a0fc42d882951d8500be02a806900e616b401780e5005201f2017c05500e6060c2d7802f008d01ce034802f055901a6116805580e600bc0aa805517be01dc68080051a6a060c01781551a1601d40ae806903ee) (q (ReplayFast.packedGroup 6 0x7240d180131f3a3574028801b0029000600280b50006003c00681270eea0a640cb8019000202741158457003e059a000c005001a003c00181270eea065c00c80010a060b0c160823b00160c4c00382a704823c84180801100be0a2c6dc80cc8023001c16082851a690036002800f032e003400f81ed04061dd400c80b5000a02741158304801b0a6400781970006004400b80050662003405681011702048c3ba81a30381005e002800f015a005c7da9038802f00146694011816a0014001800b05820c4c0078011046e04d409681a30532065c0038103001a022c00b8fb52046051c0588d1107c1005e00280ad054e1d7c00e801700620de200bc197002e00d4623845305e5005e0cb814707c20d040c54011800a0b041438234801f00140cb8003030a075c0928011013a003c1608e9d0eea118c00b400f800a00940cb800b000606140eb8125002202b4081807f0e120084124844502de068c0074021804200a416881970016081c1028003030a075c01280cf00fe0c5c00385ab0e520cac76182151e26009c25481291e420fc40ba849c8043001401482d1032e000c0c281d7024a004438480250016081c10280ad0206033c03f8317000e13ec27b802b049216ac229852f042a3c4c133802709520084018819e805300140cb8003030a075c09280110e12009400580ad020601fc01484fb09ee00ac12485ab08a6078a015cddf088a40ec1334029800a065c001818503ae04940088709004a002c103820500fe001c005802903d6082c740402980160c5c0038f110a0e17742d882151f460a24013c003034604cc6c68014804b049400281970006049c3ba81850482115c0eb8011013a005e6508166802b001400380031afe0332006c0050206027446e81a11201001e0058015000e00940018107058200346e7838f0716049c42e813f007a005a00ac005000e003402d8003070e158c8118d4f03360052012c007001a3a746e7400d800a000c003838f070e0e2c15385af05ee037c08180ad188d001e03e80070b5a00a2003c0050006001c00683910ac6408c0cd8ce5002b16bc17a400d800a001c001856300fa002c2d6800d00523ed48118d4104ca09ec054881b06260052006c0070b5a01f401480050b5e3ed413290391bbe00aa003c00d0b5e001c0128027024a00ae0028b470139009e00285d11f260992003c0050006001c16081850016068c3ba864100fd001e0018007034604940074007800a002c00680d1051a001c80f8017024a0042003c00d00160344146800704ca35ac00b90390021001e00285d1201a001c1324017800a16bc0568335013a16bc070816102ad0036102800a8007001400180790016003406681af04620902006c00500060abc03c800b0b5a05641328d770a8e152c095800d030a080c12082d8801b0014005806b0029000e0028079001607dc0018095004e0ab413990231aee169432d400383ee0724005843f00fe00140fb843f087a340400f8079001600ac006800300b6005c386837a8057001434781f105220202013c27306460ab2011c00500160c4c67c802305f6011410e828e804733e400583130526315c2a9836c804333e467e8c5b0a71005600280148033001439280b5112231a444b401783ee002c16082c310ea018c0634009800a1dd400486d0802b0b0408380ba802700140cc83e517290046002818c801f00143ba801f032e003c08d8ca1053a1e2c46e400f800a06140bc83150605002e0c180051115002600282c1020e180409d810f00ce027a003c03b0179001600580150012001c5a8909b0009001e060815e800b001400a8cf9042e00bc1c680e5057e065c1d04005801e16bc005802f000e00140378015071a33f41b9400780122d42002c183052a003c2d5800f0aee0044003801301d6024c02a8299000a36744bf400581d6024c0028015002e0d5c2668c230de60dd460c842303c1004e002801505320044003801706ae133405986f30092004a00bc997136a270448982e104b1001e0088015000a00bc0d482fd000e1bca008c00f0022005c821802f002e065c1cb800f1a6a06cc28184f70a0200042c940178012003c00280ed01de021476a8ec9002d00460cb80110012003c01780ed01de1b1476a80179ed22d22008c017055e003c2d780190022140c2808001081100461578015005e06cc6d68d3519ae00441734019801e16bc01081b30031008600a802f0a0613dc4858001182a18bc2744017802a003c002802f033205c407485af066e18bc0734015801e001401781a3024e07b403e85af0306004c26a839d02123a2c00a80eb0166005c0d980210532006402486f2804300540758005005e068c00b81ed049a003c2d78127073a04241cc8d5d00370dac1b94017801e00bc0f681a30b5e0e74821800f005e068c0f685af073a08dc00d8d35002e30e200dc02f001e068c0f685af073a01c400a80eb0afa02cc09385ab000a004c0c1823702e60e8c010845300460b040968f510035008e1318f2f042900860b981ed002e114c3014015805e068c007812703da16bc1ce81091d1616ac0728015042e3d7c1898a44802b003c01781a303da16bc1ce8ed501ca049c0848e8b0b5600140098183046e05cc2bb830b036601a44bf8d350532266c37990351329002600785af002a002403280ef01da) (ReplayFast.packedGroup 2 0x60c00380030002002c00281a3024e07b413e80f70c05001600280090016001c00780010046067c3ba81971bbe075400c40098016003c004400b800a00040078fe1001a0cb4008800b04250046002800d0145002e002800b0626371466d8f6d0e5a16ec0d6400d800a3f8400080070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22077 : (runProg 6 (evenMask 217) (s22077,get4 s22077 0) p22077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h16 h40 h60 h63 h64 h76 h78 h80 h84 h86 h88 h103 h104 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have good : Claims4 f s22077 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4516,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1155 24),(R Z5454 u86 86),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2158,(R (R Z7438 u16 16) u80 80),Z2158,Z2158⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u1 Z207 1),Z4774,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1392,(R Z5600 u103 103),Z1392,Z1392⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z7774 u40 40) u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3460⟩,⟨⟨(R Z455 u77 77),Z4887,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1564 29),Z5738,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2511 113),Z3737⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5315 u84 84) u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1838,(R (R Z6917 u16 16) u80 80),Z1838,Z1838⟩,Z2754,Z4211⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4563,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1203 24),(R (R Z5481 u86 86) u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2198,(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),Z2198,Z2198⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u14 Z267 14),(R Z4803 u86 86),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u60 Z1420 60),Z5636,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2330 45),Z3563⟩,⟨⟨(R u12 Z518 12),(R Z5213 u86 86),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1659,(R Z5818 u103 103),Z1659,Z1659⟩,(R u49 Z2532 49),Z3774⟩,⟨⟨Z936,(R Z5345 u84 84),Z936,Z936⟩,⟨(R Z1870 u104 104),(R (R Z7173 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R Z2810 u56 56),(R Z4270 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4603,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),Z5521,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2225,(R (R Z7605 u40 40) u104 104),Z2225,Z2225⟩,Z3317⟩,⟨⟨Z320,Z4829,Z320,Z320⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5670,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,(R Z2381 u78 78),Z3632⟩,⟨⟨(R u12 Z567 12),(R Z5239 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1754,Z6768,Z1754,Z1754⟩,(R u49 Z2588 49),Z3874⟩,⟨⟨(R u24 Z994 24),(R (R Z5391 u84 84) u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1967,Z7274,Z1967,Z1967⟩,(R u113 Z2939 113),(R Z4362 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1354,(R Z5551 u103 103),Z1354,Z1354⟩,⟨(R u60 Z2250 60),Z7720,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3352⟩,⟨⟨(R u24 Z365 24),Z4854,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5710,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,Z2435,Z3688⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5263,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1811,Z6811,Z1811,Z1811⟩,(R u120 Z2660 120),(R Z3990 u86 86)⟩,⟨⟨Z1042,(R Z5431 u86 86),Z1042,Z1042⟩,⟨(R u45 Z2084 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2995 u124 124),Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4527,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1187,(R Z5458 u86 86),Z1187,Z1187⟩,⟨Z2174,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),Z2174,Z2174⟩,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z227 65),Z4782,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1400,Z5606,Z1400,Z1400⟩,⟨(R u45 Z2298 45),(R (R Z7800 u40 40) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3467⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z5193 u84 84) u86 86),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5763 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2515 113),Z3758⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5320 u84 84) u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1848,(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),Z1848,Z1848⟩,Z2768,Z4220⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1209 24),(R Z5489 u86 86),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2205,(R (R Z7471 u16 16) u80 80),Z2205,Z2205⟩,(R u128 Z3195 128)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4808 u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u60 Z1426 60),Z5653,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2334 45),Z3575⟩,⟨⟨Z550,(R Z5217 u86 86),Z550,Z550⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5830 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2552 113),Z3816⟩,⟨⟨Z979,(R Z5356 u84 84),Z979,Z979⟩,⟨Z1894,(R (R Z7191 u16 16) u80 80),Z1894,Z1894⟩,(R u120 Z2867 120),(R Z4314 u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4621 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1328,Z5526,Z1328,Z1328⟩,⟨Z2235,(R (R Z7689 u40 40) u104 104),Z2235,Z2235⟩,Z3321⟩,⟨⟨Z331,Z4833,Z331,Z331⟩,⟨(R u29 Z1477 29),Z5678,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u63 (R u45 Z2385 45) 63),Z3641⟩,⟨⟨(R u12 Z574 12),Z5245,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1759,(R (R Z6780 u16 16) u80 80),Z1759,Z1759⟩,(R u113 Z2604 113),Z3878⟩,⟨⟨Z998,(R Z5401 u84 84),Z998,Z998⟩,⟨(R Z1971 u104 104),(R (R Z7298 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u60 Z2957 60),Z4373⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4676,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1358,(R Z5560 u103 103),Z1358,Z1358⟩,⟨(R u60 Z2256 60),(R (R Z7741 u40 40) u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3385⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4863,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1507 29),(R Z5717 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3704⟩,⟨⟨Z724,Z5272,Z724,Z724⟩,⟨Z1815,Z6832,Z1815,Z1815⟩,(R u49 Z2693 49),Z4016⟩,⟨⟨(R u93 Z1082 93),(R (R Z5435 u86 86) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2116 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u63 (R u60 Z3004 60) 63),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4535,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1194,(R Z5466 u86 86),Z1194,Z1194⟩,⟨Z2183,(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),Z2183,Z2183⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z244 u77 77),(R Z4788 u84 84),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1409,(R Z5617 u103 103),Z1409,Z1409⟩,⟨(R u109 Z2313 109),Z7821,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3498⟩,⟨⟨Z505,(R Z5201 u84 84),Z505,Z505⟩,⟨(R u93 Z1582 93),Z5777,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2521 113),Z3762⟩,⟨⟨Z906,(R Z5328 u84 84),Z906,Z906⟩,⟨Z1858,Z6956,Z1858,Z1858⟩,Z2777,Z4235⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4584,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1218 24),Z5509,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2212,Z7494,Z2212,Z2212⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4815,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u12 Z1430 12),Z5657,(R u12 Z1430 12),(R u12 Z1430 12)⟩,(R u45 (R u14 Z2338 14) 45),Z3596⟩,⟨⟨Z556,Z5224,Z556,Z556⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5855,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2556 113),Z3824⟩,⟨⟨(R Z984 u84 84),(R (R Z5365 u84 84) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1924,(R (R Z7197 u16 16) u80 80),Z1924,Z1924⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z4326 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4628 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1337,Z5533,Z1337,Z1337⟩,⟨Z2239,(R (R Z7705 u40 40) u104 104),Z2239,Z2239⟩,Z3328⟩,⟨⟨Z343,Z4843,Z343,Z343⟩,⟨(R u93 Z1486 93),(R Z5685 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2395 45),Z3654⟩,⟨⟨(R u12 Z581 12),Z5251,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1763,(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),Z1763,Z1763⟩,(R u113 Z2614 113),Z3882⟩,⟨⟨(R u24 Z1002 24),(R Z5418 u86 86),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1975,Z7318,Z1975,Z1975⟩,Z2978,Z4380⟩⟩,⟨⟨⟨Z180,Z4703,Z180,Z180⟩,⟨Z1376,Z5575,Z1376,Z1376⟩,⟨(R u12 Z2260 12),(R (R Z7745 u40 40) u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3433⟩,⟨⟨Z406,Z4871,Z406,Z406⟩,⟨(R u93 Z1527 93),Z5723,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u128 Z2473 128),Z3710⟩,⟨⟨(R Z750 u13 13),(R Z5286 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1821,(R (R Z6856 u40 40) u104 104),Z1821,Z1821⟩,(R u113 Z2719 113),Z4031⟩,⟨⟨(R u24 Z1098 24),(R Z5441 u86 86),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2133,(R (R Z7417 u16 16) u80 80),Z2133,Z2133⟩,(R u60 Z3009 60),Z4477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4555,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1198 u88 88),(R Z5474 u86 86),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2187,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),Z2187,Z2187⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u14 Z256 14),(R Z4799 u86 86),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1413,(R Z5625 u103 103),Z1413,Z1413⟩,(R u109 Z2319 109),Z3540⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z5208 u86 86),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1606,(R Z5794 u103 103),Z1606,Z1606⟩,(R u49 Z2528 49),Z3767⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z5335 u84 84),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R Z1865 u104 104),(R (R Z7069 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u63 Z2802 63),(R (R Z4254 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4596,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1278,Z5514,Z1278,Z1278⟩,⟨Z2220,Z7517,Z2220,Z2220⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z314,Z4824,Z314,Z314⟩,⟨Z1440,(R Z5664 u103 103),Z1440,Z1440⟩,(R u109 Z2358 109),Z3616⟩,⟨⟨(R Z560 u76 76),Z5233,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1749,Z6753,Z1749,Z1749⟩,Z2575,Z3861⟩,⟨⟨(R u24 Z990 24),(R Z5371 u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1949,Z7245,Z1949,Z1949⟩,(R u49 Z2907 49),(R Z4345 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4644 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1348,Z5537,Z1348,Z1348⟩,⟨(R u60 Z2245 60),(R (R Z7710 u40 40) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3337⟩,⟨⟨Z353,Z4850,Z353,Z353⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5696,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u109 Z2409 109),Z3675⟩,⟨⟨(R u12 Z589 12),Z5259,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1788,Z6799,Z1788,Z1788⟩,Z2626,Z3886⟩,⟨⟨(R u24 Z1006 24),(R Z5424 u86 86),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1998 u40 40),Z7346,(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z2990,Z4399⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4770,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1385,Z5593,Z1385,Z1385⟩,⟨Z2270,(R (R Z7769 u40 40) u104 104),Z2270,Z2270⟩,Z3454⟩,⟨⟨(R u65 Z434 65),(R Z4878 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1554 29),(R Z5730 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2507 113),Z3719⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5293,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1828,(R (R Z6861 u40 40) u104 104),Z1828,Z1828⟩,Z2742,(R Z4196 u86 86)⟩,⟨⟨(R u24 Z1111 24),(R (R Z5446 u86 86) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2151,(R (R Z7434 u16 16) u80 80),Z2151,Z2151⟩,Z3041,Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4520,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1158 24),(R Z5455 u86 86),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2159,(R (R Z7439 u16 16) u80 80),Z2159,Z2159⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R Z218 u13 13),Z4775,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1394,Z5601,Z1394,Z1394⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z7797 u40 40) u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3462⟩,⟨⟨Z459,Z4889,Z459,Z459⟩,⟨(R u29 Z1565 29),Z5741,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2512 113),Z3739⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5316 u84 84) u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1840 u40 40),(R (R Z6932 u16 16) u80 80),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R Z2757 u56 56),Z4212⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4564,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1204 24),(R (R Z5482 u86 86) u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2199,(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),Z2199,Z2199⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z270,(R (R Z4805 u86 86) u103 103),Z270,Z270⟩,⟨(R u12 Z1421 12),Z5638,(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u45 Z2331 45),Z3564⟩,⟨⟨(R u12 Z519 12),(R (R Z5214 u86 86) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5821 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2549 113),Z3793⟩,⟨⟨Z941,(R Z5347 u84 84),Z941,Z941⟩,⟨Z1871,Z7177,Z1871,Z1871⟩,(R u120 Z2817 120),(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4604,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1293 93),Z5522,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2229,(R (R Z7606 u40 40) u104 104),Z2229,Z2229⟩,Z3318⟩,⟨⟨Z323,(R Z4830 u103 103),Z323,Z323⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5672 u103 103),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,Z2382,Z3633⟩,⟨⟨(R u12 Z568 12),Z5240,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1755,(R (R Z6771 u40 40) u104 104),Z1755,Z1755⟩,(R u49 Z2589 49),Z3875⟩,⟨⟨(R u24 Z995 24),(R (R Z5392 u84 84) u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1968,Z7275,Z1968,Z1968⟩,(R Z2942 u125 125),(R Z4364 u86 86)⟩⟩,⟨⟨⟨Z139,Z4667,Z139,Z139⟩,⟨Z1355,Z5554,Z1355,Z1355⟩,⟨(R u60 (R u12 Z2252 12) 60),Z7721,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,Z3357⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4857,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u29 Z1504 29),Z5711,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R Z2456 u40 40) u64 64),Z3699⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5266,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R Z1812 u103 103),Z6812,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 Z2666 120),Z4006⟩,⟨⟨(R u29 Z1044 29),(R Z5432 u86 86),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2107,(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),Z2107,Z2107⟩,(R Z2998 u124 124),Z4441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4530,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1190,(R Z5459 u86 86),Z1190,Z1190⟩,⟨Z2176,(R (R Z7446 u16 16) u80 80),Z2176,Z2176⟩,(R u60 Z3060 60)⟩,⟨⟨(R u65 Z232 65),(R (R Z4784 u84 84) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1406,Z5610,Z1406,Z1406⟩,⟨(R u45 Z2299 45),(R (R Z7801 u40 40) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3488⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z5194 u84 84),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5769,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2516 113),Z3759⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5321 u84 84) u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1852,(R (R Z6939 u16 16) u80 80),Z1852,Z1852⟩,(R u120 Z2771 120),(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4569,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1212 24),(R Z5494 u86 86),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2209,(R (R Z7476 u16 16) u80 80),Z2209,Z2209⟩,(R u128 Z3198 128)⟩,⟨⟨(R Z295 u78 78),(R Z4811 u86 86),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u12 Z1427 12),Z5654,(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R u45 Z2335 45),Z3589⟩,⟨⟨Z551,(R Z5220 u86 86),Z551,Z551⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5838,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2553 113),Z3817⟩,⟨⟨Z980,(R Z5357 u84 84),Z980,Z980⟩,⟨(R u109 Z1905 109),(R (R Z7192 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u128 (R u120 Z2868 120) 128),(R Z4317 u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4623 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1330,Z5527,Z1330,Z1330⟩,⟨Z2236,(R (R Z7697 u40 40) u104 104),Z2236,Z2236⟩,Z3323⟩,⟨⟨Z332,Z4836,Z332,Z332⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5680 u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u45 Z2386 45),Z3642⟩,⟨⟨(R u12 Z575 12),Z5248,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1760,(R (R Z6782 u16 16) u80 80),Z1760,Z1760⟩,(R u113 Z2605 113),Z3879⟩,⟨⟨Z999,(R Z5403 u84 84),Z999,Z999⟩,⟨(R Z1972 u104 104),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u60 Z2958 60),Z4374⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4687,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1359,Z5566,Z1359,Z1359⟩,⟨(R u12 Z2257 12),(R (R Z7742 u40 40) u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3392⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4866,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5718,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3706⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5277 u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1817 u103 103),Z6837,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2708 113),(R Z4017 u103 103)⟩,⟨⟨(R u93 Z1083 93),(R Z5436 u86 86),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2121 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u63 (R u60 Z3005 60) 63),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4536,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1195 u88 88),(R Z5468 u86 86),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2184,(R (R Z7454 u16 16) u80 80),Z2184,Z2184⟩,(R u60 Z3067 60)⟩,⟨⟨Z247,(R Z4792 u84 84),Z247,Z247⟩,⟨Z1410,Z5619,Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z7830,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3500⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5202 u84 84),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1590 93),Z5781,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2525 49),Z3763⟩,⟨⟨Z907,(R Z5329 u84 84),Z907,Z907⟩,⟨Z1859,(R (R Z6984 u40 40) u104 104),Z1859,Z1859⟩,(R Z2785 u86 86),Z4236⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4589 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u24 Z1225 24) u56 56),Z5510,(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨Z2214,Z7495,Z2214,Z2214⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z300,Z4816,Z300,Z300⟩,⟨(R u60 Z1431 60),Z5658,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u45 (R u14 Z2339 14) 45),Z3613⟩,⟨⟨Z557,Z5226,Z557,Z557⟩,⟨Z1712,(R (R Z6723 u40 40) u104 104),Z1712,Z1712⟩,(R u113 Z2557 113),Z3830⟩,⟨⟨(R Z985 u84 84),(R Z5366 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1934,(R (R Z7199 u16 16) u80 80),Z1934,Z1934⟩,Z2893,(R Z4328 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4631 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1343,(R Z5534 u103 103),Z1343,Z1343⟩,⟨Z2240,(R (R Z7706 u40 40) u104 104),Z2240,Z2240⟩,Z3331⟩,⟨⟨(R Z348 u103 103),Z4844,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1489 93),Z5687,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u63 (R u45 Z2396 45) 63),Z3656⟩,⟨⟨(R u12 Z585 12),Z5253,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1765,(R (R Z6786 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2615 113),Z3883⟩,⟨⟨Z1003,(R Z5419 u86 86),Z1003,Z1003⟩,⟨(R Z1976 u104 104),Z7330,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2979,Z4384⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4704,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1382,Z5579,Z1382,Z1382⟩,⟨(R u60 (R u12 Z2261 12) 60),(R (R Z7746 u40 40) u104 104),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,Z3434⟩,⟨⟨(R u1 Z408 1),Z4874,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1530 93),(R Z5725 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R (R Z2483 u80 80) u104 104),Z3715⟩,⟨⟨Z768,(R Z5287 u103 103),Z768,Z768⟩,⟨Z1822,(R (R Z6857 u40 40) u104 104),Z1822,Z1822⟩,(R u113 Z2726 113),Z4043⟩,⟨⟨(R u24 Z1099 24),(R Z5443 u86 86),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2136,(R (R Z7418 u16 16) u80 80),Z2136,Z2136⟩,(R u63 Z3011 63),(R Z4481 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4556,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1199 u88 88),(R Z5475 u86 86),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2188,(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),Z2188,Z2188⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u14 Z261 14),(R Z4800 u86 86),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u12 Z1416 12),(R Z5626 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u109 Z2322 109),Z3546⟩,⟨⟨Z512,(R Z5209 u86 86),Z512,Z512⟩,⟨(R (R Z1629 u16 16) u64 64),Z5802,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2529 49),Z3769⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5338 u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R Z1866 u104 104),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u63 Z2804 63),(R Z4258 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4599,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),Z5515,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2222,Z7546,Z2222,Z2222⟩,(R u128 Z3306 128)⟩,⟨⟨Z315,Z4826,Z315,Z315⟩,⟨(R (R Z1460 u76 76) u84 84),Z5665,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u109 Z2360 109),Z3618⟩,⟨⟨(R Z561 u76 76),Z5236,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1750,(R (R Z6756 u40 40) u104 104),Z1750,Z1750⟩,(R u49 Z2578 49),Z3866⟩,⟨⟨Z991,(R Z5376 u84 84),Z991,Z991⟩,⟨Z1956,(R (R Z7257 u40 40) u104 104),Z1956,Z1956⟩,(R u113 Z2921 113),(R Z4350 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4649,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1349,Z5540,Z1349,Z1349⟩,⟨(R u12 Z2246 12),Z7712,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3339⟩,⟨⟨Z354,(R Z4851 u103 103),Z354,Z354⟩,⟨Z1500,Z5700,Z1500,Z1500⟩,(R u109 Z2412 109),Z3680⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5260 u103 103),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1789,Z6800,Z1789,Z1789⟩,Z2628,Z3938⟩,⟨⟨(R u24 Z1007 24),(R Z5425 u86 86),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z2001 u40 40),Z7351,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2991,Z4400⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4771,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1388,Z5596,Z1388,Z1388⟩,⟨Z2273,(R (R Z7770 u40 40) u104 104),Z2273,Z2273⟩,Z3455⟩,⟨⟨(R u65 Z441 65),(R Z4881 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1555 29),Z5732,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2508 113),Z3722⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5301,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1832,Z6863,Z1832,Z1832⟩,Z2743,Z4198⟩,⟨⟨Z1114,(R Z5448 u86 86),Z1114,Z1114⟩,⟨Z2152,(R (R Z7435 u16 16) u80 80),Z2152,Z2152⟩,Z3045,Z4505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4521 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1174,(R (R Z5456 u86 86) u103 103),Z1174,Z1174⟩,⟨Z2164,(R (R Z7442 u16 16) u80 80),Z2164,Z2164⟩,(R u60 Z3054 60)⟩,⟨⟨(R u65 Z221 65),Z4777,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1395,Z5602,Z1395,Z1395⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z7798 u40 40) u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3463⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4892,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5745,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2513 113),Z3741⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5317 u84 84) u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1844 u40 40),(R (R Z6933 u16 16) u80 80),(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u120 Z2762 120),Z4215⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4565,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1206 24),(R (R Z5483 u86 86) u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2203,(R (R Z7468 u16 16) u80 80),Z2203,Z2203⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z277,(R Z4806 u86 86),Z277,Z277⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5641,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,(R u45 Z2332 45),Z3566⟩,⟨⟨(R u12 Z521 12),(R Z5215 u86 86),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5823 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2550 113),Z3794⟩,⟨⟨Z959,(R Z5350 u84 84),Z959,Z959⟩,⟨(R u45 Z1873 45),Z7181,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u120 Z2820 120),(R Z4306 u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4615,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1304,Z5523,Z1304,Z1304⟩,⟨Z2232,(R (R Z7610 u40 40) u104 104),Z2232,Z2232⟩,Z3319⟩,⟨⟨Z328,Z4831,Z328,Z328⟩,⟨(R u29 Z1468 29),Z5674,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2383 45),Z3635⟩,⟨⟨(R u12 Z569 12),Z5241,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1756,Z6772,Z1756,Z1756⟩,(R u49 Z2591 49),Z3876⟩,⟨⟨(R u24 Z996 24),(R (R Z5395 u84 84) u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1969,Z7276,Z1969,Z1969⟩,Z2946,Z4369⟩⟩,⟨⟨⟨Z141,Z4668,Z141,Z141⟩,⟨Z1356,Z5557,Z1356,Z1356⟩,⟨(R u60 Z2254 60),Z7730,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3370⟩,⟨⟨Z380,(R Z4860 u103 103),Z380,Z380⟩,⟨(R u29 Z1505 29),Z5712,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2457 u16 16) u40 40),Z3701⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5270,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1813 u103 103),Z6815,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R Z2678 u84 84) u124 124),Z4008⟩,⟨⟨(R u29 Z1056 29),(R Z5433 u86 86),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z2110 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2999,Z4445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4531,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1192,(R Z5462 u86 86),Z1192,Z1192⟩,⟨Z2177,(R (R Z7447 u16 16) u80 80),Z2177,Z2177⟩,(R u60 Z3061 60)⟩,⟨⟨(R u65 Z233 65),(R Z4785 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1407,Z5612,Z1407,Z1407⟩,⟨(R u45 Z2306 45),(R (R Z7805 u40 40) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3489⟩,⟨⟨(R u14 Z478 14),(R Z5197 u84 84),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1580 93),Z5772,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2518 113),Z3760⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5322 u84 84) u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1853,(R (R Z6941 u16 16) u80 80),Z1853,Z1853⟩,(R u120 Z2772 120),Z4227⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4571,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1213 24),(R Z5497 u86 86),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2210,(R (R Z7486 u16 16) u80 80),Z2210,Z2210⟩,(R Z3209 u125 125)⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4813,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u60 Z1428 60),(R Z5655 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 (R u14 Z2336 14) 45),Z3591⟩,⟨⟨Z554,Z5222,Z554,Z554⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5841,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2554 113),Z3820⟩,⟨⟨Z981,(R Z5358 u84 84),Z981,Z981⟩,⟨(R u109 Z1906 109),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u128 (R u120 Z2871 120) 128),(R Z4318 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4625 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1333,Z5530,Z1333,Z1333⟩,⟨Z2237,Z7698,Z2237,Z2237⟩,Z3325⟩,⟨⟨Z334,Z4839,Z334,Z334⟩,⟨(R u93 Z1484 93),(R Z5681 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2393 45),Z3644⟩,⟨⟨(R u12 Z579 12),Z5249,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1761,(R (R Z6783 u16 16) u80 80),Z1761,Z1761⟩,(R u113 Z2612 113),Z3880⟩,⟨⟨(R u24 Z1000 24),(R Z5406 u84 84),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1973 u104 104),(R (R Z7300 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u60 Z2959 60),Z4375⟩⟩,⟨⟨⟨Z164,Z4688,Z164,Z164⟩,⟨Z1360,Z5567,Z1360,Z1360⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z7743 u40 40) u104 104),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,Z3393⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4869,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1509 29),Z5719,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3707⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5279,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1818,(R (R Z6840 u40 40) u104 104),Z1818,Z1818⟩,(R u113 Z2713 113),Z4023⟩,⟨⟨(R Z1091 u86 86),(R Z5437 u86 86),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u109 Z2122 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u63 (R u60 Z3006 60) 63),Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4547,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1196 u88 88),(R Z5471 u86 86),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2185,(R (R Z7455 u16 16) u80 80),Z2185,Z2185⟩,(R u60 Z3068 60)⟩,⟨⟨(R u14 Z249 14),(R Z4794 u84 84),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1411,Z5620,Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z7840,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3505⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5203 u84 84),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1591 93),(R Z5789 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2526 49),Z3764⟩,⟨⟨Z908,(R Z5333 u84 84),Z908,Z908⟩,⟨Z1860,Z6987,Z1860,Z1860⟩,Z2787,Z4247⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4592 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1254,Z5512,Z1254,Z1254⟩,⟨Z2217,Z7498,Z2217,Z2217⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z309,Z4819,Z309,Z309⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5661,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,(R u109 Z2356 109),Z3614⟩,⟨⟨Z558,Z5229,Z558,Z558⟩,⟨Z1735,Z6748,Z1735,Z1735⟩,(R u113 Z2558 113),Z3854⟩,⟨⟨(R Z986 u84 84),(R Z5367 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1943,(R (R Z7240 u40 40) u104 104),Z1943,Z1943⟩,(R u49 Z2895 49),(R Z4332 u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4632 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1344,Z5535,Z1344,Z1344⟩,⟨Z2241,(R (R Z7707 u40 40) u104 104),Z2241,Z2241⟩,Z3333⟩,⟨⟨(R Z349 u103 103),Z4847,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1490 93),Z5688,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2397 45),Z3665⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5256,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1770,(R (R Z6787 u16 16) u80 80),Z1770,Z1770⟩,(R u113 Z2616 113),Z3884⟩,⟨⟨Z1004,(R Z5420 u86 86),Z1004,Z1004⟩,⟨Z1993,Z7344,Z1993,Z1993⟩,Z2982,Z4395⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4768 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1383,Z5589,Z1383,Z1383⟩,⟨(R u60 (R u12 Z2262 12) 60),Z7750,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,Z3451⟩,⟨⟨(R u1 Z414 1),(R Z4876 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1533 93),(R Z5726 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2505 49),Z3716⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5290 u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1826,(R (R Z6859 u40 40) u104 104),Z1826,Z1826⟩,(R Z2731 u125 125),(R Z4190 u84 84)⟩,⟨⟨(R u24 Z1107 24),(R Z5444 u86 86),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2144,(R (R Z7419 u16 16) u80 80),Z2144,Z2144⟩,(R u63 Z3016 63),Z4487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4560 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1200,(R Z5476 u86 86),Z1200,Z1200⟩,⟨Z2189,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z2189,Z2189⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u14 Z262 14),(R Z4801 u86 86),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u60 Z1417 60),(R Z5627 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3559⟩,⟨⟨(R u12 Z513 12),(R Z5210 u86 86),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u128 Z1645 128),Z5805,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u49 Z2530 49),Z3771⟩,⟨⟨(R Z933 u84 84),(R Z5341 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1867 u104 104),(R (R Z7078 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u63 Z2805 63),(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4600,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),Z5516,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2223,(R (R Z7580 u40 40) u104 104),Z2223,Z2223⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z317,Z4827,Z317,Z317⟩,⟨(R (R Z1462 u76 76) u124 124),Z5666,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u109 Z2361 109),Z3619⟩,⟨⟨(R Z562 u76 76),Z5237,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1751,Z6757,Z1751,Z1751⟩,(R u49 Z2586 49),Z3868⟩,⟨⟨Z992,(R Z5377 u84 84),Z992,Z992⟩,⟨Z1957,(R (R Z7266 u40 40) u104 104),Z1957,Z1957⟩,(R u113 Z2927 113),(R Z4351 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4651,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1352,Z5544,Z1352,Z1352⟩,⟨(R u60 Z2248 60),Z7715,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3341⟩,⟨⟨(R u24 Z356 24),Z4852,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1501 29),Z5708,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2421 109),Z3682⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5261,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1799,Z6803,Z1799,Z1799⟩,(R u60 Z2648 60),Z3983⟩,⟨⟨(R u24 Z1008 24),(R Z5426 u86 86),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2003,(R (R Z7370 u40 40) u104 104),Z2003,Z2003⟩,(R Z2993 u124 124),Z4403⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4772,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1389,Z5598,Z1389,Z1389⟩,⟨Z2279,(R (R Z7772 u40 40) u104 104),Z2279,Z2279⟩,Z3456⟩,⟨⟨(R u65 Z446 65),Z4883,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1556 29),Z5733,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2509 113),Z3733⟩,⟨⟨(R Z776 u77 77),Z5305,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1833,(R (R Z6902 u16 16) u80 80),Z1833,Z1833⟩,Z2751,Z4205⟩,⟨⟨Z1148,(R Z5449 u86 86),Z1148,Z1148⟩,⟨Z2156,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),Z2156,Z2156⟩,(R (R Z3046 u124 124) u127 127),Z4507⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4524 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1186,(R Z5457 u86 86),Z1186,Z1186⟩,⟨Z2165,(R (R Z7444 u16 16) u80 80),Z2165,Z2165⟩,(R u60 Z3055 60)⟩,⟨⟨(R u65 Z226 65),Z4779,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1396,Z5603,Z1396,Z1396⟩,⟨(R u45 Z2297 45),(R (R Z7799 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3465⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4896,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1567 29),(R Z5762 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2514 113),Z3756⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5318 u84 84) u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1847,(R (R Z6935 u16 16) u80 80),Z1847,Z1847⟩,(R u120 Z2763 120),Z4216⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4567,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1207 24),(R (R Z5486 u86 86) u103 103),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2204,(R (R Z7469 u16 16) u80 80),Z2204,Z2204⟩,(R Z3183 u61 61)⟩,⟨⟨Z286,(R Z4807 u86 86),Z286,Z286⟩,⟨(R u12 Z1425 12),Z5645,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u45 (R u14 Z2333 14) 45),Z3574⟩,⟨⟨(R u12 Z522 12),(R Z5216 u86 86),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5826 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2551 113),Z3813⟩,⟨⟨Z960,(R Z5352 u84 84),Z960,Z960⟩,⟨(R u45 Z1886 45),(R (R Z7188 u16 16) u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R (R Z2839 u103 103) u127 127),(R Z4308 u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,(R Z5524 u103 103),Z1307,Z1307⟩,⟨Z2233,Z7612,Z2233,Z2233⟩,Z3320⟩,⟨⟨Z329,Z4832,Z329,Z329⟩,⟨(R u29 Z1473 29),Z5675,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2384 45),Z3639⟩,⟨⟨(R u12 Z573 12),Z5242,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1758,(R (R Z6779 u16 16) u80 80),Z1758,Z1758⟩,(R u113 Z2603 113),Z3877⟩,⟨⟨Z997,(R Z5397 u84 84),Z997,Z997⟩,⟨Z1970,(R (R Z7296 u16 16) u80 80),Z1970,Z1970⟩,(R u60 Z2947 60),Z4370⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4675,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1357,(R Z5559 u103 103),Z1357,Z1357⟩,⟨(R u12 Z2255 12),(R (R Z7733 u40 40) u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3375⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4862,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5715,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R (R Z2458 u16 16) u64 64),Z3703⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5271,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1814 u103 103),(R (R Z6831 u40 40) u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u49 Z2682 49),Z4012⟩,⟨⟨Z1065,(R Z5434 u86 86),Z1065,Z1065⟩,⟨(R u109 Z2115 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u63 (R u60 Z3000 60) 63),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4532,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,(R (R Z5465 u86 86) u103 103),Z1193,Z1193⟩,⟨Z2182,(R (R Z7450 u16 16) u80 80),Z2182,Z2182⟩,(R u60 Z3062 60)⟩,⟨⟨(R u65 Z239 65),(R Z4787 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1408,Z5615,Z1408,Z1408⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7820,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3496⟩,⟨⟨Z495,(R (R Z5200 u84 84) u103 103),Z495,Z495⟩,⟨(R u93 Z1581 93),Z5774,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2519 113),Z3761⟩,⟨⟨Z894,(R (R Z5325 u84 84) u86 86),Z894,Z894⟩,⟨Z1854,Z6948,Z1854,Z1854⟩,(R u120 Z2774 120),Z4231⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1215 24),(R Z5501 u86 86),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2211,Z7490,Z2211,Z2211⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4814,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5656,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,(R u45 Z2337 45),Z3595⟩,⟨⟨Z555,Z5223,Z555,Z555⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5845,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2555 113),Z3823⟩,⟨⟨(R Z983 u84 84),(R Z5364 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1920 u103 103),(R (R Z7195 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u128 (R u120 Z2877 120) 128),(R Z4322 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4627 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1335,Z5532,Z1335,Z1335⟩,⟨Z2238,Z7703,Z2238,Z2238⟩,Z3327⟩,⟨⟨Z340,Z4840,Z340,Z340⟩,⟨(R u93 Z1485 93),(R Z5682 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u63 (R u45 Z2394 45) 63),Z3649⟩,⟨⟨(R u12 Z580 12),(R Z5250 u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1762,(R (R Z6784 u16 16) u80 80),Z1762,Z1762⟩,(R u113 Z2613 113),Z3881⟩,⟨⟨(R u24 Z1001 24),(R Z5410 u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1974 u104 104),(R (R Z7305 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u60 Z2962 60),Z4378⟩⟩,⟨⟨⟨Z174,Z4702,Z174,Z174⟩,⟨Z1370,Z5572,Z1370,Z1370⟩,⟨(R u60 Z2259 60),(R (R Z7744 u40 40) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3432⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4870,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5720,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u128 Z2467 128),Z3708⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5283,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1820,(R (R Z6848 u40 40) u104 104),Z1820,Z1820⟩,(R u113 Z2714 113),Z4025⟩,⟨⟨(R u24 Z1096 24),(R Z5438 u86 86),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z2128 109),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3007 60),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4548,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1197 u88 88),(R (R Z5473 u86 86) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2186,(R (R Z7459 u16 16) u80 80),Z2186,Z2186⟩,(R u60 Z3072 60)⟩,⟨⟨(R u14 Z255 14),(R Z4797 u84 84),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1412,Z5623,Z1412,Z1412⟩,(R u109 Z2318 109),Z3521⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z5206 u84 84),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1593 93),(R Z5791 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2527 49),Z3765⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z5334 u84 84),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1864,(R (R Z7009 u40 40) u104 104),Z1864,Z1864⟩,(R u63 Z2801 63),Z4248⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4595,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1255 29),(R Z5513 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2219,Z7516,Z2219,Z2219⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z310,Z4821,Z310,Z310⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5663,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,(R u109 Z2357 109),Z3615⟩,⟨⟨(R Z559 u76 76),Z5230,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1736,(R (R Z6749 u16 16) u80 80),Z1736,Z1736⟩,Z2574,Z3860⟩,⟨⟨Z988,(R Z5368 u84 84),Z988,Z988⟩,⟨(R Z1946 u40 40),Z7241,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u49 Z2901 49),(R Z4343 u86 86)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4643 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1347,Z5536,Z1347,Z1347⟩,⟨Z2242,(R (R Z7709 u40 40) u104 104),Z2242,Z2242⟩,Z3335⟩,⟨⟨(R Z352 u103 103),Z4849,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1493 93),Z5693,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u63 (R u45 Z2398 45) 63),Z3668⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5258,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1783,(R (R Z6788 u16 16) u80 80),Z1783,Z1783⟩,(R u113 Z2617 113),Z3885⟩,⟨⟨Z1005,(R Z5421 u86 86),Z1005,Z1005⟩,⟨Z1996,(R (R Z7345 u40 40) u104 104),Z1996,Z1996⟩,Z2989,Z4397⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4769 u86 86),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1384,Z5592,Z1384,Z1384⟩,⟨Z2269,Z7752,Z2269,Z2269⟩,Z3452⟩,⟨⟨(R u1 Z420 1),(R Z4877 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1553,(R Z5727 u103 103),Z1553,Z1553⟩,(R u113 Z2506 113),Z3718⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5292,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1827,(R (R Z6860 u40 40) u104 104),Z1827,Z1827⟩,Z2734,(R Z4194 u86 86)⟩,⟨⟨(R u24 Z1108 24),(R Z5445 u86 86),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2150,(R (R Z7420 u16 16) u80 80),Z2150,Z2150⟩,(R u63 Z3018 63),Z4495⟩⟩⟩,⟨⟨⟨⟨Z35,Z4561,Z35,Z35⟩,⟨(R u24 Z1202 24),(R Z5479 u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2197,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),Z2197,Z2197⟩,Z3158⟩,⟨⟨(R u14 Z265 14),(R Z4802 u86 86),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u12 Z1419 12),Z5633,(R u12 Z1419 12),(R u12 Z1419 12)⟩,Z2329,Z3561⟩,⟨⟨(R u12 Z517 12),(R Z5211 u86 86),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5809,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2531 49),Z3773⟩,⟨⟨(R Z934 u86 86),(R (R Z5344 u84 84) u103 103),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1869 u104 104),(R (R Z7120 u40 40) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u63 Z2807 63),(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4602,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),Z5519,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2224,Z7582,Z2224,Z2224⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z318,Z4828,Z318,Z318⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5667,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,(R u109 Z2363 109),Z3620⟩,⟨⟨(R Z563 u76 76),Z5238,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1753,(R (R Z6764 u16 16) u80 80),Z1753,Z1753⟩,(R u49 Z2587 49),Z3873⟩,⟨⟨Z993,(R Z5385 u84 84),Z993,Z993⟩,⟨Z1960,(R (R Z7269 u40 40) u104 104),Z1960,Z1960⟩,(R u113 Z2934 113),(R Z4352 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4655,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1353,Z5545,Z1353,Z1353⟩,⟨(R u12 Z2249 12),Z7716,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3351⟩,⟨⟨(R u24 Z359 24),Z4853,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u29 Z1502 29),(R Z5709 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2433 u103 103) u127 127),Z3684⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5262,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1800,(R (R Z6810 u40 40) u104 104),Z1800,Z1800⟩,(R Z2651 u56 56),(R Z3986 u84 84)⟩,⟨⟨Z1009,(R Z5429 u86 86),Z1009,Z1009⟩,⟨Z2083,(R (R Z7398 u16 16) u80 80),Z2083,Z2083⟩,(R Z2994 u124 124),Z4414⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4773,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1391,Z5599,Z1391,Z1391⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z7773 u40 40) u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3458⟩,⟨⟨(R u65 Z447 65),Z4884,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5736,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2510 113),Z3735⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5313 u84 84) u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1834,(R (R Z6909 u40 40) u104 104),Z1834,Z1834⟩,Z2752,Z4210⟩,⟨⟨(R u24 Z1154 24),(R Z5452 u86 86),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2157,(R (R Z7437 u16 16) u80 80),Z2157,Z2157⟩,(R (R Z3047 u124 124) u127 127),Z4515⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22077 ok22077)
