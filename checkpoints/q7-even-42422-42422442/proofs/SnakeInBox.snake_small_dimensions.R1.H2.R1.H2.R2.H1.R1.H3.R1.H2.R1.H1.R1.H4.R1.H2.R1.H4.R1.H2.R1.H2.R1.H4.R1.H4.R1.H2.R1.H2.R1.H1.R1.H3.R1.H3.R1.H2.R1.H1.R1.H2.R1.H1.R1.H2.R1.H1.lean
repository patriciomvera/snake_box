import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s34209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 738672809240461334) (lf 57349)) (node (lf 828746454143238280) (lf 8265042144118633463824) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125908377215173) (lf 109963377180726) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315497005) (lf 1130512369261789222) (lf 7315497005) (lf 7315497005))) (node (node (lf 11208417415) (lf 864774695835664408) (lf 2097256) (lf 11208417415)) (node (lf 11208532105) (lf 963853888912982040) (lf 11208532105) (lf 11208532105)) (node (lf 12249124496039062568972) (lf 9371954912317672259668) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17249001717) (lf 140750642962500) (lf 17249001717) (lf 17249001717))) (node (node (lf 1171471) (lf 11678277678) (lf 107759119564868) (lf 1171471)) (node (lf 1071961176664260774) (lf 7084324430306089467934) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106603545) (lf 738675560569667598) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195157) (lf 828737101985349640) (lf 3195157) (lf 3195157))) (node (node (lf 117108257235091) (lf 6420151563962208682000) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639129) (lf 7822284272944942678060) (lf 12416639129) (lf 12416639129)) (node (lf 1876131) (lf 1130533258909286422) (lf 1876131) (lf 1876131)) (node (lf 3342661) (lf 108861181181966) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597575) (lf 3219847) (lf 129753378816036) (lf 1597575)) (node (lf 121506572181645) (lf 702645109854011416) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035937878814244998) (lf 9371954895824997842998) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1144045712696983726) (lf 138001057775664) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268778631) (lf 711654507528044572) (lf 7305739405685070168100) (lf 10268778631)) (node (lf 15772000427) (lf 9371657643955939688476) (lf 15772000427) (lf 15772000427)) (node (lf 14295916691) (lf 891797947497889800) (lf 14295916691) (lf 14295916691)) (node (lf 25502318700) (lf 138002668650576) (lf 25502318700) (lf 25502318700))) (node (node (lf 6420178585566483398790) (lf 12885450816) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308953267) (lf 7084369466302363254814) (lf 16308953267) (lf 16308953267)) (node (lf 1810635) (lf 1062927584632987662) (lf 1810635) (lf 1810635)) (node (lf 3522847) (lf 8707502790911056789516) (lf 3522847) (lf 3522847))) (node (node (lf 47830836387863) (lf 7822122127965194256400) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564827) (lf 117659287601196) (lf 1564827) (lf 1564827)) (node (lf 7315693605) (lf 13288128539) (lf 7315693605) (lf 7315693605)) (node (lf 3211601) (lf 882783596853985294) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630683653) (lf 878285499884830736) (lf 15972810800) (lf 4630683653)) (node (lf 319523) (lf 774702703892070424) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 8265096213702441074752) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007157) (lf 134150821412912) (lf 2007157) (lf 2007157))) (node (node (lf 5033271307) (lf 774706001822973982) (lf 1153052357631524902) (lf 5033271307)) (node (lf 11068532859376786292772) (lf 7084369465202851627036) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 134705007206597) (lf 10403020812) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304358772929) (lf 138004547862632) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 44533509398537) (lf 1144024264971190339) (lf 44533509398537) (lf 44533509398537)) (node (lf 1387172460260261908) (lf 10603823134) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 123160135106716) (lf 137998641790996) (lf 123160135106716) (lf 123160135106716)) (node (lf 3391789) (lf 135249326424076) (lf 3391789) (lf 3391789))) (node (node (lf 118208171532435) (lf 774698305845559312) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819292335) (lf 864786791067549742) (lf 12819292335) (lf 12819292335)) (node (lf 7986864231) (lf 16510050422) (lf 7986864231) (lf 7986864231)) (node (lf 3342681) (lf 90169885884436) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2617319431) (lf 10939924496) (lf 114362497499206) (lf 2617319431)) (node (lf 56628540203047) (lf 100065759117336) (lf 56628540203047) (lf 56628540203047)) (node (lf 114362699776136) (lf 14362001484) (lf 114362699776136) (lf 114362699776136)) (node (lf 13798732086116386390102) (lf 891820488761327684) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 42334217805837) (lf 864785690951942188) (lf 129749620555824) (lf 42334217805837)) (node (lf 26941189316623) (lf 9371846795140289593372) (lf 26941189316623) (lf 26941189316623)) (node (lf 12618104419557713788998) (lf 137998105247756) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3449251) (lf 639585919782993928) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 95669054717996) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709958095056) (lf 16845553686) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506487) (lf 8707745985290935238668) (lf 3506487) (lf 3506487))) (node (node (lf 31337759301641) (lf 819734302119346192) (lf 31337759301641) (lf 31337759301641)) (node (lf 140750441906360) (lf 123156980039726) (lf 140750441906360) (lf 140750441906360)) (node (lf 1621353597059760200) (lf 90170356203556) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3228003) (lf 140747420860436) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 548871) (lf 3309935) (lf 891795195497594902) (lf 548871)) (node (lf 237595) (lf 1008885487811264528) (lf 237595) (lf 237595)) (node (lf 1026930679425286276) (lf 963870381587398710) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307833233580) (lf 137999850078246) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1122313) (lf 89620398833688) (lf 135256305746036) (lf 1122313)) (node (lf 12349391012) (lf 123155503644696) (lf 12349391012) (lf 12349391012)) (node (lf 44535388905489) (lf 698136016694919176) (lf 44535388905489) (lf 44535388905489)) (node (lf 17181884660) (lf 108862053744710) (lf 17181884660) (lf 17181884660))) (node (node (lf 25840603750411) (lf 1144009973803499566) (lf 108858631192646) (lf 25840603750411)) (node (lf 8781505959233624260750) (lf 7895981169550786134046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287332425) (lf 85221681004558) (lf 53332287332425) (lf 53332287332425)) (node (lf 3424537) (lf 7674728314962298044424) (lf 3424537) (lf 3424537))) (node (node (lf 117108257235077) (lf 684626313297985552) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581241) (lf 900814488574951468) (lf 1581241) (lf 1581241)) (node (lf 1892515) (lf 11006148635) (lf 1892515) (lf 1892515)) (node (lf 3260743) (lf 130851414065166) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 3441021) (lf 108862791794726) (lf 1335443)) (node (lf 990895282651873420) (lf 9371648634557661675544) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535120453701) (lf 7896107289032050409536) (lf 44535120453701) (lf 44535120453701)) (node (lf 17248919761) (lf 138001997414448) (lf 17248919761) (lf 17248919761))) (node (node (lf 9731907717) (lf 783715955829489692) (lf 891802892078989348) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 7379472334386467536924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 85221278679048) (lf 1744981) (lf 1744981)) (node (lf 25636626542) (lf 1071971070926241872) (lf 25636626542) (lf 25636626542))) (node (node (lf 783713206245908614) (lf 963875879145463872) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3825623061) (lf 8264961087021922041886) (lf 3825623061) (lf 3825623061)) (node (lf 1827019) (lf 1130534357884059662) (lf 1827019) (lf 1827019)) (node (lf 3309861) (lf 675616913140924428) (lf 3309861) (lf 3309861))) (node (node (lf 47832447049751) (lf 6420178585559972954128) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 8265096202707324796972) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 16846028880) (lf 16443613413) (lf 16443613413)) (node (lf 3490133) (lf 140747018207246) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 711647910458277904) (lf 114361557975096) (lf 11074084997)) (node (lf 1368227) (lf 8264916047727113371672) (lf 1368227) (lf 1368227)) (node (lf 57730333810761) (lf 9371954901322555981888) (lf 57730333810761) (lf 57730333810761)) (node (lf 958549) (lf 882806692436803640) (lf 958549) (lf 958549))) (node (node (lf 13624254603) (lf 900806791725080606) (lf 1062950674377408560) (lf 13624254603)) (node (lf 103915460010125) (lf 7822239228152575868956) (lf 103915460010125) (lf 103915460010125)) (node (lf 990909030104334484) (lf 747682759690207244) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248821441) (lf 138005084799080) (lf 17248821441) (lf 17248821441))) (node (node (lf 10035389090457605734408) (lf 1597516) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339772698647) (lf 1144001175227039774) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114587351) (lf 1130511268542185492) (lf 17114587351) (lf 17114587351)) (node (lf 3178801) (lf 747674507178983436) (lf 3178801) (lf 3178801))) (node (node (lf 118209782210711) (lf 9371720687753653223440) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325167) (lf 8265006131814288850990) (lf 17114325167) (lf 17114325167)) (node (lf 7986798631) (lf 2097403) (lf 7986798631) (lf 7986798631)) (node (lf 3490139) (lf 114359142055956) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764852231) (lf 963859940119330832) (lf 135253218738246) (lf 4764852231)) (node (lf 10847144907794593103878) (lf 864774696439644184) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772246155) (lf 1008922871206674508) (lf 15772246155) (lf 15772246155)) (node (lf 16577880279) (lf 107762542116932) (lf 16577880279) (lf 16577880279))) (node (node (lf 95117487743115) (lf 94563100811308) (lf 129749620686896) (lf 95117487743115)) (node (lf 61026049810471) (lf 1144000075715411996) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116164759) (lf 1130533258238197772) (lf 135804116164759) (lf 135804116164759)) (node (lf 3358983) (lf 82472499068936) (lf 3358983) (lf 3358983))) (node (node (lf 7748434236364146507923) (lf 17046683715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 9371729710346070769708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 85222217875478) (lf 843877) (lf 843877)) (node (lf 3522875) (lf 936825694213242892) (lf 3522875) (lf 3522875))) (node (node (lf 48929945329673) (lf 8264961079325340647440) (lf 48929945329673) (lf 48929945329673)) (node (lf 680003) (lf 9371900848231422787630) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 1071946881670430756) (lf 7315742795) (lf 7315742795)) (node (lf 3178857) (lf 81370840498196) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1106053) (lf 3211639) (lf 91270471270436) (lf 1106053)) (node (lf 1302683) (lf 123154966773776) (lf 1302683) (lf 1302683)) (node (lf 12027736550504451858498) (lf 117659958689846) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1648378493627318318) (lf 1130533259983028262) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9739988966106397196292) (lf 13087473688) (lf 747687705076613156) (lf 9739988966106397196292)) (node (lf 1400875) (lf 8265105198911463276568) (lf 1400875) (lf 1400875)) (node (lf 15101206729) (lf 16845438984) (lf 15101206729) (lf 15101206729)) (node (lf 17181884600) (lf 1062958374113345606) (lf 17181884600) (lf 17181884600))) (node (node (lf 9961448981879765196806) (lf 954863187500105782) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 35737416605713) (lf 7084333437505344225310) (lf 35737416605713) (lf 35737416605713)) (node (lf 12691792317210438565960) (lf 891797947900542990) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3473693) (lf 891787498916200456) (lf 3473693) (lf 3473693))) (node (node (lf 954848893111279762) (lf 5829873768000938803216) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 172626681348122) (lf 8265042159511796252716) (lf 172626681348122) (lf 172626681348122)) (node (lf 8929278100447367282850) (lf 16845684774) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244363) (lf 6789140487533087719438) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 3359103) (lf 17181229094) (lf 872488965)) (node (lf 157232243359766) (lf 711652309108768792) (lf 157232243359766) (lf 157232243359766)) (node (lf 48933703852103) (lf 963875879145537600) (lf 48933703852103) (lf 48933703852103)) (node (lf 17181802704) (lf 10402594864) (lf 17181802704) (lf 17181802704))) (node (node (lf 13490004101) (lf 85767007789084) (lf 1098968476817358884) (lf 13490004101)) (node (lf 59926672416811) (lf 6715398554930970476572) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327403610133) (lf 1130533257969762312) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445881521099733975230) (lf 10402725976) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 26939175854093) (lf 109964249628744) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852154901) (lf 105563719991326) (lf 7852154901) (lf 7852154901)) (node (lf 2056403) (lf 140747018035214) (lf 2056403) (lf 2056403)) (node (lf 3227943) (lf 91268860657676) (lf 3227943) (lf 3227943))) (node (node (lf 118207768879251) (lf 711647911062257680) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559213) (lf 9371954890327439704108) (lf 12953559213) (lf 12953559213)) (node (lf 16443547813) (lf 1269864) (lf 16443547813) (lf 16443547813)) (node (lf 3424599) (lf 936826793724870670) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221601413) (lf 783705503086960656) (lf 17181376568) (lf 13221601413)) (node (lf 6778298373) (lf 783709903146827800) (lf 6778298373) (lf 6778298373)) (node (lf 114912455614661) (lf 1144024264971223112) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023543) (lf 936849887965347896) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 954852741804097566) (lf 107758045659184) (lf 1155085)) (node (lf 1062952877763674276) (lf 864776895462899740) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1761367) (lf 1130504670935449612) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 1130537662727225452) (lf 3219847) (lf 3219847))) (node (node (lf 114908697043081) (lf 116561319460940) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633159703) (lf 139648580960286) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843297) (lf 85222083985428) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 1153012773467504652) (lf 3375413) (lf 3375413))) (node (node (lf 7896026205551489900690) (lf 783705505100316688) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 175926222979120) (lf 8265042160611307880494) (lf 175926222979120) (lf 175926222979120)) (node (lf 16040911015) (lf 828752501791981604) (lf 16040911015) (lf 16040911015)) (node (lf 3408225) (lf 134150351650836) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79187223900077411688054791) (lf 1143993478645571600) (lf 135253889826896) (lf 79187223900077411688054791)) (node (lf 15503581351) (lf 8265006119719660945432) (lf 15503581351) (lf 15503581351)) (node (lf 59928551710789) (lf 1144037459110920268) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114783927) (lf 1062957274601717828) (lf 17114783927) (lf 17114783927))) (node (node (lf 95118293082253) (lf 13087637548) (lf 17180721200) (lf 95118293082253)) (node (lf 11142328842871013457958) (lf 139648446742556) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1108007568553951430) (lf 1130537656284774412) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293449) (lf 107761266884616) (lf 3293449) (lf 3293449))) (node (node (lf 1946361877) (lf 1008922875703066708) (lf 1946361877) (lf 1946361877)) (node (lf 1515577) (lf 100067101294636) (lf 1515577) (lf 1515577)) (node (lf 843811) (lf 1130511268676403222) (lf 843811) (lf 843811)) (node (lf 3440961) (lf 81373390077966) (lf 3440961) (lf 3440961))) (node (node (lf 10330573028832560988168) (lf 105562780467216) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1728707) (lf 7379562420672666271798) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 1107975678689460260) (lf 16040943819) (lf 16040943819)) (node (lf 3309929) (lf 107762206408726) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597573) (lf 3309943) (lf 108862657576996) (lf 1597573)) (node (lf 1279038238836817932) (lf 9371954874934276915216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 118210990497927) (lf 8265096208204882935862) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911023) (lf 1130537658029604902) (lf 16040911023) (lf 16040911023))) (node (node (lf 9740205143287027277830) (lf 1144003925751349272) (lf 90166933192740) (lf 9740205143287027277830)) (node (lf 7181033515) (lf 7084261378811794538524) (lf 7181033515) (lf 7181033515)) (node (lf 123159329702032) (lf 85221278351368) (lf 123159329702032) (lf 123159329702032)) (node (lf 2056427) (lf 1130537660177088582) (lf 2056427) (lf 2056427))) (node (node (lf 96216999387271) (lf 900825483422752832) (lf 96216999387271) (lf 96216999387271)) (node (lf 450611) (lf 7822203200455068467230) (lf 450611) (lf 450611)) (node (lf 679963) (lf 85221681332238) (lf 679963) (lf 679963)) (node (lf 3408159) (lf 74773770731528) (lf 3408159) (lf 3408159))) (node (node (lf 1237015) (lf 7084252365015470014480) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 963864884029259820) (lf 1548443) (lf 1548443)) (node (lf 7047258181) (lf 16845832248) (lf 7047258181) (lf 7047258181)) (node (lf 3440973) (lf 738668411193950222) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 13959299120) (lf 1409392645)) (node (lf 999903581552459926) (lf 6420241640352802766872) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166964745) (lf 117660629778496) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443662515) (lf 16845176880) (lf 16443662515) (lf 16443662515))) (node (node (lf 13490135177) (lf 10469531676) (lf 91265371078694) (lf 13490135177)) (node (lf 59926672416805) (lf 7822203199355556839452) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308436063486623764) (lf 1130538755527983112) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17249067233) (lf 138004682096728) (lf 17249067233) (lf 17249067233))) (node (node (lf 44533509398543) (lf 954873083104755784) (lf 44533509398543) (lf 44533509398543)) (node (lf 7852040213) (lf 9371810767442782191646) (lf 7852040213) (lf 7852040213)) (node (lf 9224371956932425629850) (lf 1130493676355878932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162411) (lf 114358605185036) (lf 3162411) (lf 3162411))) (node (node (lf 100615582834823) (lf 9371657637358869921808) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953575607) (lf 100067235512366) (lf 12953575607) (lf 12953575607)) (node (lf 7449944167) (lf 15973179502) (lf 7449944167) (lf 7449944167)) (node (lf 3211609) (lf 1153052356020912142) (lf 3211609) (lf 3211609)))) (node (node (node (lf 7231862348606289805445) (lf 89619861962768) (lf 13154189380) (lf 7231862348606289805445)) (node (lf 15369281669) (lf 9371729699350954491928) (lf 15369281669) (lf 15369281669)) (node (lf 114362699792580) (lf 139651399532616) (lf 114362699792580) (lf 114362699792580)) (node (lf 69826975162455) (lf 1071957876786708536) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 24740957921293) (lf 1144001175226966046) (lf 108858631045168) (lf 24740957921293)) (node (lf 1433647) (lf 8265006121918684200988) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 1130512367516958732) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 78074452492296) (lf 3293443) (lf 3293443))) (node (node (lf 114358941237384) (lf 139651063988300) (lf 114358941237384) (lf 114358941237384)) (node (lf 11437512780695877238806) (lf 9371909846634584522782) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 23623114832) (lf 1071941933398343700) (lf 23623114832) (lf 23623114832)) (node (lf 3359031) (lf 1062926485121531916) (lf 3359031) (lf 3359031))) (node (node (lf 1253401) (lf 8264925050528321617936) (lf 1253401) (lf 1253401)) (node (lf 106115624304824) (lf 1008901980485681198) (lf 106115624304824) (lf 106115624304824)) (node (lf 1108016365720617126) (lf 891802896575283236) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3514795) (lf 738671708655091732) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 734173610880778264) (lf 16509747288) (lf 13355786375)) (node (lf 100617059360903) (lf 7822320290746845429784) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 123159664394326) (lf 59928551661581) (lf 59928551661581)) (node (lf 140204310421719) (lf 1098986071620747332) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 774698310208405636) (lf 819750800632234030) (lf 891820484265033796) (lf 774698310208405636)) (node (lf 105015105872015) (lf 8265105201110486532124) (lf 105015105872015) (lf 105015105872015)) (node (lf 1108007568553853078) (lf 698140415144149006) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3244303) (lf 9127657480) (lf 3244303) (lf 3244303))) (node (node (lf 1946329093) (lf 1144031961552699459) (lf 1946329093) (lf 1946329093)) (node (lf 4362543129) (lf 9371765739143089799212) (lf 4362543129) (lf 4362543129)) (node (lf 1892581) (lf 85222218203158) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 90169483231246) (lf 3547567) (lf 3547567))) (node (node (lf 101715094446217) (lf 900799095412162576) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926090784102505085681668) (lf 7896071254737473241142) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315742797) (lf 1130504672680280102) (lf 7315742797) (lf 7315742797)) (node (lf 3195245) (lf 135249997512726) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 90117) (lf 3244399) (lf 82469278056470) (lf 90117)) (node (lf 101165338640520) (lf 9371846788543219826704) (lf 101165338640520) (lf 101165338640520)) (node (lf 117111478853765) (lf 7896107283534492270646) (lf 117111478853765) (lf 117111478853765)) (node (lf 13429720636300764741676) (lf 936839992360697894) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13355901063) (lf 900803493190197272) (lf 134156257230956) (lf 13355901063)) (node (lf 12416508041) (lf 1143997876692156440) (lf 12416508041) (lf 12416508041)) (node (lf 12249124497688531337228) (lf 9371954913417183887446) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16577896633) (lf 140754334285892) (lf 16577896633) (lf 16577896633))) (node (node (lf 17043571204107) (lf 13087653934) (lf 140750642413636) (lf 17043571204107)) (node (lf 1071952929991475342) (lf 7379472335485979164702) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287348809) (lf 1130493675953225742) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 74772696662024) (lf 3277079) (lf 3277079))) (node (node (lf 117108525670547) (lf 6715299469142098378768) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515703) (lf 7896071249239915102252) (lf 1515703) (lf 1515703)) (node (lf 1925351) (lf 1130534358420930582) (lf 1925351) (lf 1925351)) (node (lf 3162439) (lf 114358739402766) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 3375485) (lf 135250937036836) (lf 1204363)) (node (lf 846763051944411276) (lf 85772107743256) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8486466154191170060422) (lf 900825483691229248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17248936173) (lf 107762541953072) (lf 17248936173) (lf 17248936173))) (node (node (lf 110511187370119) (lf 774708756574732316) (lf 828752498369429540) (lf 110511187370119)) (node (lf 11745452171) (lf 6420241642551826022428) (lf 11745452171) (lf 11745452171)) (node (lf 16309215443) (lf 1130512367248523272) (lf 16309215443) (lf 16309215443)) (node (lf 2089087) (lf 114359612014672) (lf 2089087) (lf 2089087))) (node (node (lf 711647915559436422) (lf 13087801408) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308920467) (lf 819741998700740638) (lf 16308920467) (lf 16308920467)) (node (lf 2056413) (lf 1062934733740933134) (lf 2056413) (lf 2056413)) (node (lf 3178789) (lf 81373255860236) (lf 3178789) (lf 3178789))) (node (node (lf 47832447000599) (lf 8264843985735028801552) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056383) (lf 123156845821996) (lf 2056383) (lf 2056383)) (node (lf 7852564549) (lf 13288824902) (lf 7852564549) (lf 7852564549)) (node (lf 3375445) (lf 891790796242944014) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630814725) (lf 734172510832263184) (lf 16375513136) (lf 4630814725)) (node (lf 352291) (lf 94568200896536) (lf 352291) (lf 352291)) (node (lf 57730333745221) (lf 9371900858127027437632) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852679253) (lf 138005084799024) (lf 7852679253) (lf 7852679253))) (node (node (lf 2885804043) (lf 783715955963707422) (lf 882806686598234160) (lf 2885804043)) (node (lf 11068532859376786292748) (lf 7379517370382741323804) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121510330671253) (lf 16845471756) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105569) (lf 130852286480488) (lf 2105569) (lf 2105569))) (node (node (lf 10035389073414974177288) (lf 622627) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1387172460662915092) (lf 954849988058906654) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 15101321431) (lf 828747553519894548) (lf 15101321431) (lf 15101321431)) (node (lf 3457325) (lf 17181016076) (lf 3457325) (lf 3457325))) (node (node (lf 118209782145171) (lf 94567664025616) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292319) (lf 105564793733166) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 16846340214) (lf 7449927751) (lf 7449927751)) (node (lf 3359067) (lf 91269397528596) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764803079) (lf 9664225296) (lf 13288276038) (lf 4764803079)) (node (lf 56628003266567) (lf 8264961083723387158552) (lf 56628003266567) (lf 56628003266567)) (node (lf 1663051) (lf 15033172044) (lf 1663051) (lf 1663051)) (node (lf 13798732086116386390070) (lf 1130512371275055172) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 80999653353768227677749252) (lf 900814494413422636) (lf 130849266401328) (lf 80999653353768227677749252)) (node (lf 61026184060967) (lf 10469605404) (lf 61026184060967) (lf 61026184060967)) (node (lf 12617969311018801217558) (lf 85221547245580) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3482023) (lf 639585920856735752) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 15033720928) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 7822203208151649861676) (lf 135801968320663) (lf 135801968320663)) (node (lf 140752589668572) (lf 738675561106538518) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522871) (lf 1153029266142167052) (lf 3522871) (lf 3522871))) (node (node (lf 48929945346057) (lf 100065222246416) (lf 48929945346057) (lf 48929945346057)) (node (lf 565315) (lf 139649654702126) (lf 565315) (lf 565315)) (node (lf 197919140266056) (lf 137999715991588) (lf 197919140266056) (lf 197919140266056)) (node (lf 3260771) (lf 882786896731209748) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 891795196571336726) (lf 286739)) (node (lf 253979) (lf 1143993478645645328) (lf 253979) (lf 253979)) (node (lf 8412670170696942895236) (lf 1008906378532192310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1957999) (lf 91269867831334) (lf 1957999) (lf 1957999))) (node (node (lf 13745036271623) (lf 83567984533528) (lf 17181868148) (lf 13745036271623)) (node (lf 11141415048) (lf 139648178307096) (lf 11141415048) (lf 11141415048)) (node (lf 53331750395921) (lf 1130481580922486792) (lf 53331750395921) (lf 53331750395921)) (node (lf 140753999134904) (lf 138001997561926) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 25840603750407) (lf 1144021519413788718) (lf 140750776631366) (lf 25840603750407)) (node (lf 35737416622125) (lf 8264916051025648255006) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287332377) (lf 1130504671069667342) (lf 53332287332377) (lf 53332287332377)) (node (lf 3375389) (lf 882780299661443080) (lf 3375389) (lf 3375389))) (node (node (lf 117108525670533) (lf 83572547584016) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526425) (lf 109962706092076) (lf 12953526425) (lf 12953526425)) (node (lf 1990891) (lf 11007123492) (lf 1990891) (lf 1990891)) (node (lf 3293511) (lf 135249460641806) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 3473789) (lf 11140792358) (lf 1597587)) (node (lf 8117414155484147122316) (lf 6346391613663047041048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166964805) (lf 8265042170506912530496) (lf 48933166964805) (lf 48933166964805)) (node (lf 17181819116) (lf 114359611818032) (lf 17181819116) (lf 17181819116))) (node (node (lf 110510650499205) (lf 819744752848519196) (lf 891802893152731172) (lf 110510650499205)) (node (lf 1417261) (lf 774704902915325980) (lf 1417261) (lf 1417261)) (node (lf 64327403610195) (lf 137997836812296) (lf 64327403610195) (lf 64327403610195)) (node (lf 210015244697710) (lf 1130534362313244752) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 783713206178758790) (lf 1144019866924638272) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7852204083) (lf 9371765731446508404766) (lf 7852204083) (lf 7852204083)) (node (lf 2056415) (lf 1098963530759962638) (lf 2056415) (lf 2056415)) (node (lf 3326245) (lf 675616915825278988) (lf 3326245) (lf 3326245))) (node (node (lf 84023517546404981246148614) (lf 6715326490739862650896) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056363) (lf 9371900847131911159852) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 720923) (lf 15906676933) (lf 15906676933)) (node (lf 3539285) (lf 882783598196326414) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221568645) (lf 774708755769425936) (lf 12348751928) (lf 13221568645)) (node (lf 1400995) (lf 9371720692151699734552) (lf 1400995) (lf 1400995)) (node (lf 48933703852041) (lf 13422395464) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443662549) (lf 1130511270958104632) (lf 16443662549) (lf 16443662549))) (node (node (lf 11476787339) (lf 86866519416862) (lf 1071957873766367280) (lf 11476787339)) (node (lf 130304812884133) (lf 7896026204447548293148) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098999269653364884) (lf 1130494775330652172) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3162371) (lf 135250333057128) (lf 3162371) (lf 3162371))) (node (node (lf 79724190736521) (lf 116553870311459) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508519) (lf 116558836432926) (lf 65424767508519) (lf 65424767508519)) (node (lf 14967038111) (lf 891797948303196180) (lf 14967038111) (lf 14967038111)) (node (lf 3211569) (lf 7305658327697637818380) (lf 3211569) (lf 3211569))) (node (node (lf 118209782145159) (lf 6715398548333900709904) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325151) (lf 9371810776238875213870) (lf 17114325151) (lf 17114325151)) (node (lf 6912794663) (lf 747687708499165220) (lf 6912794663) (lf 6912794663)) (node (lf 3539291) (lf 9932832788) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617434119) (lf 963849490866397200) (lf 17181491270) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 105563317338136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128656485138570) (lf 1144030862041055308) (lf 128656485138570) (lf 128656485138570)) (node (lf 16577880247) (lf 138001863344196) (lf 16577880247) (lf 16577880247))) (node (node (lf 95118293049483) (lf 107213927055404) (lf 130849266532400) (lf 95118293049483)) (node (lf 61026049810447) (lf 116558702215196) (lf 61026049810447) (lf 61026049810447)) (node (lf 135804653068487) (lf 1071941932861472780) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 675614714117668872) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 7084369473998944649260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 827459) (lf 137998776008726) (lf 827459) (lf 827459)) (node (lf 3350935) (lf 76972793987084) (lf 3350935) (lf 3350935))) (node (node (lf 48932092846101) (lf 9371765723749927010320) (lf 48932092846101) (lf 48932092846101)) (node (lf 1614019) (lf 8265105211006091182126) (lf 1614019) (lf 1614019)) (node (lf 7449960523) (lf 1130534359360454692) (lf 7449960523) (lf 7449960523)) (node (lf 3211625) (lf 90170020102166) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138821) (lf 3228023) (lf 11006246948) (lf 1138821)) (node (lf 1269907) (lf 139647641436176) (lf 1269907) (lf 1269907)) (node (lf 12027736542807803314182) (lf 123157516910646) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 17114718443) (lf 1071947981182058534) (lf 17114718443) (lf 17114718443))) (node (node (lf 79791760533807327459983364) (lf 954852741401444376) (lf 882795691481890852) (lf 79791760533807327459983364)) (node (lf 3154485291) (lf 9371954879332323426328) (lf 3154485291) (lf 3154485291)) (node (lf 123709085524113) (lf 738675560167014408) (lf 123709085524113) (lf 123709085524113)) (node (lf 17181868216) (lf 1130533262130511942) (lf 17181868216) (lf 17181868216))) (node (node (lf 87420906365067) (lf 963870381587324982) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369121227842879504) (lf 7379481342685233922078) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12691760790363645214744) (lf 1130512367651176462) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3490077) (lf 891787499989942280) (lf 3490077) (lf 3490077))) (node (node (lf 954846693886673028) (lf 6346382602065745772560) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564861) (lf 9371846803936382615596) (lf 1564861) (lf 1564861)) (node (lf 1876069) (lf 1269808) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 7231862345302922264590) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 12348489776) (lf 1409359877)) (node (lf 157232243359758) (lf 86871619387416) (lf 157232243359758) (lf 157232243359758)) (node (lf 57729796874311) (lf 1008911876090331200) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986913395) (lf 16845045808) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268844169) (lf 107212853313564) (lf 1107975676206317604) (lf 10268844169)) (node (lf 59926403964965) (lf 7084333436405832597532) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135043605) (lf 1071941932593037320) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445881521099197104318) (lf 16845176920) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 44531361898509) (lf 13423108168) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825508373) (lf 7822284265248361283614) (lf 3825508373) (lf 3825508373)) (node (lf 1728667) (lf 698140415546802196) (lf 1728667) (lf 1728667)) (node (lf 3260711) (lf 9395634188) (lf 3260711) (lf 3260711))) (node (node (lf 87421443301511) (lf 86871082516496) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559197) (lf 7084369475098456277038) (lf 12953559197) (lf 12953559197)) (node (lf 15369543845) (lf 2056296) (lf 15369543845) (lf 15369543845)) (node (lf 3490135) (lf 78072305614862) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074183301) (lf 783715955024183312) (lf 108864805060676) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 95667712540696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 110514274869385) (lf 116561655005256) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826975260759) (lf 138001058037816) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15944059559947) (lf 954849988058832926) (lf 107759119401008) (lf 15944059559947)) (node (lf 1062944631225090188) (lf 105563585773596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426915254355) (lf 882790748511567884) (lf 65426915254355) (lf 65426915254355)) (node (lf 3227907) (lf 1130537662861443182) (lf 3227907) (lf 3227907))) (node (node (lf 79724123619464) (lf 117653516156963) (lf 79724123619464) (lf 79724123619464)) (node (lf 11437233557518980268054) (lf 8265096195010743402526) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 193520556769360) (lf 137998642118676) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391797) (lf 891789696731316236) (lf 3391797) (lf 3391797))) (node (node (lf 7896026202252887867526) (lf 95667175669776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 21475369016) (lf 11677564974) (lf 21475369016) (lf 21475369016)) (node (lf 16577781959) (lf 1130504672546062372) (lf 16577781959) (lf 16577781959)) (node (lf 3440993) (lf 135249863294996) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9597689991) (lf 1144021517400522768) (lf 17181573200) (lf 9597689991)) (node (lf 12282290311) (lf 9371810764144247308312) (lf 12282290311) (lf 12282290311)) (node (lf 59928820162629) (lf 117661971955796) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781975) (lf 1130533261996294212) (lf 16577781975) (lf 16577781975))) (node (node (lf 95118293049477) (lf 954857689941966892) (lf 1108016358136594480) (lf 95118293049477)) (node (lf 11142328842871013457934) (lf 7896161312436369653788) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 999917328870719638) (lf 1107970729880502284) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326217) (lf 108860778528776) (lf 3326217) (lf 3326217))) (node (node (lf 46731190542357) (lf 1008922877850550356) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543159) (lf 7822239236948668891180) (lf 4362543159) (lf 4362543159)) (node (lf 876611) (lf 891797948437413910) (lf 876611) (lf 876611)) (node (lf 3473729) (lf 6051198666989325418510) (lf 3473729) (lf 3473729))) (node (node (lf 84122774184073) (lf 7822284257551779889168) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 864791189114060854) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 1130538757407031332) (lf 16040943787) (lf 16040943787)) (node (lf 3342697) (lf 108861718052886) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138823) (lf 3342711) (lf 114360215797796) (lf 1138823)) (node (lf 156132597514260) (lf 6346382606463792283672) (lf 156132597514260) (lf 156132597514260)) (node (lf 127008023044231) (lf 9371900852629469298742) (lf 127008023044231) (lf 127008023044231)) (node (lf 17114718383) (lf 1107976778201088038) (lf 17114718383) (lf 17114718383))) (node (node (lf 9740205143287027277828) (lf 1143997876692082712) (lf 1107975676205858852) (lf 9740205143287027277828)) (node (lf 90068884478223274941366282) (lf 711654508132024348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 828747552714588168) (lf 5839167571) (lf 5839167571)) (node (lf 25502318700) (lf 1107994370387132486) (lf 25502318700) (lf 25502318700))) (node (node (lf 96217938927759) (lf 105558217089088) (lf 96217938927759) (lf 96217938927759)) (node (lf 417811) (lf 7895990176750040891422) (lf 417811) (lf 417811)) (node (lf 190221015138330) (lf 137998239465486) (lf 190221015138330) (lf 190221015138330)) (node (lf 3440927) (lf 78074720927756) (lf 3440927) (lf 3440927))) (node (node (lf 17044108140563) (lf 7379400270195359711248) (lf 17044108140563) (lf 17044108140563)) (node (lf 2056381) (lf 1008900880974053420) (lf 2056381) (lf 2056381)) (node (lf 7047258149) (lf 13153894427) (lf 7047258149) (lf 7047258149)) (node (lf 3457357) (lf 9076536752677232869390) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 720944) (lf 2483134469)) (node (lf 999903581552459918) (lf 6715389545532692463640) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259986953) (lf 123158187999296) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577880275) (lf 129752774836272) (lf 16577880275) (lf 16577880275))) (node (node (lf 7379382255801213173892) (lf 954848888547205148) (lf 140748628820006) (lf 7379382255801213173892)) (node (lf 59926672416781) (lf 7895990175650529263644) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308434414017740820) (lf 698136016963354636) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249067201) (lf 138005084799064) (lf 17249067201) (lf 17249067201))) (node (node (lf 26939175837705) (lf 954873077803057219) (lf 26939175837705) (lf 26939175837705)) (node (lf 1387139474911428628) (lf 900806791993557022) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 15101305045) (lf 747682760227078164) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 9395961868) (lf 3244331) (lf 3244331))) (node (node (lf 118207768879239) (lf 6715389541134645952528) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953575599) (lf 7822239238048180518958) (lf 12953575599) (lf 12953575599)) (node (lf 7986815079) (lf 16846274670) (lf 7986815079) (lf 7986815079)) (node (lf 3227993) (lf 82473304375316) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1105927) (lf 79169938022416) (lf 130855037943876) (lf 1105927)) (node (lf 125905692565637) (lf 7084369463003828371480) (lf 125905692565637) (lf 125905692565637)) (node (lf 936859236700815496) (lf 8265096218100487585864) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826975162423) (lf 1130534360702631992) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 42333143965709) (lf 783720904101576748) (lf 114355115524144) (lf 42333143965709)) (node (lf 26941189349415) (lf 9371810766343270563868) (lf 26941189349415) (lf 26941189349415)) (node (lf 65426915254295) (lf 936833944040112140) (lf 65426915254295) (lf 65426915254295)) (node (lf 3326211) (lf 639585917098639368) (lf 3326211) (lf 3326211))) (node (node (lf 114358941221000) (lf 14227767363) (lf 114358941221000) (lf 114358941221000)) (node (lf 105015777091751) (lf 9371954882630858309662) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520556769360) (lf 1130534358286712852) (lf 193520556769360) (lf 193520556769360)) (node (lf 3408183) (lf 7305793435686459179020) (lf 3408183) (lf 3408183))) (node (node (lf 13745439023113) (lf 9371729694952907980816) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620231151800) (lf 1144009971320061998) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621353597059760200) (lf 1130512369127571492) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539297) (lf 738671709728833556) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10134610055) (lf 711652308504789016) (lf 2097240) (lf 10134610055)) (node (lf 127005875364007) (lf 9371846792941266337816) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124497688531386436) (lf 139652339056726) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140204310323415) (lf 1130537660042870852) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 774704907479523466) (lf 95668450983982) (lf 891820485338775620) (lf 774704907479523466)) (node (lf 131404458746023) (lf 9371954881531346681884) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076798001593970114710) (lf 1130485979371716622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326223) (lf 129751499767816) (lf 3326223) (lf 3326223))) (node (node (lf 5704491029) (lf 5756068777307456864272) (lf 5704491029) (lf 5704491029)) (node (lf 12953526455) (lf 7379562415175108132908) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 137998776336406) (lf 1925349) (lf 1925349)) (node (lf 3195205) (lf 91268994875406) (lf 3195205) (lf 3195205))) (node (node (lf 828746454143238280) (lf 109960827043856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681079912863791333380) (lf 8265006136212335362102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742765) (lf 882796796832153638) (lf 7315742765) (lf 7315742765)) (node (lf 3244397) (lf 17181098006) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 155655) (lf 3260783) (lf 1153022669743390742) (lf 155655)) (node (lf 101165338624136) (lf 9664299024) (lf 101165338624136) (lf 101165338624136)) (node (lf 1026937276696404162) (lf 12214435894) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906726061) (lf 1130517866820010022) (lf 15906726061) (lf 15906726061))) (node (node (lf 13356032135) (lf 900827138058944536) (lf 135255768875116) (lf 13356032135)) (node (lf 12416491657) (lf 116558433779736) (lf 12416491657) (lf 12416491657)) (node (lf 1712209) (lf 698134917183275016) (lf 1712209) (lf 1712209)) (node (lf 17249001657) (lf 936857584546742342) (lf 17249001657) (lf 17249001657))) (node (node (lf 17043571204103) (lf 954858784151683107) (lf 936857580050448454) (lf 17043571204103)) (node (lf 1071961176664260750) (lf 774706002426953758) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332287348761) (lf 747682759824424974) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326231) (lf 74773770403848) (lf 3326231) (lf 3326231))) (node (node (lf 86321931657349) (lf 7084234350616960499728) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639129) (lf 8265006130714777223212) (lf 12416639129) (lf 12416639129)) (node (lf 1990887) (lf 1130537656955863062) (lf 1990887) (lf 1990887)) (node (lf 3211591) (lf 9530179598) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 3391869) (lf 17181212708) (lf 1335435)) (node (lf 990878240020267148) (lf 7895909108658213191704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035945575395639430) (lf 109964048269376) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960209) (lf 138001863180336) (lf 16040960209) (lf 16040960209))) (node (node (lf 13490004103) (lf 774704902311346204) (lf 7305793448880598712356) (lf 13490004103)) (node (lf 15772016811) (lf 6715389547731715719196) (lf 15772016811) (lf 15772016811)) (node (lf 14430134419) (lf 936833943771676680) (lf 14430134419) (lf 14430134419)) (node (lf 210015244697710) (lf 138002668781648) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 783705509597364358) (lf 954868679756480547) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1089971177395601554) (lf 100066161770526) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810587) (lf 1130533258372415502) (lf 1810587) (lf 1810587)) (node (lf 3195173) (lf 1153002877862707212) (lf 3195173) (lf 3195173))) (node (node (lf 30238650327059) (lf 9371648630159615164432) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466539) (lf 139649520484396) (lf 1466539) (lf 1466539)) (node (lf 7852564517) (lf 16845946950) (lf 7852564517) (lf 7852564517)) (node (lf 3391829) (lf 936826793187737614) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 702640711203520528) (lf 16509747248) (lf 9463472261)) (node (lf 417827) (lf 7822194189957278826520) (lf 417827) (lf 417827)) (node (lf 48933166948361) (lf 8265105220901695832128) (lf 48933166948361) (lf 48933166948361)) (node (lf 958579) (lf 135250333057072) (lf 958579) (lf 958579))) (node (node (lf 5033287691) (lf 819741998096760862) (lf 101160975794224) (lf 5033287691)) (node (lf 11068532857727317475340) (lf 819740899189112860) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 134704470204565) (lf 738675560435449868) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105537) (lf 138004682096744) (lf 2105537) (lf 2105537))) (node (node (lf 10035389090457605750796) (lf 1335372) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1499191) (lf 963857187447865374) (lf 1499191) (lf 1499191)) (node (lf 17114603743) (lf 1130504671472320532) (lf 17114603743) (lf 17114603743)) (node (lf 3359023) (lf 7305649320498383061004) (lf 3359023) (lf 3359023))) (node (node (lf 100615985488007) (lf 7822194185559232315408) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114325175) (lf 7822284274044454305838) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 2097179) (lf 7449927719) (lf 7449927719)) (node (lf 3391835) (lf 9932505108) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1543626759) (lf 954842291477438480) (lf 13288407110) (lf 1543626759)) (node (lf 10846928735012479320070) (lf 9371765728147973521432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7181279307) (lf 17046683724) (lf 7181279307) (lf 7181279307)) (node (lf 13798700558169410289718) (lf 936856485035114564) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 81000834017446539126980612) (lf 900827139401121836) (lf 135247849783344) (lf 81000834017446539126980612)) (node (lf 61026184060943) (lf 963856087936237596) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511405016791359471638) (lf 137998105378828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3514795) (lf 81372987424776) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 7895990184446622285868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140752589668560) (lf 1130493676490096662) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359035) (lf 8707754992490189996044) (lf 3359035) (lf 3359035))) (node (node (lf 48932092846103) (lf 7822239221555506102288) (lf 48932092846103) (lf 48932092846103)) (node (lf 581699) (lf 7896161322331974303790) (lf 581699) (lf 581699)) (node (lf 197919140249672) (lf 1062939682415673380) (lf 197919140249672) (lf 197919140249672)) (node (lf 3309923) (lf 891794095985967124) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 82470352125974) (lf 548883)) (node (lf 221195) (lf 116557896908816) (lf 221195) (lf 221195)) (node (lf 1026937276495052932) (lf 1144014369366573110) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438324271) (lf 137999850209318) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 40133315338247) (lf 10200834072) (lf 6789149506826970382372) (lf 40133315338247)) (node (lf 12349390984) (lf 8265096191712208519192) (lf 12349390984) (lf 12349390984)) (node (lf 53331750363153) (lf 698139315229851656) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753999134904) (lf 108862053875782) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 81604190059559036492267526) (lf 900819985864613942) (lf 114356189331536) (lf 81604190059559036492267526)) (node (lf 26941189365777) (lf 9371720695450234617886) (lf 26941189365777) (lf 26941189365777)) (node (lf 48933972287513) (lf 882790748645785614) (lf 48933972287513) (lf 48933972287513)) (node (lf 3391773) (lf 882780300735184904) (lf 3391773) (lf 3391773))) (node (node (lf 702645114753925252) (lf 7822104113566684741648) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1515673) (lf 7822320301741961707564) (lf 1515673) (lf 1515673)) (node (lf 1925283) (lf 16845668388) (lf 1925283) (lf 1925283)) (node (lf 3342663) (lf 17181032462) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 130853024677926) (lf 7158066364012550996100)) (node (lf 1302559) (lf 6420178589958019465240) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 12885524544) (lf 57729259987013) (lf 57729259987013)) (node (lf 15973843152) (lf 138002668585008) (lf 15973843152) (lf 15973843152))) (node (node (lf 10268778629) (lf 900805692213452828) (lf 9076689887159191650340) (lf 10268778629)) (node (lf 26941055131685) (lf 94568469331996) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327403610181) (lf 137997836943368) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445881521099734106334) (lf 1130537660848177232) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1187857) (lf 109962102145096) (lf 1187857) (lf 1187857)) (node (lf 3422855189) (lf 7379562407478526738462) (lf 3422855189) (lf 3422855189)) (node (lf 1826971) (lf 1107970730014720014) (lf 1826971) (lf 1826971)) (node (lf 3162407) (lf 1153003977374351372) (lf 3162407) (lf 3162407))) (node (node (lf 87421443301523) (lf 7084261372214724771856) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056347) (lf 8265105209906579554348) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 1269848) (lf 15906676901) (lf 15906676901)) (node (lf 3359063) (lf 882783599270068238) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 774698305241579536) (lf 12348883000) (lf 10000375941)) (node (lf 1466531) (lf 6715398552731947221016) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 954873077803089992) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547861) (lf 891813891691561016) (lf 16443547861) (lf 16443547861))) (node (node (lf 13624270987) (lf 10603749406) (lf 140749836845104) (lf 13624270987)) (node (lf 130303739076749) (lf 8264961085922410414108) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098995421161226388) (lf 85221546786828) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3187075) (lf 138005219033192) (lf 3187075) (lf 3187075))) (node (node (lf 114908697059469) (lf 116559171977292) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508503) (lf 117658348077086) (lf 65424767508503) (lf 65424767508503)) (node (lf 17114587295) (lf 1130512368053829652) (lf 17114587295) (lf 17114587295)) (node (lf 3244337) (lf 747674509863337996) (lf 3244337) (lf 3244337))) (node (node (lf 6715326495144419672198) (lf 7084333429808762830864) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1581121) (lf 900815588086579246) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 1130494776941264932) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 9932963860) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 1008885487810928656) (lf 13959364688) (lf 4764917767)) (node (lf 12282355879) (lf 7822284261949826400280) (lf 12282355879) (lf 12282355879)) (node (lf 59928820162635) (lf 1008923970718318668) (lf 59928820162635) (lf 59928820162635)) (node (lf 17114783975) (lf 107762542248004) (lf 17114783975) (lf 17114783975))) (node (node (lf 86321394720901) (lf 11544059948) (lf 134148204068912) (lf 86321394720901)) (node (lf 61026049777679) (lf 117658213859356) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609976533143) (lf 1130534357749841932) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 9127198728) (lf 3211529) (lf 3211529))) (node (node (lf 15944596496403) (lf 963886879429279828) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651826838) (lf 7379517379178834346028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876647) (lf 1130504671606538262) (lf 876647) (lf 876647)) (node (lf 3375425) (lf 140746884317196) (lf 3375425) (lf 3375425))) (node (node (lf 48932092846089) (lf 7379562399781945344016) (lf 48932092846089) (lf 48932092846089)) (node (lf 1630403) (lf 9371909855430677545006) (lf 1630403) (lf 1630403)) (node (lf 13355938164705535279146) (lf 1098968479434702884) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3228009) (lf 10066722838) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 101166076067876) (lf 1204357)) (node (lf 1269899) (lf 8265096187314162008080) (lf 1269899) (lf 1269899)) (node (lf 98531217821732469624815622) (lf 139650191573046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943791) (lf 1130534359494672422) (lf 16040943791) (lf 16040943791))) (node (node (lf 9740205138888510980100) (lf 954846689523949592) (lf 891802890870849572) (lf 9740205138888510980100)) (node (lf 3020251147) (lf 6346391615862070296604) (lf 3020251147) (lf 3020251147)) (node (lf 14027399313) (lf 1130493675550572552) (lf 14027399313) (lf 14027399313)) (node (lf 2089211) (lf 1071965573368102982) (lf 2089211) (lf 2089211))) (node (node (lf 96216999387275) (lf 1144014369366499382) (lf 96216999387275) (lf 96216999387275)) (node (lf 1369129474381430800) (lf 783713201681711134) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12691792317210438467608) (lf 936833944174329870) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3522845) (lf 936823495189987336) (lf 3522845) (lf 3522845))) (node (node (lf 954848892909928580) (lf 6420169578360718196752) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548467) (lf 11543347244) (lf 1548467) (lf 1548467)) (node (lf 7315726437) (lf 2056240) (lf 7315726437) (lf 7315726437)) (node (lf 3342667) (lf 7305649321597894688782) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 13153894448) (lf 2483101701)) (node (lf 855771350710796430) (lf 8264852997332330070040) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535120453641) (lf 1144019866924712000) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577896691) (lf 6979715099) (lf 16577896691) (lf 16577896691))) (node (node (lf 110511187435657) (lf 10469269532) (lf 140748495061028) (lf 110511187435657)) (node (lf 59926403964941) (lf 783712102170083356) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308436063486623812) (lf 1130537656016338952) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9408965512754617893054) (lf 138004547862616) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 26939175854089) (lf 13422362691) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852204069) (lf 7896071241543333707806) (lf 7852204069) (lf 7852204069)) (node (lf 2056395) (lf 9932333076) (lf 2056395) (lf 2056395)) (node (lf 3309863) (lf 107761535320076) (lf 3309863) (lf 3309863))) (node (node (lf 100615985504407) (lf 7822131135164449013776) (lf 100615985504407) (lf 100615985504407)) (node (lf 12684992669) (lf 7379517380278345973806) (lf 12684992669) (lf 12684992669)) (node (lf 1099008066820014244) (lf 15838961772) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539287) (lf 140747018534926) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13221666949) (lf 819744752043212816) (lf 114362363281476) (lf 13221666949)) (node (lf 11611185285) (lf 7822203197156533583896) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614601) (lf 117661166649416) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826975260727) (lf 138001058168888) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 24740957888523) (lf 963857187447791646) (lf 140750642249776) (lf 24740957888523)) (node (lf 1062952877763674252) (lf 7822284264148849655836) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48934106587159) (lf 1130511268005314572) (lf 48934106587159) (lf 48934106587159)) (node (lf 3260675) (lf 1130538762373087342) (lf 3260675) (lf 3260675))) (node (node (lf 936828446616682632) (lf 139646433067043) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11437512781245968695334) (lf 9371900839435329765406) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 193520556769360) (lf 85222084116500) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424565) (lf 76971719917580) (lf 3424565) (lf 3424565))) (node (node (lf 7896026205551489900678) (lf 7822203192758487072784) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 21475369008) (lf 954858784151928878) (lf 21475369008) (lf 21475369008)) (node (lf 16577781927) (lf 882795697320525860) (lf 16577781927) (lf 16577781927)) (node (lf 3473761) (lf 17181081620) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10134560903) (lf 734172511369134104) (lf 852056) (lf 10134560903)) (node (lf 15503646887) (lf 900803493458673688) (lf 15503646887) (lf 15503646887)) (node (lf 44535388872717) (lf 123159530176596) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781943) (lf 1071964473856475204) (lf 16577781943) (lf 16577781943))) (node (node (lf 6346382602072256233604) (lf 1144008871808360492) (lf 140753461166128) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 8265096193911231774748) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553951382) (lf 1130538755796418572) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244301) (lf 114358336749576) (lf 3244301) (lf 3244301))) (node (node (lf 1677893637) (lf 1144030862041055299) (lf 1677893637) (lf 1677893637)) (node (lf 3825655833) (lf 7896026213243641315372) (lf 3825655833) (lf 3825655833)) (node (lf 942147) (lf 1130512368188047382) (lf 942147) (lf 942147)) (node (lf 3506497) (lf 6051207674188580175886) (lf 3506497) (lf 3506497))) (node (node (lf 101715094462613) (lf 8265006115321614434320) (lf 101715094462613) (lf 101715094462613)) (node (lf 46734412161093) (lf 105565330604086) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224444023324234301610) (lf 91269867372582) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506539) (lf 10067050518) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 11006574628) (lf 1204359)) (node (lf 156132597514252) (lf 6715317487938654404632) (lf 156132597514252) (lf 156132597514252)) (node (lf 1035945575462789314) (lf 8265105215404137693238) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 140203773485231) (lf 1130538757541249062) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84122371432583) (lf 1144021517937393688) (lf 140748494602276) (lf 84122371432583)) (node (lf 11745468587) (lf 86871887822876) (lf 11745468587) (lf 11745468587)) (node (lf 14430150867) (lf 1130504670667014152) (lf 14430150867) (lf 14430150867)) (node (lf 3113076) (lf 1130538759688732742) (lf 3113076) (lf 3113076))) (node (node (lf 96217938911371) (lf 12885426211) (lf 96217938911371) (lf 96217938911371)) (node (lf 942131) (lf 8264925058224903012382) (lf 942131) (lf 942131)) (node (lf 1827037) (lf 85221681463310) (lf 1827037) (lf 1827037)) (node (lf 3473695) (lf 7305550241306580729868) (lf 3473695) (lf 3473695))) (node (node (lf 17044108140551) (lf 702640711807500304) (lf 17044108140551) (lf 17044108140551)) (node (lf 1564851) (lf 1144008871808434220) (lf 1564851) (lf 1564851)) (node (lf 7852630117) (lf 13154607172) (lf 7852630117) (lf 7852630117)) (node (lf 3490125) (lf 1153011674090078222) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630618117) (lf 734170311808974864) (lf 852016) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 7084324427007554584600) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 48933703852101) (lf 139650862661696) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577880243) (lf 138004547862576) (lf 16577880243) (lf 16577880243))) (node (node (lf 1138699) (lf 963856087936163868) (lf 936839987864404006) (lf 1138699)) (node (lf 59926403915789) (lf 8264925057125391384604) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470319301) (lf 698139315498287116) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249067233) (lf 138005219033176) (lf 17249067233) (lf 17249067233))) (node (node (lf 44531361882121) (lf 954873085252239432) (lf 44531361882121) (lf 44531361882121)) (node (lf 1387172460663029796) (lf 109961766567966) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 15101304989) (lf 1130494775867523092) (lf 15101304989) (lf 15101304989)) (node (lf 3326251) (lf 9396092940) (lf 3326251) (lf 3326251))) (node (node (lf 118209782161559) (lf 7084324422609508073488) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953575583) (lf 8264961095818015064110) (lf 12953575583) (lf 12953575583)) (node (lf 7047274567) (lf 16375513115) (lf 7047274567) (lf 7047274567)) (node (lf 3277145) (lf 675621311187435540) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1006706695) (lf 107212048007184) (lf 135253084520516) (lf 1006706695)) (node (lf 1026915284114751620) (lf 7379517368183718068248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514207752328) (lf 9371954905720602493000) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826975031351) (lf 1130537659237564472) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 42334217707533) (lf 783720897659125804) (lf 114356189265968) (lf 42334217707533)) (node (lf 26941189349391) (lf 109961632350236) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426781003799) (lf 1130517865075179532) (lf 65426781003799) (lf 65426781003799)) (node (lf 3350935) (lf 7231763262812585050120) (lf 3350935) (lf 3350935))) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 7379481350381815316524) (lf 101717107859607) (lf 101717107859607)) (node (lf 141302345490641) (lf 1130537656821645332) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424567) (lf 882782498684698636) (lf 3424567) (lf 3424567))) (node (node (lf 31337759301653) (lf 7084369458605781860368) (lf 31337759301653) (lf 31337759301653)) (node (lf 140750441922748) (lf 116559910174766) (lf 140750441922748) (lf 140750441922748)) (node (lf 197919140266084) (lf 90170356072484) (lf 197919140266084) (lf 197919140266084)) (node (lf 3162467) (lf 828743699055116308) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208351879) (lf 774708756306296856) (lf 15972810856) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 10201169944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12248998395249496195084) (lf 139653010145376) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140204310192311) (lf 1107993270875504708) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 774704907278172292) (lf 107214061273134) (lf 936856480538820676) (lf 774704907278172292)) (node (lf 131403384938639) (lf 6420241643651337650206) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287348821) (lf 10403037198) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457297) (lf 135249057988616) (lf 3457297) (lf 3457297))) (node (node (lf 83418980732527781374738436) (lf 5829855753602429288464) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115288719513) (lf 864785691555921964) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990885) (lf 85222218334230) (lf 1990885) (lf 1990885)) (node (lf 3227973) (lf 9529851918) (lf 3227973) (lf 3227973))) (node (node (lf 84122707067016) (lf 7822320286348798918672) (lf 84122707067016) (lf 84122707067016)) (node (lf 97926681115941660810297348) (lf 9371810780636921724982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693645) (lf 1130511269750145062) (lf 7315693645) (lf 7315693645)) (node (lf 3309933) (lf 738672805482364950) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 286727) (lf 3285391) (lf 882787996242837526) (lf 286727)) (node (lf 1269787) (lf 954842291477512208) (lf 1269787) (lf 1269787)) (node (lf 954873085387358340) (lf 954863182198439990) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676909) (lf 91269867700262) (lf 15906676909) (lf 15906676909))) (node (node (lf 7305658333200028598407) (lf 83567984271384) (lf 135255903092846) (lf 7305658333200028598407)) (node (lf 101166211170440) (lf 117657945423896) (lf 101166211170440) (lf 101166211170440)) (node (lf 53331750395977) (lf 1130480481410842632) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248985273) (lf 1130517868967493702) (lf 17248985273) (lf 17248985273))) (node (node (lf 25840603766799) (lf 1008901984982138926) (lf 936857581124190278) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 94568603549726) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106505241) (lf 1130494775464869902) (lf 48934106505241) (lf 48934106505241)) (node (lf 3408153) (lf 7305793433487435923464) (lf 3408153) (lf 3408153))) (node (node (lf 117108525703317) (lf 7379382255796850196496) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526425) (lf 9371810775139363586092) (lf 12953526425) (lf 12953526425)) (node (lf 1892547) (lf 1130538756467507222) (lf 1892547) (lf 1892547)) (node (lf 3227975) (lf 9530310670) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 3416479) (lf 11140464678) (lf 1597579)) (node (lf 990895282651873428) (lf 8264843990133075312664) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1646665) (lf 7822320312737077985344) (lf 1646665) (lf 1646665)) (node (lf 17248936145) (lf 108862053597232) (lf 17248936145) (lf 17248936145))) (node (node (lf 84122371432581) (lf 878296495806578716) (lf 882795693897973796) (lf 84122371432581)) (node (lf 15771984011) (lf 7084324429206577840156) (lf 15771984011) (lf 15771984011)) (node (lf 8929188018558074372242) (lf 1130517864806744072) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 25636626550) (lf 1130533262801600592) (lf 25636626550) (lf 25636626550))) (node (node (lf 783713206245908618) (lf 954868679756505152) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825623077) (lf 7822239229252087496734) (lf 3825623077) (lf 3825623077)) (node (lf 1827027) (lf 1071941932995690510) (lf 1827027) (lf 1827027)) (node (lf 3227941) (lf 82472767504396) (lf 3227941) (lf 3227941))) (node (node (lf 47830836371463) (lf 6346391609265000529936) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056371) (lf 7896161321232462676012) (lf 2056371) (lf 2056371)) (node (lf 6778560549) (lf 13959913552) (lf 6778560549) (lf 6778560549)) (node (lf 3424597) (lf 78071231545358) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 734173610343907344) (lf 2097200) (lf 10000343173)) (node (lf 1351843) (lf 7895981166252251250712) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 9371909865326282195008) (lf 57729259970569) (lf 57729259970569)) (node (lf 958565) (lf 138005219033136) (lf 958565) (lf 958565))) (node (node (lf 9597722763) (lf 864777994370547742) (lf 101162049536048) (lf 9597722763)) (node (lf 95119232770189) (lf 100066027552796) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364932) (lf 1130493675819008012) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248821441) (lf 134150821412968) (lf 17248821441) (lf 17248821441))) (node (node (lf 10035389090457605750792) (lf 622659) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 65424767508531) (lf 1008893184392658974) (lf 65424767508531) (lf 65424767508531)) (node (lf 15101321375) (lf 882790749048438804) (lf 15101321375) (lf 15101321375)) (node (lf 3457327) (lf 8707601870102859120652) (lf 3457327) (lf 3457327))) (node (node (lf 118208171532423) (lf 8264916043329066860560) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819226783) (lf 7896071250339426730030) (lf 12819226783) (lf 12819226783)) (node (lf 7986798663) (lf 2097307) (lf 7986798663) (lf 7986798663)) (node (lf 3473755) (lf 101165002326036) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2617368583) (lf 954870333050617872) (lf 130855172161606) (lf 2617368583)) (node (lf 10847144912193109418018) (lf 7379562404179991855128) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12175328511995280900106) (lf 963886874261880908) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 17114783987) (lf 1130517868833275972) (lf 17114783987) (lf 17114783987))) (node (node (lf 86321394720907) (lf 94568939356204) (lf 17180590128) (lf 86321394720907)) (node (lf 25841409253391) (lf 1008892084881031196) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164807) (lf 1062934733606715404) (lf 135804116164807) (lf 135804116164807)) (node (lf 3547567) (lf 666607514862911496) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 15033983072) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 8264925065921484406828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589652176) (lf 747682760361295894) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391803) (lf 1153030365653811212) (lf 3391803) (lf 3391803))) (node (node (lf 31337759285257) (lf 7896026197850478526480) (lf 31337759285257) (lf 31337759285257)) (node (lf 614467) (lf 8265096203806836424750) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 1130533259848810532) (lf 7449976939) (lf 7449976939)) (node (lf 3342691) (lf 891794097059708948) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162487) (lf 140747555405846) (lf 77978150488493595035746308)) (node (lf 1286299) (lf 117657408552976) (lf 1286299) (lf 1286299)) (node (lf 56630687883271) (lf 116560447045686) (lf 56630687883271) (lf 56630687883271)) (node (lf 69826438291503) (lf 1062940781927301158) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 40133852274697) (lf 10201096216) (lf 7305658340891777351716) (lf 40133852274697)) (node (lf 12349374600) (lf 9371900836136794882072) (lf 12349374600) (lf 12349374600)) (node (lf 1513254010118275088) (lf 10402988040) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16510779576) (lf 138001997692998) (lf 16510779576) (lf 16510779576))) (node (node (lf 9961448974183116652550) (lf 12214362166) (lf 140753326932056) (lf 9961448974183116652550)) (node (lf 35737416622097) (lf 6715398556030482104350) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332287234073) (lf 1130511268139532302) (lf 53332287234073) (lf 53332287234073)) (node (lf 3440925) (lf 7674737322161552801800) (lf 3440925) (lf 3440925))) (node (node (lf 7822122132367603810436) (lf 9371630615761105649680) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 417835) (lf 7896107278036934131756) (lf 417835) (lf 417835)) (node (lf 1990819) (lf 11141341222) (lf 1990819) (lf 1990819)) (node (lf 3162443) (lf 6125057700878335901710) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 3539325) (lf 135251071254566) (lf 1089541)) (node (lf 1288046537603203086) (lf 7084261376612771282968) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 40136939708425) (lf 954868679756578880) (lf 40136939708425) (lf 40136939708425)) (node (lf 17181819088) (lf 5905973275) (lf 17181819088) (lf 17181819088))) (node (node (lf 110511187370117) (lf 900827138327379996) (lf 90166933520420) (lf 110511187370117)) (node (lf 26941055131661) (lf 9371720694350722990108) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 1062934733338279944) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445881521099734106302) (lf 1130538760359821392) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 9346855575561) (lf 109956263641155) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852154917) (lf 864777994974527518) (lf 7852154917) (lf 7852154917)) (node (lf 1728715) (lf 1130538755930636302) (lf 1728715) (lf 1728715)) (node (lf 3211559) (lf 90169349013516) (lf 3211559) (lf 3211559))) (node (node (lf 100615582834835) (lf 7379409277394614468624) (lf 100615582834835) (lf 100615582834835)) (node (lf 9224227824150015983770) (lf 9371909854331165917228) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547845) (lf 2056280) (lf 16443547845) (lf 16443547845)) (node (lf 3408215) (lf 1153029266276384782) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074117765) (lf 878296495001272336) (lf 135252279214136) (lf 11074117765)) (node (lf 1351717) (lf 7084333434206809341976) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 963880277192048712) (lf 57730333745161) (lf 57730333745161)) (node (lf 134706416615636) (lf 1130512370469748792) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7453250302387237781643) (lf 13087522846) (lf 891820483057057840) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 9371765730346996776988) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098999269653250196) (lf 828747552983023628) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195139) (lf 1130534364192292972) (lf 3195139) (lf 3195139))) (node (node (lf 114908697059465) (lf 116553870311491) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633258007) (lf 123155906297886) (lf 65424633258007) (lf 65424633258007)) (node (lf 1144037465621446814) (lf 936833944576983060) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3309873) (lf 8707610877302113878028) (lf 3309873) (lf 3309873))) (node (node (lf 7895918115861830975622) (lf 7379481334988652527632) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 175926222979120) (lf 109962840309806) (lf 175926222979120) (lf 175926222979120)) (node (lf 16040911047) (lf 90170355744804) (lf 16040911047) (lf 16040911047)) (node (lf 3375457) (lf 129752305074196) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4765048839) (lf 1144003925214478352) (lf 13959495760) (lf 4765048839)) (node (lf 11745419399) (lf 7896071238244798824472) (lf 11745419399) (lf 11745419399)) (node (lf 44535388921869) (lf 1144031961552699468) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114783959) (lf 138001863475268) (lf 17114783959) (lf 17114783959))) (node (node (lf 95117487743109) (lf 11543273516) (lf 135247849914416) (lf 95117487743109)) (node (lf 11142049619144025096206) (lf 123155772080156) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 135804116066455) (lf 1098963530625744908) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 101164197019656) (lf 3227913) (lf 3227913))) (node (node (lf 1946329107) (lf 963886874261880899) (lf 1946329107) (lf 1946329107)) (node (lf 9076653868811560468630) (lf 819749695282135084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843843) (lf 882790749182656534) (lf 843843) (lf 843843)) (node (lf 3408193) (lf 1153051256375050252) (lf 3408193) (lf 3408193))) (node (node (lf 10330573028832560988180) (lf 864770298393133072) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1663171) (lf 9371954891426951331886) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 1130537657895387172) (lf 16040960235) (lf 16040960235)) (node (lf 3260777) (lf 101165136543766) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1335429) (lf 3277175) (lf 107763145932836) (lf 1335429)) (node (lf 1286173) (lf 9371900831738748370960) (lf 1286173) (lf 1286173)) (node (lf 127008023060679) (lf 7896161326730020814902) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114718439) (lf 1098969578946330662) (lf 17114718439) (lf 17114718439))) (node (node (lf 9740205143286557491204) (lf 963853888912908312) (lf 90165859450916) (lf 9740205143286557491204)) (node (lf 7181017131) (lf 6715326497336932417564) (lf 7181017131) (lf 7181017131)) (node (lf 15101206673) (lf 747682759421771784) (lf 15101206673) (lf 15101206673)) (node (lf 2056435) (lf 1130534361642156102) (lf 2056435) (lf 2056435))) (node (node (lf 87420906365063) (lf 1144021519950659638) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 95668115193886) (lf 1466419) (lf 1466419)) (node (lf 12691792317210304249880) (lf 1130517865209397262) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3359007) (lf 936823496263729160) (lf 3359007) (lf 3359007))) (node (node (lf 954848893111279748) (lf 6715317483540607893520) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1548459) (lf 954857684640301100) (lf 1548459) (lf 1548459)) (node (lf 7852597349) (lf 12349300792) (lf 7852597349) (lf 7852597349)) (node (lf 3375437) (lf 738668410120208398) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 13288128560) (lf 4630585349)) (node (lf 999886538786652302) (lf 9371657641756916432920) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57730333745223) (lf 116561118134336) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443662547) (lf 10402725936) (lf 16443662547) (lf 16443662547))) (node (node (lf 13490069641) (lf 10940022812) (lf 936839987327270950) (lf 13490069641)) (node (lf 26941055082509) (lf 95667980976156) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544182333624451366932) (lf 1107970729612066824) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105599) (lf 130852286480472) (lf 2105599) (lf 2105599))) (node (node (lf 44531361898505) (lf 13423370312) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852204053) (lf 8265006123018195828766) (lf 7852204053) (lf 7852204053)) (node (lf 1663131) (lf 738675560972320788) (lf 1663131) (lf 1663131)) (node (lf 3326247) (lf 108861046964236) (lf 3326247) (lf 3326247))) (node (node (lf 118208171548823) (lf 8264852992934283558928) (lf 118208171548823) (lf 118208171548823)) (node (lf 105565801250972) (lf 819750794793762862) (lf 105565801250972) (lf 105565801250972)) (node (lf 1892455) (lf 16846258284) (lf 1892455) (lf 1892455)) (node (lf 3178841) (lf 140747018665998) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221798021) (lf 900799095143686160) (lf 13154058308) (lf 13221798021)) (node (lf 15369347237) (lf 8264925054926368129048) (lf 15369347237) (lf 15369347237)) (node (lf 114912455598217) (lf 123158724870216) (lf 114912455598217) (lf 114912455598217)) (node (lf 65428660084791) (lf 1130533261190987832) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 42333143932939) (lf 1144003926154002462) (lf 108857557303344) (lf 42333143932939)) (node (lf 1062952877763625100) (lf 7896071240443822080028) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426915254343) (lf 891797947766325260) (lf 65426915254343) (lf 65426915254343)) (node (lf 3285391) (lf 76974940848136) (lf 3285391) (lf 3285391))) (node (node (lf 114358941237388) (lf 139646433067075) (lf 114358941237388) (lf 114358941237388)) (node (lf 11437512781245968695318) (lf 8265105202209998159902) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 23623114840) (lf 1130533258775068692) (lf 23623114840) (lf 23623114840)) (node (lf 3506485) (lf 76972793659404) (lf 3506485) (lf 3506485))) (node (node (lf 7896026205551422750854) (lf 7895990169053459496976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926222979120) (lf 963865983540887598) (lf 175926222979120) (lf 175926222979120)) (node (lf 15503777959) (lf 1130511269615927332) (lf 15503777959) (lf 15503777959)) (node (lf 3490145) (lf 738671705970737172) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208302727) (lf 702645109250031640) (lf 15838576728) (lf 11208302727)) (node (lf 15503515783) (lf 109961363914776) (lf 15503515783) (lf 15503515783)) (node (lf 59928820162573) (lf 139652204838996) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577650871) (lf 1130534361507938372) (lf 16577650871) (lf 16577650871))) (node (node (lf 702640716170477700) (lf 1144021519279570988) (lf 891813888269008952) (lf 702640716170477700)) (node (lf 131403384971407) (lf 9371900838335818137628) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108003719927611542) (lf 698139315632504846) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162383) (lf 9127526408) (lf 3162383) (lf 3162383))) (node (node (lf 5704458261) (lf 1144030866671910996) (lf 5704458261) (lf 5704458261)) (node (lf 35737953558553) (lf 8264961094718503436332) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 1130517865746268182) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 675618015336906766) (lf 3522881) (lf 3522881))) (node (node (lf 101715094462601) (lf 9371810759746200797200) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681115943860034904130) (lf 7822284278442500816950) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1941613) (lf 137999849750566) (lf 1941613) (lf 1941613)) (node (lf 3178861) (lf 10067181590) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 11006705700) (lf 1335431)) (node (lf 103914386137229) (lf 7084252369413516525592) (lf 103914386137229) (lf 103914386137229)) (node (lf 963880284776317062) (lf 9371909859828724056118) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 140203773452463) (lf 101158828245019) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731907719) (lf 734173611149213724) (lf 7231952429390097743908) (lf 9731907719)) (node (lf 11611234443) (lf 8264852999531353325596) (lf 11611234443) (lf 11611234443)) (node (lf 16309199059) (lf 882790748243132424) (lf 16309199059) (lf 16309199059)) (node (lf 3113068) (lf 114359611883600) (lf 3113068) (lf 3113068))) (node (node (lf 96217938911367) (lf 12886237248) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 9371729702649489375262) (lf 12282388627) (lf 12282388627)) (node (lf 1810643) (lf 137998239596558) (lf 1810643) (lf 1810643)) (node (lf 3490079) (lf 639588118806249484) (lf 3490079) (lf 3490079))) (node (node (lf 30238650343447) (lf 85771570872336) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564843) (lf 116559775957036) (lf 1564843) (lf 1564843)) (node (lf 7315693637) (lf 16845930564) (lf 7315693637) (lf 7315693637)) (node (lf 3178833) (lf 1153012773601722382) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483200005) (lf 684626312694005776) (lf 15838576688) (lf 2483200005)) (node (lf 303139) (lf 7379472332187444281368) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 7896161332227578953792) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224480056519836713138) (lf 130852286480432) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1006739467) (lf 1144021518205829148) (lf 1071947978161979430) (lf 1006739467)) (node (lf 11068262641749675245580) (lf 9371729701549977747484) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 117112149942421) (lf 698140415009931276) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249067201) (lf 129752774836328) (lf 17249067201) (lf 17249067201))) (node (node (lf 44533509398541) (lf 963880277192015939) (lf 44533509398541) (lf 44533509398541)) (node (lf 1387172460663029780) (lf 7896107270340352737310) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 14832803997) (lf 85222083657748) (lf 14832803997) (lf 14832803997)) (node (lf 3375405) (lf 129751768203276) (lf 3375405) (lf 3375405))) (node (node (lf 100615985488019) (lf 7379472327789397770256) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114341567) (lf 9371765740242601426990) (lf 17114341567) (lf 17114341567)) (node (lf 7047274535) (lf 16846323828) (lf 7047274535) (lf 7047274535)) (node (lf 3293529) (lf 6789077440436839301140) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1543577607) (lf 9663963152) (lf 17181474884) (lf 1543577607)) (node (lf 1368103) (lf 819738700165857304) (lf 1368103) (lf 1368103)) (node (lf 114362699792520) (lf 14227767372) (lf 114362699792520) (lf 114362699792520)) (node (lf 65427854778423) (lf 1130538758749208632) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 42333143932933) (lf 864785697394393132) (lf 6980042800) (lf 42333143932933)) (node (lf 61026184060971) (lf 8265042150715703230492) (lf 61026184060971) (lf 61026184060971)) (node (lf 65426780905495) (lf 85221547114508) (lf 65426780905495) (lf 65426780905495)) (node (lf 3416479) (lf 7305550239107557474312) (lf 3416479) (lf 3416479))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 783720898263105580) (lf 135802102669479) (lf 135802102669479)) (node (lf 141302345474257) (lf 1130538756333289492) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473719) (lf 882782499758440460) (lf 3473719) (lf 3473719))) (node (node (lf 48929945346069) (lf 7379517363785671557136) (lf 48929945346069) (lf 48929945346069)) (node (lf 140750441922744) (lf 117659421818926) (lf 140750441922744) (lf 140750441922744)) (node (lf 1621353597059760200) (lf 137999715860516) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3195235) (lf 81369766428692) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355835527) (lf 819738699561877528) (lf 16509747304) (lf 13355835527)) (node (lf 12416508069) (lf 954846689524023320) (lf 12416508069) (lf 12416508069)) (node (lf 12249124497688531386380) (lf 8265105231896812109908) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9372058511608756486326) (lf 1130538759554515012) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 774704907479523460) (lf 11677319203) (lf 936856481612562500) (lf 774704907479523460)) (node (lf 855780147877691534) (lf 6715389548831227346974) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106603593) (lf 16845488142) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490065) (lf 17180983304) (lf 3490065) (lf 3490065))) (node (node (lf 86321931657363) (lf 6346364587667236257808) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526455) (lf 105564659515436) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 137998776467478) (lf 1876163) (lf 1876163)) (node (lf 3293509) (lf 107761669537806) (lf 3293509) (lf 3293509))) (node (node (lf 101165338640532) (lf 7896107262643771342864) (lf 101165338640532) (lf 101165338640532)) (node (lf 97926681115943859833552900) (lf 900819986133090358) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693613) (lf 891803996086911014) (lf 7315693613) (lf 7315693613)) (node (lf 3162479) (lf 738672808166719510) (lf 3162479) (lf 3162479)))))))
set_option maxRecDepth 524288 in
private def p34209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x491612082e104d20434921c7310df3205437c5241802a00440e6523f8022073a91ec5bf00d609aa20ec3ed08391cce120815d03ba0d2413581ab0e661c0e4038702a47701fc21052398cde19c40e8423184161a9c88e82308ac3150c2b05237836e152c27a5235830e14fc26552338aee19843ef88211021198e291851d078a1ac20eac1d51f8e07a482541d583ce07b47e541d183aa00740e844c18ce213022edc5bb0b2e18cc2ed87e9103e203c331508ba116409419c8fd4a463057c0c6522f89224872916c0dd235e1804161922b90561d0e4068742a45316f42f042f385260bca913c4bf0a71489606380f4a4471884316427d87860f1c13e52218b66097290fc3c106c948763618564a437057c0e752198ed61fca90bc5e1242b1fa440f87830825094e11f803b057a094a909c15f032548460638120a41f031c07c51418422450429c520d830647fa905c2492413175413e5207877645ca2b3c38907bd15962b3851d0ac91da61c887790ed148161ab9203906e1d7640e875ca4030fac2d7840d0a7e131488b51ff8a7e445a114c20f045147f61c483d8a3f7031c07b51f9842a083c07b463f893e18fa8fbc0c7024547d6125829f0059477603191dca3e70d2c13551f18b96104e1f28412a3df0f940378414a3db09242e88590a3d709ac8f4d12b0dd5479e04a87258e4a479641086ec8fdb1fb43a6c8150e99478e2ef91e184d2477e89587e88e93207c3a451dd87ca104c04a91db8f06207c37551d9803a008c09151d7889a10cc65151d5853a0bfa8e9ce5d066635728e8c4b5239f20a43d3c81d0f4d4736025840aa397164434b863b0a7120961c8876d10661d9236fc8250dbe1f442ab43fb87c60fea8e4c3e50821471e39191c5903e1e0a8e1c23f04a518de34b8636a3830f8c2cc843f07f546fe37a87268c6f18dc29c51bd8b32110c2f051bba37604fc0988f82a3773c6c09c8f38a373057c0c740ff8a9a0f2c35940fb81f6004c07f5131878644c28d5d1ab0aad46de34a85490cfa1ac28dac6af06be0c1a8d9c20b033e08c28d8c3bf0d2a199c35d86b0a35f180434f51ad8ab246ae1ea91a98fae1f643ba4239842208e21f0c5090aa5065e1df86b28323064400a819687bf0f841c983dea34f015420346d1894a00ac00e84f509e6174c21046cf801e1b4436751a58be211aa094c083025145c62ac91598d521c2641887ce884b2074384412987da13bc2e98424811b0f2435a408b8b72178a002c0630276001481b40078b36094a002c13b00be3fb4002813b025a018402e805b1efa409c82082fd000d001609d813d000a40e2003d1690bae0fb409481c9084900161f6813b01160234030806300b6409c2eb8425231a40f481d84d108a216e481a800707f2001480984a91f8a057c029819322b206f48b844c1878a1aba25ec4bd098214e21fcc00900020fe28d1c321075d468602a81928f7b207c3f446d78dae1ef4289519f82be074a35ac6950d6945662eb83ed0276023402e805b1efa0bf42129041207a13bc822915908f2001c81f901304fe18a4348519d87d6091c02b802ca33712a42895199a32a17823ffc81f0ffd465e6948d270a7146568c987ea8eff16cc02b840882fb1f343bf4005895e0014000817ca32720843925165895e29e2395c161075d1c060298192800f16e42cc8007000245942f080dd0fe6094c36ec6dd0e55033e10a80ce87f316642f0915707f905f628983f90f72208406d870102f946463f7918f900e1ef2879c5b90b7643ca20fc3ed083d46361f68420a317173c2eb8300a3030fb48c05189a2aa34228bcc25500591b9e39085590dce1f6a38bd1790e2d461e3058304a30b0bd41d751598b7645628c1c69504fa17442ea86b4a303175c210517f849209f28bec15f0399446629e9118a2f70ed4113517990661f3a8bbc18b030600b28bac181031200b28b9c29d060945c681b9169204d089e29f8226a2df0614016516d87da10928b5c3ed0bae10928b4c2490bae09f28b3c3b307b91df63be86f5902a1bd28b2c5b922b1457e107915e8ff720543fd516390421dea8b0c0090002167c30183fb0ff620543be47ad90661eb23d9c70d0fa11d0641387408f63448c3e846e18dc21ec23b0c7b30fb21d828afc3b3045145763bf87cd0e510fe6004800107f2144c3bd88210f71456e3aa881d0e1d1abe34a86aea2b30024000859907f617848abc77b10421faa8aac211042a048a8a9c755103a20a28a8c29d0601453e389882ca29b03442fb9142a29720c4411514987620f628a3c38707b10c261b783a506114516125824d075d450e14e82d48dc744e41e941458dc61bf40a247398ede1c36413870c8dff44e41e846e58dca1bfa366c6cd0e720a6a8a0c167047144fe3b78753904e1d4a89ec3ef07e214e289dc3ed0b9e020c2105139a2461dba89bc193044944d618c8356a2670e041015131842206d411c512f8b5e102a896c7232257207c3964127824e006c094512990760f443bbc6e70eed1f7636687dd0aed1d1e40687468e8b20cc3a2512782be00b211dc2110475449624e84caa247209c41251218eda447e4198716a23b20e438fc7d90e3d20c64198830a23720c4419876ca2330ed411447138dca1c4a113c20f030e089a88bc20f044d086e104821aa22b082c118511381720812888c37707ad) (ReplayFast.packedGroup 6 0x9a2921c5990bbd044603382e104d2490c0884817902e406a965c2af06520e42951c47523814a0634986350d21205e40b807524cf107c3c65263886610a485352519ef240648089013249b01a439b52498b56102240bc8171ef2407c80c913580d2207e2de9134902f01d4410881f1ef2407c808902300ce205a922c3c106cd478e36283dea36b039c01651838a8e08ea89bc6c707bd42a629e8224904f043c92182688f1b209c8548433215d1cde8f885cb05c21e3439b8268a26b104c8e287e90bc520ce4018610904f112421890aa903f175c211481d80ce491240bc5bf24911bc621d86f0902b0f148da480d841e44da403c5bf23c51fd62e192668fcf01bc93147e58492460a3f1c43725451f8602e92ac8fb3018493547d787d649423e6c06f25011f2e1f2924c800f08fc0034233841608ca10ec20904390866104821887ef0f8c1fb43ff87c60ffa3e4c373226908be105822e84cb0904132441587ca1052134c24104d1099e12082668ef3110c96547638ef21d8a390c7790e411c563bc87148f1f1f643c747a98fb21f5a3cec7d90f511dae3ec879c8dab1dac36a46db8ed61b6a37dc76b0df51bce3b586f28dd31f3437446d98f9a1b623dfc7cd0f7d1e2e3e6878a8f3720343cd46fd901a1bf23aac81d0ea91d9e41387668723209c1c8479190661e42038c83300e11d6641987588f8f201c40b473d902a1cf214dc81505351cee40f873a8d97207c36545ed8fea17b22bbc7e70aed1f163f285768f871f8c2bb47958fc215da28dc7cb0a351e4e3e3851a8f231f0c28d478f8f92146a3b3c7c50a35119e3ca84668e7b1e44233473b8f1e119a374c79308cd0e463b3839085371cec14d46d58e7a0a6a038c6e900e1003e36a800e8da71b4c00746cb8d96003a36cc6d9001d1b6e36d800ea51f083c94752d98b9e107293fc06924fd49b6037926ca4f310e493c523b87da48ea13ec24904f9488612392208c7f1a5c31f42538b42094a8f8c06f23e146961f791a4a34f0fac8d35149877645220cbc695032d4466107911882d3084c0b442a984960aa2356c6950d591ac634a86b08d671a54359446b87de11aa111c20f0445089610782248457083c115425d848e0972203c3eb080d10361f5840c8beb1a642fa442387da108a192c24d0649129e1f884a6846f084411b423d842208f211ac211046910261f58408880b0fac20248218ba620828dbc3c5236d03fe34a80fea2d302148b4477f87d61dfa96bc06900de3e3a92dc3a5073e0d9a208c5bd07ca496c20852d5835a00b2969c11300594b0e22192c2a5a314fc0c942d78c6a19fa135c5bf04824b0413542d385a60e5c16b52cf88a64632927c443249d4b3605f810ea597010492752c980f24b1e2e7918c8f7b16ec960923c8e5b16f439687bd245147862d592888e6f1dac39b47838a3e13c2396c24107ca1cb43c1826b082a0d1426881d28117090404582e323c1478e12082e323c54b160e98023024902362a4808ca58701048de9157249d49de3328705a4ee1c12960d1df0bc14afe0098124a57b16642de92168f4b209c3d2524f87c6166492752af87ca4aba95dc08522d5489e0b185388987130c91352b989b231521fec3e307f94ade120826aa51709042df928aa56b16f42095267848249fc1769266a56704bc04a5209810209241b19208a56300cc0f48096a55f136420a52578482495a956c5bf24d54aae0648538a55301fc8b652a78b3216e42ef52a582760252951c5972451486637992190bbd4a8690c86f289d705740ef81aa89cf13ac273482187da020c27784228fbf179c3088577100220843ef473380d61cca210c3ed00f21082402c817100e2012005c5c10bce1994408881b10421dac3ef87050aee002c0d547f990421fe237bc81f0ded200e40a8802a53f0aec2cf847925094a763a48312a537008c095431584820c5294cc6110e6e1dac405476590661d941c85297877e1afc1ee526b848249aa931c4d924c54a563b58704a4c70f942e59263069249b2267c67706d51336266851f099d4a1e0379286a52719dc27b440b87d6102a931d26308294a462098787821e1be43c3528f8a7e089218ac269062a1d263a4872ca51b0d34332528b869209aa944c3eb00a21022943c5c724c6026e120809a8ef71dec25788210f72145a942c5e70c05161e2c3858900594a0e16c8124a5030f941a8924d24da498e931878a89cf139c29c527f8b86104a93ec8210ef6473293dc6670b2149e603185c6a4ef1dac40d51f390421f7c2bb480f903e203a04dc5c923e5026604c8001013549d61f1803707f949ce0fa919ea4e31c3438c51e5a3ca1dea937c037239949b612085cb04d547ae12081e1069247ac04c526b85c209a2934c2d90255499e3c5926304d146e602691b88b8f0f942e384d7082949961e5854d04711fce3f98736a4c71f3439a52618b2a178292fc6f30ed61e34209525d8b9a19fc2c58620a4b7178492cd1c50fd1495e1718268a39b0f8c2d184ad07f913e61f68453239913de27b852709f149560429180a4a7127427a52518c6a16bc2c8524f895e0ff2897c3eb225d48f61a8923c8fe71dac3f985dca49b171c26f84148de348a403187f1012e0db63e686f086d70dac1ce836ca49701140a5920ea47b090491e524984820d2c13591df0bc5491e31086b70d61)) (q (ReplayFast.packedGroup 6 0x4eae30386050b214ea6320869ca03f0ee480f5137871644da9d3c6490d394e9607780e9005944e689c869ca7471e3c41653a18dfe1a729cfc65103320daa9cec3d1273744e434f539986ae480e90186a68ebf1b0c3af53958a7a4e529cbc6bd0ebd4e5688c9117009a03ac0bf802ca6d34da434e53938eba1c6a9c8c5af08114e3e29e9116a71b186c1e4830100fa0c129c3c3b5270d4e2e41886a8a71312840b453878a7a4d2a9c2c3870142080a9c1c5f70d3d4e0624e84f2a6ff03c4111537d8d8a4d523afc4970ac91d1e3a3875ea6f720b43d48552a6f30e248f1537787720dfc1ec53758a8e44c29b9d22b05814dc61dc837f07b54d661e39358a6df1a9c88e8232a6db174c20e536b82e2086a9b4d153067d4d9e24e84c6a6cb1dfc26353638f1e20e29b0c3bb07b94d7e32e86a6a6bb1b1c9ab432f86321d92162c32f05894d6e2a18562a6a34d4423e53598236460a9abc53b0ac54d561c383dea6a71b1c2b353518f361c429a7c5d308414d363b5882ca69703c4114532f80a64cba9a4c37f07bd4d1e0cc865106d14d1613682fea2bf14f48af53438a7a08a29a0c083083d4cfe1dc837d07b54cf637e871ca677169c945521b83e6486a99cc05d026a0242893c07b224d4cde0af919ca66b172c1345333a51604ec8f3533182c20c92849c07d21254a6e03d929b03ad4cbe0b1818ca65b00d409d91e7262d4cae04b800501314ca62cd85dea64f01fc96351e580664ac48f2924e8b4712cc2d153258b7e17828dec5bf23794c8e01a85bf00ba1bb437591932256001c3f092db256e0c6417387650e7e0b0a990c033088a42ca983c5b3260d426e2d3909aa63f056407d46398c720c9298ec7af09c14c6e0288406a63313b48b653178b364a2a98ac5b300ae1032989c0c923494c4685a8098a61f025485ac36d21694c362de843b006a4c2e2cd93048be700c48ee42a98be60aa2984c037012d4ace018805d25654c1e02b840aa60b486404a530383da0262980c45125114bfe2dc9216a25f015489752fd8b4a4a2a92bc5c524ad4bee2e287d8a5f3169c1fd52e78b8a00c409792e68b87170c018813d23b94bde03d9094a15f12bc85752f58b8a018409b92e785da476e04a91e904d1024e02e927f23b6024a96fd2bf01754b4e21985dea55f01cc0a580c721294a2e01d82b72385499e0358349256d1fb618987ed0ad1470628e84f4a2d715e48c651358bae4b3a85ac7f10ad142ce25783fca163110c857431580ce0b842df8314a15f169c8e1915d07f942b64ff8987034226ba855c39f05a91b5e7bc84d90dae1e22853c59b2331428e1b881fea143010c2cd85df0fd6464c8e1909d8556492a84dc04307fa12a40c94f738b7e3dca84cc0612561425e895909524da008c96f50958b9601bc895928304d11e362de8433082647143f4878ca1270bf42e8917ea123057c969921aa11f428c9514f759eea47227bcc06d255d04460888f78a03f0df41ec50018aae1d9c3e8478780d249fc17287869faf0a942c84f9da2ae15a27cdc16900593e6626d8664903f1e7c24745e5898a1032088d01f022201a42f28427103d044680c811100ee45aa7cbc3bd07b91df62cf80bf007a0aec072877d07f53e5626381929f2711cc8e04f8f833e30427bad18f0f11279e386821a904f0e5c11447bd80d64a2a3bdc7910e151cde1dd83da8b931dec3bc426b8b9e45b2088c5e5203609ac2138f992122426492690ab08a6429c8578289017202dc39b90010222172485986852169044609c806724d60444413872f0006458c8e690b10f7a1a0c85947bd86a20e0c4f34737814a02e497a8f99212242641448111045a0e0c0e8426b8512179413584270f7a1cdc7c78f9500d616fc2b487e9238a499c20a473780ca1cdc40f908e8e6f3ff484a87cd1eea1cda3dec42708a63e5c7c78f930b321ef47cd86851f393e5e8088ffd212616643de909b1eeb1a1484e426b84d6179239bc067215a1cdc84d4f73a1424ab2135c289084e09ac7ba8f8f1ee63e527bad1351ffa42547b9c5e323e109ae05280b90162109c2298fd71eea3e3c7cb8f930b7e16649618f7302be49cc1a2826b032612a41fc4fd7a0223ff484b8fd721253ff697392ac9faf16fc0338599237a4b0c13587e9068a44ac9568ffd24e63f5a97ac5b722d94bce3f492f1a38a47c2977c4270ad14bb68f891c50fd2490a975c3cb25d3153411d5135a26a423a2f1d1c50bc54b9e89585e2a5cb1fa491452e38bde1f5a970d1630fd646f296fc34503a54b762cb85e0a54700f495145a38b460ff295cc1a30829499e26c8f968f1b1e342ef501d8b32201a369c6d3021d279e4c181a113cd209e1708826822304e40884feb8766445a40bc3bd04691e362c984088bcb49442f292510f1a406a37cc31f02d11b4e37c86d28bcb205c7f59019257240722f1c7e90ad317942b485e2a4c7151c11b512f898a44ba928c079083d42962a6823ca02f37646ed853886130f041844f91874a0dba40bc8172036012c0228f912036312c80b84751e5d3e4603a8f90a147455c92150a1a3be490a7c8c41f24c642ac21f90a4902f205c9338f90a13f490c2cc80410fd6458c1fe4f9180ea107c92882831f22428c85080690b7a104c8e287e90bbe490c2c98409213d494620f9250a4cf01d4933901aa55b019c95652db8b7e) (ReplayFast.packedGroup 6 0xc4c3a587f923264a7c1298c999932015c0258c929933327c0248dd491cb33ac65982bb009639d423c80a913811bbe1d483a107fe0c0418282d90afe00bc37788fd11ca16848e187270e9a0c4c1d483a128460c12377c3a907420ffc18083050afe085410886ef0e9f04b409146ef80a60854109919d05b200bc1088c9919ce1bbc6f282bb06261d2c3a787f906da4a7c0488d4703b2076c0f38d6f1c9238ee1ae92409bcb334c2178de48ddf0854109919d0dde0252673c2d919d639d415d8ec3088e1fb264cc2150426467464c8ce701321bbe37686ef22c61d3418982bb19a632f42cf932119bd339e10a8213233a339c13f8e3b03ce07b46a84e3b8bce333c72482bb08f24582673cd5903ce09fc72c4c9980c6109c6f28ce719323a526f2c4271932335a673c2bb06261d2c3fc929f1cc232662eb923a91cb00bc29b852d0a4a14cc47e8cc51bd204ec47283130e961d3c3fc836d253e375402a8d3719ce4cac048842700c63262673c213042207640f381db1ba2358c3a4c35d03990ffe1ff87491b15326691d901691cb16dc2eb8dd91bc2018c2ca843b26091d263a483ff1b7223f412987270e9a1ff410a8211025633f23a4c7490afe0ffc6dc88fd190a33142d0802f2386464c3f58ce30b72177c2278cde8e9333042bf804b07320ea416a83ff1b72179c47e821504221d242d082530e4e1fec3a6929f0c06383c3fe88e51a191ff6172813106251d2602582150422375423c8b5f05ca02a40908d0087ff36e42bf839907520b540298049042a084c8ce802f19320aec1ff8c9f1a8e04ec3fe8dfb05c6171403083130e9209a23fec2150426467413f8e491cda079c2dc87fd24c24a8499547fd889e39a21ffc2bb041e11e42cf929f15561ff40be83fb07fe05ec64684471aa932662f38049042a084c8ce8cd3190a167c64c8cc919c616e4a104c9985c61714030929904d123f647e942519cd23f615b82bb1bc923ae47582e505c2384a475c5370a5a14942998d0505c6465a459c215042204aa2bfc39907520b542bf8e3b199a22cc6e782bd04260854738847708f238ac71183eb005a09242c0840908ae0a2a459cccd1c760e641d482d50426083c10a8247233a00b471183ed08f2167c01e8e2711d622cc06c885d11fa24c41fd80b70f023264379942c91fb10b471b484f9bf60b84686457f8afe0e641d482d5109e084c10a8e9105720aec6628247233a00b447e8e0f1291509e05b845a91fb0aec1f68cd7042a084c15c8cc5233a334c66483a90742509c17f8cbb05c2180447e542780de172c6918c85006e10bc934c215042204ac8aa82d9025a476a75fd1e901293a461cc83a905aa23c2738c213042a239c475802c9c1f383c23b847319a5383e66d84791cc923c6109821511da23c40164d23829e45522bfc39907520b54109821519ce15fc01682471bca0adc4764caf88a60a2a2bfc39907520b544278e0f19ce085410883eb07da39c4748803d0b9601bc2bf8de5056e169c8e18caf0e4515fe2bf825c995f44ac935826924d2348a472c14f0241213e1098215049200b41f583ed284e339c7388e91007a213c6f28281195e3afc09d844700c616f4453c5992609213e1f58e71007a083c15b88eb114e036c75f884f07da3a441f58e71085a001c4728729016e0db4657942d80c60252a13c3eb07da509c15c85a111d650b46698cd70086338c2de842d285f4664003542d87d600ec23c8e6d05720fb41f58e610b4216f4a15c0072853464c3f585dca84f0fb41f5820f284e0aec47588a708f211dc06d8e651baa39844278281193e39b421d849511c9509e109820f19a6335c662859f04fe0a046678c8519c600dc22380630b7a177c3f587f122c60db41fe8097095207640f3818f1979509615c8cc4a84704b48aa5421842a084c8ce8cd3005e01240298c85197a111c2ef87f106da507c0f3827f199d507e10a821101324ce409681231975507624a9154a8370684117541981c20872a0bc26d07020a32a0ac38d0402014c14754138b5616a426346e38dc61a7aa08c54b0cee072427a540f86a60f4c3b8c75d0ee1503629f80cd018e14e41cd8228a81707040e3802ca81308243b3540785460c12a02c3c30a96072411c5403878606d411a54018a9606dc11b53ff8a9606dc11c53fd8786071411a53fba7de1ecc2ab53f9a7de4fde3d98558a7eb14bc29484f4a7e708cc9f8c7170aad4fbe06c821ca7db09b418153eb81a204040ab44b98936140425c53b181664ec29efc30b27bd4fa6059815aa7cf16c412e53e58cde1a42183c66f0a921ac2181c307073e0c0a9f1c187251d4f869bd91aea7bf0a4c16153dd84da0daa9edc6bd279f186c9e753d9830e13229ebc26d27ab496c18053d38376080a9e8c7770a354f3e1e486b2a79b446c35353cb8d86158a9e4c293061a48b29e3c4a502d14f161dd914687b70e2c1ed53ada75a20a29e1c5450ac50ab6156833aa7830d74040917ca30f04048c3473f8eca1cfc16053bf8ce21ac23adc3910eb60d4a8a9d15306794ef629d935a8f3b05ac111475784da0c021edc3b307b5146619f87510eae1d943ce851909714eee30086a0a773151435c8562a76f19249b453b58b621a3a8b7c0b3071a080c0a9820502be01ec08a916ea7671adc30d84c0a7630e3414753af8c161aa29d6c7a70971))) (q (q (ReplayFast.packedGroup 6 0x218642983a107520bfc1cc885d059e083c43088db1152038447d49459b964ab46f048619b4e364c429813f07420ea417f80ab00b2084c10a8ca910c1240e109821507d6012c016485387420ea417f80ab1b4e01646c98cd7199232ec09c82e107da084c10a89030b0e00b48c680b710a5240e05489d28157369c02c8d930752084c1d082151206331417f80ab199232ec09c82e1120221864e980a9005902ae1d083a9198a0bfc481839910ba0b3c6d380591b26324c4308d4308ea25146a882b7171202ac1ff4d51827e372c96b8d010b9602fc1709290928b084c10a894500592186649813f04260854025802d126602dc4304d439baa34346fd82b705c22d82662c90307320ea442e82cf1b4e01646c98cc11a86331421984291cd9331609f820f198a02c4054899b93f2266c07089be998b084c10a8cc50059350e1098215009600b46498cc5998a02dc8aa4cc591c60adc6c54c93886610c4758493187520e8464949039b4e0fac4818cd3199210a42e592ed19c5240e48183990752217416783eb0032369c02c8d93042a084409188f1126232ce15b8dd4926311d4214893092070ea41f58da71b260e8417f8cb3120633147058dfb0b7a10cc8474cc58b960b846868429211e3472659ccc919760b84481485d9b4e0854109824700b201240168ca91b26330410a8213048e0124016919d1b3a04fc23a842910ba24c605b893099530fb46d14ca59aa207b46a14c9f812a47a492b405980b236c2649c301116503968df80e4991300d40188cc48e4f1344646405981c61c9c3128058990b113c2238e6880b3038c39385ef00b20ea41098399042a1ff42d5919d059e1822393c059042608546548727233a1ff63fe8447089a39923fecca5087e327a393cca900b2364c10a82111c1e32146598c93194a0adc98b813f0e4e1d343fe831319120b640ad81209c1f113c2268e9e995301642138d931952383c227843b19be35546e8c5370a5a149429990171ba23a52707cca91b2632146598c931ba316e42cd9429262d32a602c8213042a46746e88c9f088632a26e8c2150426467407184470c523a026d6ceb7254e39a26cbc05d1a3135568c0828a9a470d741474ce79cc232dc6ea4cbd8b7a477265bc0632619328604a80631b45016602c8dac992f01bc4034749817e04c43c340599b26084c10a80590e92321464f919d192e324a3a4cd9d1b26084c1078215233a1d2466280350ad21fc41b6941f03b2078c0f48cbf197a326e02a92308e93325c09d82150426467485a803104260844995809503b207b40f180611ba2358c3a48dca993346543a54c97a62e464c691405980b2364a646c0630829016685a8c8d19323e7401b859907e61de41fe84a91b2e325c09d932b012a076402c8061041e064469d4059992e04ec04a8063265607641098215049209fc64d8d4b00b2339a64dc20f0321325e1078cbd032207640fa809700be32fa646cc99190a326c64685b70b7216ec2df8cb3196e325c1af917f212609fc16c8c89192604c415b87ec991b00f42cc8213041e178496187eb191a458c8c98d5499331664109820f1942178496187eb0fe2458c8c9836d19323214646803d1aab4cec1fe8c930952014c0ca4ca19942348e3f58568994316fc2de8213042a458c8c987790ad21fc41b68c99190a328464b8c8d26760924649805319cf0fb40164c99806e07b4995941e91fb091c12482888efb16642cd8e2300ae373a3a5c5bb0bc11bd603181ed012d161e10982150b0d15fe2c1860881c7038c6c943ff827e11d44e0423f81b62e22071c0e31b69024602f81db0121038e2bf839907520b54292853307fe038c11f82bb0dea012c02384c90efa02ac47e8c991cd21d2c7328e0f027e27023a5c4551cda1d2c73048fd857611e45cb89c119ce04c409f8cf71a46353a3bec5330a4a012c02384c9047e0aec47e8479172e339c6a8877d258e352a673c4af1b5923f60258d9c8e9716842de84370e951df62158b888e97466412946f581c6323a377cda3085a36c211fc02f190a012c024804719a623f46628cbd19c6001c394817d249e337a071ccc107fe15fc017839907520b5409d877d0e96018c071816d1a3a22cc16c82fd1c16172c13492690e5e10bc8c98e6d04a6015c6f0416d80c6165421d85bd2609038e03183e502760aec01780bf19ce1bbc736805700aa37846aa823f04a61c8c39387290d961bd41b680e302da0242377c13b085e1bba673c595087616f490c92b28e9700bc673813b05763a3472c86ed0e5e1d2c18982d91ce201546a588b31a224ab499c8dff03b6079c2e8917f1ae60d747264e719cc211e422389c1092a2e2272cc5950a6e084c29685250a6608548b1919304a6405c8ce8e6108f2111c1fd4ce78276173c8c6842708a2339ca0e82bb1a1a11e424a89c099cf04ec3778e6d11cb42d4959477d82760aec044857f005e0e641d482d511ca11dc7078ea300ae406c11f93170e461c9c394874d06da0c4c16c88b302aa345402e877d2671239609d82bb01120e641d482d502b627023bec02f041e27044c9884d08ee383c06b80550d9605b46a7474f842a084417e812a8ddf11e43be43ff87520e841ff830505b215fc1cc82d5042a0844377874f005e23946738c850096012466988fd198a167c18991c31bcb464c3a54ce78576) (ReplayFast.packedGroup 6 0x13c73082ab1bb24a9c8ca8006800709dc109820f0422022c12488e5000632f474a85b9193e4a9c2cc87eb0fe2458c1b683fd012a0264254805b00be07646b981cd06ba39340f391b91a95327e6da8213042a39841f58051005a23ec02d930a8f0f083c10a893101ee03f40a685f3859a406a001c2491b6a084c10a8001005e000c01b8035193e23ec3c3893100fa00b41f58ce7059a4f9c2f98e7891f714dc107852d0a4a14cc10a88fb202d327e107821511f637a2498c20f042a23ec68048e584ee36d410782151c261fd601789308f9b05348aa408b84ee36d410782150f9a01842df808b1c4e38fc3fa8d0911ca4774498c0351b9e23ee16680fc91cb0184008802f24d1022e3e68db90b7e018404547cd84ee36d46ff8cb71b961d262d682cd009e09722f9c59725fd09de6da805907fe016c47d827700fa01ec2f987490f9a23946648dff1ace00c42de80950dd647147bc8e0691cb016413b807d0be636d447d87490f9a01ec02d83ff0b7e23940188ccd19ae32fc6548ceb192e47ac2cb8ccf0d0633ba472c5bf00b2016c1ff80950dd644ac96d88e505c6477471348e58b7e0ffc8ee8e948f9b016402d83ff1c6e338c7058ec30062327a3a4c9311c821d2474645f39b6a17bc02c827700f601f447d805b07fe18943e68cbb0be6239416c8e4107fe016402d88fb04ee01f403d85f31982338c6648ca90b7a4b6c31a912b19de1fa496e4cc180b2016c1ff8031012a1bac895805904ee01f402d8db125b6363a65dc05904ee01f400f8021011236d42c885ad05151f366da86250b9a1f347468cd71bfe35cc7428e9b0062113475f923c8f9b32a40188cbb1c82382c6be87cd1d9532ee21d930e9953338c65f8cc919e610ec3e648e584ee36d43128089042232a22f9ce8d19ae3a14018844d261d09de47d82770be63a346888cd711ca1d2621384470efe39822f9c05900b60ffc3a4843b0b7a17cc2de843b1976497c6604c898b320fea3a4c05900b60ffc71b8ce31a3a00c472080950dd644ac3a48d7d0102382c429c5cb0fb11d266da8e371a3a338c02c8e410e923b0c2f783ff00b600c404a86eb238a09dc2d688fb004202240cc87cb010e3b2c2e891ed10a60b64333862090a7390402d8031012a1bac37b92cc84ef23ec02c805b07fe36d46448931012a1bb48c982771d1a389c42980071bb109de1ff8c891b6a23ec4988cbd00b20224145827701020ffc02d8c891b6a23ec49880950dd647143769193003e38dc6f08ce31a3a35f499d93330e921f2c73685a51d863b2c9718ec6926324c47208e8d19ae113474286251ba1390621d84391d61384e4988e271c6e38fc2dc91dc91f70164044808511f60a2a693c4512491321671b84471c4523ee02c807f010a016c6da88fb0c4a34ac6428e3f1c4637d46848e37199a111c9734c85990a384c6938d1d1a0a40746864e1399821bac1b6912b0fe2383c3f092fb1d85383e7058e13254e37ea695c4510efd3216213877f190a334e73684451d6123ee0448059010a0e8403f83a905fe0ffc0aa8e4111f6383c751844b1d6123ee03f8083010a016c47d8ce31afa347470588db19a523ee042807f11f6007c6da85ef0b5a00842e7859100fe020c042805b1c8a341467c8cbb0b7e00c404a86eb06da44ac3f8923d0bbe34b42cb86351a5539160428cc10dd644ac9568d8e99834acc6604e4180b201fc0428083003e36d46fa8d091c6e33346b48e2b0b7e00c422692f5256638fc37686eb06da17bc2e7916322561fc4951923d1c4639143eb92dd1c81358e70182e11a291e262d583eb1bba113c1248537042614b42928533042a01546e3802d202e02042de8d6303c613647bc8789231e466c2064e81837a07fa738c7810de6026272cc1e90de1334e01892b3017e334c3754e5180a247e26f2c42f0825371e1098215049202140164da78b4e010c6bcd1e7238535460f080989a87018404a4cdb887e423a669c2410dee44ac1348265021a15bc0d286ca998b11342df930a916701fc45948a78ffa229c7324cb3a2420f4a654c15b024d324e24a8126926338dc21d8e2692071d0c3b948fb91d6274a430c507034235e242ed3171bca0c4a2e1c4350b851bbe171929d24ad0ffe02c8d93198204c409d8cfd00e6323a071c0430b4e218499d405981c601643148dc6873316ac0258457081102ae3778d9c80b30e6475180590156092448183991cca166466d8d9304260854141828120364a2c8c987eb07fe00b41f68e850dbb10b42de924287ff406c72880470666353a1ccc059015609244818d930752084c1cc820f042a330409f8281059e1b741f6802d008e02a405880ad13360ffc21f885d1a8e264c0b8897e87ff39b46f082b707fd1b7636e8e6d1bc23a3423a803d056e169c8e1842910c345741fd46dd8a6e14b4292853310c223ec951908f0f0216f436e9317202d23ee7308dd50b7a23c6853931690c310cc21f8e6090bb32cc669417d870a06f433b8368815705f4498817d01564552427c453264d02ae0be8d9300b221741cc83a9059e02ac4278853016e4c9a429c5370a5a14942998cd7056e405a427c0a911e105f61cc83a910ba0b3c6d380591b26038c429886111520adc46d93170e5205f447d92a3109d23ee09f85ab0096240c42580b70811236e68e82e11c1522a66e582e11a01)) (q (ReplayFast.packedGroup 6 0x14b62968e6908623992296c42b08523a7a1ffc3a10efa027c05b878087431df41d091f900b10e860528db5075214b41d085330f0a01641ff807900ee01cc03a82ff09e61e1c3e68e371c4e35a4718874f09b227fa3e6c78500b20ffc1d08077075201cc17f878700f214b4299807509e636d410888db0e9e1f3405090ac8f9b359c1708cf88e9f02ac1cc874f08661124744478780f214b4299807509e608444e789d713520284430898084ef169c13b47858efa47e23c0c213042a24cc49b802c8efb0044022805884ef010c13b474f9ac638aa2f9c7eb2326149229bc15123f1149602185a7238509de1fd915d2385081e0f49164811705ec0bb897a800702246da82770006109c8f08c85011610ec22387fd1cc2081c008804f1aa9081e1f68db5041e08546e391f901fa37ec0a682ab059a16fc6868dd50fb200d489680068117000c13b8db5084e4784669402f848e013c01640039b6209dc6da820f042a000c3be8207005e00dc01a808b01fa1e142f942078efa000c13b8db50a4a081c29b87871b6a0fb46e380510c4a399229bc27700061df4292820707da14dc6e38051009a013c71187ed025a04d48aa8d0c8a6f09dc001877d0a4a081c6da8213042a14dc8ce878520363aa47158e030b361e0229bcdfb0e9e01847118d0d026a14dc04a47858b564c0229bce2311d61e12103cdb501a2081c10782150022016c042807f01fa47e43e682cd025a349c6ea80951bf64c8c68645258efa000c13b8db5041e08541f985370a4a004402d807f0f9a18948fc80fd025a0aac16680951b4e373c45487848f9b38ac3f08e028a4b14dc3be8db50a4a1e1e3128e0300c21f342df878724d21f8668a81351d7e1f823e6cdb50c4a38aa292c5370b320fcc3be800307da09dc04485251bea01843e687f5809e0a2a3e6c213041e08548fc802d01fa04b412382ab1b4e373a292c74f11d6149402e87850f1304d404a47858dd60db489587f125b6383a292cd050a4a1e0603088068e9f022408091550a4a04b40a685b91c06018445345378efa000c1f68277010a371c0268781025a364c09a853722aa33da29bc74f025a021409a85250a6e16e43f8909f06da12bc0bb809722aa365a3a7c3ed1b8e013c02680850e9e1e14096820f01f60aac3c4805d026a479471847899a0242bc68c47859a7e04d467b478184ee000c1f68dc7009a16643be8db50fea1e046a792a70c4a35623c0c00307da371c13b804d009e16643fa80850efa022410787810dda458c8c987790f0a1d3c3c3901b000e0aac98f47878c4a36d23c2c3f31b591e061f68dc7009a16643fa8085012a026402e81e91b2e1d3c29bd2a70a4b14dc29685250a66465c3e68ea88efb000c13b877d0f0a0044028804d009e1e1c3c487810e9e1fb42cc85690feb08443f587f122c60db41fe80950132017c0ec81771a6638ec65247ed842237546a3859b1cea16e42ef87f106da0ccc04c80911c92076471d8d6e8f0300440288789009e01341f68db50f0237546a38d0d0b36017404a836d0fe2177c19c85bb0b7239e473e87ed1ce91e060088789009e013424283ed011236d4107878102b203ec15588b30dda0db48c987f1000e4a9c9218d370b76168c3fa48b3812a017467e478184221e048b186f30fd6025404c924300ba017c0ec85bb19f234b41b192408feb37a46f88ded0fdb17bc31a85a923d91e26108812d028204dc8fb8d088f0f1e140088787025a050409b91888f0f09dc3c2804d0efa1e1c04a809900c234ec0f48e068f0f09dc3c2804f009a014400b877d00060db43f887870f120184662478986da1fc4376916307da36d46fd8e0f1a7617bc2e785a32486385c2dd85a91c3618d42c847879baa372c2cc93248f0b000c1f68dc704ee02246da820f042a03f4166828a8efb000c1f682771b6a083c10a802f006a1fd46e3814101fa0aac1668dcb1ffa1fb449882d91165022e6ea85ad059a0972001c277011236d4001808b0efa00bc01b8035006623ec3c38485041e085407e82cd0f0a37523c3cdb5041e08543c380fd059a375469b85ab081a13146ee87891bda25148ef87e28efb083c10a877d193e04b407b4c9f993e1df465e8db5041e085474291f9029a03f468882ab059a01746ec80950e4a001a64fc77d0282327c3768ca0993f05046da8537041e14b42928533042a464c07e82ab059a001c65e90168f0b117c8f0477d8f0a1df2472c141196d1e16027804d00220aac07787852326001c6c5478591ca084c10886ed0f0a025404b813503b2368c2de841509a245540e78cf703b633e2472c2150422018c030805d1bfe344417e81208efb013c0268051041e084407d812d0efa1bb404a809900c6018402f81d91a9637646ff8d73066638ec726477d99ce458c65e8d4b0ef23a22045cdb5041e0854713806301161fd404a86ed06da464c3f888e501fa1df491448e59b6a0aac16680071b9d1fd610782150fe9022e031820f042a04b4045802f01ed022e096820f042a03dc09685bd041e013c4728dce800709dc001812d0116389c71f806323f21df497f48e581f60aac64f408b825a14dc29685250a6604d404588e5232e47e40089154993f001c8e3841291cb16f410788e523f203ec0178051009e0aac6ea859b285d23962de8063242a4a9a045c20f1d2a47e472880fb005e) (q (ReplayFast.packedGroup 6 0x4c8e325863ea643447c4188e9b074a3a2298fc29d229a20d438c8e88a633447c418930da22a4c2e26d86a6a5ff190434652fb8e1a448c97cc21b066e1a7297ac7c90ee20f3a976c3390d394ba63268692a5cf05ec10d52e382f64eda96dc76f07a545363869123043a453434f52d7835a0c9296ac8311cf91c3e387875506754b4e0d4835727264452966c7550e354b168ad833ea58319342c85195a32a087295ec025002e03da6c7c3f107d6131a09bc1371dd9187630e8d8ea5670c14180807d23ed4a8e00d801101f1120e241934d235d4a7e320868ea53b27fc3b6529990461a72948c6510d1d4a2e0d1819f16ad49ee3058101060549be92188229d533aa4354526b84960924180526980e647da927c27106051aae32e86aaa48720c49d7820b223e20c4119834f02021d941488304838b07140df802c869f1a9c1a79114a4570f2c6e342a980220492065c0cb0551488638d842503dd3a6e88f88311d35487e1e293bea3f319043494df19be247e45e4521ba2720f52720ce410e3148663a1882b0d411dae1868293058511fe3b5847ea3f30c3c1868b84a3d720c435351e98756033a8f3c07b0399391641887591c8a1d928f2c293057d0b0e9dd922b0585477e2a581c9047938ee71d93eea32b1c548ca51dd8e16471e88f8dd0a37f1ce41e951bb853a0b428dcc07300ee0bfa8cdc651033208c28ccc52901d6033a74fce9f0d51465e1fa9102a32b20bc3505189847201ec11d5187904620c49af5181a04e3df41769040a2cb01d40e65161874a0b528aec0450175455641a935ea283129c29c512da6be06a474f511d8eb21c2a859c16b040142c614e82ff22a2040430590a5a14a08ca383c7a50e0d42be21385e0a15b0a3c14490a780ee482a852d11d0d51427e33887eca13303cc167508f833e0d5a3ffc7ff0fed407623b869e9ffb0ddc1e94fd7838e08da3f2c54d07961f927b9c67d0d69391672286a49d9706dc0ff4ec78ca2182c355477d81fe184c3be4ec38e32374275fce230f0d0bbe12f810105dd3ade05c84989d6301442644ea99ae620ea751c1bb083213da74fd11d22293a6e353934722293a5638683111d231dbc1ea4e8d8c3603fa744c6a9230e08ca742d14f043939f632886a69cf31a6415083ae9ceb182c31646e58dca051a736c823105e39a64ff8d729ccb06cc96a471d8d6e13020a2c1450e3939860d693889c9b448488a4e49893a48d2722c38f05d20d52720d1230d3d38fe71d821a9c2f047c70b4e3ba29e1a7271bc1270d6e3e326e3c23b018e371a718c54d226138ae0658dc69c4f19c43484e238e720f5270dd121046537d605c819904011f963f2807d25d1368e3f686711b450ea61d28397075237d270bc11d0059384e11c914103a5383e5318c1d03422ca2705c26d06cd0236337808c9c0f453c34f4e03a23e08ca6ffc26f023e0c0a372c6e50ee937ee02884609bdb445c6f682289beb45147eb83ae9be30c3c1888b669bdb013407c4de98452445c026920e9bcb0c446b14de1a3763ccc81c81331ef9377609e8f329bb30f248b94dd587d60fb422c4dd1820e08ca6e7c53f0455372e65991b29b8f08e411d8db580f604926d8c27f05a136b689083ce9b4f01442064da38a9a0f2c3f68239047619bc03d92c49b2f008c0e94d938a9a0f2c35a4d8f8c3e16426c5c30f07a9329629f8ca49afb09b405c828c858718041614d738eee0f4a6b7c69d02d635a632084cc9acf186c3154d63a35e20bc3bb83d49ab31d0c9ef4d55833207fa6a7c2a10be9352e0d491149a8f34dc3154d3f8c8647ca69dc66b0cea1642161c0dd058534de30a86190b211bc621686f0840f11141034d338b7e4982696c20f28191bd621c86f49a4f010c8584d1d8b7a4b4a68cc43f1ee5172622185c89a2b10b495e45e5810a1792688c5b924c134362cb874a9a13018c6f24d05893a4f62048c033012134062279098808301048594cf980ce49aa36ac2430da91b3612186cc8537090c14d473d87ce1cf2233c3e708cd1ba61f386e88e770f9c39d4cf780864be2679c06f266933be222926e8b4701042d14ceb8b9e4c62673c1f52781335e03a921a99a70ed49a547cb80da1f2a667c3bd230533361d982268a5b16bc2964cc980ae4882660d11f10623302662c3bd27fd330635391150ca2066427a4cbf8792187c1389150997b151c2b14cbb87a61ce4a0c4ca98efe47841674ca5a22e08a406391769943062c1154c9f904620bc88f88310eee08cc35482e507a905ce0b9821a991f09b490f4c858a8a0f1435849ffa23e20c488a834d0d4d275e1da9394930309c430c9150928b1f3c2ab49318c3623ee35b80fe91d7338466f853891b70e7c1c982d0916708cc99e81469153068488a48a78aae218638486a68ffb0f049a247ed8a9a0f2c35847e1a35215623ecc1b507860d923e6c07d24151e1e06d821c8f0b0f2430d86ae8f0319b493d477d8796153407f86b10c2e49ea3a7c3cb21491bc601b85990de216f42cc9229006e1fac3f49163238a0ff42808c8c8bcb175c8b6854b04fa08e22c3c0350b361bc229bc06125b514ce8b1909a8a5b01542f2421580ea057c0f981d2805f084c10a802e87ff4b0413441d780f6075a1d0c5990886201a001c003191e0e846da83ff013e109c3be80590b0e14dc8f0918d0a5a3a24742843d1cc1) (ReplayFast.packedGroup 6 0xf2435753ada74e19249d6550f871a1a4a6bec3811af91bd601a86f485ef0e0417b4e618302398265ec53b19793e5e1d88f9699d7020c675525f80de497a396c06f0e59425e03d9096a12301ec8485415815a5052a86d0930515299ea868c270a16299aa86c50f0a1229b2a1ac213286945668ac8556aa1753ac88290bf9e1610fc78c42eda17e0bb485c5509837a4a4aa83c39306d154168d78aa6aa074824347550196424d7c59c54ff8036004407e54fda37e0872a7dc5af081953e68d989eaa9ef041c9f9514fa29e46baa7ac2e5046553ce8d789bca9e31e1c55754e98fa2156238bc7170ab1535e2eb8590a0731c2c386911f0fa208cc09c8558825f04bc81c8ed902763c6a4c3d4e9130d04de09b94d71db205047c142a7854e17d2a77c083046d53b62978521099521864308558831f0c3c1888b688047008c00a80f882c7058c0c754af848e53b20f8c08f03e143f622390fc930f52bc4c354eba9d644042179108a9db092c16854eb8876111c87c54e98a1e14244c654e79416121c50154e580c63452a5cc5f700052ace5598aa7061e2a8a559c311061a2aca901ce8b19c232ac75a94b91d6527064e089ee86b3480c1ac54e395b630d406d89f6987f538c5368505187d538e28584fd14dd53863d8869ca98f27244ed830b13ed3776a638ddca9bf482427854dda9ba269aa66c247299953764c894191361536e06d8a9494730c441878a38a9b3102400b85908aff15e42bf54d7826e04d409c8ef4a9ab2f0455987871399534ea098608a9a3364c1e58821047140ae81d906d205641d47c28d1920ad533e05b8158a99b09241435105a20a443421d8f14a99716ac2024da78b56369aa64c37107a540e609a81311dad3e6e0fc81f71f351c5e38b9114826f3df409b9038a7e34fc488a54bf81ba036454d4b11a97e2c42a63d4c71e7204ec77a54c7827e050476b4ddda072377477654c586e2080a4e0c9d106162702a61c30d178d40b617282e1205953063d4855896232c04588830d135942fe17282e1217d0bb617690e2a97f52fc57e830f134d52fe1858311135152f62ac8717046552ee063804501f152e6018813b02d928e65ae850f147152de6598232a96b12342458bcca967147c0b44fdf9e023c0c0f38fdea963400c78181db1fbd3c068628f0103d23f72a57c50b13f91b9630086e287af1b941eb54ad861e0c4451c4d978036365aa55ca3d235e29a2744c831223e0a741e08e88a95314fc66954a7a5ce49c46a5549f803a00440ca52c18416527a325c64b258152967119418a94708440eb823ca94345d410254478e1a448c10e869f01a2511aa4fd11f0eb21d9411782e706a5527624e8cc0a937452c34f54998632519aa4bc1b904f20daa945c1870455383e9458e0e9a0b14fc6824725812e1c948e154958a7e08a292dc38304da496c3fe41d786c20eba090c12103ad426612a9098a92703cc0c28222a91b5134192436186c25232097cf331dda04bc7be42a980260aa2a48c1f70471523e009801102450dbe2a486b28243008c00e8120839f0934014801f039e0dbaa46c165064b18f419252d386324b4aa45c38d040552262d4864e85ef06bc17b5129a2524d7aa43c3730dfe4e9aa42c1a92669520e0dd948180e6080aa3fc04503f54e560cf9394a63f0ec41dd931ea8fb4e9c63a4ca18a7e0ed40798ca0a8f7041c4594af582e22bd2990c3c126414b1618c92c4a1770bb485d547980a60b3aa3bc4db222951ce3209472a8c70c7ca315475836a07faa39c6510d1151c63208688a8df19a433993aaa5474a8c8ae546d85b60d4aa35c2df0ec9472e2e991caa8d312240a444b982ee12e2847c71b0eba423aa33c293072151961d98f96a11f0c641ba908e96a719245a954638706323aa30c375067d466e1e0826d191e466c1b3528ba5162a223b8c31907a61dc41aa545f86e636b2a2ec60b2875516e12b82cea8b30e043ec5015a02a4bb6976821aa8af095c16952f586e64bd2a2ac2570511514e1879046a8a30e3414652c5a58a4b9aa27c025003e0482a26c023003a0492a25c66f24a50d5e1ba8356a8930ec494b54478bee0b4a8add15b26d51c3e0b8870f26d519f633e9252a88b01340c65443a5f60f4aa20c373182550fe1908366a16309b41e090b0a87b0c6419e543b84da0f048a8520588aa02ea355c6ab0cba068c902540f8632503a16bc69105ae1a4aa1cc4c9099619342045437a81a1aa2a07c373281d50d634b8323075d50ce011801501ed50c688f88311d1150b6324817726d150961dd83b123f94eee10d869d02d64eea57ac17715e9508e973914f274d50862a59252a83f0de48df936aa83b0954056828ea81b20d441d8d73a5f635ca9f3c2570c9d0bc61c7831705e14b160bd92c4a7bf011407b5147877a451a9ecc1a326694f5618f836886a30d4435353c187060d9a9a3c2b50ec9477e144934705193dce1e28f72865b0f0c8ef42bf865a0afa9dfc3c104da0dec9df871f10721a9c35486510c164f529dfc37b04664454080819927274e4c3fe53bb8c8244929cac759223e0d4c117825f02020bfa9c9c3a5191d478e1bd91e2a13f1adc84f534d86e6308217bc31f191d032e17b80caa6970c041cb83d8a68f01249f342f186ce097c1785345871e0c9c15f53358cba48149af46db82de05e436d532b8642))))) (q (q (q (ReplayFast.packedGroup 6 0x11247318e8707324a2416a825c821b10dc6d740bd817a043410a8e8e821b02f47a5912b0502383471c91c50d2a01bc679926d23de495c16c8345021a134492e8ec4842b02f47a5912b050a39541408e0d1c7208546bf86970d2a0fe468f82e100ce33e4132809b0b6e0d142098ecc87f30a0414280bd1c720fb47a5912b1caa383410a8d7f00921a641d58535075a14ac1d18523048e0fe41808ec51ad61714171826709f20d2c8e58ecc89f316b431643f9825238a210ac6990d2a01ac933834924ae16dc1328f251d8902f67a5912b050a0a0434c83a30d2a0e9c1fc85690fd6458c05e8365042a16fc95684f90d2e14ac34a85311ada33ec6bd80730b46361c37b8d7509e601bc33f92570b9a360a37bc6990a6a0eb42958523048e0fb42e991cb1e5a16b42d88d711b0236141fb8d7708aa48ea2d1cd7b0a5614c4328834b250e13d41338d7505c609ac6c144f980d6499c91e826924ae396c72f82d91e6908561408d90817b0a042b487eb22c602f42db85bf0b463c8205ec281050a3d2c1fc912b0d2e1a545da80bd256e0d1408682150ba6104e277867e842b47148959257256e0d1413482d90d2e1a5410a867f0b9a47c474b42158d321a5426884151c7904361428d991e9644ac04d8dc2817b2ed41408f4b238a02f42098e00817b0a041428df9176a3d2c1fc85690fde463c3f591630dee01241d183a7048e38941b385a30af202f469e810d1bfa114c27c84a92682134470481eb0a2504369618e08817b173c70a83ed00ea08540f9917d2816105c11680bd017604b40898d0705ca04322d1c28107da012434c86970a4614c41238f2d0b2237f42d88e190b4634f40f9815f1f2938961f686990a6a0eb42958523048e174c41091cb1e5a382422a85ad0b6237f47028e1107ee38625dacbb50252389271ecf351d2d38961408e24976b0a045da8e259b4a01bc6c84bb585020a145da8e251b2138a614283ed0d321a5c12385cf276a1642712cd990696370a6b5c075029e115409380bb27fe4d025dac3a707460a0414283671e960fe4895869907561a546b582ff176a389495682e31bee34a2712c6990d2a341c1728df71c292ed61338bb51a0e115405b8e050272272a6b5c2811e9644ac6b582671b2135ae14082851e960fe434c869505b235ac70e82e31daa37de2e786209ad70a046c88281050a3d2c1fc82e305b20e9c1d1836700ea203c6b580b9016e0fb434c86970d2a091c0928d9709a2105c33285910c4218cc2d88ed29ad70a0414283a707460d9c60043f9a2560e8c1d38df71c4216fc3de8d6b1c7a0d9c723834b013649b47148e3307f238942298c0087f3012496183f91a8212a40f992129c7b44ac71085690fd6458c3de8d6b238a1a6429a83ad0a56148c1238e3323e238a41f685d31042472c79684550b5a16c47128e2d1c7a0fdc7214f4b8fd23cf62b48db29e6b17343104f2d8d321a5c12383eb0b6616421fbc59d095a11cc1fb4f2585b21882790c5bd0b7e380276bceb507323a8273dce091c664ab468d4ce38b32165c73d4cdf9e7a337c24b80fb19c63b5a78ec06f07fd338e24b80fb0c4a189c24892c919c63c747b780fb1e6a01cc79085951ece3d447b185bd00de0ffc2ef82d90fd61fa40929163238a004c05d8f6d00823de479281f31e593cd60398f211e693d1e02482889e8b16543f94f318572470a790c77f0096102420380bb0b5e14ec14481f92a4a132a78ecce309224b2424b80fb1e6618947908f1d1e6a012c2048f310b263d947a785bd1e3d3cd679b842d1e693cc62ca92c91e623d2c2df8f1e9e6316f421b8f4d1e3f1fcc9564f1d9e3a10dc78f4f21892e03ec2488f310b363d147948f3f1e413d1679f8f4e9e6312447988f4f1e423d1c794877f0b323d82798c5951e623d2c78e8f2980ce3ca2798cf1b0b2a01a47988f2985c20ffa671c4912592125c07d8f330c4a189c67182811e523d1479785bd01f6166c2ef87e9238a2e2c15c8f211ea701a495a4f4585023d947a28f3f85722e2a794cf3f086e110c7948f5a9e7f3cdc2168f5d1e53012c20485af05061a4a671c07721260bf4093937525bd337e24b80fb0c4a124490b8cdf1eae3d247ac8ce3089e3d52671c5511a661fbc8c78ce31ea6173c963841d010613447948f5503c61452671d2f31a65337e90b849701f618942488cdf00c6338c79e89fb1e7e3cc42ca83ff061a2e2a79ec49701f63cf2671c43b1e79337e24b80fb0922551479b85cf258e107400d80110a86469466f8ce519c63dac22295491ebd337e223844f0a863d746708cdf2a93101c20484c32a8f16bca905545892e03ec24889fb026a3cdc9938f1aa42f125c07d849124aa3cdc24b862501f63cf421d85bd00c63cfc2ca9216aa870ecc11155418ba20a2a1ffc5bf07fd4b0618c83cf25821db2a9fc557235346a41e943dd87620f72a9ec0b302b154ee2a383bd047154e60cf91b306ea4882392c2b90e4954de03980baa54b00c4952553580be025a8f7c5cb23dd54ce1e58238aa63388c10d552f89fa155aa96d3cd07a954ae29d84c6aa53150c9c055278f661552a92c5270ac5548e0cf93f0aa4314ec892551f87161b143495271843649c488a53d986324f62a8ec5590f9e1f443ed883122461ddca8dc6a72a331a741e995178ca2545632083710d1d544e8d4855aaa23) (ReplayFast.packedGroup 6 0x381c10d4479a29e5062013c243048a0e4200cc4b312ce24dc00c83ed07d6124c22c4019926e34f44b98d51042e006401380f708f2210468d8866908341b42af907a88f3006410b802701ee25cc6a889511a3635c44a48973126e036c23c869f105a1c4c0b98d6d1081254600c8217004e24dc07b8d3d1aa2219e4a8886701b6124479c4d7187de0fc44758f690aba3db26b7c3c7047134fe3208e3e9a7b12cc69e8966896712cc4b98d3f0fa21c34891821d08f21a7a69fcd510ab112ce6a8855912e60fac3e884b31a7e25424b9cd511a160fac4b98d3f0fa215644b34d6b81b64d424b9d4231ad63544685893712e625442ac87d1092a1c343c388669adb0fb41f580b908b9356e1f683eb284d342e6ad8d0b07d615742af8d9f1b3a44f26b5cd511ab70fac82a4d51926e35262428dd49a871c34891901d043934fe38691231ade086a259c70d2246086c259869c9a7b0fac1f8853b1a7a1324320816b1c7d34f61f583f12a5534a6742869e9a3712b42578e3e9a170fac82f4d07808a37ea392c5a10e49340687284df200533ee2dd92c299f344ac8e292b9256d33be03180351af1338e1d9936081c711d407143f98b3e0fe2653cca720ea41b4219906299c333847f984db20d1338626c84d71ff133462d08f30994f329c837843720c1329e224843120c9324602183fc991317543474bb59ef235b2419cc5518b230048968b3c902716fc0a08bb487ef0fdc8b187eb24c11fce17185368def04ec03091da89f3495427c46efa5c247321fcc03d07f11b5e0f286d68b63475c653843b1d0d104e09c89d2869719942f38833102502f603386ee813702f404d842724aa322204dcc890fe60d2c05e82470e6616c412b8259013636cc0968037082604ec09a8dbf0ad21fac8b18cef19c2483c68d44139c8615a4719927d0fd5026e12380bd0e6609642d887f301360d2c13f85230a62104c71c8e2119a2131c6484413848e02f4399825904ae16c43f9809b069609fc2098db319a235b402f86f70ad133462b487f106da35446b044138a4614c42638c91006e39547648eb3082639c48e64c91806e324472e8e531f3a4732648d3110827076490984128fe7367c04dc09b017a091c3f94c89813636923f9c5b31b4a1cce34c869707da535a04dc09b192236cc21d8569087616f403192148def00dc3f8836d012a04b409d813519a2483c68545ed8d2e1a542ea83630cfd11960299212817b364405e834b8136324205ec34b22561fa439791631b6602f423f84650d2e16c432784a90d0e3a0c2cc844724e911fe2b484270efd11962df8ce30bb90d2e0308db308ca113c223843b1c66495c1a544659b6602f437b84650d0e3a0c01b873288cb36cc37b87f308fe11946df447f80c202f46d986f71b2a1fc41b692a50fd2471492b92ad0b7e4adc1a2853705b239dc6878cd5018e11fc91e8d7100f617b473191ef212a13440969273012a00cc6a445ed8d321a546fb447f9cee1a6434a8f351cfd11966d986f70fe61fac8b18ce30b7e09041f192751a7e36cc37b8d950fe61fc41b680371a8605043f5916300c23224952853705b6495c2fc846508fe17b23f9cce326491cce2cc86970b62193c25483fd22ae4c9237bcd9500c236cc92b86f70e663aac0a087f2976b177c9508d428fe7018492b92ad1a5216cc1f585bf256e1a6429a83ad0a56148c1238bb51daa472c74b90b5254a026467687491d9e34cc3f491c523de068c6c1807b0fe52ed60309257255a34a47968651247a17646c1807f0fe633b485a92a48fe701843a480c71d9e4674699815f0fe2356c1b6803301291cce6d985691b6602f42df8061256e4ab437b8f2d0b9a1fcc29b82d9216a2ed491e83450fd247148f7873309a236cc05e8d7b1cf6026c29583a300f64a6c9398cf9025a371c6ee4cf9812a00cc6a94bb580c24a941a28d2f1d5e33d40a08095013200cc0ec8d5f0e92421469987e9238a47bc26881a31b0e01ec8cf47f39e5a17342e792ad1a263a74743923d028235d485a807b00c24a9404a8cd90066031c99b8d4c8def018492b8db3255a3cb429b82d90b7e3cf43f487f106da4a9437b85cf0b9a1fcc6898e9d19b248f40a680c71b6a35d23f9cf2d1b6616fc956806124ae3cf43f487f106da4a9437b85cd0b9e471495b8345017a026c3128733255a3af49018d1b247a053406392f71af51cce8f784d10b7e3de468092791b0e357c697807b24e51bde8e285b31a5233b4980814d018e3ae474b90951ef201ec6c145a38b9e3a3a27cc69907560e8c34a85cf264e0bfc310441383da079c6a943f988f20fea1a5ce8b1cd63ae42e78f2c84cf111c984410d8b2a177205ec28d013702f42138db301364d3c086426584ca39ac21f8ea084bb394c21b8e4e813709746d980bd050a0a041338f21084e085404d8e8b260e393c7008d751d3a136c3998d4d098a1a3a133c25d017a109c295853109ea4942132c4430892399a12ec265017a109c12e882107da36cc14282810d321a5c123868f0b6216442db85cf04ce110c6cf42679c1238cc7298ebd1d7239ac1a582e30b321fcc1334265817a109c02485b30811097605e810d1b65026e21b84331c12394c75e8ed700de3d1404d410d842a04347964215842a10b421b8e6a842b3a2c2218e62821b109c02483ab073615e40868e8b0886)) (q (ReplayFast.packedGroup 6 0x1dc039809f19fe170c09c89fa8b873a94702859b1e51104e13285a107ee0eac1d185c300ee01e403986ef05fe027c47282e116c2104c47348e59a3e345c2198d128ddf383470084331c09170e65385b1a58e18b22cfc52b0746052c2cf43a787ee026c80d8de3074e11246ef43a78a6214d404d852b0a46378c1d390171bce16541418dcd1e52340c993862c874f026c80d84331bce165468e87e9238a3d4c6818073074e16dc0a580c7050642546e643a780e6026c6f3901b11c60e9c6638477171116861328dc901361bbc47285c30b42406c6f18de7192a376c22685951a3a18b43f4828b238a3d4c4af8d028b4316842d885690fd61fa48c991c5000e000401a92b5194525662de93288b433a947608cad1d1e05042d0843519dd170e47283f723c2188c4ac8ea5195a339474785c31d8925662d88b8a91cb026c4ac91e10c46239480d8c951bb6331c2e18dea91cb0adc6728cdd190e239466c49598136239c4ac8141187e379c7608cb71d2530fe4ac85b700a2026c15c8de31bb6018c3c6495f8d321a542e882fd0c41256604d8c95057232c2473ce2d1d4d1bbe92a85a28b6f026c2db89591bcd16de15c82b719d10fde04d83ab07360b3c8f08ce284cb36cc1fb8dc901361a642db901b1cce010c3118eab0b72239c13286090b523ab43778ea091cf026c80d8e6700860aac00391930fd6099495345b787ee37246cf86230b6d0e9e00c8045074e14c40a580c71f3602ea2dbcdbb0b6a16e421f85990d324ca43f591930a4a0aac30485a9129236fa2dac09b1b19168e04d828a8b3f02eca48921087ef372404d83f70b3e1a1c2da459f9cde099400c8e6f0136375c73982b90b42399c1d5839b05a21a6434b8b8911c611dc31685912a8233548f6924b1bfa3ca468743f79b92026c4af859f187e16d42db85a307ee406c716804328550fde2d1809b087e25dc6f783f71bbd168e00c809b07560e6c16886990d2e378c75282b908e62e2447384290c5a168c2c845b78032026c1d5839b05a21a6434b85b70b22342c6f18ea5057211cc4734d0b849216fc1328e0508e624b261fc6871b9125de2cf8043057250ba4afcea71d8210fc34380191d82026c34c86970b6a3b444af85b70b7e16441248e1092bf026c6f380430dde3ad24acc2bb198d25268b186491921104626b8410927b49643f1492382a2457248bc13110b9242e04d828891ef087438690391d2122fe1bc895e915f362c8908dd0913b006416a82d1018e45e242ec2b710b9221600c80ed23691576073818c80b330fc2ae402f803200bc02c4873802a48fa2aecc41188a140453844df86e24c821f6c4df20c50fae1c2932081570c441ea40199ada0062010c11b2805006605580191a16248c1f688af00420fac45f43ed90e6363c491855d004225dc49e83eb87da0fac22c84852a3921ce3208d0b10e6221434e882d0f5235242ac48738d3a20bc3bb8ecd124515764918ed70aba0084439889d235625241878311121623dca1d891712b23ff424595129daf155c45387d10fb6194489187770d3a54541e94ed581b63c8a4bbc89d0a1625da769c9e70fa13b3e08d83c722e537e688f8831222a37e43534ecd86f20f4a764d3f323560b948ac4eb98a960fba2aecd0b0ab924de2a286ac8abb157449b4923a6f2248a743c1011d0d3ace7d490bb21e93abe1dd91509d2f0ec49e24e87a05a4602742c0f1059d3a0e24a862e927b342c49e4e7f8d8a1a4273bc3b3203d398e36294649c7b1b7c34f4e2d8136406c15c8e2c99c70eac71e4967893605dc9d64949929202ae0558966927b24f4285888492d71b146714949929225aa6eac0b328a125266ea8949090e24da6eace631ba939c60c9822a9cc712144b5c0210c1645c44b54e5b8c4e159a13bc2b904ed395608090a487df046c1f74e47a9364eba721d49b0d5138f604d82d09c730aec10e4e3381360eac1cd82d09b1f14fc6c743d987660f62712c11b25d5257e65988a8919f0e0c9ee4891aa4e4b9a015c3bf0055073635d935480571aec1ed40219ada008435b81cc80431adc015802112be487c0e988912a66233a4afc54d119e22464af88911c4a14149f84e298a0a06849f84e2592be06844484e1587923852710c495016a056270cc3cb060d0fc60bb9538839b0c1c1e583ed005600841f886b7236e152433781cd09f5385630d83049c0f0f2c9ff4dfb816a081239cc739043537e60cc865109ed35b66858d6d126d12be83d905f095e3f526fbc7d11b6b448c9d34d9d891615626c1c64f0d2535e66708ff49a03340486b4d778a8613ca405c3bb23a91bee405810f8df6043a685cd0b1af210dc6bb83eb20b135fe1c680ba9af30fac6bb83ed20a535de685842b08860fb48324d718a8e356e29e85629aa30ae42924d3d878e4ffa68dc51d222d342e83a83eb1a1610b482b4d0b87da418a4b9d4eb10cf10e44334951885610dc7864867888a414a420d05720c610bc77b455d892a356a1f7c3c7047502ae055922f126d02ae1f683eb1082157405583ee8abb0fb46d2842d1b650fbe43383ef07da329a1f7c3ef07e215742af853890cf21041f6906b085641ea420cd0b07da0fac420401990ce0fac1f690530032416421b905690cf0064433842b085a41d2433c01907da419422190629083414c2199058896710f42158f0e8927) (q (ReplayFast.packedGroup 6 0x4d0c6529116996b08ec8c486f4996312940e084f4995b19ec33c84d8995706848014ca78a0a155a652d53b12be333a651d39b07a9327606c8e950439326e36f93a6992b151436083bf0d611bee37d86108e731ce41e94c918e1a448c9dd49e782d6279a646c4cb1936131a644d11f2229321e2a486ac990b151c8c18019047130fe9109114976b02cc1024b938a7a4f0a051c0af014600b24ebc03d07f9257e063804d0031242e222930291d708ec473c393045123963388c8491bb019c92b47898bde182202ec05d0f1104860ed812090cf01fc20f46378c6e12f432745e98bd2031409c846d091e1cec3cf48258d8618ba3ebc14d241d006600c91268f970064a6c478d80325282325c0190c95071600c81c48f030064732477d803251ba30ec0190c391d2e00c8e16875300641d4473380321df237ac01919491bc600c87808ddf00644eb469980324eaa2f6c0191a6d171e00c8d468b77006469d45a38032502a2d0c01922e9167e00c91768b2700649d24591803245ba2c1c0192121157600c91f489db00648f644d980321642016c0190059135e8c6858308d510568c6841f0b0613b420494cb002611ac25e44118a9219bc35643a780f24b3a132c1412621097643389511de5094e24d93ac842b012c20340698b8e49540344121806a54d2034c0190b42097410a85c7049236cc090809b0d3214d434b852b0a4614c412990170b7a099420885d50b221f5c2c983a7245201543f491c51ef2323420a8d65192a016c034920906c6057c0f98d031c2e45f2208c5310a6a026c2958523202e09946e986970d1e16bc897864f1a7212a40f58f750a25099604d84d109ae13646f985ed1ac9094e00c8db30b3604842e382150d2e1a64124825d04a616bc2c8912f0baa168413284110f1a393a132c2651cbd094e00c81210b8e097412486990d2e094c2d58c890b21094e09082531cae0cd47684253824236cc2cd85c70b42097410a859f074e16f491480550fd61fa43f89193238a0db41298f791b32006412483350dea33c46c28cb50102057c0f9802d0aba02ea2d0c25d0242026c6ef8e530666354c89785a084bb08542e38db30242097473592550136377c2cd86971d1648a42d087eb22c6464c6488cf70a4a12a432785a90c023ad212ec2151b6604846e485a30b6a367c12e8e4f0b7a166c3789229258632743f587e91a8a14cc8e28bb484bb166c19a825d0dde1bc474c85bb0b361a5c8b19193192233dc29284a90c9e16a43008e928ddf166c34b8ca3196a48a43f591632326324467b85250952193c2d486011961097612e8da48b771fac3a586811d39097619983350b361a5c2de92290fd61fa48b191c519223de425485bb1aba1a0432785a904b916ee6b0853382be07cc02385328b4749542e3425d9aae35046af85bb12ed08560908db30b8e0854320809b04ba16846ef425d842a190404d843724aa168c6ed421584920854729825d1cba110c39985af1c95085637784370136495410a8e991bb644bc3c6c3331a991bbe75d86ef24aa0852377c09b1bbe44bc1998d528b8f048448545c38eee16de1b983d28b47168421b859e8b43394c19a8eba8827104c6cc459f9d320cd472744f986ee372a209c3351b7d0e9e04d83a71ba637bc19b8d38874f474c19a83391a89099604d8df30666357a090cdb30dde026c0908089051504863778d9504ca37241d3812087ef02ec023822a874f026c34386850b42168c1fb83a719ea38742098df2874f13e42d083ab07460c0404d85bb0bba1fac1d391930f1a37321d3c5bb07560e6c04d82cf00f2168427c87eb0fd2464c895923d0c5216dc1d3859f262e470c676800124ad167e120809b1bd637bc17185e70c6623748f943f780f20e3449143a7813636046f381f7262e248c67441219b2a1bbc1328dc902420e9c34385a10b860854790809b00960fdc6ed8e010bba1fac3f4919322564c5c9568cd91a26054490743f7842a012c790809b0a6a14ac2918531086e377c70485dd0fd61fa48c9912b262e33cc73d88eb05b201cc2cf43a787ee0852090cd950dde09946e48f21013614ac1d185310d0e1a142d084f1074e1fac3f49193225647142e38cb91c3a37cc75e8e9d255a33cc93693171ef234bc16c834519ea361c0a78dc70241171e2d185310a5613c404d83a70fd61fa48c9912b0b8e376c7009317255a48f466c8d131aea0544022807303ee02ea2e3d1c522561f2c2e38e091cf635ec0a781f7212d171e04d84d70b8e47bc02d838d1b9a248c3c6d31719951bbe6e4809b0d0a0a0c92a86ef192a32e4651859b0b76170c9148cab0fd2135c8e291c88ddf49543778dc90d0a026c6c68dc31b4a36bc2cd927924b21d2a2e1c5c319451bbe227843b1d15170e21b8caa8b6320941e845a18136166c2cb8dee874f4c942f085bb1c3909966ca82650b42012c92483a688274c5c2df9428874f09942d084130dde16c414183a68b63012c29583a3292202ec11d83f7029616dc5c543a7882609942d083a707ee0eac1d186950b620b6418082ff0c16040499385c305723b047498e110b363c722e1cb93214a2c0a2d8c2650b420e9c377841300960fdc47388e50b8616c43c682e1249a2d7415c8e928f1b383470080690f19239e2cf85b7171236dc6d484771985239679f8d248ddf104c13285a1074e) (ReplayFast.packedGroup 6 0x40c4a3288c306a244522c4c2490b1e0ef4a2785890c463a1c4254589a0620b847c6424d8496093434a83bf075d0b6e125824707620b3c06894af0bee34a434f8823223e0ec49be86c510ea4dc47cb88ab2366227a00bc1cf10b2091c44994af05a60ed448f80d1116e005ca7e820901a20924123821d0e161c54417869d06560cd43b282db2021005e2c488b7048e005a449c91f0bee35ea00bc9071aa6005c47c458f8bee000c8a282491b22372417186230b1d073e449891f10b2092475781cf11a238ca449c85911c6224c1c988989127228c10b889305b209241258301048e4af416986230c4a42048128f4320e604fc42e48d18c463722451c8b7076a2266a5785f70dc5224e125824710fa22dc12388e31a8121f61da8e8481eb03d41e94859a6f2216243cc23305ca1aa242cc01f11bd039601d80e523852156743918110973e241718f7a908f517c6a5484386e60c6419f47d9a35a0f540998e1a86cf0c4406c8f32839f0eec4234111861e04420a2c625060504466e88107028900a632386450aed005e45b8017005204440ec837902e206341c18fc68223210c3ec88b7048e04440e783671aae1dbc4964367893a005c0148371070a0f4c6b6818d10f222643b68641224a147466041cf9a060f140cc81bd19ee21e41b88cb28223210c124824d022219c41e281cf070a0d9a088c843116e5034425889911ae0e1408883d307aa4bec38c87d1046615646a3813910a9044646b82470eda1dbc3ba911f0e1a448c3d48cf50466086c9768559033204040b584850221212e45b8843281a0824124824b049a091c35386a90ca224b43b6876f223e1c3489192fb04360874976869d0d3e0cc406888590eca0e1415a836706d63534846839303320b3c174911515f9210e45b88430786212c42c887d0ca2507c44c940d0d4d222638687d1194d21f6124824d29920d9a42cc76f0eea1c3489187a926d608742ac901d1111212e3388d26907b077488a48018a06155a3ecc8b7100200a400b819528461f6441e484384920934a2c483da83e224a3ecd423049209341c6883d25f60dcc38c87d11222133c3ec896d11a2155c28191151bea24e241ec3d3048e355c3b748018b1222dca1189708b4b1904679458f849609346dc8dbb075d16060cc8cb2857715149ed40f58eda447c4188d64804b2004308401f9a92092400b801f0052091c0128581057623f407a818d10b2212c342858f051602ec213883d1fa23f347e08fd31e46169464c92fc907b228c188883d02e2210a42cc029002e06341239025208e3f5468b8f428b1f163c821484b8d0e23f22c7c5810052005c0c68fc5048e0ce4809458d8e1a4daa2c0c249002e007c01482470b1e0aec47e8581208e409c82190130d0a1694822828b207a02ec2138d0d0fd61fa44a4912b206a48f46578fed0e5a40da2c0c8fd06e2160442586e30c0221622c0c31111d90aee15d93790b1a258a15dc2bb10fa16046bdc69f105e1ddc496c3d311c70dc447e45818c02222215dc249048e0de414580b707a61b8c3ba87a90576238c2878556857716041248017048e180415d815102961024496850f20550aee15d8f2f05723cca6bac3192859349e124824d078a4f022c7c8fd0b02163c32784a9002e091c01286871aea03e46934d758492091c1458581002e02dc6ba8151029610248189081208e417c8398d191f1935d62c0858f0c9e12a41238d27a51e13148128f432102411c83d905f056e349a6b6d13907a505ce8df81729acb08cc93d86a89ac306642714d5f87a653f43b6877501a2447c3d482330ab2040469bc48502a933ce0b59520929b142c2ab493390621d9416f86a891e7182c75982e505c63e7a437c11b05fd21a61c488fc908f092c12683b1295e52e41d74841881213222c6c91f0b1335242c68581002e00a42c78247108e14f42c4864f0326445c1da8609108221a4437860110fa05dc479486f911205dc4a64869a0420ce484148419f9e3f443248cf30c0223ca2c4c8470a7a16246a493b90ebe20f4437884106f20f4c45f876d10d2150ca4e48478b1235243af883d283e210a420c75f108e1f2e3618d708b1335240968017003e48bc05d86c30b1a16242c0858f0aca34dc3e5893304bb09744204d5d83324cd26abc70d22464bec80a4d5386e635026a6c249049a49126a4c38d11f92ed61c68bb49a8f02cca66485586e20924126837310aa44540cc836506d60f1432886a710dd351629d93b89a83511c96d41118222080269dc4910c5d34e635c8e189a6f162400f8491231934be32e83569a4b0c649714d1f87061a3a687cd0f274d30fe0d08c3e899f06f42674d17856e228a689c4f109e619440cc93989a1f20bc685c7771d99340e2a4944a99ef0924126867706cd33d688a88d6914721f40b888a2857b079477b42bb857a0aec8094cf38c9225321abc31906ad33c61b992d299df0dcc9624973815a095414346b58c361ad24a8c0dd01b62aba259c9732a1612cc4a88f0699db0c14935874a99d3006c00880f699cb19dc92d4cb399664452671c0db29f9337618594a499b30f1c8c14cd5906a20e441d870d0e3e1ddc10e8233199f04c41ea4ccb8a0612342ad4cc7891646b2661c3c7023608d265cc15f222d187e336861f2a2132161e38c8487a30c2c1e84cb78d722e4a652c3b30a7a)))) (q (q (ReplayFast.packedGroup 6 0xce0199044807f49548174033a0fe015c83485bd0066134483c84370bc64722019c05720d200cc01f902301223e2c83f9079086e024c1428281209e40bc3f385691ff21fa405b82810172425c8174093807e1dfc8114057806600fc81184530efd00ce01f902301223e2c83f8fd31dfa00cc04981e720d204348178efd20fe050409080570b9e421a0a0cefd205e01840a0907e83cf3bf4049902f00c241fc7e980330876079c0a0d07102824c3a0f3d07f0876079c7e9803320fe396483c41e7a0fe02447c5803f20463f4c0198093205e015c84385950c4a421202bc5bf00c2015c17188070dee16547a09085059a1f5a090c4512475024e83f803f2046024c1b687f108fd024e83f803f20463f4c04990711a561dfc834842720f2018c9584093889a050404c81e704fe413a01fc0911f1641fc7e9803f0076166c81780931dfa048484285ab03ee1fac8c99317000e3d0415580510fae1e2483888f9210d07de77e907f056e07dc83442b7807640bc83f824f0bae0adc15c85d700fa092484982fd0bde0a3c1ad916d0c42188c16d41219dfa00ec817907f007e093c668872923260db43f581f720d2175c15b9329024216e47fc90871a46424a15bc427247507de21d8958812700ec817907f0126464c3f581f7056e41a20fbc07d2269024e98b8007213a3d02048d07f0126408c2cd809103ee3bf4229845720d241c442592591a3907de04884270126408c83f8fd3007e01740fb86ed06da42148c987f10b56001c15587890573421c2dc93288123024c811803b205e3f4c01f8091210a33448c987eb20fe05b415bc59b0b7a17720fbd07f0126408c7e9803f19a21ca41b6805d021b113c83c40918126408c01d902f20fe3f4c01f810d05ca421c2e882d90b5647847a08131262e1ca41b684090022012c8bf8efd051e02441ae8ff8821b00ec81789171e8204340b6d25520d104362de859b23c24214a148cd08127040483f8fd30b66024c01c80331e823bf4140902f05c24ab439a912b0f161fa40869069109641c422b92888127024c77e828101263bf4080907f205e0b84956873522561e2c3f4810d20d2212c83884570efd043683f902f0b7e16cc6e08dc3074e01e422985cf210e0c0c142816d0bba04342cb9085082a42220b6d04f205e3f4c7fc836b03ba0d240ff8a4c812741fc7e988f30efe109c04980e5a0d21144132907081271dfc21393390dd6471409a816d0126212c42940e38076411203dc1f31fa500ee01d906900f63bf4071905d20fe0adc7c5884f210e0b8c072812d029621747a040e581c6417403d8efd007641a415b8f8b109e421c072907120fe012c0fb844920f10ade03d8efd007641a4071905d20fe0394838845305c24ab448b81390e623d043a691e106260ae484240e5a0fe16fc2cd80e51e3e3e2a072c07b1dfa00ec83480e320ba012c2298079049e097c0a78d7f0511038e03d8efd01ca3e2c0719071029e0ada071c0e51f1601ec77e803b20d20fcc8439327084e038c83f8f410b7e42821f9c0e51f1601ec77e85c507e6038c7a090a120fd0fce21f907e856f03947c5804300f63bf401d90690e6641fc84382b7000e464c3f592a70743110c83c42b785560adca5d8f4081cb00ec834807b1dfa019c072813920e21ccc843907f074241e2072c0e520e2346483f40e580f63bf40728f4100ce0b8408083f3007641a403c825f08aa1ccc4918151210e0c0c92b89cf0e5e464c29282ab13a203ec1fa89d51a0a4942072c0670b4e01ec77e803b20d20adc99d8131017e1c8c072912b08ea495c83888138e66421a03dd07f00f641742d3803500c216fc2238977100e204c429d085210e172e312907080f700d4030803b20d241fc2cd85bf00f6495c95690871f164c9c2138451102641c203dc0350e5e44ac8c98911262e3344213806f9e824784842403b80de41fc2cd85cb10a63bf401a8813007601ec8384853a0fe172c480907110a64c5c97887228b97172c83f4853a0fe01ec2e5c43720f101ee7a085cb00de242477e8035122244ac42985371f160b640a680c7024a01ec7fc8cf924be025a488c59b0fd2177a484c59b25ca241e89592af255a3e2a480c5cb249a3e2c83f859b1a3a23c43f492af1e8107de03c824f04be114c83f80bb0b36201c14481f700d63fe247cc5b90492050422693050bbe017c3f88ff906da257c04c8fd311e707a483c48dd85020b34822902f249623747c548ed9fa614cc3f548e783d2078c7e9895f1ff12396335832106d1120e300848291c71274a0848df846e08d428e88e691af005400881d2911322249b548d182f6094a461c617098119f62a4867c915713543b3468d8d6e1c741c286710c26185c325868c91471db43b7911f0e1a44540ef821a8b6b1b0c69d4413882616d244fc0612549224e1ba93d88cfb06f433e410d8b720432267c385099d21d62a58cb08d6b0f2435a48598a764d9a232c1f508c9212e2198f5286a30e7c1a847718d722392399c4552591163e8c48e128b130dcc3b8403b80764cca1d4c54d29a10d461d583a8860f1adc39942db8a9232b4358424b8eda3b320e7c3bf0d760c1a00bc859039e092c00b424d91e63ee417090c084970ec4a57824b048e0b3c16d80f1120209341dc858e849b17dc001824d0492162448488f90d3e208c88f88310d8a) (ReplayFast.packedGroup 6 0xc1e00b868c85c7005c4af40a3802e028a16dc01719090ae600b8cb4856f005c652427d802e227213bc0171109006600b801884cf005c3c64265802e192a0e2c0170389092600b8780848f005c3be41f7802e18720fac0170e95079e00b830682db005c37a4165802e1bc20b0c0170d31050600b85ec8277005c2e34121802e16ea086c0170b4503e600b85a081cb005c2cf40e3802e164a05fc0170b21025600b86ee8127005c2c14091802e1362016c017005901ee2fb8e7480db088c11283930a3a08e200fc1df03d23baa00bc06d002e007c47e83b506e22262036c869123d005e9bc88b7123e091c00b83d50ede511c00f4017802e0aac00f406ba36644848884063a5a2088a030d1af0c024dca02fc60b271501769bd93a680af447c4189115273e1a9a022c2572375010e29f859f224900fe31785ef0c6100f6361935a8077047c08e802d038a518a01bcf47051900ce0ae80650d95008e03280bf0da5000683f803320ba0e848228001006600fc2308023205e000477e803320ba00dc01d87f106da01747c5807d0fd6458c8c982491b82370c01e83f91aa23d0481180c7029a47dc0278125078e1d2c8fd80f905ea0ed41d7816502c2010668d8238807b008c81780011dfa00cc82e803700761fc41b6805d1f1601f483f87eb22c61fa48e28249007e166484284950c4a421c2dc8d0920d241e40208fd3007a04ec7a091f712be179201ec03b0fd600cc82e80011dfa00dc3f8836d00ba3e2c8c98023205e092404c890b11ce413c7a0827f2676408a01dc56920fd008e019905d20fe166499280011dfa00cc82e907f20f200ec811824700c21fa43f8912b06da4ab4133889f1f16239c7a04001a0fe00cc82e8023205e41e48de803f000241c422a906920fe008c81785bf208a00cc82e87e900da241c01e8f40800300048429045004640bc01d902320fe16fc019905d19b6015a000d07f004640bc2df9045007e00cc82e85990bbe3ca43f587e91f16458c03983f91e824abc0a580c720d211548388f9300024a0c1ff4023a08a00fc83f803320ba008c2de906908aa41c4021908508e609dc02f4043a0fe008c83c85b9210e00cc82e85ef0ad21fac8b191930502408c0218525239a0aac84485a90c11008e019905d20fe01ac2cc85df00da41c466d8f410fd6458c8c9803f20f201047e98063204602e429282ab008a426c05b802280db00cc82e907f0b321fac8b183fd09521fa48e2803f08aa41e483480411ef23f4c7fc81f30a66057c380902280d700cc82e804300bd00fe01f90450fe20db43f4912b00da41a4019905d00d63bf401b907f00ba3e2c993923b210e175c3f9902e80db00cc82e806b1dfa539483f403f8066417483f859924521784834907f0b7e00fa035d07f00f641a4035902f0066417414082832046413c03686dd066623b2036cff900da41fc0198d1520b901ee035803e80df0c7c9e3406b80de421483f803320ba1664822806b20d2325c84385cb20fe16fc019905d0b3234743f48cdb120e3d02035d04500f601ac7c5407b8066417483f85991a32019c8388807102501ae03c80e3204601bc8429045009241fc2df803320ba16649939087100e4a9c03587eb0fd23fe48b1912b11ba3d0466d907120f2053c020807b017501be0719023048e41fc2df803320ba16642ef87eb0fd2458c89583f91e820a14822904f255a1ef47c58ff912be3f4c3bc907880c700cc82e83fb08e611d484280578e923d02019d07f0122408c0318efd00ae115c8389079084e01bc83485bd0066024c3f491c51ef2212c7fc8f8b01c640bc124895f208a23c47a040938122408c2cd8057084e01bc9149068812300cc0868057084e01bc83485bd20f202447fc893d1ef102460318efd01220a04817409180c63bf402b803302be07cc04890890b2e01d4213806f0e5a41a2048c4c50e0101be0318efd08a6015c83f4063a0fe00cc02b8427012240bc03790690b7a14b4844907900c6408c2c387e303da078c3f4904f1ff24714040835d0e4e49ca031c05720f20244817806f20d216f4213806304fe4c54040904f09521b5c7fc40918122024c07190228127015c2139045113e3d0412380330e9242142ca8057084e41147948f8b12be3fe469987e9238a16fc83c88e71ef20392048c5bf00ae109c048803280df02140374063a08a01bc83480630b7a092402b8427006609fc82780931e8200c409d8091012904362969088812741a42de8057084e024c7fc90790dae12a498a40938066257c7c5813520f241a42de8057084e00cc0f6809901230db429687f125ba4222037d04500ae1144838806f20f2175c2138265049200cc02a81ed03c6413c7fc815f19ce0d74016827d22fe1d2ca03406f80ae114483890790bae109c019806f209e411413281e31ff2339c1ae8ceb04fa424c11d406f80ae11448389079084e07b4132904480bf0a04811405780ae0dc4019912f0d1d015e019912f2112165c82780572046091c98384a9050a09fc83c90451dfa40bc2278061264a201c3f487ef0fe2421c895918f06da4ab444f8f8b1e824c9c4af88e719c2144a02bd04f01c640bc1418efd006a411402b803320f202447fc805f03c64cb4392806e8123057c67381f501020d740e9854b234e12fc92a84f080af015c071902e80af0a0c77e843b02d9)) (q (ReplayFast.packedGroup 6 0x20c489186a70d3a194432084cb031623343a5c49d0a9650841d18d2d021918de3a5839b1d9a24621cdc54b093a14fc1078761224a445c26482250c9a0e4c1cd84030c6e08e4064810c8ec3152c24e818303160e8c696810d005a10642d143a38a96127429f820f046e08ec475810d07464aaa3a5cecd118d1cd61da937e8e6306dc9ff940100da0e741c98117222e52cc13b472f8a7e4492396c31123551ca62458870877f0efc35f91668e4f1adc3f64725a35e0c2c37f44e18a961382391c6170821172e1f183e70b961a7a390c38b1cfd1c0637a86f7816607ea37ac1af037209da378ce610bca1bbe12482348c97179446f45d187c60f9c2e845e5822e17922f6d4030b621796089802c8bbf082c1f383e92001175e1e381f5046917162d883c30a7e08d411d81bf0a5209dc25f84e28b63045c9fe45a786fa0fa41f38dab200113962a684e089c7039494744e187660ef415c44b7877a47f223dc12920d50df64b2834988f625a41a486c30b890d262ef847b096e0d2427084e306fa068444d437d8dde11ec25b834909c2138c0d489150772066410486c306fa4cfc1ca85a706d1138e10485d689c3082437785a719290d261a4922f09fe25043b894a7121912de3778349245e138446484b70a0244dc44144e1869213fc46684b788f625a4377834907ca54ec0cc83e307d2325432884e50f5e1e940bd84b688f70d2432585df0d861bbc1a4922f08f624bc45884ff0a7a0adc27088cb0b62222a23dc5df0dde0d2491783e307d2138c105847b0f2e1e643d687a70bca14f415b8feb119205ac27f84b68bcb1bbc1a4922f07d20f9445688a109fe3584a9d447b8d86179437783e307ce11ec23e860101a2457c4528f971141138e36185e50dde0f8c1f384e30f2e11ec23e85f70c0203448af88a5076242ac1ee45e58dde1b1c2f244e18dde0d241f183e907ca3fac1d9816b267e12dc3d187ad09c61384105865d1189179624285648b4f19442d344e387d20f9c3c843498bca0d24271892b1a8a249a2f2c4e312b625a42a2935c8b4f0fa41f285ec89c71bbc2d386c709c6151c15b93571175138e2ef85a70d8e48bc1f483e50bca232446988a1076633349b8887b118a141c0d18d2f0ec2138a2f2c5e50de233344ad46f18b4e22e22f2c5df0b4e1b1c91783e907ca223c45c893503420ecc28384e326e21ed448787631a5d177e2ef895c8b4f169c377838b0d8e08241f483e70d26190437045a78dde08242ef922f0de225bc49d88950bca169c469953b0332175a2d3c5a711511bc636393570a8e082446685df07d20f9c3b38719111e22a44ae45df8bbe1bbe1a489208bbf0f8c91785df0d8e41ec82f93bd080e4204025844f1dfd1bb63bd821a8dd7253c666888a8baf0fa41f285d687534bac99383a88b4b448c386821b0b4a1a72370c79125311b762a192528daf4c2c2de43498692251a369c0690a711a3620e841f0af2004420445ef881221622f0c08323190d261a4922f0bde4e5c2f045ef996e0d222f2c5e50a1a141c4b745e5912a13fc44b45e38d7a10749b685e28bc324d443185e511710d261a486d28913082c3c787751d990d263468349091245ec46683e907ce082c3c7882d235e23ba244d22f09121d7c2f04489a45e2284456875f04160f9c1f487930f361d9c38c878f0eea0f8c24488448bc30fa41f382090bde17843c7851b105a1c5497c46d38d1a223c466869986f217822e9c5d324751a362a383490c1314ec9e542db876a4464075911701e60b6a1a4c349245e1b0c1f183e52206442c2038405002245aa2e3c64923a10d261a486090b8e13fc286875f0a8e48bc3618d710ac6147c34c85e510d61a3441f469990ee22f4346d401036e187691b84f30ce648ea2e3c75f245e215c361922f1ae2159445684850b8d18261a486090ebe2192304d22f127617943e588ba869325a430e895b06921822244c4890466333c23e43498d1a14f42a886c326b6257427f850106911a3629e922f119213fc361935b11a918263af864b0c1117be2f788c88c9708241f483e70f221c2c973460987d20f9c450884504161e4438586088c3b1b0c83d46098f0e22e22f7c5e5109117b6299931c8bcb12242e345e38c2e24da2f0c20b07d20f9c9e883d28bbf48bc49a45dd83464bd22ebc5330f5e138a2e8d1af0c02172e415879b0901171e1f183e71ad61e1a2e2cb93117116c610583e907ce14043b385b08b7b082c1f483e70a361c8488a45a78e361b842d345b18f5e169a1a4c20b07d20f9c3b38349106a1c64986434984160fa41f38767069216c22ddc4db2a5916ce05a81fc8b6315d42b788350e321dbc3539115251a0f4a2d4c0b50401169e1f483e50342138a2d1c54b2701168612b828e8b3f07d411e459b852616c22ccc29d072a0c7c1689143009e00b22cbc3c104da0c0407a83a506e2466a2c9d11f106221e22c8cd9d0b0f1ecc3c34583a6d644741ab453387ce0fa43b3452587824f5a28ad3a7105a1ea44a644d9876a03c48a144bf84ee209c067447f82fe09da239c547082b071411c43ff836a500c0fd8113022e03e215ac2b505620ff6711821c87f70c3c8d643f9805a06340c980eb29290fce1da8228874f0c649db43a182360c0a1aec6b9126d0d6e32e88a6869314543df8818808718cc7cc4017802e010a01dc0170075) (q (ReplayFast.packedGroup 6 0x1df42428793020204e409b8ca307aa17dc3b6911f106250c46b2839305020b423c9c233223e092a3bec5590ef7342c3ed404398f60b6427c877b0056155c5d083110156328c90d876d0bf6447c41891150d4e1aa42e08611100a010a015c7cf0fb6447c3bb802a8ef746b4a5e917106220404305830304da2dd23bcd37918711cc65a68a0f187222bc5ef472991ee1f64393c131027e52f2382c31129851bc68a687d08d831b045c946ed878e336411c81ad03e911ce29e9343222e01341e18473018e460a375c3c7036a0e14472827b06d21b860b085988cc319b449b463d8e321c6c1c8875d28d9177e84791b28ba31dbc7fe45cb8d7e51922dece3d00f645622d3c29d0792186c3c29151256618f42ea81612285168e0938f8c869f082c88f8831069e1d92299c651253d13861c6868e88f71c2c4118e390d3d0fa600483d50eda20c435486a70b82486c65186450c8e1f7a004c5a7001225a21bec70b0f9e208c10e901d0ab1002600492650d6e0df43f643e5899a10040f34009801223321bec3e508f500261be85df09c200221f3c1991a05002600483e707d208243c7882d0d3e00241be83e707d2082428d8715043a14cc3e8855908ee168c48d800907ce0fa4104851b0e2a086c2de819903be222c1c581fe8b5f16bc20244e182d613822d3c3e907ce0024a0488350d4e1944104878f105a4ea42d386c50d11169e49085a380120fa41f3940904121e3c41685a30e2a1dbc97c83d28b47002410483e907ce146a2bac2650d1515be320950e8ad719cc334809089cb0a8c0e244e1801208241f483e70dd912c60d48cb2891302b417b847d814200b21d4c21f03160e8c171816d00fe168a1a4d39b1d9900261a4800912c90ce694886a68013002445c400d844e0e4c9ff40098b4e0ce400683a9001211f4285850512ea073c4b7447d913622540e784fd112d00261d485750ade11f444d8881112a13f444b866f090221ec00086610e0a0022240c66f0e4d11f6285850512ea249c4b7866f08fa1c9c469447d87d20f9c10587910b7a1db41f1c1e507a50ea61d483b308fa143c28283e312d2073c35d88d51b8a4dc429989130e3246ca23ec3b31136073c35d88971b8a51949b8853310f621fc38c8d4a87c7139424043a987c611f4258889b0752225c2818489110512c61f1850f0a0a12041d4893f09131adc0f3840120bd0ea62a6839b0cde12741d484f0890325041cd897888fb0fa41f3847d11b2226c244892a88fb11f41f483e70962082c3c885330eda1c642408897222a352c26d887f0ce20002258c87b0a0a2352240c5051d9a24a223ecd03033216f446640af8ab200ae1ea81390465003601585a7067200341f184b10c8211f44ba86b720be14b4057447d87c60f9c9f180d109c21a74415879b090211f4300848b0de113861f483e704161b82258c00d096245ec0c393e3099a034466485cb0c0223d435b908a896325d435b950e80570ce425884e10056547c49544e18b4e0ce425484b10ad613842e8463580a248022e8c02b125633141c588d903fe06642de402b80562482270c64107c60fa41f3816b0a5a12ec6cd87910f4512c6258816b07c60fa432493a7239e12ea258c5a70672138425483e907ce4e9c41184b1015e36f43c840af8dd616bc2e8840d080a18d40578051040a088c11286870726147435846eb87c61adc82f45d18b5e193a258c3e907ce12c469a879089c34e9c00683e307d220a441587a70f36138447a83b50ba21de411145d187c60f9c06880f10e5211f2270c509128200346f28871016a1cc2006c3e307d2138400689750a1217444a0400d89c200344a746d78cde0f4c34e86b706e24bfa006c3e307d2142427e800d127e174632493a710521e9c25d816b0ae70e34889400d89c215cc27e85090aea15bc703866f0002198440d929503b20f8c1f483e507ce002446493a710461e446d08d9b08a61cc2004c00d00120fa41f3820b0f2216f43b681ab069a0f4a2b9c56b12ae381c1f483e7039e249c463820b0f221dea2b5c573005625e427e897489c3333448d818707d20f9c270820b0b7a1e440cc876d299207fa270c4a90f2604b49f1917b07c6255c46592eb241e1adc028905e8673169c1f184e112ba141427e877d0dae17444a786eb0f2645ec0c3891b0ad623a46cd8d350622332490d83391b1117464ae86d70efa1e5c8bd8ccd27c603442e888e10ec61bc23cbc95d09fa256a378d17b044e4f8c42686f111811e4e4a788cb10b61e3611393e30de30e541c980ed01ce1bc23bec505111d1b5e1f483e704164d8c36b477982d6192425d4763891654722b9c92909fa249a2b5c3e90ade15ac2b983e70f221d9c3b687cf104620d41ea8d8b1b3a1a7c35483110c221ffc94244e189c20fa41f38779044e39241c9864127fe1d8c34e477989c2256c3bc81b727fe500434c8393078e1df403f8125018e08a43c5c51f246e194435387899b6a20d23c0c3731ad91df61f483e507ce13dc32886a7106a36843b347638ec6208a3bcc7790ef7208c9d3477987d20f9c3b1c79104162332398c3e307d24e9c32488290f4e12ec0b5838d04091a663989401030a05fc2f244e18b4e223c287850b12b6138434c85bd033e24841d99377121d18de1d9937689c318dc27088cc8ec31b149b04637893a14fc31b876d0ede) (ReplayFast.packedGroup 6 0x220445d484b917222f44a58c0717aa29fc1b9878106923aa43238645109522e61ed88b90cf6297a45dc8bb18be22f62458d9d235a1f6c18787771d9a295245dc3db14fa22e61bc88b78a1654fa458c29d059d22b61cf91890ab922962a583c7047608e40e081f490a7220442948a19b3a155c617850b14d1214e4298899891630b2429c559062f1f4489193a7186d05f61da82271026226414e884f10a62ce45aa93a70c9220a43c08755165619dc1e08385292e05f418b8e8090a70ed41138853113f547444ec48b1681226e1878cc69133226459c8b1f16aa0c3c44a489990a622641878763162922668d6921b0916225e3248b42912b192490d485396660f6c597467b86e619246b6467983764e121f0c48707c10d0614e85490792186c35a86790cf6214a046c61b01190c5e18b8340911f06c40164341876a05ac0bf8341005a093c07582ce911706c40bf81fe910b15741d74883805a028c9e94881876a14fc1f983a9222d21fe07580cf0a420fca435c3751ae9218e4279401036e13dc43a923700fe147c01680c707e520fe03f802c9027213ca0081b70a960e347658203290605fc05c802d018e0fcc28f84f3269e13d2373c6e71ba11e660a083008eaf09c41454741803a00440c947039ed2436c0988fb08d2f09b41c0943e8c770594a8842bf8e820a4c15f94668b9b03cc016400f8e06003a253c17703dd059e31d8167094d0f769188fc6829332fc30d83c90d6e359c357866702c100ce4098033141e1a5c1ee91370b9a0aec36181488e0b0f043ab4149871a4a0434981490d2117562ea867e8b9b1c1443543dd8d2e00cc89b83dd0d2e00cc5078c390576173404a8aed0d860e343488651169a31ec66a86a6812b02543bcc26f014251422e6c547078e336411c811d049217261c6941c87bb283c40980330d2e1e64431838d0d861a4c32086912502507441f87790aa207641ee85cd02c21fec24881270f6a18842bd84091c7e3edc7da85c91f5d0f76361862b0bee465406d83dd18611e661c686c30d261a4494087710cda1e640b082650c2618aa431c6c326ea32f43ccc38d0d221a4c94093e721591de656b830f15751a5e019937d10c61a5c4098a0f18f22d343939039043a2bb234bc813141e1a5c63c8a0f18720ed43cc820f10c6169c3bc85590f9e1f443ed883122461ddca8d8c7a8b4f0a7434a83c9075e1adc2d3479990261e64507487b82c218aa431c8130066283c431879910f61a5e34b8c3890f70f1c61c893110f62be4641940d28461aa463f860b22a237fc8b9943b04be047460e80f9281e354c0cc828104fe080243dcaed0ef221de2ac88718fa235cc3ed486b96ca0c3c5c147998f3230e23d9c7b31b3921a63f2945490c7204c5078863062230e2431c03310c62e84432c3c7053a0ed442780410bae07d41249199047501060d6817f0081218e0198813141e1c1461c830f17d62d948bd8bd717ca0f6e6fb8d9c877b0ef436283da909b0ec48a3481390261b0c823483f8f96283c3618127107d204e42683cd1025216e0c481fe909b31e461c884d141d215e2eb852702fe1be2429c1612566450a427c3b5292521366638c608f8b1efc3e2484b8c1e1834363928490931ba43e246d98db21f12422c3b327891ec62ac87b1235d20fe3da8f8c904f5144904869090371904a8f4819869e0a6e14d87948f6b1ed45a648138066201e9be8c38900b47743c34803830a03ccaa147fb8d8618c2019c033150d1f9e651921b07aa17f42fc876d10621a9c35485c10c661f1a15bc10127d900ce01987e7056d1f662f385c10c6617f43e3c61110061e5234bc3111741010e34b91a280670adc3fd80430f8e00ca0b4c16900591f1e15d829d169a1f1c3b68ffd18f642c460847c7a23e1f6463d83c128611f0e33287c70f851fee01982b700860b6ca0f8aec85b714f416d46c78ff61e52019c0430d8e0ada004c0090065008e00480228053002401446db80121b6a007c009001d1b2e00486ca80170024005479580121e523e2c0090f891ffe00491f28aef00242bb47c380121f0a3eec0090fb91b6600486d88d9f002436747f3801248ca363c6c70fcf283c6308de517411b1e3638a0f18c21e1c386876f1b162f7a3f1c37718211b1e36386c3141e049c3f18b1b0f6a3e323f1cd8b0eda447c3f146c798c21b0c50786c71ae22aea363c30f1b161dcc37e8aed223248bc06886c718a911ce1da847287bb2f5c4578b44856f2a1c15b8c3918c2010c57687e70576283c3c380db0e160f7488f8b4d0fb24efc63d47e798c2283c3c380db0e16447c1ee87e3969a1ed411947df87624dda1eec6c90a8e0ef41ee935701f606440b88f228fb346cc60847bd8c921a82363c08f28d10ade15b8c3900862d341d986c726e207447c78ffa8f6b041c5ef414384664cf40a147afa636469c85442b780860adc61c404398f22a1c021877d0ef2283a3d6c7a9129a31ca3cdd45d22e11e661878bde8087010c61c4731862246b2021cc79150e010c73187308f2f122c9f04731941e1cc43bcc48b18c11cc62ac87d10e1a4dac5764149a3be1754136867e80d705241728142808731e49bc8a0f0e62010c5a68779150e186c0358dd9020208cc88f876d1ffa1e4a035cba1062201ac3c9c61b0e3a3042021ca87141e4de43988b4d0ef2010c63d829d141e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1adc33781350d221a241b886411ada27c20afc2d505a6014c2ae4135810a0ed409a853f1942340c0af8187027203ac115415f9a0619bc2a4849d09e2020c29f8ca1076a057c0c183f882bf0ed488b4135810a0ed409a815f0376081a1a0c10717b9057e042866f026a13dc0af807f00f20d042a888bc8683021433783b51d46057c103c1b10206088c0d88e07076a061409c855d10fe0d04093415f8cde152446e84f5094a237a09ac0850cde15241da85510be204d4464849920da057c2578223222e3f24079931b0a3e41542788207010602ec77a44af8a9212bc04192c71ee645f2257c8a109e1057e33785490f1d04d6042866f076a04d40af8223095e18d42adc6b70d1112be33780010ab6122c62f86b7095d156e83690551f9233ec837415f8a9219bc3c7815f23421524337878f02be156a09ac5490cde1e3c00083b50d6e1ad464991b720f6321c35886890d2242047c692410c4a0e7c900904705a2417c09a8465050a33ec772478f914213d22f8c4810109156e230804703250a6e2f880cd08d5071e0e581c30059021604281c7053627dc5058a03090e1e3c65088d9131e143c1bc91a90ab51e3e50b84ab8a12017214dc1c7010a2394409829b1942236476b89fb0a1e262a14dc4d110760a6c1a6d50924aa133a14dc78f09560a6c1a68e6d0bd2156424393a713f917a63e78e690fb512ae2ab953f095617a241dc9870aae229c8ac87cf0fa21f6c2e091230eee0f5441d8e3d0d3a23a42c9953f068a179c2ce863306e21994990881110a21ffa409c8810a96071c04283b5102619dc1969131282207249498875130e147c03f8e3d020617dc46682d300a608aa409c08511ca071c409883b930e54fc1b985e999362792255c9ff0f9d0d364f2850913bd0a6e503850913f1071e1da81c7044e021450981c7010a0aac470842713e217a414d838513661a3c320869d1046327c99089d28537109c4f885e9084e12ac3c788e713c639b41a686550cb61a7434f83d31d5216743b685e7223e0d3c119824305d6030c14d478f936a19ec4d545e98ca219dc255c8a70d4e20e43d4855910761ddc41a91230d3a1a7c1ea83d311d2082c9b785e90f1e12ac1b989e491d34e9c4da48e5810a27c2470c813038f02141da81c70a7e328447089f7131e0de41cd89b9241a445c1fc8cb3083206640cf929313d523860e38ca10a7e02141da88e5241a445c1fc841911c213dc0cc89f111cf23144d948e18ca22382472c39b038d23864f886a710761ddc766898a838f02140e3898b0a162832462d11519661c641b891230bb74a7c34e423d876a083c1d78e79053a18820e3c427010a071c2ab87d1224641d411e89b9131e548c34e89eb0bb619dc000423d9dae23520e3c0851426231445385570ca21f44891823d038e1a7c2fb889e91ab4e9c4f9423d90ea152c1da823d09ee237427a839f0832040c46694790455231604288d5076a229c328887511c2232c1118193118a014c45848e189ee237403f88df82060fca46cc8d91a09237628f91c091b34e4472448d5931e145450b44fb8ad613ea465c0eb1195234e246848b18a1233628f84a51ce1096e12d82d28c9f193c344459f878e167a251c4a309e923163a0944d11892326246848b1895071e0e381c10aba2322465c0f3021923260e083b5021a064c075822b118f1484067488f853a223a45ccd9d117229f2462d2bf032523061c1828686cb0c7c1b2489f81e60954169488f876a4262088cc65091652f42ac811102021f6c5f18777053a0f4c3fe8373182902be411882d105e447c3d48777015d173633b81bd119d05f624594bc827306ec447410381d61732042c103010a30f45458c6509161df2042c10302fa0ed4042889f0a7e4834650911707f2134409c824b1bf2154403f841900f222f624c8136917336744a68c5e8697170434e869f0c660d2a44fc17d0206227c04248a1876a147c25283f3222e03cc0c9489f89a204e43be848b1a1e317a09cc89f14f90216081817d076a04e429f920d1942445c1fc88b91142226488a8199046604048b885590c161f3c41886a714d62f0c328819f09ee2fd4042830891733744450d11f0f9e36746164139820605f445087cf10621aa435385c1223e44543e8912309a204e240cc079240904e69d3869d0d3e29b461789250b3a19142fc819f0f85040e08181390d8f122c6324139876a089c2ac87d122464e9c63b410382fa040c1da82ab1172089c45781d909a22064363813924360fa4324894a8d8f08cc9b787190e3e448c41c869d0d3e4e9c35486330c8e179c942894b0b821b1a40cd1711032156245cc1d909a2227e2458d9d22e22066a5e87cf0fa21f6c08291230eee0f6e41886a7223e445434e869f07a618cc2ce89ff0015040e0be884f076a089c155889f1ba208cc08083db053a21fc0818677070a525c445802c8207227c11981031ba230b42458d9d22e21f3c3e8883122461a9c2e093a70d3a1a7c4928bf70c8e19142fc881887b72f141ed8bc0913f1c6488f91230f9e36749d38c2e90a701140a0484b891629f20bec85302fa212c44f8b5090a705f4598884b90a6212c4409405076a22e414e9099114922e645c88bb982a21ac63b48b994b22a3c532830f290d212e4298881280a0ed445c80f30446014c1da82ab1162212a45cc853114a) (ReplayFast.packedGroup 6 0x46b434e83d305ba0cac3b448fd91fa27ba49bd1af16d5243648686b7236d243604285590f9e447c4868a6a924f4dac54c490d97ea46cc59845bf94d21ec451e40858b7e02143be8a7c810b16fc4868085124e24d63d88b60924f249c2ac87d10fb6448c3bb91af1b16270a496ca430cf70c2c6b140858b7e243404294a9280a249c3be8a550cf62932493c77d07452436240890d14a6507c55b490d8efa2432490c30b07a924365118a8b041245c48d6855905be1f3c3e887db0eca1c343bb821b06520f4a475ca2319ba290a2dfca6b11d630b43d88b7f010a52a42df48fd8f6226f2475ca6b15a615642c6c58d0fa11e7624a86308747152c3ce83a3022e044c0b684e3072603b4474c10d04711e76a02879d06e629823cec72514c22a14521864906320ed4078879d26d111a62348bfc918f038c0ab43a38a7e152c1d180ed11d51d2e61b886b17e916fe61b850b00b913c63248375063205dc28c446990d6310a229c2e906a5019e44280670b7d09a6234845280cf019c1348899091622145ca831107aa1dbc38693ef15c61dd43d4876d10620aa409386b70d8e1a9c328874b117109a6442826905ce2f0a134c8850d6e09a48d6446988d227c2176c97f1ffa26ea173cc2d27922dfa033c2ed00ce121435b888505ce531ca8e89f085db15440338499084e18a431384850d6e221413482ed01f604bc7999041207e40f481d84570b2a344449690350fd612a48b189d684d309a461687b116fd0bb644286b70aa2019c24c86290c4e12148d6893505da218432884f10a961e3c7be44f1893a23342788451082e24e2176c427090a24b48b88fa721be438468887e92256471493f90d722d2115417690b90a6e3c0a033c88500ce231c4f8899f08a62704473c4791385231e07d8de08e0722642458ae3193a2e52033c88500ce1c0c4c589b313e213e422989bb0616272a381c0670e0622642458bd3115e2d02381c067110a239c8d68b11295a0c3c47e4067910a019c2dfc9f108a611a64e9830b1385114e6518401940a18044e143a984760e7c46388ea85cf46b44f840678d6e019c44c86c709162f4c53e8c05061e0ddc65181c380f63aa2033c54b110a1c0c213813700ce02940e1849d05ce1cbc1d4840085cf1a0449082e6880314fc24e820f0e5e005c263893708d2114c200856b09e10b9e34391de84d30c3c188951d16d1070e21381c3221a3ec42b487e922564ab485e91690506429c22c868e838723a4a56830f0622142c5b14067910a3e9486e90db125a12740e191ad0ad21fa48958067216e249c48640678b7e019c13482e7185a48b45bf492d91d20f543ba87a911711c0e442854b026e24b4951893d0e0628e4533493d8e0646b4533493b84ca132a49cc53f098e132413280e5054f11a41534937a3d2130a49acbcb170e4f2461a492f974a3794632492d8a7e247a495ccc908b924a634284f6920f1a1427a402f853a00ba442c9070d8a0212192c3251109249e8b494de90171dfc65482d0870f260414e827f04de22c48dd8103286a0582126c24d1d650c861c3828c805f09e4190802f075d1b8614e83b1240e202c3118db089db0a741378045020650d42764321864209ec37042a185aa18b41508f34924b4834081491f893a247c0e180ba924345a4278491f8096011c26441c380ea01e49c0406f838601ba48dc28b2a8245fa12bc257051524665a8810717c524561328688920f241c0424913840a14b422e445988b2117c02594fa922301f4039828c83ab07547728eef03d63bda487cfdf1e0207b40f58ee68c7318e4192868e8e57084c39548418c9a2102486d169241613da485cce922b91886317803f0c41242652981071465241e1ef8389010924069408d829143127445040cf805a040c06748fd8ab21f3c88f88fc90ff0a7c43f48fda3662ee247ccc2d0f0e2b4a448c50911211a868a986a091ef0c640b8946091eb0e34a2a48f3889e110c78448f184ca156a477cadb29c60872476c78f1f19167e2a581b70b3d23a661b850b14d5239e0938f830f1f1e3c59848e58d121a4432083711ad923864ef848713c1237e94f921a919b1274278808324a522f63b18ae28ab719bc2ad47e18e1a1214a74467d861e2f8a19cc48b15c5044632088310671021608889f1010a04444cf88bd0fc226cca0f898b0cfa284ca0686a90d4e182c32888c50332237464887190ede08cc2db83d505ca278c2cb89d28cfb19f468189e303320dcc65947e1810a04444cf88bd093a08b4a0887e113c60dcc50294fd08ee1b8a45ec0850222267ca118a0c82230444042885195a61644616483ba8462b4a088c0850222122c41d8ae30e522d0241dc48b15c6122c41d849d09021b1ca0f8a7d281a39f491b483ba846317a088c085107604443948b410e4f4fdc3c34111953a22bc55b829d235a52f439381011c2a5474088483b907613444289171235a156418787cf0fa21f6c41891230eee1a9c2db834a90a3214424e9411090230541b98ce318c92146240942318ed20ee04284812a3a2bc23f0c9b32846283424e941113c61f842db4813893a15243378d030d6e321c89d84f08f1f041c5e146b1a846314a31ad30705a518760db854b0c3917c624586e6895f0de4287953e840f2ccc28a8a2e8117022c4d08171131904d61da802d020606141154085810a)) (q (ReplayFast.packedGroup 6 0x17dc30084d91749026e04d802e919f445428ac199119d01be28a894d127a01bc4a385f70c0213645bf494797ea39048d9493d811a30f2037d0b1186e01bc5bf8823235d14563e7911f23662fd43e89123011a14548d78b870d3e24962fb84d88a2b1f3c0378515186d0f8e1e08303280e09e4072406f878214fc88f8831286235941cb82a304f20394037822a83cb239403383e303ca23aa48ec7d10e1a448c9b591af152907960f28557107a1c4455688c58c020d2241ecb7f08f22b4a0f2c08d0f9e1f443ed911f0e1a448c3bb91b3118a445449f83d303ca20f4478d1af154920f61b8883c918b163456948a391ca2cc2388c92511460f4c385841183ca32221f1c06711ca02341f18b31283e2a721f1c3e30e22155c2ac88c5082213e456348c595a60df488f91b317e91c463e787d10fb6447c3bb91b31d9a0a745fe8ac128620e4c8a643e3853a0f0433b88f10aae156448e84110e221db41f188c4924b086c45181eb07a5247661e8ad3121b3a241be48f18f9e1f443ed8e890eee3b34386936b15b523ae54e8479160d20f62ab87cf0fa2447c990870d15e220f410d48e580ce25ac47243d987760f648b383b309b20e1c3118eae91cb019c4729425153a1f0e0e78af107761f0c5568ac724de46ba472c1cf08f2239458384790b1a15646a1871923661f0c5b848e58d8a0ec43ef914d106a1c643e888e50aae143c5a88b3d275e3a0a472d31f23663052388ca9d28622bc2162c601283203843858711232a1d943a182c491a7121c24589be9177122c4c54811890e29da310c4950c411f0e33b87a186fe39fa3bec885138518863ce857f8afe18823aad21304451d2e4dd8479132d1c8e8d789c88e370374a6d46e7a35e2c3236bc6d70dce4f2458346d7a7c2270a363c47914451a5e8d78b712a46290a2edc7490c590ee61dc837f26e20e5474d4067a6f2019a2e8c0db1e8516f64cf94191385036e06d80dd155915764a889a501c227220eec1dd1da512be44c89f088b3234ca7340cf8aba033a20cc3b51249105e1e08696874714044b3439b910a00ca16fc29d0ff9066e1b992c0810b0f1c6764067810a019c0cd8c4b095e29f2134c3792a7d02160cd8085090e019c5e78a77119227ec33d8b8b04d22cf416f8c59193e3b2434f869d0a1610442fb864118a62b7424e80f10a7e4d9416942df90261adc8db8c5305be3002134c4870cf62e2c242848118b216f42858c53093a52a4a088add1802350c2e8406784d2019c0cd8085090a2f4c53e8b41115e281420c8c65193e13e434e86c7180909a60cd808509160e6c442826887370e8c0cd8067010a12141cd841908b210442ed841706870de424283428d9f17dc316441797c619ec1bc8349174a32cc2fb80f1076a0664150862d1c660b5427b83a5073e105c11e45db88b22adc5788c9f09f21a7c56385f70cee18b4462860b03ca3aa222cc5572a4654fc2de87d1182a0dc489186770bb510662a4866f0d6e1ab434491b70e46184c4788459016e1064230931512351b1e32086771a3d0e6e242839b03862d42208cd4311460f4c38c81e522290e8e0cd8067010a122c2428a531466262c33d8a4307362a2c64f869f0d3a17dc320862d0c161aa4754883506e2350c3478a2301e20ed4150439b8cde1adc47242df8a16548a033c2df0736066c5e98a05061e362c90d876d0eea120432088310f52319435388b90ca21274344941100cd0e6e16f819b010a04b4213848509022f4c53e894318ca123c2de87a10a16317c24e9411180a0ddc7fe8d6d1d521b8c3b6859d0c1e183441887ff0caa1a9a174c6c714250b7e042848b03360b7c44289d30cf6270a16fc0850336121416f940507360ba424088bb03870de40e1834885d30e8c52942df890a0ba424082df15e216f42858aeb093a504456383770687070c37142df8902350c41a876f07a60dc416f86a71dae19440f58d3f0d1d0ba62428a53144623ac2408d43151620d43b786a70d520f4c328860b06e221d431680b7051e1d2412a85e502a90b7ea0f8af0833702140cd8251985a121c612419b94d60b7c0cd419d8d6e1b5c208419b96622f0c105891d09a20ba461e874b08a62fd433b871b104620a488f88310eaa445411986a90d4e06740cd81e503be0424175860d0c1e1d9418e866510221ffc367864704a20d0a38dc69d0c82347a229c20b2366067c18c83750e321c6c74f83910eba114a3a5c5572a46229c8ac87d10c1a183c89187c285d31adc33784110e4646dc344861304ca1d2a16fca6b05be50141cd874a85bf0214535889913e230b4240854b090a2f0c5698c3d041211e45bf85bd0a1630dc24e941117ea4dac18c83750e161c543b28e451a2620c44178651083245a4354901d10ea0b7c17480e31e911b66a0c8b7e8daf1c8c30988f0810b021426886d7121a24f43be8a59145a45c4a5e855901bf1f3c3e887db223e448c3bb911500ca0f6a06bc69d0c66087434f80df01ae17e42fe86d8927b2f0c486c93d0efa24324a0c28105a524fe10d81dd07a524f648684d10ab21f3c3e8911f224624fc8b888610c1a183c49e91b30f872474616869f0d3a17f432287c291fb221447e493f8dae30f249ec085166101be0378276921b0214535893914651b5e48685590fb61ddc3e891230dad24e62ac87db0eee1f4489194bd0416) (ReplayFast.packedGroup 6 0x14142aa87d10e1a1e1c5784587802e283c44489a48a2b006428a8e630b0d16f63d88afc8b0f005c0198e290a0a155c3e7883126be161c24585bd0c6e253a2dece63002e00cc28285570f9e20c49af8e290fbe2c922c3c017006614142ab87d12246161c8d789c28b0f00cc2828e290066155c3e7883126be1f7c73189aa8a2b006428a86e70a0a155c3e891230b0e122c6a191af1325161e00c86e70a0a14542de85870f622ab22c3c5050b0e155a2dec5570fa21c349f085bc8a2b0ec425b85148dcf005c0194515802e00cc2828e290aae1f44386851501f6537438d8f3a8a2b005c01983b10a0a155c3e7883126be38a49bb85150b2226aa370ce290dcd1886418834a8b7f09fc8dd405f878608ec11a851d00bd0d2e9af8ac680bf16c42e281bf04ee20340a980470449006602f801726f20d2c61c85050aae1f44891801908d346bc5bf40198a0a155c3e78831076a03c4a548cd30446147400c846902bf4d7c5fa4019878616c411d8239022600640df804702be056c314907a869730e47148b3080bf005c02f862115a6005c1dd86c50696046c2df91e3102e4d841ef8d9711ae0e5c07e82ff0506054a1a5caed0a0a155c3e787d11062448c1a58af08c434de44448c388b7f046c7cb86e12291017e00b805f15a61b14576858d8a0a41ea28ace2926be2a5a1a5d35f1c522a5c8d787df1529017e444801700be30e43628f970c420d2c2ac847b890e31521a5c7d10e1a50645d0405f80be0d2c4448c1f08f62d621a5c889188e1f7c1a5405f9112145402f8b3508f62fe202fc6c50b7e143c2c685590e222cfc1be805f1d051c463628d43106a1c6435491b30c163a0c60145bf8b1a155a28ac58d0ab230e4362837f1a8620d4285ce7d0d2111ee8d9911f06f90d2e23c8bae856b01bc736834f056a1a7a037c76d08f60f52033c77b14e9005e0378a7d00ce023403785150b7e0d2c00b850b06ee301200bc7c300de31942df871106f20f4c3b791230eda20c403386a70d52194430593a9002d1f0e03785bf06961f0a285c3d32a7e1dd428587a91172281a1a5c06f0b7e019c33b834505b213440008c6506f20f4c754876f22460d2a28ac067011a1454033806f0b7e3ae43e1c7c3169213e460647c3868616fa28ac67700de16fc0338eb906862d241bc851519650f8e15183970a7e08ac1f1811901c9062e4f0831116dd005e2a583c70a7e449443a88cd0316005c0fa94068efb548c5f9471180de2b8ca0f85be83bb1c442ab953f03ba4fc22dfd37900de30b2253d36b15890f6e9b58a9a877329044c493f914410bb6277868883930dd4253406f80de0f6c45d87b107b62214521806f8392120403741c9877201bc1ed82ed0b7e072424589e306ee1b920e4c48b039219dca108379116e2832176c77d07b622141dc892f05d91df6a8e83b885db0ee41ed806f00ce22143be85590fa21f6c8918777235e0bb23bec1c9142621842ac86510fb61ddc1e9837127b91b1e1ba81ee87730f6c03783b9095e398c2df848b08f2267a2dfc48b0ef90ee61ed806f07721ec44428e6316fd0ee61ed8885107a0f6c44283b90d8a15643e8912322e2182c34f85f70c5516f69b5899287b701bc2a583ef00cd0ee65d2847915e1037e24a80b702b501be06f806f1465037e033808d01bd0be61888cc681bf01bc1dc82f9110a037c539898f1bca292a06fc88509a222ec2ac9171297a037c2df42f9877201bc545806f05f2290c8d7882314d616f47368a6085f3019c03783db090a0a7436380f109b221f42fb82f910461a7a17cd11f106250c46b282f905020552363c6c706fa288a363c29d223e20c4a188d65222a1a9c17c81990ca2056427b80b724a916f6033932106e229ac3728a4287b71344a5e85590f9e447c88a80650fb61ddc3e8912322e20f6c53543b980de019c1dd83b90d8a4d2444285bd110a019c363872391761ec2363c97f1476367492187ce8b7b263c52583d989161ec21dcc06f1516019c1dd86c522ce0f6436383bb14360df492183b914750f661ec931f1445104630c924e80df01bc046806683cb1f44891872280df01bc20881e50f8615620f2c41103ca01bc44280670fa2448c4b591af0fb61ddc7668b008823079403788850b7a155c2ac848b1386228c25791af0c02208c20886e29147122c03383bb0d8a0ecc9b891af1046447ca7c91af1046490c4f145bd83ca01bc442806705b213443e787d10fb6447c41891230eee46cc4b588a3091623142de86a7069645c2462c677119d228e88f91b30e4653cc1e98371264246bc4dd47c3891626ca2dec7b116f10796037888503ca16f42ac848b132211e44d3474b932203844d345bd83ca01bc442891c83cb01bc44281e50ab2122c473899e83cb019c03788850b7a1f3c3ed87770fa2448c38687c303ca1d2a3e1c72311de3794a78474ba23e46cc44291150f8624fc1e983d506e24c843a5831115491f0e47c88fc8b7b16343e141e5891616f2037c1e500ce01bc4a688a3164a0ddc46289250dc521f614e887c929f1ec457f494d80de079403388a3129a23164628b06929b0f04107894c914701bc451494d876a0a7426c8949808626040b041838316060c4a3c115023200b249ec26d11cb3e443fe477b870609b405b828c80df0794472806700de24f41a1c77b0686156249ec08d0692))) (q (q (ReplayFast.packedGroup 6 0x98624b87fb0c0a181c41286c3270e1af454586050c0e1a542a2858902ca491c0b0839d26462a1432482608d7b0e0c09086908abb1c2c38685931d211076544855d083a29f2351c397054637b220eca6b148610743518d628d6b197401946a38622262a330d48f2a6d10763308a7c87cb0f9420e46619486125c2e791af104620c4354860b1049173e15d8a8a8b3709dc114455d94fa157452945898d7a185c330455d948619ec535450f8cba33c2014c2d906e616dc07a876d04be447c1a785890466030c32d86d5005112c618583730632166a253c3730961109687f910d088a3c5a1f2c86706b90f6e27f919686bb173c92a830284c329ac5118a6119de2a120f8c66f06b907bea0686a928860f5438c94f48127005c049850f06fe006413086d9006614141ed81a306ea157401985050d6a27bc65387d10fa6448c212869d03e207bc3208c2302d60f921edc26917e5098636b83db0126169c1bf40938a1e0dfc00b86d90a9a024c40b926507de0664287837f0d46006400b85cb04c214141348c2c84c3254c6048c3117322f5c1ba86e30f02503c18585ff0bf6191413087f325e9024e1bf850f0032024c65387d10fb61c343bb86c70d9e3ff42534093802e006428786d906fe3024572936b02e21c343b78ffd18621aec97592651faa235c04946d98a1e005c0e8837f00321b8428287370db200bc38847378346068459147118efa2cba370cc09168a067c1ba8cb318621b6635d8ffa8d6b30c41d18c2e8a1f1ad41bf8019002e143c36c85051c5209a459746d99862343c63386710d6e1c7430986171229143e28786d7877e0dfa35ad09f06fd143e1bf909f07b7005c00c83db18c1114e00c8c2c86ff006400b837f08a600bc637445386fe00bc00b80190066254c09683791d9a0d24a9f8ea90eda1dd42f3850f10621ea46b686a70ab2191c32285c10fba207a1bfc01908a630d41bf86c528ca005c00c8c6f1c522d22229c37f0032005c2298ca70f9e20c49af8e290d6a2fcc7318b228d6b18dc616445398620ecc4b586c526ee2f5ca328c0908a62d121bfc37f0032005ca0f802f15c9145655a892115550dfe35a8ca70fa2448c38687cf1062141400c86cf0d8a4dac574935f158a1a741bf86410a2a1a2a367d36b15a11ad600c80171862005c00c8ae526d61b1438687150fa220bc2ab850f189e00cc9c1879c87b7329c3e787d1223e1c3445483da8d2f0de41e745d195e250645d245c58db22b4a0b6c5b10b8a044c0b684e301ca0e540768277038a4e222c6c649097115d60d18582898307447fa44b787060ae6305852480330ae400c80170d6e12dc2c68032896f1adc25b876f0eea448c3d48ca70aae1a7c28785f70f3a315225bc02f07a60dc425b86b70ce2130430986170aea1a2c320869d0f5a20b22ded1af15450d8e2a686b50c36046c1d083630e9d11a62a683cb1c564baa15cc019057211a409685a78d6e24c46d144698b4e0ae42de812d0dce141424584690aa9169e15c812d0b7a1b9c00c812d0a0a122c2aa87d10e1a38a43c38a99041e0ed42d3812d0f1e38da2dec12d002e00cc282848b0e22006435f85d1076616f430d87850e6e130491c86970d9e253a2dec505091604b437086d70b791a5e282848b0aaa1f4489187cf223e506c08088150d2d1b86282848b0aaa1f3c88f8dd11269174609680fb0ba11b3e0d1900e85731b8415c86cf0a0a11a42ab46e1802e1b3c61c41f784b207da367c0190d8f1aec2b3458786fe389a15cc5870032005c38886e1076a30e428285570fa6109436389dd0346548c0e489ad13e60f2c2a682b88d8f205c07885050aae1f4c21283b507461b3c29f822b02d62fd40d186c6902f03c41da92652952235c3aa47e38c363b3a370cc390a0a155c3e8870d0fc61f3c3ac86e103461adc3f6865106ad1f8e9b58ac08d9f38a4599466382020b7a2c3c019002e1b3c388909f0b0e198c71489ac8cc719c435b866319a51c46a2480188d9f006436787df213e1b8628285570fa21c3471489268d9f006400b8587987207961d886bb26e1006600b801903ca161a2ccc11b00bd161e0178c7a8abb14141bb953e89cb1b3c34f44b78fc60f4a1a1c3710a4907961a18018805f1414134401983ca30f40f28019005e3674234c7d10833448c234403b870609b401b803b0ffa13949c940198032079400b8033005e14142ab87d1224653ca18bc9bd28322662017c01903ca00bc25b4207911e00ec16f407da4264f540c9402f802e00cc4f88d9d0f9e20c49af8bf5002e00cc4f88d9d0f9e20c49af8207076a083c1e1807d053a2524017407d9786005c01989f10a0a45646ce87cf10624d7c10387d50dfa122c03e83171b3901f629f83f301a2106403593fd011201f41c1828c840f0ed40198e290a0a2c84103853f07e6445c20c838304e60a3466b836b0a2b1944453402f853a0f0c1da820f22860b4471980eb005e0ebc17f811f0b3112de00b801903ca00cc28285570fa212dc2c88ad2896f1c349b5899883cb006428a855d076612dc00b80330b0e079424585050aaa1f4489186e083cb161c00b80330a0a07942ab4587802e157401987df1cc6074436287df071238a459581a306ea40122aec0170b0e122c388855d102e1ec455748178066329c406c7d10e1a08723e1c6c51e851c462c3848b0736) (ReplayFast.packedGroup 6 0x2b6c9af8ac0832f0c840e687e1032e0c8461b8e251c620d645cf880d99ba317a1accb6317760d645ea47e195d6065ea11832125d6044c9328249014e381c7128196864329dc3f08321101a4df45798c37073a0dcc607439da7fe0e740db94010e7205ac9e38abb03f92bce61b820915e6305c5d384b117c92bce63b8c0f15ab4d7c88d85b6901b1f8457543218fc234f40598cc3023600840cc832102b2054c24280d1101a1562564cbab183631ac1acc37319750c8657b8ac915e60c6432e933506b20dcc12f832115a91f86a1187e09577029c2f247e1a6fa1f82537c4fd19351f863f08a6f280a2bb4a9787db155a1ddc55b892115a529be53787e18166046c55d81590fc24b9a55dcd3d0042046c0598aba8aa30a4c16241979c62154457e819715a52bf657e8aad158e2adc57fc3730e492bf655a8aab14ea2b12572c83126be303a56bc373225129be5568a6f1b6a1dba537cad3156e29bc5634abb95da13f40ac84850aa61f3c418834b15e12a8e27e803294ef06d4451425389fa094a53ac30b290d29be1b983d094cf33249d84a65890e2d0252dc627022928e62468487136128963e787d11062448c9af89fc89bb38f42ff84dc940715cc4df4951972e17c44e249039242240c4a849ff85461ff2121c6b7279d008e394802304860d3a321c0b50d1e190c9d4496f892a25ba38dc71b297e2c12478cc3526be2fca18bc31713dd1e564788ac48e7b02ac94e865a89bb082c2ab87cf223e1f448ac88a70466445401385e70b82194c26e87952002031439e49778c361adc31549758126005c4bb897493fb297c8d78a3a92af005c4ba89571449277e138828c886b10d488449d78baa1a424d0ca3b26be292a4afc95f14e51b6636c8a7c9097212c4c5467f8afa15e433f498789fa29fa484c909131516ee18589210b7639324bcc4fd150925de52f912d15050bce18682f2850f029c143497581262a024b9c9c9298e358a4b8cec923560c2c5ce496f816a117c3488129040125b6457898a92d3155c3ed877712423b245d247139aaa4452321c823105a447c38991150e22086a2f4c09314dd069605a81f922d2375201cc55727e64fc471e88a722b21f442f480650bfe448c00586430d39008e88f89ff222a08cca7e8739034a00e4011471783521c5a49ec78f1399065e93281ad0a9a0f2c8c492eb0d2a08442e586bb23620e2c0cb8267053615048a048ad8422213c1da8041226248ac4568223075e24f49984967855254da4b2c4fd186d258e2a989378f9e1f44418912326be24dc5f942e785ce27c24afd35f14b525663f28dd481970edc065464b892a2562290c73519a6213c0bf85210c9525763bf825c92b7424c2ed4959816a117a03dc69f00f61aa24abd419148d254618591e487fb0ff465184772359253e25285e4929b024c5114949802e2a1a49fc2a9241d24f62be81e6926b1974430492f8cd64caa493ca1726be27923adc4fd18d5196e37183d31ada3aa42ce876d0bce20c435386330cb61f1a170c20b033e18f411782e105ba1d6a492d231009a011c0a942af8416352c38c870d07220abc10e40cb84221a541e580ff0fda4bac065926481fb03f40a9491d816606d42f6c1fb02fe06142f648fd8d6e19c438e868b0c26185c13248f98d6e186c31748f3892a1182156c31923660ab438c48ef80de1b8c9a394fc83f3125422f4169814e07e40b442f18e8a0bc2463c1af27a91cfe1c28200882b0f0c20a42c18e7e0cac90c82c083af10f446340cb8196075a21ec43d11e6109221ec43d0892112c78648e9a0ee3bec0f48fce919f3f2c7dd81e31dc9233678b9105086e3c3a463d0bf1e291abe02a84088d071acc35785270a3a1a0c265401fa962007c7de81e31dcd21e6008818c8f9320d438c88788e8f1d1c3e448bba9fe22ea462c35d231922ee07e80f91d61045608a940691730c7c0c09388916f4f341e948a988c2332414742ad8ea60ab41c84843a3664b3442147f584da046c2d88cc30ffa06fc151802d01521fd40a94815a23e20c41199115020206649f68ec71029228e05991328efb0e143be487d8b120242412c2af0ec9207e05981fc902f0a4c490890305810dde1bb9128902b0f0449e461d8c3a50023fdc0b3282d1fce07c81fc857f1c3415f821887ff02cc1c083fe8fa7093c9d8464b81e2179432581b3019d1eb60c282248deb0e1437a82028efb06f41014701a7c6061c38047379986046c0d681b301c61cda292c37328790bde13682f705be0e043be4287813a00b20fbc3850ce2525c059925b04da0bdc14384170a4a04540fb802c8efb046408a897300591cde05981528e23066485946e187024e4a122c243048a1d9236cca2301c2290a36bc53d007911be80e846f27451b3e30086cf235d1b568c391ae8667018419993ac8d9f356441546bd8d6e487a352c25f060510762a588e884c30704463402980524d4c544402995121074130802914d516261e0826d07060484a1f402994fa162401485cf131628cc53082db14460dcc67145cf807628ca014c5cf0d4a0aac4468a611cda1a7434f85f900511a9685885ce8b13173c24b85888c0b181c318426194d62a241308a530d86514c4c545898d8618c441285f71c8d0986544841d0d86125c3fd88250bee182c130869f104620bc41887770d4a0f4c32883710d21)) (q (ReplayFast.packedGroup 6 0x205a14ac2950e32447c891876d0f9e175a14ac2950eda1f3c41185d78b6e155c2848401052f2b743bd8ac6852b2adc88a8233041604b40ec831b2a5e06ac5788e1505220cbc0468792835720c4032820b0d521a9c2e082950eca06ac1a7831d24ed0a5614a82970df50c6e88a81990fa21f6c89187770b6e1b843ca41ab84160d3c3b2831b0355172ea118b9e8b8b466c1d287fc8b87063c20c84c9a8462d2a20cc18f153910062de8ab486b7176c9d84213832a084c9134355870a525c1e088c700590c5e2e28c2c831f00340c781e70d6e0e349744197836a4b5a006c197062e0d6c0c78317032e00cc2a581b724a600341aa84010e0619444304401831e0c5c0cb80330a9606dc929865106aa1a9c41a912308021a7a1adccc500650d560cb83170066063c174800d06aa172c5574355832e0ba43d88c64862f170c2648419062e063c0c38ccd032e0d541ad951d15aa122c5b7435b86b6140c2b98b7a8b870c5c20c84c9031e061c2e185731191170e0c78ccd030e0d5439889370ab1132620c84c9062d154618c8373266913260c78197044e0e4c0c393e3199a0d542a884c9097e149c4f1823906320dcc6ae455193de53cc8c389dc8993061c2b944bf830e14fc91a84c90c9a4a2220cc18f062e061c6668197083215445c3855906aa1f6c2e18b7888330c5c0c78419032e33341748731187910660cb8a12862f0c5c25f841909162e522a8c9c909162e7225fc317032e03ec25f855101b2122c64e87c31859154625f8479032e281225fc317067212fa1a3c9a509162ba218bd37d0aa20c5c0cb85cb032e175c1a3859115aa46b45b7830f00762d7a2ebc8771379172e4e487271739154618b8aaf032e264c9be8aa715aa46b4552803b15650c5e9be855127f208240cb85590fa21f6c3868777062e086c1ff821c8aa34df425f83d90e622b4225fc197133d10660cb89c287ff46b496583d2868f16445be432d8bae06040ff42ef8a4e08ea0cbc19724ca4bac0898249014e0f2c2a69189031e0b161c68266832f065c162818f01f21e341ff8c0916ea11e4565419785de065c1628a77065a30141a3937d16d50d1e9be82090aa22eca196c2c5032e0bbc53b832d08f22dc2196c209176e2dbc149830b00de1d94a98833124350bbe162818f0f1a29dc56787950c42208a162c18f01f20bbc0cb878d15da0d1c1048319058a2e645b2937d17060df4a1b946b07f90b16104832d08320b14149937d178d10669be8c30868f08245d78c6f0aa22fb2177d37d032e0d1c9af883505de0c6420c818f0f1a448c25f820926fa2df4a338bc0897f12fc9be9504897f4df4568439d852608241624347832e0bbc0c7878d15e24df41048b87186a15445e542ef831e1e340cb8ad506e60c6417782090b6e23bca7e86e30eea2e7423b94c085df2abc5748725157d065e177818e81f3500408b811301f206dc2d98196865b08241b9839d096253f465d832d01a22f5c2ac811b016634da177c3c707de046c17780b30a4e14740ac81531176045430c86150c4e0e34132c2650d250cce3b785b685cf0dcc4774197893a18720c7c197031e0d1c1738e310666172c34c8c0f0e8a30dc1b984be8e8b12244ea4699940e133c5038b970e6230ba25fcc370e4a2e7a1a3c197031e38c4177895885cf0ccc0cb818f1c0e172c1a38033097e13f434c82e7061e46aa34cc4fd17a61e5c5b044bf832e063c1a385cb1c620ccc4f889d3138629d44f14347831e065c2e583331c62381c1a38bdf187212fc5d04347832e063c93281ad25d6179405383cb0a9a462413b84fd00ba12140ad43339262063e0cb83bd0666063c1a38489099e2e7c61b830d235912265b183d917a90cce0c7833314190d1e0c78489068e133e2458c5e868f063c0cb83331a7a00cc63b83470ab21f3c3e8883122464d7c34f8c070c022dca244c333031e065c69e8033138a281c8d7882310620d1c493418f8666063c5378033032e50049ff83930f1637a21adc4af12c50d1e89881b5070a0d1c28e818528fe08921aac38528e9063e199818f06aa331469e8c3513ee2e1c9e48bca86ab0ccc1aa8032831f0ccc24480331a7a50141ad818f11290d6e1e6835a89130ccc1aa435ba98e521c4f5435589fa0ba402e4347a26206d442b4333832e1a641aa8b9f18e6065c1998355068e31dc1ad8ae510450d6e8d7937d185d0d5619981970d32201c1998197068e0d541de8bf486ab13f41ad937d18790cce0cb8333173e0d1c177869906aa305c5f28aff18cd0d561a382ef06aa303c185837315ae1c94635435597d22eec9af865d06320dcc41b875d06aa097c6ea4333832e1a641998ba1068e2dc45d2878926bd0cce0cb83470d320ccc24484bf94ea3042244c2ef0d322f7a199c34709fa126c244830b052629d460283330e4912261a382ef17c62f4c36a8bb8868f0e1448e42ef87de330c08d851d0a5206cc0d68277097e1eb40164197832e0bbc9be8c36832f0d1c1778197193a2e7a0cbc2ef032e28321a3caeb05df508c177432d84121f3c3e887db10621c343bb86a7043a0f4c1ea834710490bbe177819715a6331424442ef8fc20f340cb899f15662a8c8d583d509fa1db45768ab7155a133c3a2832d05260bba551c3cd133e2acca438ac68fc334f40cb84899546326a1acd403023a06d424491328643) (q (ReplayFast.packedGroup 6 0x63c2e1847b091e379433d89a8891f11ec0c78009001e04141b386b71b8a188223dc18f0b8611646f289b288b3003c0048105030e089c947839701da07de70a87d700f504160fb800f08b20414019847b0cf62f7a23dc6b70c363a0c23d87b0820b0414537867b17b9041616c8a6f0d6e1e143288cf102091166007845918ce19243c0921b18120c2c9d98bd688b329bc62f43ff862227020fbc18f169a063c0fb435b94de26d20fbca6f1695003e007818f025a00cc1ff80ab0eda1dd43d481f72632155a0fbc00f031e0024096803303ee0ffc055876d223e44540cc87750f52332c1888cc7030e0d6c62880b90e7d0ffe18883ff01561db43ba88310f524d7c3538d9d0ca22c8c1c288de87ff37945a441f7801e04b401983110156331c3ba87a9004754bc62f400f804600cc0fb80650356106489689d113c2003c6be89f880cb282c4b986010f621b8c22c837300c907de0c789b113722b544d5867b0f6226a451c8d7d135d008e0118009030e0d9c0fb83ff08ce082c6378953181216dc18c837309621dbc1c886e305630ac41f443ff83ee00241b3818707fe119e8d7860110461b8c88f83710e2510069f8953f0332428a1ffc35b225a003c2b98bfe86b7129c60641f78012063c1ff402383ee008c2008c7b0f6218042428e430c160d6a200cc6f18ce19249d38781193e30243fd8bd68047008c20081ab835646ba20cc92105fa3b22200ca6f18ed008e200912d00461a645ea85bb12e110065378c6a85fb4c643b641f7831e0bf45a684012a5e2d5433d8ad503ee2c62200ca6f16850ffe0c3836707fe46bc4118831169a2d449af8b2487ff2d145a48b2306320dcc99a8199103d0d9e1c2870085fb1f4489191af112e1a72173c80113d90ae69d48e4882fb17ac30886e91011043e89193a7173d04162ed8bdc80170c4465185ff041602ac3b682452436447c1198105222a20c445786a70d521cf4319800a818b0e3405c88a880cb35f44f54023841654bc27e849b0f9e4fcc4b493f122b21e4403280c50bd6043c23340098012008a03dcdd505fa0d6a037c0b329150026004810102fa0ae4119911f00de05f415c8009020208cc88f876d07a60dc438c870d043605ac3e7872900f616dc4dd8e8105ce280a15cc18f05722c1a173c80100650ae603d817d0012063ca47922506ce26ca03dc17d0012040403d82330e32447c3b6944280f713ac0c7817d00f62d0466e8b1680f7063c583818f00f64ecc15c876f0e1a50645a042b98b6e0ae43d88b2280f7063c1ff848505721db43b788310e1a448ca0c807b16910ae653285b7167a1dec5924297835e22e20fbc7fb164d05f60048101031e07dc14b8233223e1c7c3b68839091e264c0be8aaa852f03ec173899083ef0024080841904661c6488f91230eda07dc28a94bd090e0a5c4908400852f0a5455441f7820208cc88f876d057207dca5e84870b6e0a5a0fbc5b703ee2b1215cc2330e3e20e488f876d0e321c3415c85d10d5216dc3058597158d0ae657483d30b6e4dbc3548371158a194415c448f815624841e9899506e6265c23b93b3134911de354860b0b2d0d6e1ad93e8862f20d438c87d1261a155a173ca950e360c44799400980120c5c0c7800908ee0b9c4758b4088ef267c57182f915590c5e25785590fa21c3418b42e78e52239c50242bf993a2c1a004c009004506ae30080d590464c6471e4023907a30b2007c50309b900260d58023001e11dc2de800901aa337418386f716e202d41b98d5e81ab11e45b04009972a0b9c105812d061624848d695310eda1dbc4a18179223e0afc88a823301aa00243cf848f084e1bda173c20b16be0c1c1738bb68b7b008c5718ab70cf62ab223bc023031e2a742e1818f162e3374583431ba97a46b41729170801f0a54011818f0636063c37d800f08ee19ec2eb44778dc22f8a007cb9518ca11dc00786e086372a745718af115ba121c2ac94bd235a45c43e882e5224616f2011c1ab00463854152861b04861adc293851d0c76504c31540239c421c0c18d8023172a175e4388559090e2e2a011c5d708f2312c16c850318ca008c602834d18c1175e1058557235654fc3e8870d04364b2c10e431b8e060c6c2eb85568e07063c20c86fb960e0ffc532847916750ffe2ac87d10fb61ddc386821d043608241ff46f790260c1c23b86f718aa129c60046f78416140c5ef8c1109622e82370c0230dc22f7c1a68bb88dc31b845ae8477281a01bc353911f28ed1b8628184768c432c1c58b84b11649175e2eb8aed069a082c16c8aad15e222d456383e90b6e0c641b9876f07220ac437145d78a062b8456a87fb158506e61c281b90401172e65984db116d0d0e30586510685170e0c78b4089d7063c5834295816a299c47941ab835630dc41d81ab8b860a542e58295284611dc275800f0c42003c2eb812d03b21a64a0c870b223e20c488a823303561a9a34cc7fb180d13ae275880d0c4311e45ea44eb84160b9c27585dba766303a275c7fb1591003e2eb820b12420c2c2ae876d2a62087488f8831048a05e40b780d5222a08cc35384db0216003c27545d7841612c401141ab89b606aa011c5b700461db2173c31905cd11dea9f93f10aae0dc40cc87d10e1a086c0b586f6852b2ab414a8aea86371f3c88f831a852b0a5418591ad15c61f4c185890308ee) (ReplayFast.packedGroup 6 0xa3417c9168854300fc1a688710aae02cc07384850012069401f8d5f04270dcc2d085c9081210f4600412b80d204ac0738213016a07e495d8dd48427002424281a5007e08b405982f72762003c3bf843d1065069601f8371296e4faca7e412b80d2039c242803f016637549d8838d2576003c0fc877f087a312c07183fd179e1f2462c40f989a60ff423794fd01df082407789330e16208c97c40ef86520cac71f4069801201a439b8b31007e00240348737099201a407780f9007e002439b812b16822c946a1833282bf191c3e240f990ee00fa077c03f00121cdc15c40e38e1a086c0b591230012511c34e877f1ad1029e4b28c3880f7029c349406980d201ec0d28069001203a4598800901d20ae401f407b801203a435b83850ce21a2c320807b014f02d4479852d12dd01ee15094e10ab101a616e83671662002403480b511e612540ad833501de0ac2034c069014e0e1c071406980d2002401f821700f6038e12880e30aa630942818c3881c71f3c418815e80f718749ff94010a9603e403d851f0a5e12941c9839f022e084c071947882bf30f40af8c3886cf069401f82b901660d9a1c3c61d129e50021bfc801090e31821b3c03f10e200fc0048559090a05640ad811301a203bc12494c529f90cd60ac815b0226045c07782490fe50b7616e8a7716610b7616e82f9816a07e44798dd527624aec0de86771a3e4c54262873e85bb00fc53b82b990ee0a865a084871679096e1948932825712541e0829d016a0a5c095815505fe09e4071412b816a0a5c4a3840308c1003e007871127e101ee0db81fc807f002401f852101e245ec059815b092a12140a98101297a2cf42558b4a807f002403d86b7054202d44798e21092a117c741879d007e056c03f861704d6369c123891481d3079c9759265022e044c30381ad0492038c12d407b801201ec15080b511e6388424a81f902b601fc07780e901c604ac0d681fd03020ac62068da70af215ec911407b8542388424a807a854300240598dd50b920e342d092550812097456e4295802e17a2121c4cf141907fe2be8588804300842cc4019803220420fbc84b005106c61558008831f07641bf409383b2024a0b4d1430541059617d84ec82af0ed41c3410f90361a72082c92b051d03169f482e32a7900269be8008818701bc5da819902d649c205fd3191045003e769855680170dc435f83de801300240058b7e8013002c0078009095e1ec204ec487013900260058009017e041461b800f001646bc41687a907c20a5461240bf8012003c005818f017e46bc3d88823090e447c14a8c29165a309c6a5836717e102fe005800f235e1ec441684870f5254bc14a8c28813b140c9f0400f985a002e04e800b172a0314005800f013a2e540618033021e00243e787d10fb6447c8918777222a08cc1e9819902020dc415c80bf274e2dca087c5b70eea1ea4062c5590916270a061c00b013a2e540618559090a031446940c3801e002c04e8b95094e082c00487cf0fa21f6c88f91230eee445411983d307aa06640808371021e061c34e869f0c820cac19b83350bf213343b48cc901860b743668fd91fb61fa42818568821f055c05fd3a712a24e4c5b1409d852a027405f8009001e002c032810f171a19243c0834d16d9043e24380e78ab21f3c88f9115033201ba04ec0bf0012002c07380b5013a2e5c32487810efa2dba073c00b001201945c48165172d02fe004800f001602fc05a810f01ce2e9c24a86490f022dd437a815a821f02d40c38dfb03fa0dc42c040e7801e002400584a7017e02d40ab86f501bd02fe004800b017e039c5c784870ab212ac3ed8ba70eee0d9c2db8b7481cf0024005800f017e129c073818706ce10042818b6c81cf039c2438559021e1f420abca6f16e5039e5378b8c817f003c00580091732129c5378b6f06ce2e5a04ec1871a0a02fc947840301ce04e2007c4eb0017003c00582f90f62121424380c513f5003e0058009001e46bc30084670f62208c3718485223e0dc488a8233033204041018157013a11fa05fc187093a089c94781ff03fa0e54073809d02d1003e037818f001e002c00481b1037a06ec13b91af0cf620bc3bb85b7017e2c3a0c5c5c7235d01960c3849d097e4a3a01cc1392915002e004800f00163924320803924361e0418883ff0b9a2782005c039031e003c5a084d103b2019450388af001612240468c6a80cb003c01c80650c92486c04683fe80cb00e40c78b41274e192441180af24361e04418806507fe11dc4f04039801e0024082818f001e2d0410580390a92062c35e808d180e12c45ea418b8a921af4046864924361e041858bb68073003c0c78b410072252c63581f706e60f4c0c5876e83ef301c0de88a28317448c34f820b0632526415883908073134414a818b007214249d38823193e39b45e683eb17fd00e60ec8038831731440b2d3a70a121b7a082c1871a0a4a3c02880e711b204e42d9400f801e11ec0048105030e119a007c47b041600240078105030e05940198367044e4a3c604839701da12c40fb8bd682cb11ec004800f020a05940c583ff07aa1db488f8d4b060e2edc45789e083170d9c2538c0482cb00240078105030e0f2422c86b72766090c30d87850a4e14a434186670cda4ba491a835102ca19042fa85f724361b8c1b9818a88f7))))) (q (q (q (ReplayFast.packedGroup 6 0x845f1408d8042284a017ca99133217c456840218126008401780190b4d00be010800903ce427c49887e511e9008600c86b7004200bc0d282a1011a05249d9803302aa0ac20d2c02f034a2a744388559048722744d941a5805e1adc0048149024e3e341cd84a714de0694394812b0649069615c8ab9060e2ac20aac4a7143a1ca44c140218d8e008436386b705f205240048a6a805f00641218155090200cc017824302aa0bbc4c589310d8e07dc2ac87db0eee362c0d242eba2f60022121c1550652090c1898009012628c46f282ea8627090c1948009012625f2121c3290012090c0aa8313065602bc457869d0c82156c01984a714a64ecc530432b801225fc39189888653090c0aa814901260ca4195889d0ab21f6c3bb85b71b162c3c1838a2c865726cc194c39b0486024c0a48155094e0ca44578a5302920c1c5dc43298486024c0aa8325060e262a192c39b094e278a189c379117e32cc1f380328487005c0198155048600245378b4b117e2a12121c1550066052453782430ab21f6c3bb8313136a362c58c431392722f720aac01902aa0bbc363806685df0f2c2a686950012219445641558d8e0c4c17786b702a90bbe36381270d6e0bba189c6c7095e15643e891230d6e15bc34e42fd812629a451789850be2293a17cc12705dd0bde53789f281c7005c07142ef91da27c2175c0091455005e00b888500110b760048a3d27f6287a15cc107133d0ac60048a32854324242d1429b8eee1a5a14ac38d044e061c9f18393040a444c92582ef00b9094e480867f0d210946a02803281c712bc0714213a91a528a020c211076a46244278041064907be29f928a82d3122c60241558f0a4ecc3288a6b17ea177c5984105871a4f940a4861f0ef245b447c849901720412095c3851c4d039e14d853881c7029c2aa40d5872a541a05fc41f268201fc11a40b59a9606a4105884706e60c6431e409da4a2107c03f815280f7192430086a080d30e0c348406788a629aa02ec4bf27c500fe28285570fb61ddc4448e291d9a2a62010c00f14d500669bc800f012629ac007801701262a1c01084a7001e006401f80930d6e1c7433888c30c2629bc48a8a84807f024c0078a6080330064007809315150066007809314d600fc0078021002e024c00c8a8112ea01743e785570a06019a00cc00f012625240078093007e00848968069003228944fe80bf0aad017698c932106e254fa00cc0210126003c02e877b003101a601f802100d213642fb80d50d3d01a601f8021225a024c0078a23121a298202ed12d0ab21f3c98c953f06e24c84530403f801e024c545800f012629ac007809314fa003c00b8093150e003c049802101c6106418d8ec9090a121c98c876d10460f4c1b8803f147e02dc454403f825603c41da84850d3e1a742fb864102d21a3a010d379001e024c519803f00ba0fbc28e8cd319860664712811b0042027202ec00f012600fc00b80e7052a017403d8a6f14d90176007809301ce0a5405a803f00ba05b4034895e80bb017401f40e7816a003c049803f002e05545288a811482248418587750f5254bc53f807b02da039a0aac0b5001e024c4968a52816b00fca54805c807f003c0498a33016a046c049800f03de00fc30d83630e9e0e840aa819904be503c51d8a1d08f2297a01fc00f012629ac007803f01262a2c56a803b14c107be00780931d9e1f8c3058a6b0126288ca1b8a8a82ab29a451e8479143d02d60aa800f012602d40f7809314461dbc38686d9043907be53580931242290a0d2c093149e16dc84f8a4c82ab003c0958155090a1adc30281e682ab024c2ac894d10e229aa095c00f012604ac2ac8a2314a629f45358a8b07fa350c07792da82571f443ed87771446510c53540e7950629a456b8a5e80bb003c0498017150e039c007809314fa003c049812b00ba294c5218a8514d61b3c24d8475031504ae007809312f1017602e93e11489039e00780930e6a05ac1298a8481c7003c05a409d801e024c00b809d15022a0c534855114bd02760078093002e038c0958a87235e208c418809d01cd04ae24a94ce81cf29749af8a7a81c7292c5238a3d0aa228ea05ac09314a501ee29f869524ca05b4975854d0796365c08b858f09c64c4c47d4069a29652aa01fc01701262a1a007d37d001e039c05a8154801f038c004807b001e052461e838d00d200fc321865104621a9c0cc883513ce16a203dc0e7001e04ac61e838d00f505564799315276104ae07380b5001e01a401f84950256055461686a70d52350c1be865117861c643218233070a0bac1a78bf482ab20d46a18c2c8257002401f855922e252f43e8860b0202511c31682cd02a9039e007803f04a2038c6128891186d038e01f800f04a2156407187d081333b2417e81ee801f01a4007803f01ce12140d28099025601ee35b807a8257508c629848718bd02660738485034a1adc03d83070426039a007c00f00d2026405a812b01cd0266150800901ce12140d282b1016a0262158c0e7007e21c41bf86b08257121400481a501331684147846104aa1032007c2b1025601a40738485034a0b6426884a9007e06c40ec812d0542109c05a800f0a261eec3e087bf0e9a1bcc3f88313013215a47824213816612140d2803f0012357c109800e856301a409582a1016a039c24281a503f2) (ReplayFast.packedGroup 6 0x3c033802f00e2009c1da81ef01d6061c14e888500420c5c891869f0d3a17dc32082d1099a48d4270877f0942127c2ea80a328a1009e00483b503de03ac0c3853f001a0a740134071801e0d6c0078ad50012003453790b113c9019e017800d0012219400782f705ce26b2017c00f001a0024432829d076a00844dc8a6f142e14fc666818703de27dc07584a713d6009e1e08297026a008e8dc81b8801b00840c7800d0046294c007c009001e0e6a011c023001a04fc52940238046009c00c8067001a00bc45e859117a5019e0068bc2805f00344e94027801a009c1758a52804f00345378bdc80470554006c021031e4de40068023004e288c2c88a7c804f01c40968009073621446c587750f5236740138ae2804700340388067005e01c400780090736267c10480230aae1564a0686a701f22812033ca6b001e27c2017c019131225ec4c2837d07fa082407789330e720cc46b6402384121f3c3e887db0e1a1ddc10d83d504b60f4a006c02f1cc60034096802300ce07dc1fd4023825a005c01982eb00461f6c3bb8d8b014e326c61b40239b3a008a006c019005e00345378a0d05d6262a006c39b004200344c540718042063c04c80210032005c0878033036204fc07181a51b160c3c1fd876d0ede1ddc651921b2356122c1a3870d0c8a191c4aa82092a6208740bc816f0662034c09e81330eca0a6430187f70d961f7439d8263081e146c26a8070834b008400c8a12827f00bc426800881c7008400c80e313ed043e010801914522a0c2c8898e81c7008400c8adb29c630d43d9821c81330264175808c813300bc0108019002e00cc5378a8f18d6285c24583fb077a310a017c019005d02360108a8a805f023458b9379005d01ae010818f146d00be017808d00d6043c09f80990736038a04cc591004e026209fc97d283e26b2087c021146e507c59c406b80d6023454e40e3857e2cc204cc889145d00be035808d01c60264004839b005e0e2c3ef86c5021e1644591935f0cba20d4430870d25f6087409f90cc821f2a6c54b848b126900be0178591004e2cba017ca9b113600ba013c209061e362ca9691ab0ede194c32c84d3286e5024306802681c701ac046802113722a842c88b4880d7023403580e2821329bc59940e3812628ca035c0e301320234004839b021201ac1878243235901ae00483b503de03440c38ccd165e122c6ce917110c21f5432e86fd164201ac14b808906250426004839b001229bc5a1848b1b3a21843ed865d0eee2c9c6c587df1665038e04682b0813326cc046c08d05fa02640718dd1020e1c6438681090736049c7c688af0d8a0a82084c0e3011a026415c8dd10e3e20e4354860d020e4dbc2e087190be2082c32994f71c52134c3b380271441026604682f90401023607180090736023404c8109225a0c5c192870d1b3a2ad45db87290fbe5352084c021157e16445ed4099811a038c04c820b0be2374438c80090736041c9b786590ca61c7c41c86a90c1a53dc2698767004e22bc3288108804f448c386821d0d3a1a7c013823082131c8456840999ba21c64891810f05dd0236004839b01c60084046899513b644b418b89cb25f60e143ef89cd0b96412a046c0e3011a00241cd8099133e217c0844099873644b44ce89e101321f7c4f7410984160df488f88312632445411986a90d4e155c71e81a70212183c30686530fa217f40d2857681c7038c0d5822b05fb274c1008155012629441928d9c845714fc004818707360ed411580eb05fa0c6c89683251b3a15645db8297020606e405194b4864b082c3e787d110624c6412291230d521a9c71e869d0cb2194c2f386470f8d0c6e0108ccd001232840c38bcb17b602bc245869d094e52f43208bbf020253b414b8325019d0bf600483b50a7e061c11580eb073600844ed912d13960e1414b81030372028c03b89cf00ae140c4a241ab8356080600b80328357080400481ab020e0ae49b786511ba21c6489185f1001200840498975115e1e84a5541ab8402002404982b9131206ac4bf420181c600841008ccd0fbe0bf42f8897485fb08040718ccd05f338a44c5420181c6024c100896d05f908061008dd10be20bbc88f912d0f9e332c45783b503de03ac0c38bf305f2308a100c3b503de061c04682e7040212fc2508103225a0c6c4708325814206e2100c3b503de03ac0c3853f193e547434e8ec9090a190498c84cb0eda12841e9810301460dc4100808308bd0c4e0dc810285cf44b41da81ef01d6061c4ee8385052e040c0dc80a300ee0b9c02b87ce85f30a5c08180a303710bbe2f88021115e30d2150cad327de2dfa118c0d30b3a2122071c2310126005c01982f901c60a849be82f914de2f544828bc5091602bc34f869d22e21f6443040e3802e00cc8968dd10be20bbca7b911f001213f43b687cf180e362c3ef80e285f3008417c8a6f17d10be601085f10eb653da118c01700660be4189832526fa08c2192c0170066024c537898c862729bc4ea4231802e00cc896820b0626281c4f989e5193e1a7c34e831b070a3b24320846d26321db434783d50ca21f2445582308627005c019952f09fa1f3c3e88593224646ac46a42f9802e00cc0108a6f142d0bbe04985f1130e53da15cc09300422a0c52c85f1131d0ac60108b50854329bc52a41a58e1a086c01386da82ab)) (q (ReplayFast.packedGroup 6 0x1adc0cc81011b8e182c3f693e30ca2010463a8009061e192404b829305860bcc3a38c0a812f00245d140938012302c9e48b7680d7002401283bd1875019e0048c1280bb2b5c609403f884e025a012c03f00ce1b0c9178d5b0a4e01743d7802516322c4c1ed8b14804b009401f8067245e1b0c6ad852700ba01ac3d7830f20f6417c90d84ad169501ae6ad852700ba1ebc4da89af07b626c2033c03f00c300245a7403f807e019c0048be1007e009403080678d8648bc6ad852700b901864578020807f009401f8061115e1b0c917812720f63e341a084ff179d01860048be1004a22bc01fc03f141a126c32493a710521e9c91789fb09fe12d41fa8a04807f00240338025041628544ec886d1432126c9d38823105620bc41887910e861ddc35486a726be1834307865313d200fc4e3829306160f443b28327268a018416080c10bfe212201fc3850416126c9d388230f22118c41886a7223e0ed4427803f00d6033c0818101044608bc0b584db275901ae1da817f035e01ac1114067801232dc508402589a2023401283b3199a1b04364933f0716094a012c08d0d8648bc6ad852700ba27c40128c370c922f0c616876b16fd00963d780250a7a0ed488b816b00cd009609389ad165a2cbc599878f0049019e4f88bc3186e30b424d820b00ce3b0a046d379002d01c6004810717c100fe050803e80d70ed488b81fb0a3e028437c810280cf19243d291230ece12ec23887bc807f09cca284027861e36b46e8402587ea13fc7d5402380122f82010c009142100660048c7c802f002461d400f8cee382a006c1f505fd002600c800f0012008c0498017006600840128591001a07dc1dc400d812600340138a6907621f7c8a6915514bd009e04981f72a390096004800f002e00cc0108093131211e41be897f10624d7c4c187df03ee54744c24021802e00cc049802312f628841ec848b1b3a286c3e7883126be547450e87df143d003e01380098012003474b803f00ce01c42c8800f001a002414e802115aa1ca4a1b940d10e21a9c30585590ca222741e39151060a301413c806a80430034012803f00e2164400785030042308c44c85590f9e20c46be88f080e300240068e97001a009401f80670412003c16c89f1286e5474a0686a70c1612142e084d30c5a17dc34f8d29104611bc3c880c102f9019e01f8009001a3a5c010802301c60ba443b403f804a00240068e97001e140c01f806700460ce4a8e8ad280cf008c4cf403f804600340108ae1068e15643e887db22461ddc34e86412a3e2b6c2db8d7d159d009e0118093021d009600c802700ce01c404685570f9e1f44418870d26d6026401f802500424d7c4d093ef130502662ab87d10e1a4dac3ed87770f9e20c40118021015e4beca9f82dd12be0e6a046c5570fa21c34012802700e2155c3e7883100460d2a038c02700ce01c4046803f01461b9a046c067004600840c78a2880e3009c033807101a61b9a038c023004228a41348ada80cf019c2ab87d125f60e348254067801e0034004829d0046019c03883bb0762155c3e7883128624d7c8a38a9680e3019c00780230042155c3e787d11062448c190869d2a7e545c4534067801e0024011800d00422b3c2ab87cf0fb620c43bb85b71d2e0c8201fc09b0019009e8f1800d004e00fc033808d0aae1f44386936b14d5019e013809900cd00fe004803f004d01ae08e86ea807f01c4006402b90b60cb2013c02b007e029c069839b0066009ca02872900d5034e01088890aae21c453940a78042263c4fb80a71112094201fc02b0aae1f441c292fb209500ae011802115b6034c514802b004600341cd803b007d034e00683c1001209b4a1d898111ea185443e40af930a16dc4c140a78042263c0ee89b881470084444898f27f6292a04dc3b10de2155a04cc00d011b229ca9f834322b101c6a2e915880cf008c569402b804226943968aae804f008c0108adb13ee4fec5c340258126008c007839b12ad008e010818f00ce008c0128027001a0b64530888d06e6196a013c00d004625ac535402580ce008c013812d001a0d140388099004a00cc33b85cf091a122c00682d9015e00ac34e869f274e155c00086470c8a144c3dc87b70ff2203c332856d0ae2180c18883e8804b009c0118067011a01c404c848b001a0b644438a41062202ac90d8ca32a5a1db432386450bf6196441887ff004a1aa204cc00d10c245c432884b680e318dc038408d801a0f040338023004e04b414e820703ee15643e79431013101c60118a6a80cf0234011c02700ce01c4011800f001a00244328ad501321d8c5914099801a04b4121879a804700340048865001e008c74b8021165e54043848d9c804700240068865053a0ed400783c11cee04240c381ef052e008c08140718042019c006800910ca2d42033c02700ce0264038800f00ce44b40b44099801e003416c83250ab101c6033800d21620022033c00d0012019c038800f0042129c60680af14de1a742458c1b0c8252f40c38ca1246a53b408084a10ef2033a038c12d00420ba433194bc805f0a741e08043028200ba033c02100ce39dc61e4067801e00240068e97004230d45fe848b0e2d00be14e83c10086454413d809b02c20b42013c019131600340048e97005e00340048865001e019c56a8071004e26ac006800910ca) (q (ReplayFast.packedGroup 6 0x508c118432d8f0e09a2130c54b04c208da195c25f10dd0ca619384331e310c9e1908325089210c47894325889a112c21a4321919a44142278439220d02462ec943f0121077e0f68ff483b7233c0ef81db03d23fd20efcef703be3ba218dd1f91ad9064e24e84a50325066e170819a862f507c0b74313818e0b041138893034d0c1e43a85e485fb0fbc28e8cd285e7532c31a423f8a020bca0cfc19f012e48bc11f8b030d862ab40b881d90ebe269c07d871b1e463cec0c88507277a2c2211fd22f0d86076417e853b26ae4ef43af85270066068411f8873191a48c4420423f81f62ab47fa8f270a0e08fc4cd42fd955a07640c88b9f02e23f2c917850d1715067e04b875f0a8e18249a9819f245e07640c88aad02e203ec17e850d283e2e0217ecb891daa26fa17cc4971379067e556817103b23f2c0c8819f05ef151c304419f955a41ec362941f0311066e0cf819a85e70de40bb8c3e85df07b414f42eb90d60a52035c06b0cd6105a174c06706ea04fa173c5ab0c6104961da82db2232445c46580eb0e820494931400980124d3216ec00915e900a6004802885ab002470742c980123072161c00914690b060048a48857f002458e42b98012295a158c00918c50abe0048a0885430024288429f8012145a14cc00918fd0a560048bbc84e7002456642698012302a131c00917f5096e0048c2084a70024634425180122a32121c009183108c60048c40845f00245f3422b80123202113c009175908760048c78843300245ab420980122be2100c00918d907ee0048c4483f3002464141f780122a7a0f7c009165107760048b3683af002453841bd801230ca0dcc009152106c60048a62835f002454941ab8012289a0d3c00916ed06960048b0a831f00245cd418980122e120c3c009175106160048ad88303002457d417f8012268a0bec00912c105e60048bd882df002455e416980122faa0aac009179104fe0048a88827b00246244139801231c207bc00917dd031e0048bb080c700245c8404f8022007403183f28007000ca1d83c11302185443e802f8c0e515a001c003040e0e0c07882df122247da001c2df04da000c16488c1018e052c9ef400385be031ca1d829d0782000c1688045009e050407b9435128d000e2fb8607000600ba09ac14106a20c12099c393215504ae03c8422821f0e7c14f86ee820b04b401c40cb802e01be004875f15de00243af8c790012032c3af806f021e0c1c08280610256052403380b517c104ae00486b702560c6405a884719e20abc328878516cd04ae0048b770c0203842b79194820b0024183810518160c6405a8847055e2f640a48b9a821f1d7c050800918f200240748061294e304a074c6b70255032e03786b701d2032a037c75f00de02cc9d88dd5257607e4983825d00122b7ca118c5a82130024577410580122d1a07cc00915cd01be3af80f9020a00245da80b3071a05ac0c081890bca054c06882190e161c54418882f021238840378c5c82131a9c299869c820b030c030406f816601bc9d8934112b903165da80c500dd03e6004875f15dd03be88194cb221d01fe03f826a81c733841f6800081a70024508809b804a00cc36b80091876009401986d70072009401980d31c92002461d864101361a72069c09b019f0024a3e40c18b724b0a057c1d7087a02bc2128441220102be22690fc813302640048df0814f002462b4099801227d44e3830b13b101760048c2b14020c3c5e84039804a00cc01c838b11163a5c4018cc50cf200b4093887e8073009401986d7004a00cc01c884f076a0264123914301d6017204cc38d004a00cc01c884f014e0a741da8227111602bc07583f3044623740b581f30132450ca2d8ddd0c52240204cc00913ea27a41b98098815f04e4016888309ee080c20d8420814f213c1da8677037a0d5446e80eb045100e61c68025006600e4053824727fe0e7ca00944d076a520c08182d4814f213c093887f00bb0e3401280330272222c23e8202807300940198863024e0094019884f10fe04e427b88dd27ea0ed488b805d00f200e204cc00913d20e9c50a4039909e0094019887f007101760c2817f019d01066a78090804b010465b84d10d8601740128095871a543c8ef928113ad009602e80410d8600941c2826d23be543a02ec041012a0092021c5470dd9010601288450086005c01280a70012017405780c101a601046058c7117360c4456b4041801202645bb8bb10082192414a8ba881a700245948b0b168e1b545ad40c192620182057c009094e302c6f28b7680bb0024432814900ba2d6c594804122f62d4a04cc00928820262053c0090086005c01289e906320dcc05389c71412002436a806d1431029e004802510ca05244db94851431010e01280170042010c051c009012e379463140438782083c1da829d008601aa04dc009105e1ddc0558ba281330c4437f91ae80db1adc082406ba87609b447a814080bb00242538c128083461c34e4025804a1f2c0048be1001201b40358021061e0174004804118f901b60128041013244c428e8385280606d41e18de9127e0e549f1806d06d205ac328809b0143002463a409b8012126c9d393ad104613fc41882030d4e02e462e4099a2621474a01944d070a06d41f9948102050106004802100d6009434a8e3124ca4bac2a683cb11f6) (ReplayFast.packedGroup 6 0x1b0c1c689df05ad0376084835907d604b4498835900120f4ca7e8ce30ede0374134870d229a172456a8333072a00cc730859e8013060409c800919c5025610d8e3f02221c2a015d37d013624c469e83c704220d643bc838d005608ec11a84110a4e14742958199035a45b416b8095034e0edc31c83af0546092401b80ad04be099ca078330812b10442e491730c4e185409b81f301720f6c49d840680570e341ac8d3d025a00cc49883c7023a025414e85c904120924101802b01c602e433f83ec812b0e349be8359025a026c69e80331262069c1db809506c20004347865d0c82060471d80c686c30e341ac89311a7a0f1c33f868108260d84a0a8203005602e405f83ed88160f6a1b0c11d071a0f1c108824906c2461401b43eb80ce0dcc00b43e98af210821f3d25110ce05621f0ceef2096078c7f741678c020ac207fc6150c322452073d26501fe1fb4975816701cd0f7e46e935a87b70f6c8329075064641621eed07b20be0e8484043db87b60d4c1d0905287b7418c193905687b34d6c1e8c51f11ba4d3c6bb43bd8a8613cc494851f0ac50eee29d94388773434c86c832321bd0ec68688353219d0ea608d80608543109c150429f884e0a7a02ec44500b90e9e223805c8743110c02e438f887e01721c3c50700b90da627f805c86af10ec02e4355887201721a9c43700b90d1e219805c865310bc02e4327885a0172191c42b00b90c86214805c8637113c02e42fd88920172104d18b04110be61e1832885e70be40c4400f8782003a027c3b5009d0bbe14e86a285d74c6c17942dd889e0bba037c3cd00dd034e1e680d280bf500c02f409b825a026a0ffc58b03fd059e274816684e71aec2c34165876a05920f8c8af0fcd007600e8878819f033c0f886b90cde4d6c13988dd010648bc96341b183de01c40d842c38586507c0fb41cf84c608c46928184839721ac05041b386f206ca0bfc1cb023209e40bf40cf85ba033a0cec12500cd033e0e7819d00520de41e9876f2246033a16ec38d0d6e4f920e7c1cf002d0a56286805c852319a425140e381c635e2139c54305d5023e047805c8127024c14a426b825a00a4907810523f5096e0de8311031d027e12e93270c5d00b6054809f0059075610281d5005108360fe81aa815f02bc230805c84134aec95482fe83f70f049a541f984d618b20e9c3a506461e620dcc35528e6160a0d9c373036106be22f832100b9046e9bc87f50366330c0cc8eb902364bac9ac81b9035d06ce75c8cc326b2046c05981ad03660d1c06541b9a6b2005c9ac837903b2046c66181991d724bac0dc82fd062607e408d92eb26b23ae40ec82fd06260de41e38cc3033207ec13482c9074646bc121882310621aa43058dff060a074c1cb920c83f7224c10091af0632208c41887590d520d4c30586a483f3046c97593591986066475c812d045a07e412d813906320da430091af10461d641ab829106a6197c3b2825f041a0e8440e8d310c4634820dcc20903f606be0eb81af036215440dc41fba83e07ec193813c841306140c082730aa2082212ec45b096601720cdc25d00b9065e1fa805c824b0c641bc819a819b24449fe40ab819a20fa053c1911fa9018ea19944480bb01749a980a680bb3094055812500c60e1c02e80a70d721fb432880ab1a7200cc092819700522b743b885751801065e05386b90ee2151434a8063079a0e1c10883cb0fda079c11c87e50cce11a40cb83af11ea0eda092c05d196e029a031c0a70576017662c80ab13f601745c58de518950176031838f079a029c055809b15ba049460083850d860c6c97d876f1b16017416e4125a84602ac053837315aa16dc67180330ede16946264063824a00a46878b3d0156029c0318c52824b029c055812500662b546008473074d049605580a707520ec456e853d02490ec6a0f942314f10ea644083a795ba0e6ea0f802880c73b343b6883106f222fc353806319650e3e4fd80ab8ebe029a031c1990ca21b74019405d8f0e1c343b783d507a60dc4055870b025a0f342db8c01071e01740018062871f20c4361850a85bb000c5e6427b8e361d2c4d841ab83b600a20bdc2dd035605ec128424b8cea186413d85d880e301c41c793b30496205400c438f9d9a1db488f91b300cd01c6038838b1c361a5a1c5c30f00450e1e56e8b3d13f6312c3c3870b238e2f3a00fc199003d0dfe2049547080d0df615f8233223e1db476686c502a90cae489950304050a46148838f052603dc1a983c706550da69ce91290c02031a1b3c525227e16da1b2c28320650d8e038806086bf04b46f08eb7025d037609680dc86bb07740c294a70461069e1318311034d03ee07d8f3301bb036c06e818e846f125405b80df02b218bc318811b022e1d2448d41c186b6152c11b81c104ee0ea40a980a902190d6e2a581171fad084e10983ae86ab456c47b434f8bbe1944a388842842f076410b817107b90d3616e8fba8697082c3b2829127290d1e13b8152865307141b2802c864f224c131432586ba1082190c321064e0c941948f10868b462c8c643438342068c59242afa6ae06420bfc3c111c9037606e82af01c205fa06ec0dd01b203e219cc5ef10b20154a90433585160a3c1af87cc85d71e0c2b142b985720bac1174179837a0c3c0bc432d865a09ca199c787043605ec1294331830a)))) (q (q (ReplayFast.packedGroup 6 0x464c07983b5005200046e3851d222e0214163901301ca001c22b80351dd902166ca872b05a20fe40528eed20760b740f190331fda09fc171902710aa14da000d04700520e7c1e182d101d6019c819827f0d0a409c81d800104820a8432b87fe807f00c401484910129007e0188029000a00242488495003e00fc82386270c5204cc169818d00064544075827f206500fe018801f000a002482383f30c52147429f8133113e484c11c401f806200a400280090922125400f845708aa02c405280850c4e00fc7f081eb21cd021601780850786030431482d305020a1417c82a702420242060d0f11fc2439c87a80c121a9021604280890052008424280eb019a0374141828505a6005c31483d70202093206ecfdd218e431486180c12195021601483c7000603ac01f836522a100fe312862705a60a14866401f806200a4042849100ce21ac00b80a10012007c017800925ea503c328825f0516093c1b386410d1253b426686270c5211442ec803f0c7e0e548b040cd82aa0c5c15c83b51b9d02160048383121d01063f686271b2500c60188041071a02e41468491092a00840828005001202143e688df002d021606e8016808302e40028381036a080a01fc161008100c600480310c4e411a018c491092a008405c8105000a0d7ca009433071a51442e492bb021e02141954005801212542488021019a001401881d9020a02e4097903d25de50cc3f785730b92463c81d819509520a7a018c2df053a00a407590472066189c314830506060e4c2df4005892a124400480cd23b2001408f90470c4e50ea002c495291e0024248802103b202e41358eed1e66411c81e8031000a189c314803f208240fc1b685b90b2a1fc4857411f8052479c07590471fda40cc16a892908aa048a081c29d023e040c00a888f0b9209f43128184824700a48f38eed1fda078c81d4103853a0f1c0fa8981286a21ec0b0885281d706cc1ba826281cb40f481a85f325dd0336010800d824e0d8c7be4009892a1244004800d23c600840368099805202560c48108801b002431b800c80770dec13681fa801b12542488009001a0084036803b012a50ec38293ed072e0a8c177948f02461f5c29f874104450256010806d0052049c1b18f8d012a0df201dc49509220024010806d00525014019803b0132005c18783b5074608bc29f920d070608a406681028013124424a802102ca0c3c011849102ca1254010800d00da00a400481a30c5500260728319092a1244010816500da06cc18880090c520f4c3b7875301d60cec12781b7012d03ae2488495004201b40b281b301ca35b4320802910d60c44004816b01d6061c39786b7062503ae0b583b523fe072a072c495092200840b283cd00da06cc004800d0052069c1da829d111e068c8a180eb1a1e090c29f8d6d0c8206c46ff808501ca128426541a38bee0d220b2c00902ca0ecc7318491092a0084036802900c201ac3b08022801312449bc8495004201b40068029030a1adc0d18199002e0c3c0d9800900e20c5c1e982c3078e1db43b7823910621c342a586a70d6a0cb20d1c495092200349bc8017004201b40148311061e06cc038819f07a60b0c3b7870d065a0c5c14e83c70602097ca074185805218ac2fb8189069206120c4d41f002d01ae03382e906320b82006ce5b092a1244035800c830301c415f41658922005a035c02100d6008400b8311027b000c04b400d8922019c24a849100420034035406385424644977400d892a1244010806d00520034026c01700e20182006c61b0c2a1864026849509220084036802906320dd431386250c160f1c0b2803303461aac09e8e33053a018c0dc8181113e0ed4006823c82cb0f1c03680290a96229411d80b121260a2c12a82590ad6096c47486890c0219046b68188801b01140b281d30019013624a84910c4e189410481f7078e186c30a8319004201b401483750c160134031813d0d5600cc2a588a50476011c029950c827b04f418880c680c70c64010806d00520dd41699143049e09541da88a500661c3c3558180809b0f1c305802100da00a40268063114a088410f803305de1aac09e8311018e38cc0b2872b001907de0b58319004201b40148375046a07dc03183b52376093c19d87510ea6447c3b791b307a6077211ac375046a07740c4820b055908d6188834f034907de18c837505a604cc8a1824f076a0cec3a8870f069607da0c6c2d3026609540c69231289a08d2104c06b004106de1da91ba835b4aa40d741799e0e0e84789416f87423bc20a0c8b1072645ca071c0e30282017418d8fac82833eac1d38fb281c74a242bc918d01c501b69be802b805601ae1c580168057050400b831100da05bc015809b00d62ab40d2940d08ed05be03580c680db04b40364141802e026c084802b00c2019c1b985b729fa1db40988e02826f0504382411d804a00ca04fd1e1013d04463a4828a8193032423540e39f02010e1ab8f86805700ac05c80ad01c6010c92883db05ee101a07bc40707b5038e021802b036e02e436183d880570e34021802b0d86209c10140ab8a7612749c080ab0a71010e9be802b025a02641c68043213e21a40f34043808602561878016808700ac0968099020a0e340aa816f01ee05e43c38ce30e2a20bc34e8337012900ae01583c727fe010c9ba80ad0576) (ReplayFast.packedGroup 6 0x1dfc0cd405580021dfc147402580aa00940009255051600043bf809080ab00940008151015200bc20483dc804b000492a8497004a053c1928855004500960009255092e0a2c146877f071201540a688670ba61a1c12a9451070600a401283b52952334c111846511b900961b8810900b248c42668025039d01560a9800124aa0a34145838906e21dfc24b80f102120154a2886850d0e00a402c8925099a009400b405991ba076c0c8932f098d01569a0841f019600740d540538456065c09c4015a13e478c00a4041a2ba0fda00ac01500a600840b6804080a7005c0298029025a00140e1801880a7005453b88e3023a01060378016807f0de409f4015a3c6005c00a806e805b102c0cd40158706398c006805f022600540df81c5005a0a3c02981d4802b398c00685b1078608e4293851d002a089437c8276802b398c006805f280a00540a5814f016e02748d3801e802b0154731800d0082501402f811b078601641468015257601f419a8cc904ba0004014803f01490166731800d078608e428e85b100be046c13b85e50452014c19a80d480ab0f0c0da93ff00aa047405983810bd901568f180cb0019010602f811301e2334c39a851d00a900960508173027d003600b80a1001a343c09f400d8042026c084942301410026020800b001200340128001004204fc47c812706c6005c7be830f03010036012800100160084004806d11f20032020c6bf252e0ecc0e68040804b01640058021019e002435b802500da01ac338806880d70b5426040258012002c02c80cf00660094035811d01d2042403d884711a2090a03dc8d1169501ae004800b019e00cc010813f00e22d2c32484b905361eaa012c0590016008400480252766049c1b18fa6804b0164067800b00660024035823103ba098c1ae802507e2075a035c059019e002c019800900c2019c0d49003039a074202cc0cf001600cc0108009007e0da45a5825100da03a4121884726fa08c201fc295070e0a62005c00b077e005c05080cf00b201ac07486b7007e030411382c906e601ea060c49b06d2025c1588197031501ee164820106321f4c03d405980d6002c1df80cf001201641e2813f0ce24ecc38e860b002e028406081a504320afc185850106f205dc2c6864905261e8c28c838305e1030611f821c80b304fc00583bf00d6033c00480cd018201640ee823107e2098a066c6b7019e186c4bb87851d06532c9b683da818303040ce81a5043207bc1498b4b0a0213c2060c169045e08fc15f400b819e002406086bf26aa05ec0c8838900150306067800900c6032c06b400b84e60b540e8800b1f7d01ae06680c1289200d406e8009019e0524066813f2892008c06082d501ca039c035801681cf04fc16a821903de163438381c880d7445488f876d00d60f3a072d449019a04fc0a4800901822d2c11880e7045d037600480c102925124066813f019e016406e80f1004603945a580e7824a090a072c0df05290376067800901af04fc0e882d503220d32066c0cd26fa033c06540cd818203c466980b30a3a054c35b80cd0d661ab409986670cda0582066d0931ba9030635e81e50a3a334c0314009819a169c06080cd0042026c031854d07961a5435b893103ce1fb42348dc7005e0022066c11b0d6e1fb49329209019a375401440cd8d6e076406787ed24ca04a42a686bd11ae08dc07b40c19cc61afc2a682110d2a150407340bf8a7e48342cd40558786501420a804700aa056c00080bf033502c676d8fa106523e8a04cc55f0da5006e35784c30af2026400d918c814f4db496c9341061102960529101014e43e2052c0a5014e0e9c05840a5814a0c8c1948f18816305e478840a786a60d5c1938f0a814b43ec884805d1e2502662bd846a812b3bdc1a98ef281273be40b78ef68123417c83d805d1dfd007e00f809120b20c848324091871e0d1c829406f80de025c084808588f20ac2037c10900de0f0ca0f813f00fe00849ff80ca80ff0424a0f813f00563afc158406f855601bc09e802280df0184084806302fa0064158855d193e086c34e8337116e3aa465994b70b82057408580d680c7005c0678099213e1adc9d9806f0042049c1b18f8c808305ec053403f9d06388403f864a806b06cc07581d68063162c9988e78803f418482a832720dd002610883b70425001e1dc83b1064e0e8486b4005893200060008491092a001400480fb004100162489379002e000424a849100424de404d802900e200140048061000e0064248849500424de404d802906f200241ea876d000a4e8432092d50d11001e0108e8d213e033c0208093006619442ee4005892a12440109379002e1adc00c86290c4e002404d802907aa1db43b7875322464e9c1bc800500ce0e0c8638e1f2196432497782450b72179c2ca87eb23261ffc322831d067e0cf41c881750566001a002c37906ee00143428687003e38d486f90e921d643bc87682450542179c2e0865502bd007e97790f30fd61fbc8c782a121ca438471790e30caa165412285e70ffd00168638063218900069bc803f076a00c4002849100020a741e38207003e055c8a882ff0c4e040a00fc491001200a40759032800300fc00f80310052001400484950922411c31386290002343c00b4001a07a40fc2ca90410bce0aac2dc90af0fd61fbc8c787e92256)) (q (ReplayFast.packedGroup 6 0x18b430580191caa00d400c403b9a1e2d2a01ac01500c200d401f8ea8806b00d401d40558bee008c026cc9f0d3d00ee3058023193e139201ac0350076013413680f4809b00d41b885c4807700540304035804e0034010802b80120312013c13f002a00ea00fd4a90ea9005600680210012005400f802702b2056c146895b051d009e00f800d00424de40048015016e02cc01a904d20920bf4825401f801a008400f835b00120e3401381c104c20424042802a804f0034010801f002a015401380a9050a152c02680090236044c0a585e5083a04342528393073e241c167857f0c61009e004815902b6009c04f8630804f05643428875015e009c2f24055801208dc05b80df1a0e1a141838158803f00340108009002a046c00f80b701be056408b81af03f245a4088401f80aa0034010800907ce007c20480278152009a02ac579001a00840048055016e06b40ac4055801a008400a804d0af615e4004811b00aa16ac911405587b604ac057404d80121adc06781e7046e0f9c17383da8057067c160400da6f2005c03f8017025a034c09f807100c204b4006802b1102028c00b402b802a00ac35b812d002e034c09f837907a61db4418803300324d7c033402b802e00ac026812d0b4e005409f80eb07a61db400c91eb0ca21a243208d6c80a70d4409b404d8056013409f402baa1e1904015921b002d014677482bd07c1013e04483e103c2077a018c08f116500b6a4f918c804f01440ad401d81b62e5406c8ae2800b007415d8004803b001465b801c804b242c78d401d803a002406780050002178c012822d024e12140168031004e2f4a018c005003a009400480cf006600b400085e3045a049c0188ab70f0e1c2c88f8d4b0ee22ee2018c001090a009e083830f11660224058802706e20152016cbc3185a20145694025800a1dc400e800913a600244f889e3019e02d4019401d800a44dc0678029001200cc0d08001070e08b400e88731fe9007600280010bc603dc6a28005800a0026027849700a6005c0048497004619ec0184009892e014c00e80250012046c016800100c201640c781bd027209a427c82b5005203e4032850f0401016624b802500ce125c00e80530236018400480590212006402f82b5002d017e084811b00c204b417984f9018600a202cc497003a00b4029811b00c20024096800100b20bcc06384f90a1e00a4032822680b3125c0168053023600940048001003200ec36a802900ca0872029c49700a60ea424b801d012e014c24b803100c2398c084839d0045014e018849700b20074105805f12d6025c8d780531045017e0188497003a042423c809680b3125c8f180668063125c158402d892e0ac42428001003a125c016803100b225ac0844031890a000400e8497005a00c4731810900b3028404b819701c2120a018c497006200740338097235e208c030820b00a7008c149832e8063478c016c031005a00a2027c497003a025a018c4970062046c012803b802e019c27c80608063125c00e82b1012e008c33d8016805b000401640258ff600a40129379092e007400b80311a1e061a018c497023600249bc80170062189c030803b07a60dc402791af10464c8400c404f8b2e04e201dc76d223e0adc1194031892e000408d800926f2009400b8167005200c46878252806300c40298197169646bc41184df0dc900c60508029052a03ba012c001006200ec19283c1125e092c09a857b004a0a5c0278a5b050d0096018803b092e009408d8029021204b413687fd19ca02a41c183a5191e335c0b882171f863f147e68f7106f20c52027c38504c900ee0188025003a00040a994ff118a00ec07e8051033500ee4ff80318782000401d83a505ea00c42e993c0807704641e08001068a00c60a7800104da01a2012c53f004a05340c18224804b1ff429f820f0012046c0008497072e0eac15182a508d600c40a8814d01da445c05f8279004a029c2a784c3033500c61cb9494804b05fc0e384e7010d002624b80090c36009401d93ed0e0a018c0a683e2804b00941528497003a1adc30d83c900121acc31585270a3a534a012c3c90c3600049c68345022a125c0048e15029e046c35b836f058a0b540e88ee91fee0d5c7f9401d804a189c2b38001003a00b605993b11baa1dfc92a819a803b0094312801d005a000492a8059004a189424b828f05a60dc406880f1021253f400b402d82a2250200ec025000200740a880a90e6600bc20483da803b00b4012862500020a34145825707061dfc12a801d041e03c41da94a919a6088c02788a1026600c428e9213258e13ea00ec0290002066c9638083003a076a016c0250c4e189400092d9005a017c034c0590515017e24b802500024b64313862502a202a401782d308120a1402f801700de01a202fc497002a00d4828402d81e252a444f802f05a600b41428900804b125c000802500be054401780a908120aac0a7806d025a01ac81b90651e6e419c7c082e5017a21748148281203101b61818281028101ae0368327206a416c0358f7e80db41f47c3903d00d70b94011406983a20b547f98ff7064e3fc202fc0250002125c02f802903361dfc02a828b070601a4084806d0bee01aa036c2d311b6053494491730af245fc00e808103b501ae0b8849280d30bac0788ca1005e102202fd3b100b3) (q (ReplayFast.packedGroup 6 0x4de4000800300ba00140008003002a1dfc0148757051601c4035907500da3be2001c005002a00240008661064a000c005802d000e004405d8075001d0046002801500120004330800300160c94016800719ca4904007c0670079001e0028015001200043308325000e0b640148033070e068400780bb124601244398f2b1ffe245c806400f870e016c03a900720123454806400b802a00240008021008e0e6410a804b003a1024315864d001e03fa003c0150052000400480070096007405d803300ea0e1c6554003802a00240008021000a198419280470052002c0018007042a012c00e8409017600cc3268075070e3404007c693070619fa005c0150012000401080050cc20c9448583db0efe0e6431582d3007d000e004800500062cc44d98311160d001600a802900020024093800b001e0014012801326f22c441da8011008201e403b8075005a1dfc00e828900660e0c1c383431eed0046004801300020054014801b011e002c107812719163b84771835307423b7c0088edc804b4de40028001002a00a400d808f090a2cc400981470dfa1dcc1ea4013802a00a4000800b0012004a002c01b000a009448c9379002a00a4000808f090a00ac0a38c3d17c61bf43b98d8a8057006c002802526f219f461e4025a6f2006c00a80290002023c0058485004a0ed4015814301a200ea015c0150052041c47f8bd300561db43b7883122461aa4353869d0fb21a7a015cecd0f1d0096004801b26f200540148001011e1214012947b006223fc49e81f117a500960128b7f061e2d82012c311061a2f0a00dc009136600240028a130012002c00a80290002004c9bc80250466447c3b68719224654649b740138042013c83d83870035002e004800b26f20094009899e804b00244f84013802a0e6a005c00900020054014800b0026023c77b890b1e7604c481d4013870e0a5400d8013004200e2005c00b0012049c0008cfd19fe0044030400b801601340048127002a00a40008025141e0e1c7c240259f0200740218ed8803b01a410a400b8016034402680010056012c204802f0039002e0268009024e015400a8029000200240128f1b19d24c6c72892890af6032400580e3141e0e1c770402580020054004802480ab00240938015005200040478f1b12163b62026c009024e0004016c06f1efd00ae00080150052023c00481271db1009e2c285e1052100560158027004200b41c686910d264db40328014805b0e340108693005a012c9c8402d804e49441ed4027804e008401b8021005600b42d7950e805b0164010802b009a00b4101404d80b20054010802b0376463441085850af2193a016c027009a00dc031805f03fa19cc016403f84f600fa029c06b1df1006e3da8a0e80270d045a540118d1a009c00d8055002600448c684d70af2101425e80528037006c8d34071a4aa1084145406f9f020c9c7c3406d83da0d540f481e3063643dc7f38ce72015002e0138023093a002c00b405d8126017418d83a720ad017683a805d20b101ae04a831b06ae418a034c0270046247a032d12f0409016603280b9015a102420383e900b101961c680b90042019434884ef07b501867bf8f8507423e1a02cc061093a07cc02c400b8132002a033c3d1001501961ec800a80c70ef40054061aa52002a02fc3df001501661dd800a80af02ac005405586fe002a029c33900150146157800a809f1b5c005404d9ab6002a01ec03d0015011e15d800a808b35c4005403f99be002a01dd343001500e69de800a806f4d5c0054035a4c6002a015d22f0015009e2a1800a804714ec00540218d86002a00fc547001500662b2800a802f158c005400f8a7a002a006c00b0a56148c2b18535075a14c4000809880070ed4006800300161b0c1238669008a04ea001c00b001a000c137826d111e4e1c01c83b505b614f488b800b0a8645f400f400d8016000c16d826d270e00e40e8802904e209bc1da829d002e003c0ab82fb0b6a202c0064017801609b415d827105060062001c00b243a002c2488003002d007e0c984f4802f0ed414e880b00161b5c1f280148007002c1da9387053a0b6c29e822924d20bfc1e4800b05b64e1c1da853d045249a4181801723760a1400140178016051431185648007002c1da853d045203cc9c38039002e000c00f922f0175007e03984110033002c36182d6802f002c0018017270e00e429e85430032011c0c984f31032158200cc00b076a4e3a00bc00b270e00e41da82db0a7a32e48b2401588ba066a007c04f00a100360068423033500368b6845c801700340108017004e0e0c005877b03fe09b400783e50512092c2d68052801702340058019004e0e0c00b85f7007619d413a836b0332005400f805710464a7c34d401f807e00d200ac027070600ec33a827506d60034010803705120234005802b0032005c2fb8015059a0b2c011804d003e0b0a01dc08d00160034010802b0032009c00b85f700aa0584014892f0046013400a803a80ab023400b85f71946023401f808d0016006402a8016807f00540d2830b057d00d600a83d50eda447c88a80608017009c1c1800d004223f40054027801a0084015808d079a009a00bc00d0042002431886c5002e005401a8060801f19dc1c1800f04da496c18f8037128d00d60068021001218c435b802b0d8a) (ReplayFast.packedGroup 3 0x8400c8003003e001c00080150052001404780890012008401b805101160834006800b0b5e3fa41d38fe2801b0c6c7e6400b80423fa4344835710423f92002c005000f000c0108044800b0004002800724a21a3402e40078002005400480050066000c00f80070046008400b400780520e1c0058ef6800b000c00f8001004200dc0028007001708541ed4007800a000402940058042000c00f80370002009c002800705da52243154007801a000c00f82110002005400480351ade1b442e989670552015c27a816304190016001801f00024c9ca7792c68007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34209 : (runProg 6 (evenMask 217) (s34209,get4 s34209 0) p34209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 51] [12] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  intro h16 h26 h31 h39 h46 h47 h56 h62 h64 h80 h84 h88 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u90 := (R u26 Z1307 26)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u26 Z1507 26) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s34209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R Z7314 u116 116),(R u1 Z3 1)⟩,⟨(R Z615 u108 108),Z4863,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1752,(R (R Z5664 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u62 Z2754 62),Z6416,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z128 65),Z4079,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),(R u65 Z128 65)⟩,⟨(R u84 Z1018 84),(R Z5023 u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1949 u46 46),Z5846,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u124 Z3079 124),(R Z6566 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z300,(R (R Z4390 u39 39) u103 103),(R (R Z7748 u108 108) u116 116),Z300⟩,⟨(R Z1196 u88 88),Z5211,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2246,Z6114,Z2246,Z2246⟩,⟨Z3413,(R Z6818 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z489,Z4737,Z489,Z489⟩,⟨(R u84 Z1447 84),Z5457,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u113 Z2510 113),Z6276,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3641,(R (R Z7073 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R (R Z7406 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z715,(R Z4912 u102 102),Z715,Z715⟩,⟨(R Z1814 u103 103),Z5701,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2839 u103 103),(R Z6452 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u84 Z175 84),Z4123,Z7513,(R u84 Z175 84)⟩,⟨(R u93 Z1077 93),Z5072,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2116 109),Z5994,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R Z6604 u108 108),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨Z347,(R (R Z4523 u39 39) u103 103),Z347,Z347⟩,⟨(R u93 Z1293 93),Z5247,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2315 109),Z6149,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3467,Z6896,Z3467,Z3467⟩⟩,⟨⟨Z519,Z4761,Z519,Z519⟩,⟨(R u93 Z1491 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2529 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3690,(R Z7108 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3976,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4957 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1831,Z5733,Z1831,Z1831⟩,⟨Z2946,(R Z6482 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z201 1),Z4195,(R Z7629 u64 64),(R u1 Z201 1)⟩,⟨(R Z1117 u30 30),Z5127,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2179,(R (R Z6042 u16 16) u80 80),Z2179,Z2179⟩,⟨Z3300,(R Z6656 u116 116),Z3300,Z3300⟩⟩,⟨⟨Z372,Z4587,Z372,Z372⟩,⟨(R (R u26 Z1332 26) u30 30),(R (R (R Z5277 u39 39) u102 102) u103 103),(R (R u26 Z1332 26) u30 30),(R (R u26 Z1332 26) u30 30)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6188 u88 88),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3528,(R (R Z6944 u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z551,(R Z4804 u102 102),Z551,Z551⟩,⟨(R u93 Z1590 93),(R Z5533 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2586 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3732,(R (R Z7188 u16 16) u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4018 u39 39) u103 103),(R (R Z7453 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z954,(R (R Z4994 u39 39) u103 103),Z954,Z954⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R (R Z5790 u39 39) u102 102) u103 103),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z3020 u60 60),Z6534,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z267,Z4327,(R (R Z7668 u88 88) u108 108),Z267⟩,⟨Z1154,Z5156,Z1154,Z1154⟩,⟨(R Z2210 u47 47),(R Z6076 u108 108),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3333,(R Z6741 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4629 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,(R (R Z5423 u39 39) u103 103),Z1402,Z1402⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6236 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3578,Z6996,Z3578,Z3578⟩⟩,⟨⟨Z573,(R Z4840 u102 102),Z573,Z573⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5561 u39 39) u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6378 u116 116),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3769,(R (R Z7237 u64 64) u88 88),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3824,(R Z7363 u108 108),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4871 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1761 u102 102),(R Z5674 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6424 u108 108),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z141,(R Z4086 u102 102),(R (R Z7486 u16 16) u80 80),Z141⟩,⟨(R (R (R u84 Z1037 84) u88 88) u116 116),(R (R Z5031 u39 39) u103 103),(R (R (R u84 Z1037 84) u88 88) u116 116),(R (R (R u84 Z1037 84) u88 88) u116 116)⟩,⟨Z2043,Z5958,Z2043,Z2043⟩,⟨(R u124 (R (R Z3099 u108 108) u116 116) 124),(R Z6574 u108 108),(R u124 (R (R Z3099 u108 108) u116 116) 124),(R u124 (R (R Z3099 u108 108) u116 116) 124)⟩⟩,⟨⟨Z314,Z4418,(R (R Z7776 u108 108) u116 116),Z314⟩,⟨Z1200,Z5216,Z1200,Z1200⟩,⟨Z2253,(R Z6122 u88 88),Z2253,Z2253⟩,⟨Z3434,Z6840,Z3434,Z3434⟩⟩,⟨⟨Z500,(R Z4742 u102 102),Z500,Z500⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5464 u102 102),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u113 Z2514 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3647,(R (R Z7078 u16 16) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R (R Z7414 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z721 u80 80),Z4920,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1819,Z5711,Z1819,Z1819⟩,⟨(R u120 Z2880 120),(R Z6460 u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u84 Z179 84),Z4134,(R Z7532 u108 108),(R u84 Z179 84)⟩,⟨Z1091,Z5092,Z1091,Z1091⟩,⟨Z2136,(R Z6002 u108 108),Z2136,Z2136⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),Z6614,(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z351 u103 103),Z4531,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u26 Z1310 26),Z5253,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 Z2319 109),Z6156,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3495,(R Z6920 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z531,Z4770,Z531,Z531⟩,⟨(R u93 Z1496 93),Z5489,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3713,(R (R Z7117 u64 64) u88 88),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3983,(R (R Z7436 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4961,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1835,Z5746,Z1835,Z1835⟩,⟨(R u62 (R u26 Z2965 26) 62),Z6494,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4215,(R Z7638 u88 88),(R u65 Z227 65)⟩,⟨Z1138,Z5131,Z1138,Z1138⟩,⟨(R Z2184 u108 108),Z6050,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u120 Z3310 120),(R Z6664 u116 116),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4592 u39 39) u102 102) u103 103),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1368,(R Z5284 u102 102),Z1368,Z1368⟩,⟨(R u109 Z2420 109),Z6196,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3545,(R Z6959 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z557,Z4812,Z557,Z557⟩,⟨(R u93 Z1594 93),Z5537,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2590 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3739,(R (R Z7194 u16 16) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4026,(R (R Z7459 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z959 u20 20),(R Z5003 u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z1917 109),(R Z5797 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z3028 124),(R Z6542 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z276,(R Z4335 u102 102),(R (R Z7673 u88 88) u116 116),Z276⟩,⟨Z1161,(R Z5164 u102 102),Z1161,Z1161⟩,⟨Z2231,Z6084,Z2231,Z2231⟩,⟨Z3340,(R (R Z6764 u16 16) u80 80),Z3340,Z3340⟩⟩,⟨⟨Z455,(R (R Z4647 u39 39) u103 103),Z455,Z455⟩,⟨Z1409,Z5430,Z1409,Z1409⟩,⟨(R u49 Z2490 49),(R Z6246 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3596,(R Z7009 u108 108),Z3596,Z3596⟩⟩,⟨⟨Z580,Z4844,Z580,Z580⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5571,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2687 49),Z6386,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3793,(R (R Z7272 u108 108) u116 116),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3852,(R (R Z7398 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4878 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1786 u39 39),(R (R Z5681 u39 39) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6432,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z4092 u39 39) u103 103),(R Z7495 u116 116),(R Z162 u20 20)⟩,⟨Z1042,Z5042,Z1042,Z1042⟩,⟨(R u120 Z2073 120),(R (R Z5972 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u124 (R (R Z3103 u108 108) u116 116) 124),Z6582,(R u124 (R (R Z3103 u108 108) u116 116) 124),(R u124 (R (R Z3103 u108 108) u116 116) 124)⟩⟩,⟨⟨(R Z325 u39 39),Z4486,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1215,Z5224,Z1215,Z1215⟩,⟨(R Z2263 u60 60),Z6134,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3455,(R Z6849 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R Z508 u90 90),Z4751,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),Z5468,(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61)⟩,⟨(R u113 Z2521 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3665,Z7084,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z4928 u102 102),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1823,(R Z5719 u102 102),Z1823,Z1823⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R (R Z6466 u88 88) u108 108),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4155 u102 102),(R Z7554 u116 116),(R u84 Z183 84)⟩,⟨Z1099,Z5103,Z1099,Z1099⟩,⟨Z2152,Z6012,Z2152,Z2152⟩,⟨Z3260,(R (R Z6630 u108 108) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z356,(R Z4556 u102 102),Z356,Z356⟩,⟨(R u26 Z1317 26),(R (R Z5260 u39 39) u103 103),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 Z2323 109),(R Z6165 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3501,(R (R Z6933 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z542,(R Z4775 u102 102),Z542,Z542⟩,⟨(R u93 Z1528 93),Z5502,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2557 113),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3719,(R Z7145 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3993,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z68 65)⟩,⟨(R u26 Z903 26),(R Z4970 u102 102),(R u26 Z903 26),(R u26 Z903 26)⟩,⟨Z1845,(R Z5760 u102 102),Z1845,Z1845⟩,⟨Z2999,Z6502,Z2999,Z2999⟩⟩,⟨⟨Z247,Z4226,(R (R Z7645 u88 88) u108 108),Z247⟩,⟨(R Z1143 u88 88),(R Z5139 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2189,Z6060,Z2189,Z2189⟩,⟨Z3320,Z6680,Z3320,Z3320⟩⟩,⟨⟨Z392,(R Z4596 u102 102),Z392,Z392⟩,⟨Z1380,(R (R Z5291 u39 39) u103 103),Z1380,Z1380⟩,⟨Z2435,(R Z6206 u108 108),Z2435,Z2435⟩,⟨Z3563,(R Z6970 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z561,(R Z4817 u102 102),Z561,Z561⟩,⟨(R (R (R Z1628 u30 30) u31 31) u64 64),Z5546,(R (R (R Z1628 u30 30) u31 31) u64 64),(R (R (R Z1628 u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2614 113),Z6358,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3759,(R (R Z7199 u16 16) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z113,Z4047,(R (R Z7466 u16 16) u80 80),Z113⟩,⟨(R u84 Z969 84),Z5007,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1930,(R Z5810 u102 102),Z1930,Z1930⟩,⟨(R u124 Z3032 124),Z6550,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z287,(R (R Z4340 u39 39) u103 103),(R (R (R Z7677 u64 64) u88 88) u116 116),Z287⟩,⟨(R Z1170 u31 31),(R (R Z5171 u39 39) u103 103),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨(R Z2236 u108 108),Z6092,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3357,(R (R Z6783 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u26 Z471 26),Z4654,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1413,(R (R Z5446 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u49 Z2498 49),Z6256,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3616,(R (R Z7038 u16 16) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4851 u39 39) u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5653,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2719 113),Z6394,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3799,(R (R Z7297 u16 16) u80 80),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3856,(R (R Z7402 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z4897,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1800,Z5688,Z1800,Z1800⟩,⟨(R u120 Z2820 120),Z6440,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z166 u20 20),Z4118,(R (R Z7506 u88 88) u116 116),(R Z166 u20 20)⟩,⟨(R u29 Z1057 29),Z5062,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z5982 u88 88),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6592,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z332,Z4515,Z332,Z332⟩,⟨(R u29 (R u26 Z1255 26) 29),Z5228,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R u45 Z2308 45),(R Z6142 u108 108),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3462,(R (R Z6863 u108 108) u116 116),Z3462,Z3462⟩⟩,⟨⟨Z512,Z4757,Z512,Z512⟩,⟨(R u93 Z1487 93),(R Z5475 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2525 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3674,(R Z7089 u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R (R (R Z7426 u16 16) u80 80) u88 88),(R u1 Z40 1)⟩,⟨(R Z773 u80 80),Z4952,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1827,(R (R Z5726 u39 39) u103 103),Z1827,Z1827⟩,⟨(R u113 Z2928 113),(R (R Z6472 u88 88) u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4159 u39 39) u103 103),(R (R Z7571 u88 88) u108 108),(R u84 Z187 84)⟩,⟨Z1108,Z5108,Z1108,Z1108⟩,⟨(R Z2159 u46 46),Z6024,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3296 124),(R Z6640 u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z363,Z4562,Z363,Z363⟩,⟨(R u26 Z1327 26),Z5267,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 Z2328 109),Z6180,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3517,(R (R Z6938 u16 16) u80 80),Z3517,Z3517⟩⟩,⟨⟨Z546,Z4783,Z546,Z546⟩,⟨(R u93 Z1580 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2576 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3726,(R Z7169 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z87,(R Z4014 u102 102),(R (R (R Z7447 u16 16) u80 80) u116 116),Z87⟩,⟨(R u84 Z925 84),Z4978,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z5767 u39 39) u103 103),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z3016,Z6518,Z3016,Z3016⟩⟩,⟨⟨Z261,Z4251,(R (R Z7654 u88 88) u116 116),Z261⟩,⟨Z1148,Z5143,Z1148,Z1148⟩,⟨Z2198,Z6068,Z2198,Z2198⟩,⟨Z3325,(R (R Z6733 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4620 u102 102),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1386 u31 31),Z5302,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6218,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3572,(R Z6977 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z565,Z4821,Z565,Z565⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5554 u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2626 u116 116),Z6366,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3763,(R Z7208 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,(R (R (R Z7472 u16 16) u80 80) u108 108),(R u65 Z118 65)⟩,⟨Z979,Z5014,Z979,Z979⟩,⟨Z1943,(R (R Z5823 u39 39) u103 103),Z1943,Z1943⟩,⟨Z3037,Z6558,Z3037,Z3037⟩⟩,⟨⟨(R Z296 u102 102),Z4374,(R Z7734 u108 108),(R Z296 u102 102)⟩,⟨Z1191,Z5178,Z1191,Z1191⟩,⟨(R Z2240 u108 108),Z6106,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3385,(R (R (R Z6787 u16 16) u80 80) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u26 Z476 26),Z4691,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u26 Z1425 26),Z5453,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u113 Z2506 113),(R Z6266 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3620,(R (R Z7068 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨Z605,(R Z4859 u102 102),Z605,Z605⟩,⟨Z1734,Z5657,Z1734,Z1734⟩,⟨(R u62 Z2742 62),Z6408,(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3811,(R (R Z7305 u16 16) u80 80),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3821,(R (R Z7336 u88 88) u108 108),(R u1 Z4 1)⟩,⟨(R (R Z616 u80 80) u108 108),Z4867,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1753,Z5666,Z1753,Z1753⟩,⟨(R Z2757 u56 56),Z6418,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z129 65),Z4083,(R (R Z7480 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u84 Z1023 84),(R Z5028 u102 102),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1950 u46 46),Z5856,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u124 Z3082 124),(R Z6568 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z302,(R (R Z4392 u39 39) u103 103),(R (R Z7753 u64 64) u108 108),Z302⟩,⟨(R Z1197 u88 88),Z5212,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2247,Z6116,Z2247,Z2247⟩,⟨Z3427,(R (R Z6822 u88 88) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z492,Z4739,Z492,Z492⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5458,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u113 Z2511 113),Z6280,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3642,(R (R Z7074 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R (R Z7409 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z718 u80 80),(R (R Z4913 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1815,(R Z5708 u102 102),Z1815,Z1815⟩,⟨(R u120 Z2868 120),(R Z6454 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z176,Z4130,(R Z7516 u116 116),Z176⟩,⟨(R u93 Z1082 93),Z5088,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2121 109),Z5996,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3211,(R Z6606 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4524 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1299 93),(R Z5249 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2316 109),Z6150,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3488,(R (R Z6902 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z522,Z4763,Z522,Z522⟩,⟨(R u93 Z1492 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2530 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3707,(R Z7109 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3978,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4958 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1832,Z5737,Z1832,Z1832⟩,⟨(R u62 Z2952 62),(R Z6484 u88 88),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u1 Z206 1),Z4198,(R Z7633 u88 88),(R u1 Z206 1)⟩,⟨(R Z1119 u30 30),Z5128,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2180,(R (R Z6044 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z6658 u116 116),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4589 u39 39) u102 102) u103 103),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R u26 Z1333 26) u30 30),(R Z5278 u102 102),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u109 Z2409 109),Z6190,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3531,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z554,(R (R Z4805 u39 39) u103 103),Z554,Z554⟩,⟨(R u93 Z1591 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2587 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3733,(R (R Z7189 u16 16) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4019 u39 39) u103 103),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u1 Z92 1)⟩,⟨Z955,Z4997,Z955,Z955⟩,⟨Z1871,(R (R (R Z5791 u39 39) u102 102) u103 103),Z1871,Z1871⟩,⟨(R Z3021 u60 60),Z6536,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z268,Z4330,(R (R Z7669 u88 88) u108 108),Z268⟩,⟨Z1155,(R (R (R Z5157 u39 39) u102 102) u103 103),Z1155,Z1155⟩,⟨(R Z2211 u47 47),(R Z6078 u116 116),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3335,(R Z6742 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4630 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,Z5424,Z1406,Z1406⟩,⟨(R (R Z2484 u80 80) u108 108),Z6238,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3579,(R Z7000 u64 64),Z3579,Z3579⟩⟩,⟨⟨Z574,(R (R Z4841 u39 39) u103 103),Z574,Z574⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5565 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6380 u116 116),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3771,(R Z7250 u108 108),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R Z7364 u116 116),(R u1 Z15 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4875 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1762,(R Z5675 u102 102),Z1762,Z1762⟩,⟨Z2787,(R Z6426 u116 116),Z2787,Z2787⟩⟩,⟨⟨Z146,(R Z4087 u102 102),(R (R (R Z7487 u16 16) u64 64) u80 80),Z146⟩,⟨(R (R (R u84 Z1038 84) u88 88) u116 116),(R (R Z5035 u39 39) u103 103),(R (R (R u84 Z1038 84) u88 88) u116 116),(R (R (R u84 Z1038 84) u88 88) u116 116)⟩,⟨Z2045,Z5960,Z2045,Z2045⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z6576 u108 108),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z317,Z4420,(R (R Z7781 u64 64) u108 108),Z317⟩,⟨Z1203,Z5217,Z1203,Z1203⟩,⟨Z2255,Z6128,Z2255,Z2255⟩,⟨Z3451,(R Z6841 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z503,(R (R Z4743 u39 39) u103 103),Z503,Z503⟩,⟨(R u124 Z1458 124),(R (R Z5465 u39 39) u103 103),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2515 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3649,(R (R Z7080 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R (R (R Z7416 u16 16) u80 80) u108 108),(R u65 Z32 65)⟩,⟨Z722,Z4922,Z722,Z722⟩,⟨Z1820,Z5712,Z1820,Z1820⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R Z6462 u88 88),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z180,Z4142,(R Z7533 u116 116),Z180⟩,⟨Z1095,(R Z5093 u102 102),Z1095,Z1095⟩,⟨Z2139,(R Z6004 u108 108),Z2139,Z2139⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),Z6616,(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨(R Z352 u103 103),Z4551,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u26 Z1311 26),Z5257,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 Z2320 109),Z6158,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3496,(R Z6925 u108 108),Z3496,Z3496⟩⟩,⟨⟨Z536,Z4772,Z536,Z536⟩,⟨(R u93 Z1497 93),Z5493,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3715,(R Z7130 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R (R (R Z7437 u16 16) u80 80) u108 108),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4965,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1836,(R (R (R Z5753 u39 39) u102 102) u103 103),Z1836,Z1836⟩,⟨(R u124 Z2975 124),Z6496,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4219 u102 102),(R Z7639 u88 88),(R u65 Z232 65)⟩,⟨Z1139,Z5132,Z1139,Z1139⟩,⟨(R Z2185 u108 108),Z6052,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3317,(R Z6666 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z380,(R Z4593 u102 102),Z380,Z380⟩,⟨Z1369,(R (R Z5285 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u109 Z2421 109),Z6198,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3546,Z6962,Z3546,Z3546⟩⟩,⟨⟨Z558,Z4814,Z558,Z558⟩,⟨(R u93 Z1595 93),Z5541,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2591 49),Z6350,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3741,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4027,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨(R Z960 u20 20),(R (R Z5004 u39 39) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5801 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u124 Z3029 124),(R Z6544 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z281,(R Z4336 u102 102),(R (R Z7674 u88 88) u116 116),Z281⟩,⟨Z1164,(R (R Z5165 u39 39) u103 103),Z1164,Z1164⟩,⟨Z2232,Z6086,Z2232,Z2232⟩,⟨Z3351,(R Z6767 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z459,(R (R Z4648 u39 39) u103 103),Z459,Z459⟩,⟨Z1410,Z5443,Z1410,Z1410⟩,⟨(R u49 Z2493 49),(R Z6248 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3613,(R (R Z7016 u108 108) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z581,Z4848,Z581,Z581⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5572,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2693 49),Z6388,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3794,(R (R Z7293 u16 16) u80 80),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3853,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4882 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1788 u39 39),(R (R Z5682 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 Z2815 120),Z6434,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z163,Z4094,(R Z7502 u88 88),Z163⟩,⟨(R u29 Z1044 29),Z5050,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2074,Z5974,Z2074,Z2074⟩,⟨(R u124 (R (R Z3104 u108 108) u116 116) 124),Z6584,(R u124 (R (R Z3104 u108 108) u116 116) 124),(R u124 (R (R Z3104 u108 108) u116 116) 124)⟩⟩,⟨⟨Z328,Z4491,Z328,Z328⟩,⟨(R (R Z1224 u20 20) u56 56),Z5225,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z2266 u60 60),Z6136,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3456,(R Z6850 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z509 u90 90),Z4753,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1484 93),Z5472,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2522,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2522,Z2522⟩,⟨Z3668,Z7085,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u1 Z37 1)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z4929 u39 39) u103 103),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1824,(R Z5720 u102 102),Z1824,Z1824⟩,⟨(R u49 Z2895 49),(R (R Z6468 u88 88) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4156 u102 102),(R Z7555 u116 116),(R u84 Z184 84)⟩,⟨Z1102,Z5104,Z1102,Z1102⟩,⟨Z2156,Z6014,Z2156,Z2156⟩,⟨Z3261,(R (R Z6632 u108 108) u116 116),Z3261,Z3261⟩⟩,⟨⟨Z357,(R (R Z4558 u39 39) u103 103),Z357,Z357⟩,⟨(R u26 Z1321 26),Z5261,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 Z2324 109),Z6170,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3503,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3503,Z3503⟩⟩,⟨⟨Z543,(R (R Z4776 u39 39) u103 103),Z543,Z543⟩,⟨(R u93 Z1529 93),Z5521,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2558 113),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3722,(R (R Z7152 u108 108) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3994,(R (R Z7444 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z906 u20 20),(R (R Z4971 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1848,(R (R Z5761 u39 39) u103 103),Z1848,Z1848⟩,⟨Z3011,(R Z6508 u108 108),Z3011,Z3011⟩⟩,⟨⟨Z249,Z4227,(R (R Z7646 u88 88) u116 116),Z249⟩,⟨(R Z1144 u88 88),(R (R Z5140 u39 39) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2192,Z6062,Z2192,Z2192⟩,⟨Z3321,Z6692,Z3321,Z3321⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4597 u102 102),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1381 u31 31),Z5293,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R Z6208 u108 108),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3564,(R Z6973 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z562,(R (R Z4818 u39 39) u103 103),Z562,Z562⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R (R Z5551 u39 39) u102 102) u103 103),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2615 113),Z6360,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3760,(R (R Z7200 u16 16) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4048,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨(R u84 Z970 84),Z5011,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1936,(R (R Z5817 u39 39) u103 103),Z1936,Z1936⟩,⟨(R u124 Z3033 124),Z6552,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z290,Z4342,(R Z7683 u88 88),Z290⟩,⟨(R Z1172 u31 31),Z5172,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R Z2237 u108 108),Z6094,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3359,(R (R Z6784 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z472,Z4656,Z472,Z472⟩,⟨(R u26 Z1414 26),Z5447,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u49 Z2500 49),Z6258,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3617,Z7039,Z3617,Z3617⟩⟩,⟨⟨Z593,Z4852,Z593,Z593⟩,⟨Z1712,(R Z5654 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2720 113),Z6396,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3800,(R (R Z7298 u16 16) u80 80),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3857,(R (R Z7403 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z4906,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1811,Z5692,Z1811,Z1811⟩,⟨(R u120 Z2822 120),Z6442,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z167 u20 20),Z4119,(R Z7510 u88 88),(R Z167 u20 20)⟩,⟨Z1065,(R Z5064 u102 102),Z1065,Z1065⟩,⟨(R u45 Z2084 45),Z5986,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z6594,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z334,(R Z4519 u102 102),Z334,Z334⟩,⟨(R u29 (R u26 Z1260 26) 29),Z5229,(R u29 (R u26 Z1260 26) 29),(R u29 (R u26 Z1260 26) 29)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R Z6144 u108 108),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3463,(R (R Z6886 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z513,Z4758,Z513,Z513⟩,⟨(R u93 Z1488 93),(R Z5476 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2526 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3675,Z7093,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R (R (R (R Z7427 u16 16) u80 80) u88 88) u108 108),(R u1 Z41 1)⟩,⟨(R Z774 u80 80),Z4954,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1828,(R (R Z5727 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2933 113),(R Z6474 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z189,Z4163,(R (R Z7577 u64 64) u88 88),Z189⟩,⟨Z1111,Z5109,Z1111,Z1111⟩,⟨(R Z2161 u46 46),Z6030,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3297 124),(R Z6644 u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z365,Z4563,Z365,Z365⟩,⟨(R (R u26 Z1328 26) u30 30),(R Z5268 u102 102),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u109 Z2356 109),Z6182,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3521,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z547,Z4801,Z547,Z547⟩,⟨(R u93 Z1581 93),Z5525,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2577 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3727,(R (R Z7173 u16 16) u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z88,(R Z4015 u102 102),(R (R Z7449 u16 16) u80 80),Z88⟩,⟨Z928,Z4991,Z928,Z928⟩,⟨(R Z1867 u116 116),Z5769,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3017,Z6520,Z3017,Z3017⟩⟩,⟨⟨Z262,Z4314,(R (R Z7660 u88 88) u108 108),Z262⟩,⟨Z1149,Z5147,Z1149,Z1149⟩,⟨Z2199,Z6070,Z2199,Z2199⟩,⟨Z3327,(R Z6736 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4623 u39 39) u103 103),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1391,Z5306,Z1391,Z1391⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6220,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3574,Z6992,Z3574,Z3574⟩⟩,⟨⟨Z567,Z4825,Z567,Z567⟩,⟨(R Z1655 u80 80),(R Z5558 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6368,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3764,(R Z7209 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4055,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u65 Z125 65)⟩,⟨Z980,Z5020,Z980,Z980⟩,⟨(R Z1945 u46 46),(R (R Z5827 u39 39) u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3042,Z6560,Z3042,Z3042⟩⟩,⟨⟨(R Z297 u102 102),(R Z4386 u102 102),(R Z7735 u116 116),(R Z297 u102 102)⟩,⟨Z1192,Z5186,Z1192,Z1192⟩,⟨Z2241,Z6108,Z2241,Z2241⟩,⟨Z3390,(R (R Z6788 u16 16) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u26 Z478 26),Z4733,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u84 Z1444 84),Z5454,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2507 113),(R Z6268 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3633,(R (R Z7069 u16 16) u80 80),Z3633,Z3633⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4860 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1735,Z5658,Z1735,Z1735⟩,⟨(R u62 Z2743 62),Z6410,(R u62 Z2743 62),(R u62 Z2743 62)⟩,⟨Z3813,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3822,(R Z7352 u64 64),(R u1 Z9 1)⟩,⟨(R (R Z617 u80 80) u108 108),(R (R (R Z4868 u39 39) u102 102) u103 103),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1759 u102 102),(R (R (R Z5672 u39 39) u102 102) u103 103),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 Z2764 120),Z6420,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z130 65),Z4084,(R (R Z7481 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u84 Z1029 84),(R (R Z5029 u39 39) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2030,Z5954,Z2030,Z2030⟩,⟨(R u124 Z3085 124),Z6570,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z305,Z4393,(R Z7769 u108 108),Z305⟩,⟨(R Z1198 u88 88),(R Z5213 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2249,Z6118,Z2249,Z2249⟩,⟨Z3430,(R (R Z6823 u88 88) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z496,Z4740,Z496,Z496⟩,⟨(R u124 Z1449 124),Z5459,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2512 113),Z6284,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3644,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R Z719 u80 80),Z4915,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1817 u103 103),(R (R Z5709 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2869 120),(R Z6456 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u84 Z177 84),Z4131,Z7522,(R u84 Z177 84)⟩,⟨(R u93 Z1083 93),Z5090,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2122 109),Z5998,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6608 u116 116),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z349 u103 103),Z4525,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1304 u90 90),(R (R Z5250 u39 39) u103 103),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 Z2317 109),Z6152,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3489,(R Z6916 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z524,Z4767,Z524,Z524⟩,⟨(R u93 Z1493 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2531 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3708,(R Z7110 u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3979,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4959,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,Z5738,Z1833,Z1833⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z6486 u88 88),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u1 Z207 1),Z4207,(R (R Z7636 u88 88) u108 108),(R u1 Z207 1)⟩,⟨(R Z1120 u30 30),(R Z5129 u102 102),(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z2182,Z6046,Z2182,Z2182⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z6660 u116 116),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4590 u39 39) u102 102) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1360,(R Z5279 u102 102),Z1360,Z1360⟩,⟨(R u109 Z2411 109),Z6192,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3536,Z6950,Z3536,Z3536⟩⟩,⟨⟨Z555,Z4806,Z555,Z555⟩,⟨(R u93 Z1592 93),Z5535,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2588 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3735,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4023,(R (R (R Z7455 u16 16) u80 80) u116 116),(R u1 Z99 1)⟩,⟨(R Z957 u20 20),Z5001,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u45 Z1879 45),(R (R (R Z5795 u39 39) u102 102) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z3023 u60 60),Z6538,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z270,Z4332,(R (R Z7671 u88 88) u108 108),Z270⟩,⟨Z1158,(R Z5159 u102 102),Z1158,Z1158⟩,⟨Z2213,(R Z6080 u116 116),Z2213,Z2213⟩,⟨Z3337,(R (R Z6749 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4631 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,Z5425,Z1407,Z1407⟩,⟨(R (R Z2486 u80 80) u108 108),Z6240,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3589,Z7004,Z3589,Z3589⟩⟩,⟨⟨Z575,Z4842,Z575,Z575⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5566,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6382,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3773,(R Z7258 u108 108),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R (R Z7377 u108 108) u116 116),(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z4876 u39 39) u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1763 u102 102),(R Z5679 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2802,(R Z6428 u116 116),Z2802,Z2802⟩⟩,⟨⟨Z148,(R (R Z4089 u39 39) u103 103),Z7490,Z148⟩,⟨(R (R (R u84 Z1040 84) u88 88) u116 116),Z5037,(R (R (R u84 Z1040 84) u88 88) u116 116),(R (R (R u84 Z1040 84) u88 88) u116 116)⟩,⟨Z2048,Z5962,Z2048,Z2048⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z6578 u116 116),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z321,Z4475,(R (R Z7797 u108 108) u116 116),Z321⟩,⟨Z1204,Z5221,Z1204,Z1204⟩,⟨Z2257,Z6130,Z2257,Z2257⟩,⟨Z3452,(R Z6842 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R Z506 u90 90),Z4744,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5466,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u113 Z2517 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3651,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R (R Z7419 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z724,Z4923,Z724,Z724⟩,⟨Z1821,(R (R (R Z5717 u39 39) u102 102) u103 103),Z1821,Z1821⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R Z6464 u88 88),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u84 Z181 84),Z4151,Z7537,(R u84 Z181 84)⟩,⟨Z1096,(R (R Z5094 u39 39) u103 103),Z1096,Z1096⟩,⟨Z2150,(R Z6008 u116 116),Z2150,Z2150⟩,⟨Z3258,Z6620,Z3258,Z3258⟩⟩,⟨⟨Z353,(R Z4554 u102 102),Z353,Z353⟩,⟨(R u26 Z1315 26),Z5258,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 Z2321 109),Z6162,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3498,(R Z6931 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z539,Z4773,Z539,Z539⟩,⟨(R u93 Z1498 93),Z5494,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3716,(R Z7131 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3991,(R (R (R Z7438 u16 16) u80 80) u116 116),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4967,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R Z5754 u102 102),Z1837,Z1837⟩,⟨(R u124 Z2986 124),Z6498,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4223 u39 39) u103 103),(R (R Z7642 u64 64) u88 88),(R u65 Z233 65)⟩,⟨Z1140,Z5133,Z1140,Z1140⟩,⟨(R Z2186 u108 108),(R Z6054 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3318,(R Z6668 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z383,(R Z4594 u102 102),Z383,Z383⟩,⟨Z1370,(R (R Z5286 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u109 Z2424 109),Z6200,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3547,(R Z6964 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z559,Z4815,Z559,Z559⟩,⟨Z1606,(R Z5542 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2612 113),Z6352,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3756,(R (R (R Z7196 u16 16) u80 80) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u1 Z103 1)⟩,⟨(R u84 Z967 84),Z5005,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1927,(R Z5802 u102 102),Z1927,Z1927⟩,⟨(R u124 Z3030 124),(R Z6546 u116 116),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z284,(R (R Z4338 u39 39) u103 103),(R (R Z7675 u88 88) u116 116),Z284⟩,⟨Z1167,(R (R Z5166 u39 39) u103 103),Z1167,Z1167⟩,⟨Z2233,Z6088,Z2233,Z2233⟩,⟨Z3352,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z460,Z4650,Z460,Z460⟩,⟨Z1411,Z5444,Z1411,Z1411⟩,⟨(R u49 Z2495 49),Z6252,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3614,(R (R Z7021 u64 64) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z585,Z4849,Z585,Z585⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5576,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2705 u61 61),Z6390,(R Z2705 u61 61),(R Z2705 u61 61)⟩,⟨Z3795,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R (R Z7400 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4884,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1789,(R (R Z5686 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u120 Z2817 120),Z6436,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z164 u20 20),Z4095,(R Z7503 u88 88),(R Z164 u20 20)⟩,⟨(R u29 Z1050 29),Z5058,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u120 Z2075 120),Z5976,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6586,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z329,Z4511,Z329,Z329⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5226 u102 102),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R Z2267 u60 60),Z6138,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3458,(R Z6856 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R Z510 u90 90),Z4754,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u93 Z1485 93),(R (R (R Z5473 u39 39) u102 102) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3670,Z7086,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u1 Z38 1)⟩,⟨(R Z771 u80 80),Z4932,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1825,(R Z5724 u102 102),Z1825,Z1825⟩,⟨(R u113 Z2921 113),(R (R Z6469 u88 88) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z185,(R (R Z4157 u39 39) u103 103),(R (R Z7556 u64 64) u116 116),Z185⟩,⟨Z1105,(R Z5106 u102 102),Z1105,Z1105⟩,⟨(R Z2157 u46 46),Z6020,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3263,(R Z6636 u108 108),Z3263,Z3263⟩⟩,⟨⟨Z359,(R (R Z4559 u39 39) u103 103),Z359,Z359⟩,⟨(R u26 Z1322 26),Z5262,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 Z2325 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3505,(R (R Z6936 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z544,Z4777,Z544,Z544⟩,⟨(R u93 Z1534 93),Z5522,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2574 u116 116),(R (R Z6330 u16 16) u80 80),(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3724,(R (R Z7157 u64 64) u108 108),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R (R Z7445 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z921 84),Z4972,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1851,(R (R Z5762 u39 39) u103 103),Z1851,Z1851⟩,⟨Z3012,(R Z6512 u116 116),Z3012,Z3012⟩⟩,⟨⟨Z255,Z4231,(R (R Z7651 u64 64) u88 88),Z255⟩,⟨(R Z1145 u88 88),Z5141,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2193,Z6064,Z2193,Z2193⟩,⟨Z3323,Z6696,Z3323,Z3323⟩⟩,⟨⟨(R Z402 u88 88),(R Z4617 u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1382 u31 31),Z5297,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R Z6210 u116 116),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3566,(R (R Z6975 u88 88) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z563,Z4819,Z563,Z563⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),(R Z5552 u102 102),(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2616 113),Z6362,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3761,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R (R (R (R Z7468 u16 16) u80 80) u108 108) u116 116),(R u65 Z116 65)⟩,⟨(R u84 Z971 84),(R Z5012 u102 102),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1937,(R (R Z5818 u39 39) u103 103),Z1937,Z1937⟩,⟨(R u124 Z3034 124),Z6554,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z294,Z4367,(R (R Z7684 u64 64) u88 88),Z294⟩,⟨Z1186,Z5173,Z1186,Z1186⟩,⟨(R Z2238 u108 108),Z6096,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3375,(R (R Z6785 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u26 Z473 26),Z4671,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1416 26),Z5448,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u49 Z2502 49),Z6260,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3618,Z7054,Z3618,Z3618⟩⟩,⟨⟨Z594,Z4854,Z594,Z594⟩,⟨Z1723,(R (R Z5655 u39 39) u103 103),Z1723,Z1723⟩,⟨Z2731,(R Z6402 u88 88),Z2731,Z2731⟩,⟨Z3808,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u65 Z25 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4909,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R Z1812 u103 103),Z5693,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2828,Z6444,Z2828,Z2828⟩⟩,⟨⟨Z172,Z4120,(R (R Z7511 u64 64) u88 88),Z172⟩,⟨(R u93 Z1070 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2110 109),Z5988,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),Z6596,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z340,(R (R Z4521 u39 39) u103 103),Z340,Z340⟩,⟨(R u29 (R u26 Z1261 26) 29),Z5230,(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨(R u109 Z2313 109),(R Z6146 u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3464,Z6892,Z3464,Z3464⟩⟩,⟨⟨Z517,(R Z4759 u102 102),Z517,Z517⟩,⟨(R u93 Z1489 93),(R Z5480 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2527 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3677,(R Z7094 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3974,(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R u1 Z42 1)⟩,⟨Z776,Z4955,Z776,Z776⟩,⟨Z1829,(R (R Z5731 u39 39) u103 103),Z1829,Z1829⟩,⟨(R u113 Z2934 113),(R Z6476 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z194,Z4167,(R Z7605 u108 108),Z194⟩,⟨Z1114,Z5110,Z1114,Z1114⟩,⟨Z2170,Z6034,Z2170,Z2170⟩,⟨(R u120 Z3298 120),(R Z6648 u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z366,Z4564,Z366,Z366⟩,⟨(R (R u26 Z1329 26) u30 30),(R (R Z5269 u39 39) u103 103),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R u109 Z2359 109),Z6184,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3525,(R (R (R Z6940 u16 16) u80 80) u116 116),Z3525,Z3525⟩⟩,⟨⟨Z548,Z4802,Z548,Z548⟩,⟨(R u93 Z1582 93),Z5527,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2578 49),(R (R Z6337 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3729,(R Z7176 u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4016 u102 102),(R (R Z7451 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z934 u90 90),Z4992,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5782,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z3018,Z6524,Z3018,Z3018⟩⟩,⟨⟨Z263,Z4315,(R (R Z7661 u88 88) u116 116),Z263⟩,⟨Z1151,(R (R Z5149 u39 39) u103 103),Z1151,Z1151⟩,⟨Z2205,Z6072,Z2205,Z2205⟩,⟨Z3328,Z6738,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4627 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,Z5421,Z1394,Z1394⟩,⟨Z2469,Z6224,Z2469,Z2469⟩,⟨Z3575,(R Z6994 u108 108),Z3575,Z3575⟩⟩,⟨⟨Z568,Z4838,Z568,Z568⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5559 u39 39) u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6374 u108 108),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3765,(R Z7227 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4062,(R (R (R Z7475 u16 16) u80 80) u116 116),(R u65 Z126 65)⟩,⟨Z988,(R (R (R Z5021 u39 39) u102 102) u103 103),Z988,Z988⟩,⟨(R Z1946 u46 46),(R (R Z5831 u39 39) u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3044,Z6562,Z3044,Z3044⟩⟩,⟨⟨(R Z298 u102 102),(R Z4388 u102 102),(R Z7741 u108 108),(R Z298 u102 102)⟩,⟨Z1193,Z5208,Z1193,Z1193⟩,⟨Z2243,(R (R Z6110 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3395,(R (R Z6791 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z481,Z4734,Z481,Z481⟩,⟨Z1445,(R Z5455 u102 102),Z1445,Z1445⟩,⟨(R u113 Z2508 113),(R Z6270 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3635,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3635,Z3635⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4861,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1736,Z5662,Z1736,Z1736⟩,⟨(R u62 Z2751 62),Z6412,(R u62 Z2751 62),(R u62 Z2751 62)⟩,⟨Z3816,(R Z7308 u88 88),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R Z7355 u108 108),(R u1 Z10 1)⟩,⟨Z618,(R Z4869 u102 102),Z618,Z618⟩,⟨(R Z1760 u102 102),(R Z5673 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 Z2773 120),(R Z6422 u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z139,(R Z4085 u102 102),(R (R Z7484 u16 16) u80 80),Z139⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5030 u39 39) u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2041,Z5956,Z2041,Z2041⟩,⟨(R u124 Z3091 124),Z6572,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z308,Z4402,(R Z7770 u116 116),Z308⟩,⟨(R Z1199 u88 88),(R (R Z5214 u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2251,Z6120,Z2251,Z2251⟩,⟨Z3433,Z6839,Z3433,Z3433⟩⟩,⟨⟨Z498,Z4741,Z498,Z498⟩,⟨(R u84 Z1456 84),Z5463,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u113 Z2513 113),Z6288,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3645,(R (R (R Z7076 u16 16) u80 80) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z30 65)⟩,⟨(R Z720 u80 80),Z4916,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1818,Z5710,Z1818,Z1818⟩,⟨(R u120 Z2874 120),(R Z6458 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z178,Z4132,(R Z7525 u116 116),Z178⟩,⟨(R u93 Z1088 93),Z5091,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2133,Z6000,Z2133,Z2133⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),Z6612,(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z350 u103 103),Z4527,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u26 Z1309 26),Z5251,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 Z2318 109),Z6154,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3491,(R (R Z6917 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z530,Z4769,Z530,Z530⟩,⟨(R u93 Z1495 93),Z5488,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2532 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3710,(R (R Z7111 u88 88) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3982,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4960,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1834,Z5742,Z1834,Z1834⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z6488 u88 88),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4211,(R (R Z7637 u88 88) u116 116),(R u65 Z221 65)⟩,⟨Z1127,(R (R Z5130 u39 39) u103 103),Z1127,Z1127⟩,⟨(R Z2183 u108 108),Z6048,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3309 124),(R Z6662 u116 116),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4591 u39 39) u102 102) u103 103),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1364,(R Z5280 u102 102),Z1364,Z1364⟩,⟨(R u109 Z2412 109),Z6194,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3540,Z6954,Z3540,Z3540⟩⟩,⟨⟨Z556,Z4808,Z556,Z556⟩,⟨(R u93 Z1593 93),Z5536,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2589 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3738,(R (R Z7191 u16 16) u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4024,(R (R Z7457 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z958 u20 20),Z5002,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1894 u39 39),(R Z5796 u102 102),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 Z3026 124),Z6540,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z275,(R Z4334 u102 102),(R (R (R Z7672 u64 64) u88 88) u108 108),Z275⟩,⟨Z1160,(R Z5160 u102 102),Z1160,Z1160⟩,⟨Z2229,Z6082,Z2229,Z2229⟩,⟨Z3339,(R Z6752 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4632 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,Z5426,Z1408,Z1408⟩,⟨(R (R Z2487 u80 80) u108 108),Z6242,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3591,(R Z7008 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z579,Z4843,Z579,Z579⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5567,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2682 49),Z6384,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3774,(R Z7259 u116 116),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3850,(R (R Z7382 u64 64) u108 108),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4877 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1785,(R (R Z5680 u39 39) u103 103),Z1785,Z1785⟩,⟨Z2805,Z6430,Z2805,Z2805⟩⟩,⟨⟨Z159,(R (R Z4091 u39 39) u103 103),Z7492,Z159⟩,⟨(R (R (R u84 Z1041 84) u88 88) u116 116),Z5041,(R (R (R u84 Z1041 84) u88 88) u116 116),(R (R (R u84 Z1041 84) u88 88) u116 116)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5970 u16 16) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u124 (R (R Z3102 u108 108) u116 116) 124),(R Z6580 u116 116),(R u124 (R (R Z3102 u108 108) u116 116) 124),(R u124 (R (R Z3102 u108 108) u116 116) 124)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4483 u39 39) u103 103),(R (R Z7826 u64 64) u108 108),(R Z323 u39 39)⟩,⟨Z1209,Z5223,Z1209,Z1209⟩,⟨Z2260,Z6132,Z2260,Z2260⟩,⟨Z3454,Z6848,Z3454,Z3454⟩⟩,⟨⟨Z507,Z4750,Z507,Z507⟩,⟨(R u29 Z1477 29),Z5467,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2519 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3661,Z7082,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R (R Z7421 u16 16) u80 80),Z35⟩,⟨(R (R Z746 u16 16) u47 47),Z4926,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1822,(R Z5718 u102 102),Z1822,Z1822⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),(R (R Z6465 u88 88) u108 108),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨Z182,Z4152,(R (R Z7546 u108 108) u116 116),Z182⟩,⟨Z1098,Z5101,Z1098,Z1098⟩,⟨Z2151,Z6010,Z2151,Z2151⟩,⟨Z3259,Z6624,Z3259,Z3259⟩⟩,⟨⟨Z354,(R Z4555 u102 102),Z354,Z354⟩,⟨(R u26 Z1316 26),(R Z5259 u102 102),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 Z2322 109),Z6164,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3500,(R (R Z6932 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z541,Z4774,Z541,Z541⟩,⟨(R u93 Z1499 93),Z5498,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2556 113),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3718,(R Z7136 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R (R Z7442 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z883,Z4968,Z883,Z883⟩,⟨Z1838,(R Z5755 u102 102),Z1838,Z1838⟩,⟨(R (R Z2997 u90 90) u126 126),Z6500,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z244,(R (R Z4224 u39 39) u103 103),(R Z7643 u88 88),Z244⟩,⟨(R Z1142 u88 88),Z5137,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2188 u108 108),Z6058,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3319,Z6676,Z3319,Z3319⟩⟩,⟨⟨Z386,(R Z4595 u102 102),Z386,Z386⟩,⟨Z1376,(R (R Z5287 u39 39) u103 103),Z1376,Z1376⟩,⟨(R Z2433 u103 103),Z6202,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3550,Z6966,Z3550,Z3550⟩⟩,⟨⟨Z560,Z4816,Z560,Z560⟩,⟨(R (R (R Z1627 u16 16) u30 30) u31 31),(R (R Z5543 u39 39) u103 103),(R (R (R Z1627 u16 16) u30 30) u31 31),(R (R (R Z1627 u16 16) u30 30) u31 31)⟩,⟨(R u113 Z2613 113),(R Z6354 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3758,(R (R Z7197 u16 16) u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,(R (R (R Z7462 u16 16) u80 80) u116 116),(R u1 Z104 1)⟩,⟨(R u84 Z968 84),Z5006,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1928,(R Z5806 u102 102),Z1928,Z1928⟩,⟨(R u124 Z3031 124),(R Z6548 u116 116),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z285,(R (R Z4339 u39 39) u103 103),(R (R Z7676 u88 88) u116 116),Z285⟩,⟨(R Z1169 u31 31),(R (R Z5167 u39 39) u103 103),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2235,Z6090,Z2235,Z2235⟩,⟨Z3353,(R (R Z6782 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u26 Z465 26),Z4651,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1412,(R Z5445 u102 102),Z1412,Z1412⟩,⟨(R u49 Z2497 49),Z6254,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3615,(R Z7030 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R Z588 u16 16),(R Z4850 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5580,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2708 113),Z6392,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3797,(R (R Z7296 u16 16) u80 80),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3855,(R (R Z7401 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z671,Z4888,Z671,Z671⟩,⟨Z1799,Z5687,Z1799,Z1799⟩,⟨(R u120 Z2818 120),Z6438,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z165 u20 20),Z4099,(R (R Z7505 u88 88) u108 108),(R Z165 u20 20)⟩,⟨(R u29 Z1051 29),Z5061,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u120 Z2076 120),Z5978,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6588,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z331,Z4512,Z331,Z331⟩,⟨Z1254,(R (R Z5227 u39 39) u103 103),Z1254,Z1254⟩,⟨(R Z2268 u60 60),Z6140,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3460,(R Z6857 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R Z511 u90 90),Z4756,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u93 Z1486 93),(R Z5474 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2524 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3671,(R Z7088 u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u1 Z39 1)⟩,⟨(R Z772 u80 80),Z4936,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1826,(R (R Z5725 u39 39) u103 103),Z1826,Z1826⟩,⟨(R u113 Z2927 113),(R (R Z6470 u88 88) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4158 u39 39) u103 103),(R Z7570 u88 88),(R u84 Z186 84)⟩,⟨Z1107,(R (R Z5107 u39 39) u103 103),Z1107,Z1107⟩,⟨(R Z2158 u46 46),Z6022,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z6638 u108 108),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z360,(R (R Z4560 u39 39) u103 103),Z360,Z360⟩,⟨(R u26 Z1323 26),Z5263,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 Z2326 109),Z6178,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3506,(R (R Z6937 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z545,Z4779,Z545,Z545⟩,⟨(R (R Z1552 u90 90) u126 126),(R Z5523 u102 102),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨Z2575,(R (R Z6332 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3725,(R (R Z7162 u64 64) u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4011,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z922 84),Z4974,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1857,(R (R Z5763 u39 39) u103 103),Z1857,Z1857⟩,⟨Z3015,Z6516,Z3015,Z3015⟩⟩,⟨⟨Z256,Z4250,(R (R Z7653 u88 88) u108 108),Z256⟩,⟨(R Z1147 u88 88),Z5142,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2197,Z6066,Z2197,Z2197⟩,⟨Z3324,(R (R Z6716 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4619 u102 102),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1383 u31 31),Z5298,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z6216,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3569,(R (R Z6976 u88 88) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z564,Z4820,Z564,Z564⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z5553 u102 102),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2617 113),Z6364,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3762,(R Z7203 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R (R (R Z7469 u16 16) u80 80) u108 108),(R u65 Z117 65)⟩,⟨(R u84 Z972 84),(R (R Z5013 u39 39) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1940,(R (R Z5822 u39 39) u103 103),Z1940,Z1940⟩,⟨(R u124 Z3035 124),Z6556,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z295 u102 102),Z4368,(R Z7699 u116 116),(R Z295 u102 102)⟩,⟨Z1190,Z5177,Z1190,Z1190⟩,⟨(R Z2239 u108 108),Z6102,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3382,(R (R (R Z6786 u16 16) u80 80) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u26 Z475 26),Z4672,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1419,Z5449,Z1419,Z1419⟩,⟨(R u49 Z2505 49),Z6264,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3619,(R Z7061 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z599,Z4858,Z599,Z599⟩,⟨Z1733,Z5656,Z1733,Z1733⟩,⟨Z2734,(R Z6404 u88 88),Z2734,Z2734⟩,⟨Z3810,(R (R (R Z7301 u16 16) u80 80) u116 116),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R (R (R Z7405 u16 16) u80 80) u116 116),(R u65 Z26 65)⟩,⟨Z714,Z4910,Z714,Z714⟩,⟨(R Z1813 u103 103),Z5697,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2831,(R Z6449 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u84 Z173 84),Z4122,Z7512,(R u84 Z173 84)⟩,⟨(R u93 Z1076 93),Z5068,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2115 109),Z5990,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R Z6602 u108 108),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z343,(R (R Z4522 u39 39) u103 103),Z343,Z343⟩,⟨(R u93 Z1292 93),Z5234,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2314 109),(R Z6148 u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3465,(R Z6894 u108 108),Z3465,Z3465⟩⟩,⟨⟨Z518,(R (R Z4760 u39 39) u103 103),Z518,Z518⟩,⟨(R u93 Z1490 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2528 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3689,(R Z7106 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3975,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4956,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1830,Z5732,Z1830,Z1830⟩,⟨Z2942,(R Z6478 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z195 1),Z4188,(R Z7614 u108 108),(R u1 Z195 1)⟩,⟨(R Z1116 u30 30),Z5114,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2171,Z6038,Z2171,Z2171⟩,⟨(R u120 Z3299 120),(R Z6654 u116 116),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z369,Z4567,Z369,Z369⟩,⟨(R (R u26 Z1330 26) u30 30),Z5271,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u109 Z2362 109),(R Z6186 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3527,(R (R Z6941 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨Z550,Z4803,Z550,Z550⟩,⟨(R u93 Z1583 93),Z5531,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2579 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3730,Z7177,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4017 u39 39) u103 103),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨Z936,(R Z4993 u102 102),Z936,Z936⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R (R Z5789 u39 39) u102 102) u103 103),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z3019,Z6528,Z3019,Z3019⟩⟩,⟨⟨Z265,Z4326,(R (R (R Z7667 u88 88) u108 108) u116 116),Z265⟩,⟨Z1152,Z5152,Z1152,Z1152⟩,⟨Z2209,(R Z6074 u108 108),Z2209,Z2209⟩,⟨Z3331,Z6739,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4628 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,(R Z5422 u102 102),Z1395,Z1395⟩,⟨Z2475,Z6228,Z2475,Z2475⟩,⟨Z3577,(R Z6995 u116 116),Z3577,Z3577⟩⟩,⟨⟨Z569,Z4839,Z569,Z569⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5560 u39 39) u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6376 u108 108),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3767,(R (R Z7231 u88 88) u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4075,(R (R (R Z7477 u16 16) u80 80) u116 116),(R u65 Z127 65)⟩,⟨(R u84 Z1017 84),(R Z5022 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1948 u46 46),Z5838,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3051,Z6564,Z3051,Z3051⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4389 u39 39) u103 103),(R Z7742 u116 116),(R Z299 u102 102)⟩,⟨(R Z1195 u88 88),Z5210,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2244,(R (R Z6112 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3397,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3397,Z3397⟩⟩,⟨⟨Z486,Z4736,Z486,Z486⟩,⟨(R u124 Z1446 124),(R (R Z5456 u39 39) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2509 113),(R Z6272 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3639,(R (R Z7072 u16 16) u80 80),Z3639,Z3639⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4862,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1737,(R Z5663 u102 102),Z1737,Z1737⟩,⟨(R u62 Z2752 62),Z6414,(R u62 Z2752 62),(R u62 Z2752 62)⟩,⟨Z3818,(R Z7313 u108 108),Z3818,Z3818⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34209 ok34209)
