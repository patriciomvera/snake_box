import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s24035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080980466318344259) (lf 57349) (lf 57349)) (node (lf 127005338427527) (lf 963865983540903982) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926090784102505085681668) (lf 1130534359494672422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132507192090799) (lf 134154378182736) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81000834017446539126980612) (lf 8264916047727113371672) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 954868679756595264) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412305) (lf 1130537660848177232) (lf 53331750412305) (lf 53331750412305)) (node (lf 135805928128694) (lf 140753326932016) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1220629) (lf 1008892084881047580) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 137999715434504) (lf 30239992635415) (lf 30239992635415)) (node (lf 696345) (lf 130849266073608) (lf 696345) (lf 696345)) (lf 3522847)) (node (node (lf 31337759301641) (lf 7084360466799689891884) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 891797948303196180) (lf 2056383) (lf 2056383)) (node (lf 7315693637) (lf 9002839848374808018958) (lf 7315693637) (lf 7315693637)) (lf 3162467))) (node (node (node (lf 872488965) (lf 6420178585559972954128) (lf 872488965) (lf 872488965)) (node (lf 3825606693) (lf 864790089736650804) (lf 3825606693) (lf 3825606693)) (node (lf 126457193447558) (lf 138004547862576) (lf 126457193447558) (lf 126457193447558)) (node (lf 13577312605488510992464) (lf 828752495148138532) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 25840603766799) (lf 1080947480969412632) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416622097) (lf 131948912148552) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728595) (lf 1108019656671526939) (lf 1728595) (lf 1728595)) (node (lf 25502253116) (lf 9076689904751377694788) (lf 25502253116) (lf 25502253116))) (node (node (lf 117108257235077) (lf 7822194193255813709854) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 138004547862536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 1044949469739221000) (lf 2056403) (lf 2056403)) (lf 3424565)) (node (node (lf 1286299) (lf 7896071249239915102252) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 1130534358420930582) (lf 4094009373) (lf 4094009373)) (node (lf 7449927751) (lf 134150485868566) (lf 7449927751) (lf 7449927751)) (lf 3424633))) (node (node (node (lf 4764803079) (lf 8264925050528321617936) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 8265096207105371308084) (lf 15772000427) (lf 15772000427)) (node (lf 4899512329) (lf 1130534360702631992) (lf 4899512329) (lf 4899512329)) (node (lf 1153054011731837136) (lf 9003074047650059616292) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 783713206245908614) (lf 711654508266242076) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 92487031301390908245950482) (lf 131948912164940) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470204565) (lf 9932275720) (lf 134704470204565) (lf 134704470204565)) (node (lf 3449251) (lf 8781695128555888640080) (lf 3449251) (lf 3449251))) (node (node (lf 30238650327059) (lf 8264961087021922041886) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825639449) (lf 828747552983023628) (lf 3825639449) (lf 3825639449)) (node (lf 14967038111) (lf 9395634188) (lf 14967038111) (lf 14967038111)) (lf 3227973)) (node (node (lf 1302559) (lf 1008900880974069804) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 15973179502) (lf 12953575607) (lf 12953575607)) (node (lf 860233) (lf 11140464678) (lf 860233) (lf 860233)) (lf 1080943082922860560))) (node (node (node (lf 1006739467) (lf 9664266256) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884133) (lf 12214452278) (lf 130304812884133) (lf 130304812884133)) (node (lf 12248998395249496195084) (lf 1130517868967493702) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 958517) (lf 140749836845104) (lf 958517) (lf 958517))) (node (node (lf 10035389090457605734408) (lf 7084369465202851627036) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 99517816152213) (lf 15033172046) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951430) (lf 828752495148040200) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3408145)) (node (node (lf 100615985488019) (lf 963857187447865374) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532881048) (lf 137998239137806) (lf 105565532881048) (lf 105565532881048)) (node (lf 843811) (lf 9529851918) (lf 843811) (lf 843811)) (lf 3457359)) (node (node (lf 1368227) (lf 100067235512366) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 1107975678689460260) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584194605) (lf 127555697705016) (lf 7584194605) (lf 7584194605)) (lf 963864884029186092)))) (node (node (node (node (lf 1106053) (lf 15033172035) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 7896161322331974303790) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377182341) (lf 140754334040102) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957436268718) (lf 134155988795496) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 95118293049483) (lf 95667712540696) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 12885540928) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388905489) (lf 1062977065811017832) (lf 44535388905489) (lf 44535388905489)) (node (lf 974953) (lf 1153029269094957112) (lf 974953) (lf 974953))) (node (node (lf 46732801155093) (lf 116558702215196) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 16844718088) (lf 101717107957911) (lf 101717107957911)) (node (lf 778315) (lf 1044936275599491080) (lf 778315) (lf 778315)) (lf 3457325)) (node (node (lf 3825410069) (lf 7896017206044386557996) (lf 3825410069) (lf 3825410069)) (node (lf 1400987) (lf 1044920335634071572) (lf 1400987) (lf 1400987)) (node (lf 16443580645) (lf 8560181040999756775438) (lf 16443580645) (lf 16443580645)) (lf 3309933))) (node (node (node (lf 4630618117) (lf 7822131135164449013776) (lf 4630618117) (lf 4630618117)) (node (lf 7046897701) (lf 98961147363380) (lf 7046897701) (lf 7046897701)) (node (lf 57729259987013) (lf 138005219033136) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192107241) (lf 1071946878650023972) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 43433863667727) (lf 10201186328) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288702993) (lf 639048) (lf 3288702993) (lf 3288702993)) (node (lf 14295916691) (lf 882782497342062600) (lf 14295916691) (lf 14295916691)) (node (lf 17248944320) (lf 1153035866970128452) (lf 17248944320) (lf 17248944320))) (node (node (lf 117110136348821) (lf 7084333437505344225310) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558581) (lf 138005219033096) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 1099005860212703240) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359035)) (node (node (lf 1286173) (lf 94563100852268) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 16845684774) (lf 12953559213) (lf 12953559213)) (node (lf 16577798375) (lf 1098960780235505686) (lf 16577798375) (lf 16577798375)) (lf 3375485))) (node (node (node (lf 10134610055) (lf 7822230214356251344912) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 8855446060660679245876) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 1130517868833275972) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986913395) (lf 1098969576328527910) (lf 7986913395) (lf 7986913395))) (node (node (lf 26939175854093) (lf 86871887822876) (lf 26939175854093) (lf 26939175854093)) (node (lf 12282388627) (lf 14227767372) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 11006148616) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178761) (lf 9003074085033454960744) (lf 3178761) (lf 3178761))) (node (node (lf 47832447049751) (lf 864777995108745246) (lf 47832447049751) (lf 47832447049751)) (node (lf 532537) (lf 1044920335097200652) (lf 532537) (lf 532537)) (node (lf 141302345490641) (lf 135249326424076) (lf 141302345490641) (lf 141302345490641)) (lf 3211591)) (node (node (lf 10551960982613777399822) (lf 116559775957036) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 2097403) (lf 12819292319) (lf 12819292319)) (node (lf 15638249700) (lf 134151559610406) (lf 15638249700) (lf 15638249700)) (lf 963856087936163868))) (node (node (node (lf 11476770955) (lf 9664315408) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 117659958689846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523106831) (lf 1130533262130511942) (lf 44535523106831) (lf 44535523106831)) (node (lf 134706416615636) (lf 140750642249776) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 114358941237388) (lf 8265006121918684200988) (lf 114358941237388) (lf 114358941237388)) (node (lf 101716973625493) (lf 131955623329876) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553853078) (lf 91262686642184) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3162391)) (node (node (lf 118208171532423) (lf 1008893184392675358) (lf 118208171532423) (lf 118208171532423)) (node (lf 516139) (lf 936833944174329870) (lf 516139) (lf 516139)) (node (lf 1990885) (lf 134149948997646) (lf 1990885) (lf 1990885)) (lf 3359067)) (node (node (lf 3557138469) (lf 7896071250339426730030) (lf 3557138469) (lf 3557138469)) (node (lf 140750441906360) (lf 828753601303609382) (lf 140750441906360) (lf 140750441906360)) (node (lf 132507057873069) (lf 108864805060676) (lf 132507057873069) (lf 132507057873069)) (lf 5100863523)))) (node (node (node (node (lf 1597573) (lf 83572547584016) (lf 1597573) (lf 1597573)) (node (lf 2617548809) (lf 117659421818926) (lf 2617548809) (lf 2617548809)) (node (lf 1026937276495052932) (lf 138001863180336) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856946281) (lf 135255768875116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95118293049477) (lf 98966247473176) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 116561118134336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843385361) (lf 1130537662458789992) (lf 62127843385361) (lf 62127843385361)) (node (lf 958521) (lf 8707908139066776682552) (lf 958521) (lf 958521))) (node (node (lf 99516071190675) (lf 8855446047466539712540) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107859607) (lf 138001863180296) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 936856480001851400) (lf 1810635) (lf 1810635)) (lf 3506479)) (node (node (lf 10268885140) (lf 7084369473998944649260) (lf 10268885140) (lf 10268885140)) (node (lf 1548349) (lf 738675561106538518) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 82473304375316) (lf 15906676933) (lf 15906676933)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 774698305845559312) (lf 11074117765) (lf 11074117765)) (node (lf 7046832137) (lf 954862082686812212) (lf 7046832137) (lf 7046832137)) (node (lf 44535120453641) (lf 882806692436803640) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192074449) (lf 9002839860469435924516) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87420906365063) (lf 116558433779736) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695672337) (lf 1008923970718318664) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 738668406630367240) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 8781587036667273412678) (lf 3162371) (lf 3162371))) (node (node (lf 7822230220957885309074) (lf 810734799177547806) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558553) (lf 698139315498287116) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338135) (lf 140753461166088) (lf 6510338135) (lf 6510338135)) (lf 3375425)) (node (node (lf 10478020865789331144716) (lf 1080958476085690412) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12684992669) (lf 13154607172) (lf 12684992669) (lf 12684992669)) (node (lf 16040911047) (lf 11006246948) (lf 16040911047) (lf 16040911047)) (lf 3473789))) (node (node (node (lf 13355901063) (lf 100065222246416) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 7822284278442500816950) (lf 59926672416781) (lf 59926672416781)) (node (lf 99740291179273090748661770) (lf 1130533261996294212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443662515) (lf 9002839861568947552294) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398543) (lf 94568469331996) (lf 44533509398543) (lf 44533509398543)) (node (lf 29140480991253) (lf 1080987063388209228) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986667591) (lf 13153894408) (lf 7986667591) (lf 7986667591)) (node (lf 3178765) (lf 9076897090125446414440) (lf 3178765) (lf 3178765))) (node (node (lf 100615582834835) (lf 8855301933377975222302) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107974297) (lf 1130534357749841932) (lf 101717107974297) (lf 101717107974297)) (node (lf 1153045214564942032) (lf 8560117989505461846028) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244363)) (node (node (lf 999903581552459926) (lf 8855446056262632734764) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806208975238779568176) (lf 828752501791981604) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040960235) (lf 13153894448) (lf 16040960235) (lf 16040960235)) (lf 10603749406))) (node (node (node (lf 7453250302387237781643) (lf 123154966773776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 954868679756546112) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 1130538759688732742) (lf 1712209) (lf 1712209)) (node (lf 1103514964915290292) (lf 1071965570347876400) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3422724115) (lf 963856087936204828) (lf 3422724115) (lf 3422724115)) (node (lf 134702322458773) (lf 131956428636256) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167513) (lf 1044926379994693640) (lf 5839167513) (lf 5839167513)) (lf 3473693)) (node (node (lf 7895918115861830975622) (lf 117658348077086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 1130534357884059662) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 747675606690611214) (lf 1990887) (lf 1990887)) (lf 3539291)) (node (node (lf 1026919682631049378) (lf 95662612480046) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 1130512369261789222) (lf 680003) (lf 680003)) (node (lf 1080994218402152620) (lf 17181474884) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 589891)))) (node (node (node (node (lf 1597575) (lf 7822122127965194256400) (lf 1597575) (lf 1597575)) (node (lf 7046832167) (lf 7084369478396991160372) (lf 7046832167) (lf 7046832167)) (node (lf 98531217785703672605851654) (lf 138002668585008) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856716849) (lf 17181868148) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 774704907479523466) (lf 7822284261949826400280) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62125695688749) (lf 123158187999296) (lf 62125695688749) (lf 62125695688749)) (node (lf 16107962577) (lf 1130534364192292972) (lf 16107962577) (lf 16107962577)) (node (lf 2056427) (lf 9003083065844430651448) (lf 2056427) (lf 2056427))) (node (node (lf 86321931657349) (lf 6641602572536254922782) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968320663) (lf 138002668584968) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 1044943972181000200) (lf 1827019) (lf 1827019)) (lf 3277107)) (node (node (lf 12349284500) (lf 864785691287486508) (lf 12349284500) (lf 12349284500)) (node (lf 532541) (lf 891797948437413910) (lf 532541) (lf 532541)) (node (lf 15369543845) (lf 91269531746326) (lf 15369543845) (lf 15369543845)) (lf 3457393))) (node (node (node (lf 13221798021) (lf 94567664025616) (lf 13221798021) (lf 13221798021)) (node (lf 3154485291) (lf 12080218164) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 1130517868027969592) (lf 5436416069) (lf 5436416069)) (node (lf 141303419347153) (lf 9002902910864219226148) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 96217938911367) (lf 123155503644696) (lf 96217938911367) (lf 96217938911367)) (node (lf 62126769446929) (lf 15033172040) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327135043605) (lf 882783596853706760) (lf 64327135043605) (lf 64327135043605)) (node (lf 3227907) (lf 1153052359779008582) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 8264952079822667284510) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 738675560435449868) (lf 3825655833) (lf 3825655833)) (node (lf 6376054815) (lf 7231763265011608305676) (lf 6376054815) (lf 6376054815)) (lf 3522881)) (node (node (lf 990878240020267148) (lf 963864884029259820) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 15570526312) (lf 4362592287) (lf 4362592287)) (node (lf 15503777959) (lf 129753378816036) (lf 15503777959) (lf 15503777959)) (lf 116561319460899))) (node (node (node (lf 40133852274697) (lf 7822284257551779889168) (lf 40133852274697) (lf 40133852274697)) (node (lf 90673421238059478307651596) (lf 12214403126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 1130538759554515012) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056519836713138) (lf 9076870032243798425638) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398537) (lf 7896017197248293535772) (lf 44533509398537) (lf 44533509398537)) (node (lf 93091568025198314593337364) (lf 14227767374) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164807) (lf 16375513096) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162383) (lf 1153055660864077932) (lf 3162383) (lf 3162383))) (node (node (lf 118208171548823) (lf 963857187447832606) (lf 118208171548823) (lf 118208171548823)) (node (lf 105565532897460) (lf 738675560569667598) (lf 105565532897460) (lf 105565532897460)) (node (lf 876645) (lf 8707754992490189996044) (lf 876645) (lf 876645)) (lf 3490125)) (node (node (lf 319523) (lf 8264952088618760306734) (lf 319523) (lf 319523)) (node (lf 1441187618913452080) (lf 1130512369127571492) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1941613) (lf 15972810800) (lf 1941613) (lf 1941613)) (lf 94563100622883))) (node (node (node (lf 42333143965709) (lf 85772107743256) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049810447) (lf 105558351380544) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523155985) (lf 1062963871671484496) (lf 44535523155985) (lf 44535523155985)) (node (lf 135805995245751) (lf 1062977062656868400) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12013723795) (lf 1008892084881031196) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 137998238859272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839069209) (lf 108856349163528) (lf 5839069209) (lf 5839069209)) (lf 3408159)) (node (node (lf 7896026205551422750854) (lf 7895990184446622285868) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056381) (lf 85222083657748) (lf 2056381) (lf 2056381)) (node (lf 8929278100447367282850) (lf 1071934784022118414) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473761)) (node (node (lf 3691372583) (lf 1008901980485681198) (lf 3691372583) (lf 3691372583)) (node (lf 1728707) (lf 1130531060959739942) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 135253218738246) (lf 1957999) (lf 1957999)) (lf 117653516173379))))) (node (node (node (node (node (lf 90117) (lf 14227767363) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 1008901980485697582) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681079912863791333380) (lf 1098969578946330662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507192058031) (lf 135253889826896) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81000834017453136398098436) (lf 8855211858086892765208) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403384971431) (lf 963875879145553984) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434513) (lf 1107999867945271376) (lf 62127843434513) (lf 62127843434513)) (node (lf 135805122822326) (lf 140753461166128) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 46731190509587) (lf 1080949679992717340) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 91269867290632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794697) (lf 134148203610120) (lf 794697) (lf 794697)) (lf 3162407)) (node (node (lf 1677910025) (lf 810742495758942252) (lf 1677910025) (lf 1677910025)) (node (lf 1466539) (lf 1130512368053829652) (lf 1466539) (lf 1466539)) (node (lf 7852564549) (lf 9076626824669780443150) (lf 7852564549) (lf 7852564549)) (lf 3309923))) (node (node (node (lf 2483101701) (lf 7084261372214724771856) (lf 2483101701) (lf 2483101701)) (node (lf 3288637449) (lf 7822284277342989189172) (lf 3288637449) (lf 3288637449)) (node (lf 1035945575395639430) (lf 130852286480432) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577312605488510992432) (lf 891802890870849572) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 43432789811215) (lf 10201137176) (lf 43432789811215) (lf 43432789811215)) (node (lf 62126769446959) (lf 622664) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 1130538762775740532) (lf 5839167571) (lf 5839167571)) (node (lf 208914994790460) (lf 1153030369411907652) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 117110136316053) (lf 7895981169550786134046) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651826838) (lf 130852286480392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 1071971067906097160) (lf 1728667) (lf 1728667)) (lf 3506485)) (node (node (lf 1302683) (lf 8265006130714777223212) (lf 1302683) (lf 1302683)) (node (lf 499757) (lf 11007123492) (lf 499757) (lf 499757)) (node (lf 7986798663) (lf 135249997512726) (lf 7986798663) (lf 7986798663)) (lf 3449251))) (node (node (node (lf 1543626759) (lf 8855220860888101011472) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 116560312827956) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 891820488761327684) (lf 57729259970569) (lf 57729259970569)) (node (lf 1153054011731804368) (lf 1153055656032239652) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 783713206178758790) (lf 7822131141761518780444) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282405043) (lf 639052) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 1044916484389896200) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3482023) (lf 1153049061915164752) (lf 3482023) (lf 3482023))) (node (node (lf 47830836371475) (lf 100066161770526) (lf 47830836371475) (lf 47830836371475)) (node (lf 466997) (lf 882790748511567884) (lf 466997) (lf 466997)) (node (lf 123160269340830) (lf 114358605185036) (lf 123160269340830) (lf 123160269340830)) (lf 3293509)) (node (node (lf 10551816850382935736334) (lf 1080958476085739564) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 16375832692) (lf 12953575599) (lf 12953575599)) (node (lf 131957033582820) (lf 101166210285606) (lf 131957033582820) (lf 131957033582820)) (lf 9664225296))) (node (node (node (lf 2885787659) (lf 1008885487811264528) (lf 2885787659) (lf 2885787659)) (node (lf 130303739076749) (lf 8265096208204882935862) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124497688531386380) (lf 1044943975603830854) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7852433461) (lf 891820483057057840) (lf 7852433461) (lf 7852433461))) (node (node (lf 114908697059469) (lf 100066027552796) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322573461) (lf 16107044942) (lf 134702322573461) (lf 134702322573461)) (node (lf 999917328870719638) (lf 1062939679260966920) (lf 999917328870719638) (lf 999917328870719638)) (lf 3457297)) (node (node (lf 118208171532435) (lf 1008893184392658974) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 828747553117241358) (lf 516157) (lf 516157)) (node (lf 106994141370981130044981282) (lf 114358739402766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178833)) (node (node (lf 1400995) (lf 864786791067549742) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 140748495478820) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129722466349) (lf 134152767569976) (lf 62129722466349) (lf 62129722466349)) (lf 1080971124496269356)))) (node (node (node (node (lf 1138821) (lf 16107044931) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8265096203806836424750) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125358554259650) (lf 101165472088112) (lf 125358554259650) (lf 125358554259650)) (node (lf 131957436235950) (lf 135255500439656) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 86321394720901) (lf 7084360455804573614104) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071952929991475342) (lf 7896161332227578953792) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395921) (lf 1130533264412213352) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986815033) (lf 8560181064089500958776) (lf 7986815033) (lf 7986815033))) (node (node (lf 46732801187861) (lf 8265105201110486532124) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 101165472088072) (lf 135802102669491) (lf 135802102669491)) (node (lf 1558297153620230170) (lf 1062950674377408520) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3506477)) (node (node (lf 3825410057) (lf 8264952087519248678956) (lf 3825410057) (lf 3825410057)) (node (lf 2056363) (lf 1130531059751780372) (lf 2056363) (lf 2056363)) (node (lf 15638241477) (lf 9003083042754686468110) (lf 15638241477) (lf 15638241477)) (lf 3342701))) (node (node (node (lf 4630683653) (lf 86871082516496) (lf 4630683653) (lf 4630683653)) (node (lf 7046733833) (lf 954862082686779444) (lf 7046733833) (lf 7046733833)) (node (lf 40136939708425) (lf 17180262427) (lf 40136939708425) (lf 40136939708425)) (node (lf 141303419363565) (lf 140748494602276) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 81605370723237347941498886) (lf 7896161310237346398232) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703085) (lf 1008922871206674504) (lf 7583703085) (lf 7583703085)) (node (lf 16309215443) (lf 891789696731021320) (lf 16309215443) (lf 16309215443)) (node (lf 17248813248) (lf 1153049061109858372) (lf 17248813248) (lf 17248813248))) (node (node (lf 117110136283269) (lf 7895990176750040891422) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813337) (lf 17181138952) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305045) (lf 1108013059601661960) (lf 15101305045) (lf 15101305045)) (lf 3391803)) (node (node (lf 33537050976269) (lf 94563235069996) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559197) (lf 393243) (lf 12953559197) (lf 12953559197)) (node (lf 15638257863) (lf 1153052356557783062) (lf 15638257863) (lf 15638257863)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 8264952072126085890064) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131685) (lf 123157382692916) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047028745) (lf 1044942876092203076) (lf 7047028745) (lf 7047028745)) (node (lf 7718199347) (lf 140748628820006) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361898509) (lf 774704902915325980) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308953267) (lf 1008923970718318668) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 11140382728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 1153051262549065832) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 7822284265248361283614) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362543129) (lf 1130531059214909452) (lf 4362543129) (lf 4362543129)) (node (lf 141302345474257) (lf 7305649320498383061004) (lf 141302345474257) (lf 141302345474257)) (lf 3227975)) (node (node (lf 86441664369572064459407374) (lf 8265105209906579554348) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 747687708499165220) (lf 12819226783) (lf 12819226783)) (node (lf 16108036326) (lf 135251071254566) (lf 16108036326) (lf 16108036326)) (lf 1080949679992627228))) (node (node (node (lf 13624254603) (lf 8265096187314162008080) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674252) (lf 123157516910646) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197523471) (lf 1130534361642156102) (lf 61028197523471) (lf 61028197523471)) (node (lf 134706416615604) (lf 936857579513495600) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13959831694) (lf 105563585773596) (lf 13959831694) (lf 13959831694)) (node (lf 134702591025317) (lf 8855446079352376918102) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 828753594659684360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375389)) (node (node (lf 118209782210711) (lf 10603839518) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 1044920335231418382) (lf 417835) (lf 417835)) (node (lf 1876163) (lf 135249460641806) (lf 1876163) (lf 1876163)) (lf 3391835)) (node (node (lf 99517413499013) (lf 8265006131814288850990) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 882796796832153638) (lf 565315) (lf 565315)) (node (lf 132507057823917) (lf 114362363281476) (lf 132507057823917) (lf 132507057823917)) (lf 13086851144)))) (node (node (node (node (lf 1138823) (lf 5829873768000938803216) (lf 1138823) (lf 1138823)) (node (lf 7046750245) (lf 8855446057362144362542) (lf 7046750245) (lf 7046750245)) (node (lf 1630279) (lf 108862053597232) (lf 1630279) (lf 1630279)) (node (lf 62129856946257) (lf 135255903092846) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6346382602072256233604) (lf 7084369463003828371480) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719405) (lf 8265105220901695832128) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192721) (lf 1108013062084804712) (lf 62128917192721) (lf 62128917192721)) (node (lf 860217) (lf 8781695115361749106744) (lf 860217) (lf 860217))) (node (node (lf 117108257235091) (lf 123155772080156) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669479) (lf 108862053597192) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 1044942872669356040) (lf 2056413) (lf 2056413)) (lf 3244337)) (node (node (lf 101165338640532) (lf 819749695013699628) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575925) (lf 85222217875478) (lf 4362575925) (lf 4362575925)) (node (lf 15906676901) (lf 101165002326036) (lf 15906676901) (lf 15906676901)) (lf 3309935))) (node (node (node (lf 13221601413) (lf 774698305979777040) (lf 13221601413) (lf 13221601413)) (node (lf 7046897673) (lf 963869282075770932) (lf 7046897673) (lf 7046897673)) (node (lf 7047028807) (lf 891813891691561016) (lf 7047028807) (lf 7047028807)) (node (lf 141303419363537) (lf 1153022670682914852) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 96216999387271) (lf 8855401009271242670104) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362477585) (lf 1080981565829988424) (lf 4362477585) (lf 4362477585)) (node (lf 46734814781461) (lf 747675606019325960) (lf 46734814781461) (lf 46734814781461)) (node (lf 3187075) (lf 8707908146763358076998) (lf 3187075) (lf 3187075))) (node (node (lf 7822230218758660702340) (lf 810734799445983262) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543159) (lf 698140415009931276) (lf 4362543159) (lf 4362543159)) (node (lf 6510338127) (lf 140753863868424) (lf 6510338127) (lf 6510338127)) (lf 3408193)) (node (node (lf 103914386137229) (lf 11543314476) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 16845930564) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 101166076067876) (lf 16040911015) (lf 16040911015)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 864770298124697616) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 8265006136212335362102) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 1071964473856475204) (lf 15772246155) (lf 15772246155)) (node (lf 16577880275) (lf 1153022670817132582) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175837705) (lf 6715398554930970476572) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412501) (lf 15033172044) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839052823) (lf 13288128520) (lf 5839052823) (lf 5839052823)) (node (lf 3195149) (lf 1153055660595642472) (lf 3195149) (lf 3195149))) (node (node (lf 118207768879251) (lf 105563719991326) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719513) (lf 140747891376140) (lf 106115288719513) (lf 106115288719513)) (node (lf 140752589668560) (lf 8707691942095406694412) (lf 140752589668560) (lf 140752589668560)) (lf 3375437)) (node (node (lf 999903581552459918) (lf 123156845821996) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047702584) (lf 1130504672546062372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906726091) (lf 13959299120) (lf 15906726091) (lf 15906726091)) (lf 783720904101576748))) (node (node (node (lf 1155085) (lf 131951059927056) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 963875879145504832) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523156041) (lf 140754334302278) (lf 44535523156041) (lf 44535523156041)) (node (lf 134705476960436) (lf 140750776483888) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 10134659219) (lf 1080949679992668188) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 85221546491912) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510272585) (lf 1098969576328445960) (lf 6510272585) (lf 6510272585)) (lf 3490077)) (node (node (lf 7896026205551489900690) (lf 123155906297886) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548467) (lf 140754333843470) (lf 1548467) (lf 1548467)) (node (lf 1892547) (lf 8560036925811680657422) (lf 1892547) (lf 1892547)) (lf 3318163)) (node (node (lf 1026915284114751620) (lf 95662746697774) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 936839992360697894) (lf 1614019) (lf 1614019)) (node (lf 131957302050988) (lf 114362497499206) (lf 131957302050988) (lf 131957302050988)) (lf 1597512)))) (node (node (node (node (lf 1204363) (lf 8264843985735028801552) (lf 1204363) (lf 1204363)) (node (lf 3825524745) (lf 7896026217641687826484) (lf 3825524745) (lf 3825524745)) (node (lf 98531217821732469624815622) (lf 127553751547952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722695761) (lf 6789149506826970382372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 774704907278172292) (lf 8265006119719660945432) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477615) (lf 131954281152576) (lf 4362477615) (lf 4362477615)) (node (lf 15034097808) (lf 140754334613612) (lf 15034097808) (lf 15034097808)) (node (lf 25502318700) (lf 9076870042139403075640) (lf 25502318700) (lf 25502318700))) (node (node (lf 99516339658901) (lf 7084324430306089467934) (lf 99516339658901) (lf 99516339658901)) (node (lf 7010591510958326464662) (lf 127553751547912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 1062958370958917640) (lf 2056415) (lf 2056415)) (lf 3309875)) (node (node (lf 1269787) (lf 864785691555921964) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 936833944711200790) (lf 4094074925) (lf 4094074925)) (node (lf 1892455) (lf 10066722838) (lf 1892455) (lf 1892455)) (lf 3482023))) (node (node (node (lf 1006706695) (lf 7084333429808762830864) (lf 1006706695) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 963869282075787316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 1044936279022436408) (lf 57729796874309) (lf 57729796874309)) (node (lf 141303419314385) (lf 8707908128071660404772) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 711647915559436422) (lf 131951596797976) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91882494649641645491191824) (lf 16107044936) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 117112149942421) (lf 891790796242665480) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 9076897071433748742214) (lf 3260675) (lf 3260675))) (node (node (lf 30238650343447) (lf 98966650126366) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543157) (lf 747682759690207244) (lf 4362543157) (lf 4362543157)) (node (lf 6375989279) (lf 7305550241306580729868) (lf 6375989279) (lf 6375989279)) (lf 3547567)) (node (node (lf 990895282651873428) (lf 1008900880974053420) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309039) (lf 16846225512) (lf 4228309039) (lf 4228309039)) (node (lf 1908841) (lf 134151425392676) (lf 1908841) (lf 1908841)) (lf 684626312694005776))) (node (node (node (lf 4899086345) (lf 8855301925681393827856) (lf 4899086345) (lf 4899086345)) (node (lf 90673421238057828838834188) (lf 12214435894) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 140750642962500) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007157) (lf 936849882931986480) (lf 2007157) (lf 2007157))) (node (node (lf 10035244958226898321416) (lf 8264952078723155656732) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93091568025198314593222676) (lf 1008923970718318670) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116164759) (lf 16509747208) (lf 135804116164759) (lf 135804116164759)) (node (lf 3211535) (lf 9076897093423981297774) (lf 3211535) (lf 3211535))) (node (node (lf 100615582834823) (lf 10603790366) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845495992472) (lf 747682759824424974) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 942181) (lf 8707800028486463782924) (lf 942181) (lf 942181)) (lf 3539277)) (node (node (lf 352291) (lf 98967723868206) (lf 352291) (lf 352291)) (node (lf 141300197744825) (lf 1044925283906158628) (lf 141300197744825) (lf 141300197744825)) (node (lf 7584194667) (lf 16375513136) (lf 7584194667) (lf 7584194667)) (lf 94568939356204))) (node (node (node (lf 42334217707533) (lf 8264852997332330070040) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049777679) (lf 963875879145537600) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412361) (lf 1130533262801600592) (lf 53331750412361) (lf 53331750412361)) (node (lf 135805189939383) (lf 1071984262045827120) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14161207443) (lf 10469605404) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 1269768) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 712729) (lf 114354578391048) (lf 712729) (lf 712729)) (lf 3440927)) (node (node (lf 1253401) (lf 8264925065921484406828) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 137998641790996) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 7305739393590442262542) (lf 1876069) (lf 1876069)) (lf 3490145)) (node (node (lf 88859811120685952352403462) (lf 1080959575597350958) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 1062940781927301158) (lf 1613893) (lf 1613893)) (node (lf 62129856700463) (lf 17181491270) (lf 62129856700463) (lf 62129856700463)) (lf 131954482479182))))) (node (node (node (node (node (lf 90119) (lf 14362001475) (lf 90119) (lf 90119)) (node (lf 1035927981531652258) (lf 1080959575597367342) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115941660810297348) (lf 1130537658029604902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131957436268774) (lf 17181573200) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 86321394720907) (lf 94568200896536) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384938639) (lf 1008911876090347584) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 1130538760359821392) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913385) (lf 140753863868464) (lf 7986913385) (lf 7986913385))) (node (node (lf 29139004497941) (lf 10469621788) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 137999849668616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794649) (lf 17180262408) (lf 794649) (lf 794649)) (lf 3457321)) (node (node (lf 31337759285257) (lf 810742496027377708) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466523) (lf 936833944576983060) (lf 1466523) (lf 1466523)) (node (lf 6778560549) (lf 7305793436785970806798) (lf 6778560549) (lf 6778560549)) (lf 3178861))) (node (node (node (lf 4630585349) (lf 711647910793822224) (lf 4630585349) (lf 4630585349)) (node (lf 7046832165) (lf 8265006135112823734324) (lf 7046832165) (lf 7046832165)) (node (lf 44535120453701) (lf 138004682096688) (lf 44535120453701) (lf 44535120453701)) (node (lf 13577312605488510795824) (lf 1044925280483147812) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 43433863553039) (lf 1080947480969445400) (lf 43433863553039) (lf 43433863553039)) (node (lf 62125695688721) (lf 117653516173384) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430150867) (lf 639588113840177160) (lf 14430150867) (lf 14430150867)) (node (lf 141303419248833) (lf 8560226106682844512324) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 99516339626117) (lf 8264916051025648255006) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 138004682096648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 140751447654408) (lf 2056395) (lf 2056395)) (lf 3359031)) (node (node (lf 1269907) (lf 8855301941074556616748) (lf 1269907) (lf 1269907)) (node (lf 499741) (lf 16845668388) (lf 499741) (lf 499741)) (node (lf 6912794663) (lf 8707601875600417259542) (lf 6912794663) (lf 6912794663)) (lf 3187075))) (node (node (node (lf 4764852231) (lf 95667175669776) (lf 4764852231) (lf 4764852231)) (node (lf 15772016811) (lf 8265105214304626065460) (lf 15772016811) (lf 15772016811)) (node (lf 7047094345) (lf 1130512371275055172) (lf 7047094345) (lf 7047094345)) (node (lf 1153054011597586640) (lf 828753594659766310) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1187857) (lf 7895918118056491204636) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 963886874261880908) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 10066509832) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3514795) (lf 1153051260938453072) (lf 3514795) (lf 3514795))) (node (node (lf 30238650327047) (lf 864777994706092062) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825639449) (lf 891797947766325260) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 129751768203276) (lf 1843297) (lf 1843297)) (lf 3342661)) (node (node (lf 10551960965571011592206) (lf 11543363628) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 16510050422) (lf 12953575583) (lf 12953575583)) (node (lf 131957033582820) (lf 127554489745446) (lf 131957033582820) (lf 131957033582820)) (lf 83567716098072))) (node (node (node (lf 5033271307) (lf 9664299024) (lf 5033271307) (lf 5033271307)) (node (lf 846771849111306380) (lf 116560447045686) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124497688531337228) (lf 1130531063107223622) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7852433461) (lf 936856480001851440) (lf 7852433461) (lf 7852433461))) (node (node (lf 9731948684) (lf 7822284264148849655836) (lf 9731948684) (lf 9731948684)) (node (lf 103916265447589) (lf 117661971955796) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 1098968476816801800) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3277077)) (node (node (lf 118209782145171) (lf 10603823134) (lf 118209782145171) (lf 118209782145171)) (node (lf 499755) (lf 882790748645785614) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 127552879132686) (lf 1892581) (lf 1892581)) (lf 3211601)) (node (node (lf 1466531) (lf 864786791201767470) (lf 1466531) (lf 1466531)) (node (lf 140750441922748) (lf 91269867372582) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315497005) (lf 135252279214136) (lf 7315497005) (lf 7315497005)) (lf 12080144436)))) (node (node (node (node (lf 1204357) (lf 6420151563962208682000) (lf 1204357) (lf 1204357)) (node (lf 3288653861) (lf 116559910174766) (lf 3288653861) (lf 3288653861)) (node (lf 116561454579844) (lf 138001057775664) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407344877742) (lf 17181769832) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95117487743109) (lf 8264952076524132401176) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664260750) (lf 8265096213702441074752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843418129) (lf 1071984265065775208) (lf 62127843418129) (lf 62127843418129)) (node (lf 974905) (lf 1153030368606601272) (lf 974905) (lf 974905))) (node (node (lf 83418980840614172431630340) (lf 8855401011470265925660) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091751) (lf 138001057775624) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827037) (lf 140749836845064) (lf 1827037) (lf 1827037)) (lf 3522861)) (node (node (lf 101715094462613) (lf 8855247897879028072492) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056347) (lf 1071941933398343700) (lf 2056347) (lf 2056347)) (node (lf 15638241445) (lf 9076897040647423164430) (lf 15638241445) (lf 15638241445)) (lf 3162479))) (node (node (node (lf 4630814725) (lf 6420241635954756255760) (lf 4630814725) (lf 4630814725)) (node (lf 3825606665) (lf 1080962874132201524) (lf 3825606665) (lf 3825606665)) (node (lf 5436416071) (lf 17181138992) (lf 5436416071) (lf 5436416071)) (node (lf 132507192107217) (lf 8560118002699601379364) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87420906365067) (lf 8265096191712208519192) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416605713) (lf 1080980466318344264) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134419) (lf 1062926485121237000) (lf 14430134419) (lf 14430134419)) (node (lf 141303352131776) (lf 1153051260133146692) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 6641530511650192507012) (lf 8264925058224903012382) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825655861) (lf 17181925384) (lf 3825655861) (lf 3825655861)) (node (lf 15101304989) (lf 140753058463752) (lf 15101304989) (lf 15101304989)) (lf 3506491)) (node (node (lf 1279055281468424212) (lf 954857684640268332) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12685058221) (lf 1269808) (lf 12685058221) (lf 12685058221)) (node (lf 15638257831) (lf 9076897045045469675542) (lf 15638257831) (lf 15638257831)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 98965710602256) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 131953475846196) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1130531062973005892) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 7674674288259443916838) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 7895981168451274506268) (lf 26939175854089) (lf 26939175854089)) (node (lf 8929043885775664726162) (lf 1080981565829988428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653250196) (lf 393224) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227913) (lf 9076870068527682142312) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546404981246148614) (lf 7896071241543333707806) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 466969) (lf 1062934733606715404) (lf 466969) (lf 466969)) (node (lf 123709958095056) (lf 891789696731316236) (lf 123709958095056) (lf 123709958095056)) (lf 3293511)) (node (node (lf 855771350710796430) (lf 8855401020266358947884) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 90170355744804) (lf 1581121) (lf 1581121)) (node (lf 16108036324) (lf 17181229094) (lf 16108036324) (lf 16108036324)) (lf 10469531676))) (node (node (node (lf 11476787339) (lf 116557896908816) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763625100) (lf 131953610063926) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100948774286038799349235726) (lf 1098987171132375110) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 134706416484532) (lf 1044943972181000240) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 13959831692) (lf 85767007830044) (lf 13959831692) (lf 13959831692)) (node (lf 134702591025301) (lf 123159664394326) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510272597) (lf 882796790993436680) (lf 6510272597) (lf 6510272597)) (lf 3391773)) (node (node (lf 118209782145159) (lf 116558836432926) (lf 118209782145159) (lf 118209782145159)) (node (lf 352283) (lf 1130531059349127182) (lf 352283) (lf 352283)) (node (lf 1876131) (lf 17181032462) (lf 1876131) (lf 1876131)) (lf 3473755)) (node (node (lf 125906229502117) (lf 8855301942174068244526) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 1130511269750145062) (lf 581699) (lf 581699)) (node (lf 131957302051044) (lf 127556503011396) (lf 131957302051044) (lf 131957302051044)) (lf 5235081283)))) (node (node (node (node (lf 1204359) (lf 702640711539064848) (lf 1204359) (lf 1204359)) (node (lf 3825606695) (lf 123156980039726) (lf 3825606695) (lf 3825606695)) (node (lf 47834058006599) (lf 138001997414448) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856946225) (lf 17181818990) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 702640716170477700) (lf 8264961083723387158552) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622125) (lf 117660629778496) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901283135817486237712) (lf 1130538761970434152) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1693418338862825528) (lf 9003056044246666379320) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 99516339626131) (lf 131951865233436) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669463) (lf 138001997414408) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 140750642249736) (lf 1810587) (lf 1810587)) (lf 3326257)) (node (node (lf 101165338640532) (lf 8264961094718503436332) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575917) (lf 828747553654112278) (lf 4362575917) (lf 4362575917)) (node (lf 16443547845) (lf 135249863294996) (lf 16443547845) (lf 16443547845)) (lf 3375473))) (node (node (node (lf 11074183301) (lf 7822194185559232315408) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786177097736) (lf 1008905279020564532) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 4899528713) (lf 1130512370469748792) (lf 4899528713) (lf 4899528713)) (node (lf 141303419347177) (lf 8560181053094384680996) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96217938927759) (lf 117657945423896) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583834161) (lf 14362001480) (lf 7583834161) (lf 7583834161)) (node (lf 7852433477) (lf 78068546912264) (lf 7852433477) (lf 7852433477)) (node (lf 3195139) (lf 9076843028238220197958) (lf 3195139) (lf 3195139))) (node (node (lf 7822230220957683957892) (lf 810734799580200990) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825655833) (lf 10403020812) (lf 3825655833) (lf 3825655833)) (node (lf 6510338079) (lf 140753998102536) (lf 6510338079) (lf 6510338079)) (lf 3473729)) (node (node (lf 121506572181645) (lf 94563235102764) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592311) (lf 16845946950) (lf 4362592311) (lf 4362592311)) (node (lf 16577781959) (lf 114360215797796) (lf 16577781959) (lf 16577781959)) (lf 3539325))) (node (node (node (lf 891803995751956615) (lf 864770298393133072) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 90671650296583557193433100) (lf 105565330604086) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128656485138570) (lf 1130534361507938372) (lf 128656485138570) (lf 128656485138570)) (node (lf 16577880243) (lf 9003056034351061729318) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 95667980976156) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864341) (lf 16107044940) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667543) (lf 13959299080) (lf 7986667543) (lf 7986667543)) (node (lf 3244301) (lf 1153056760107286632) (lf 3244301) (lf 3244301))) (node (node (lf 87421443301511) (lf 86866519457822) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288703129) (lf 140754333827084) (lf 106115288703129) (lf 106115288703129)) (node (lf 140752589652176) (lf 7305793435686459179020) (lf 140752589652176) (lf 140752589652176)) (lf 3391821)) (node (node (lf 8191210140077751713934) (lf 131952938975276) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702576) (lf 882795697320525860) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906726059) (lf 15570108464) (lf 15906726059) (lf 15906726059)) (lf 878297596391964716))) (node (node (node (lf 24740957888523) (lf 8264843990133075312664) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026184060967) (lf 1008911876090298432) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412365) (lf 1044949473161969744) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023543) (lf 1062963868517138480) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 10469572636) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 137998104625160) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794711) (lf 140748628738056) (lf 794711) (lf 794711)) (lf 3522845)) (node (node (lf 7896026202252887867526) (lf 131951999451166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 10403086356) (lf 1548459) (lf 1548459)) (node (lf 1892515) (lf 1153012773601722382) (lf 1892515) (lf 1892515)) (lf 3375457)) (node (node (lf 1026919682161262724) (lf 11677532206) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 1130517866820010022) (lf 1630403) (lf 1630403)) (node (lf 130307833233580) (lf 127556637229126) (lf 130307833233580) (lf 130307833233580)) (lf 117660831105100)))) (node (node (node (node (lf 7158066364012550996100) (lf 85771570872336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897703) (lf 8264961099116549947444) (lf 7046897703) (lf 7046897703)) (node (lf 126458200121538) (lf 138004279394352) (lf 126458200121538) (lf 126458200121538)) (node (lf 62129722695729) (lf 8560036937906308562980) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 774704907479523460) (lf 105563317338136) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288719377) (lf 5235114056) (lf 3288719377) (lf 3288719377)) (node (lf 16107839632) (lf 1099009161364930670) (lf 16107839632) (lf 16107839632)) (node (lf 208914994790460) (lf 9076897063737167347768) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 117108525703317) (lf 774706002426953758) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925158) (lf 138004279394312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 1107994367903711240) (lf 1826971) (lf 1826971)) (lf 3375413)) (node (node (lf 237595) (lf 864785691690139692) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 1044920335768289302) (lf 4094074909) (lf 4094074909)) (node (lf 7047274567) (lf 108861718052886) (lf 7047274567) (lf 7047274567)) (lf 3252619))) (node (node (node (lf 1543577607) (lf 783705504831881232) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 1008905279020580916) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 1130531062167699512) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153054011731837160) (lf 9003056033251550101540) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 783705509597364358) (lf 6641539521041959993372) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 117653516173388) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 1044913185854963720) (lf 134704470319253) (lf 134704470319253)) (node (lf 3293443) (lf 1153055658313941062) (lf 3293443) (lf 3293443))) (node (node (lf 47830836387863) (lf 7084369466302363254814) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542169) (lf 85221546786828) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101321431) (lf 81373255860236) (lf 15101321431) (lf 15101321431)) (lf 3178821)) (node (node (lf 990895282651873420) (lf 11543347244) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309023) (lf 15838961772) (lf 4228309023) (lf 4228309023)) (node (lf 7584161865) (lf 135250937036836) (lf 7584161865) (lf 7584161865)) (lf 79169669586960))) (node (node (node (lf 4899151881) (lf 105562780467216) (lf 4899151881) (lf 4899151881)) (node (lf 95119232770189) (lf 963870381587415094) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 140754334285892) (lf 59928551661581) (lf 59928551661581)) (node (lf 958579) (lf 1062950674377408560) (lf 958579) (lf 958579))) (node (node (lf 10035389073414974177288) (lf 8855247889082935050268) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973740197) (lf 1080981565829988430) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068487) (lf 2097160) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244303) (lf 1153056760912593012) (lf 3244303) (lf 3244303))) (node (node (lf 118207768879239) (lf 86866653708318) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717040857240) (lf 1130494775464869902) (lf 101717040857240) (lf 101717040857240)) (node (lf 827427) (lf 8707908114877520871436) (lf 827427) (lf 827427)) (lf 3359055)) (node (node (lf 417827) (lf 7896026214343152943150) (lf 417827) (lf 417827)) (node (lf 141300197728441) (lf 1062939682415673380) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315742797) (lf 16509747248) (lf 7315742797) (lf 7315742797)) (lf 107213927055404))) (node (node (node (lf 42333143932933) (lf 86871619387416) (lf 42333143932933) (lf 42333143932933)) (node (lf 91276186993368266130636814) (lf 1008911876090331200) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843434569) (lf 1071971070926241872) (lf 62127843434569) (lf 62127843434569)) (node (lf 135805928259798) (lf 1099005860212703280) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14161436819) (lf 954848888547295260) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424645268) (lf 2056200) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794709) (lf 127550328537096) (lf 794709) (lf 794709)) (lf 3473695)) (node (node (lf 13745439023113) (lf 8855220876281263800364) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564843) (lf 828747553519894548) (lf 1564843) (lf 1564843)) (node (lf 7315726437) (lf 8560117990604973473806) (lf 7315726437) (lf 7315726437)) (lf 3514795)) (node (node (lf 100617059360903) (lf 11677564974) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412161093) (lf 1130533259983028262) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076637231) (lf 127557308317776) (lf 61030076637231) (lf 61030076637231)) (lf 639043))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 15033172003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 11677581358) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943859833552900) (lf 140748629696550) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1080995317913796782) (lf 130857453863016) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95117487743115) (lf 8264925054926368129048) (lf 95117487743115) (lf 95117487743115)) (node (lf 855780147877691534) (lf 1080969471202017344) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843418185) (lf 140754334384208) (lf 62127843418185) (lf 62127843418185)) (node (lf 974965) (lf 140753998102576) (lf 974965) (lf 974965))) (node (node (lf 46731190542357) (lf 8855392004271011168284) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 10402267144) (lf 101717107957927) (lf 101717107957927)) (node (lf 598041) (lf 936849882931986440) (lf 598041) (lf 598041)) (lf 3309867)) (node (node (lf 1677893641) (lf 7822230229749414133804) (lf 1677893641) (lf 1677893641)) (node (lf 2056371) (lf 1130517865612050452) (lf 2056371) (lf 2056371)) (node (lf 15906709733) (lf 8560172033800502018062) (lf 15906709733) (lf 15906709733)) (lf 3195245))) (node (node (node (lf 1409392645) (lf 711647911062257680) (lf 1409392645) (lf 1409392645)) (node (lf 3825508361) (lf 105565196386356) (lf 3825508361) (lf 3825508361)) (node (lf 4899528773) (lf 138005084799024) (lf 4899528773) (lf 4899528773)) (node (lf 13577312604388730732592) (lf 1062939679261065252) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 43432789794827) (lf 10201169944) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362477613) (lf 131948912164936) (lf 4362477613) (lf 4362477613)) (node (lf 16309199059) (lf 9395339272) (lf 16309199059) (lf 16309199059)) (node (lf 17248944352) (lf 8781587035567761784900) (lf 17248944352) (lf 17248944352))) (node (node (lf 117108525670533) (lf 94568603549726) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 138005084798984) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 1062977062656868360) (lf 1663131) (lf 1663131)) (lf 3424567)) (node (node (lf 1269899) (lf 105564659515436) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 11141341222) (lf 12953559221) (lf 12953559221)) (node (lf 16040927463) (lf 9002749780780306956310) (lf 16040927463) (lf 16040927463)) (lf 3219847))) (node (node (node (lf 4765048839) (lf 7084360451406527102992) (lf 4765048839) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 117659824472116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416009) (lf 936856485035114564) (lf 5436416009) (lf 5436416009)) (node (lf 1990771) (lf 936839987327270950) (lf 1990771) (lf 1990771))) (node (node (lf 9346855575561) (lf 8264852999531353325596) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308936883) (lf 1008922871206674508) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 1098960780235292680) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3547567) (lf 1153052360450097232) (lf 3547567) (lf 3547567))) (node (node (lf 47830836371463) (lf 864777994974527518) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362543129) (lf 936833944040112140) (lf 4362543129) (lf 4362543129)) (node (lf 193520556818512) (lf 134149814779916) (lf 193520556818512) (lf 193520556818512)) (lf 3162439)) (node (node (lf 10551960982613777399830) (lf 8265096202707324796972) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 2097307) (lf 12819292335) (lf 12819292335)) (node (lf 131957033582820) (lf 130853024677926) (lf 131957033582820) (lf 131957033582820)) (lf 10201096216))) (node (node (node (lf 9597722763) (lf 1080943082922950672) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674276) (lf 8265105215404137693238) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028331806791) (lf 1062958374113345606) (lf 61028331806791) (lf 61028331806791)) (node (lf 134706483601589) (lf 1044942872669356080) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114358941237388) (lf 7896071240443822080028) (lf 114358941237388) (lf 114358941237388)) (node (lf 103916265447573) (lf 123159530176596) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108003719927611542) (lf 140748494503944) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293461)) (node (node (lf 100615985488007) (lf 963857187447881758) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 1130511268139532302) (lf 516147) (lf 516147)) (node (lf 1925349) (lf 130851414065166) (lf 1925349) (lf 1925349)) (lf 3244369)) (node (node (lf 1351717) (lf 7822284274044454305838) (lf 1351717) (lf 1351717)) (node (lf 140750441922744) (lf 137999849750566) (lf 140750441922744) (lf 140750441922744)) (node (lf 110016382146554406048989228) (lf 17181376568) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 12885450816)))) (node (node (node (node (lf 1335429) (lf 684626313432203280) (lf 1335429) (lf 1335429)) (node (lf 3825524773) (lf 8265105211006091182126) (lf 3825524773) (lf 3825524773)) (node (lf 125357547602052) (lf 107762541953072) (lf 125357547602052) (lf 125357547602052)) (node (lf 1974385) (lf 134156257230956) (lf 1974385) (lf 1974385))) (node (node (lf 95118293082253) (lf 8855247886883911794712) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664227982) (lf 8855392024062220468288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750363153) (lf 1130534363923857512) (lf 53331750363153) (lf 53331750363153)) (node (lf 958569) (lf 8781587028970692018232) (lf 958569) (lf 958569))) (node (node (lf 86321931657363) (lf 117658213859356) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505339063) (lf 107762541953032) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810643) (lf 891820483057057800) (lf 1810643) (lf 1810643)) (lf 3359023)) (node (node (lf 101165338640532) (lf 98967589650476) (lf 101165338640532) (lf 101165338640532)) (node (lf 9224227824150015983770) (lf 10403102742) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443613413) (lf 1153055654555844622) (lf 16443613413) (lf 16443613413)) (lf 3244399))) (node (node (node (lf 10000375941) (lf 7084324422609508073488) (lf 10000375941) (lf 10000375941)) (node (lf 7046897713) (lf 12080185396) (lf 7046897713) (lf 7046897713)) (node (lf 57729796874311) (lf 17181925424) (lf 57729796874311) (lf 57729796874311)) (node (lf 141303419363561) (lf 8707691955289546227748) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 96216999387275) (lf 8855392002071987912728) (lf 96216999387275) (lf 96216999387275)) (node (lf 62126769446957) (lf 14227767368) (lf 62126769446957) (lf 62126769446957)) (node (lf 8929188018558074372242) (lf 9529573384) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303352131776) (lf 1153055658179723332) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 7822122132367603810436) (lf 95668115193886) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543159) (lf 698136016963354636) (lf 4362543159) (lf 4362543159)) (node (lf 14832803997) (lf 1108016358136594440) (lf 14832803997) (lf 14832803997)) (lf 3350935)) (node (node (lf 1279055281468424204) (lf 1008900880974020652) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12685058205) (lf 2056240) (lf 12685058205) (lf 12685058205)) (node (lf 16577847527) (lf 91270471270436) (lf 16577847527) (lf 16577847527)) (lf 3441021))) (node (node (node (lf 11208417415) (lf 7084369458605781860368) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 864791189248278582) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 1062957274601717828) (lf 5302231115) (lf 5302231115)) (node (lf 16443662547) (lf 8560118003799113007142) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898505) (lf 8855211860285916020764) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 14362001484) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 12348489736) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 1153052362060709992) (lf 3326217) (lf 3326217))) (node (node (lf 87421443301523) (lf 8265006123018195828766) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719541) (lf 1071941932861472780) (lf 106115288719541) (lf 106115288719541)) (node (lf 140752589668572) (lf 936825693676109836) (lf 140752589668572) (lf 140752589668572)) (lf 3342663)) (node (node (lf 999886538786652302) (lf 117659287601196) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806208975238779568176) (lf 137999715532836) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449976939) (lf 12348489776) (lf 7449976939) (lf 7449976939)) (lf 878296495940796446))) (node (node (node (lf 13624270987) (lf 117657408552976) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 105558351347776) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 1130537660177088582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1103514964915290292) (lf 1062958370958917680) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1543675923) (lf 85767142047772) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 131955757547606) (lf 103915996881045) (lf 103915996881045)) (node (lf 712789) (lf 936839987327189000) (lf 712789) (lf 712789)) (lf 3440925)) (node (node (lf 6715326495144419672198) (lf 8265105202209998159902) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11584834534455200006170) (lf 1071941932995690510) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1925351) (lf 6125057700878335901710) (lf 1925351) (lf 1925351)) (lf 3490139)) (node (node (lf 810742502000967812) (lf 105564793733166) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 891803996086911014) (lf 614467) (lf 614467)) (node (lf 1080994218402152620) (lf 135253084520516) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 131948912115779)))) (node (node (node (node (lf 1335431) (lf 702640711941718032) (lf 1335431) (lf 1335431)) (node (lf 3288653833) (lf 131953073193006) (lf 3288653833) (lf 3288653833)) (node (lf 98530627489893313900199942) (lf 114359611818032) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856913489) (lf 135256305746036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 774698310208405636) (lf 100065759117336) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189365777) (lf 8855446067257749012544) (lf 26941189365777) (lf 26941189365777)) (node (lf 132506252353681) (lf 1071986464089030764) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056435) (lf 9076843020541638803512) (lf 2056435) (lf 2056435))) (node (node (lf 117108525670547) (lf 6420241643651337650206) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418967) (lf 114359611817992) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827027) (lf 936857579513495560) (lf 1827027) (lf 1827027)) (lf 3162419)) (node (node (lf 12349284502) (lf 100067101294636) (lf 12349284502) (lf 12349284502)) (node (lf 4362575901) (lf 882790749182656534) (lf 4362575901) (lf 4362575901)) (node (lf 16443547813) (lf 90170020102166) (lf 16443547813) (lf 16443547813)) (lf 3408241))) (node (node (node (lf 13221666949) (lf 8855211853688846254096) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1080962874132234292) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 936849887965347896) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057856721) (lf 8707755005684329529380) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 96217938911371) (lf 8855446045267516456984) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703057) (lf 1080987063388209224) (lf 7583703057) (lf 7583703057)) (node (lf 5704818709) (lf 828740400519954440) (lf 5704818709) (lf 5704818709)) (node (lf 3219847) (lf 1153049061244076102) (lf 3219847) (lf 3219847))) (node (node (lf 7822230220957885309060) (lf 7822230222052832739358) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 466999) (lf 16845471756) (lf 466999) (lf 466999)) (node (lf 6376054863) (lf 78074720927756) (lf 6376054863) (lf 6376054863)) (lf 3506497)) (node (node (lf 846763051944411276) (lf 954857684640301100) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 16846028880) (lf 4362592303) (lf 4362592303)) (node (lf 16577781927) (lf 127554355527716) (lf 16577781927) (lf 16577781927)) (lf 3383707))) (node (node (node (lf 1677860873) (lf 864770298527350800) (lf 1677860873) (lf 1677860873)) (node (lf 90673421238059478307651620) (lf 963870381587365942) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 1107993270875504708) (lf 59928820162629) (lf 59928820162629)) (node (lf 16309182643) (lf 1153049059096592422) (lf 16309182643) (lf 16309182643))) (node (node (lf 44533509398541) (lf 810733699665920028) (lf 44533509398541) (lf 44533509398541)) (node (lf 93091568025198314593337380) (lf 1080980466318344270) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 15570108424) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293453) (lf 1153052362329145452) (lf 3293453) (lf 3293453))) (node (node (lf 100615985504407) (lf 86866653675550) (lf 100615985504407) (lf 100615985504407)) (node (lf 864792845495992472) (lf 698139315632504846) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 843877) (lf 8560172032700990390284) (lf 843877) (lf 843877)) (lf 3457357)) (node (node (lf 303139) (lf 7896017207143898185774) (lf 303139) (lf 303139)) (node (lf 1441187619047669808) (lf 891802896575283236) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9224444023324234301610) (lf 15838576688) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 107213927022636))) (node (node (node (lf 24740957921293) (lf 8855139800492854706200) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026184060943) (lf 12885491776) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843434573) (lf 1130531063778312272) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986667575) (lf 140751447654448) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 963856087936237596) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 85221680726024) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 712777) (lf 107756703318024) (lf 712777) (lf 712777)) (lf 3359007)) (node (node (lf 7896026205551489900678) (lf 7084333445201925619756) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548443) (lf 747682760227078164) (lf 1548443) (lf 1548443)) (node (lf 1990891) (lf 1044913185855242254) (lf 1990891) (lf 1990891)) (lf 3408225)) (node (node (lf 1368103) (lf 963865983540887598) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1044926383417786406) (lf 1663171) (lf 1663171)) (node (lf 131957302001836) (lf 134153707094086) (lf 131957302001836) (lf 131957302001836)) (lf 622659)))) (node (node (node (node (lf 1089541) (lf 6346391609265000529936) (lf 1089541) (lf 1089541)) (node (lf 7046750217) (lf 864790089602433076) (lf 7046750217) (lf 7046750217)) (node (lf 117661100425350) (lf 129752774836272) (lf 117661100425350) (lf 117661100425350)) (node (lf 62129722499121) (lf 9002758795676143108132) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171471) (lf 1008889885857742872) (lf 1171471) (lf 1171471)) (node (lf 7583703087) (lf 116553870311496) (lf 7583703087) (lf 7583703087)) (node (lf 131956429430928) (lf 1130538762373087342) (lf 131956429430928) (lf 131956429430928)) (node (lf 25502318652) (lf 8560181070686570725444) (lf 25502318652) (lf 25502318652))) (node (node (lf 99516071190661) (lf 774706002561171486) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925142) (lf 129752774836232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 140750776483848) (lf 1728715) (lf 1728715)) (lf 3391797)) (node (node (lf 253979) (lf 7822284272944942678060) (lf 253979) (lf 253979)) (node (lf 499765) (lf 1071941933532561430) (lf 499765) (lf 499765)) (node (lf 7986864231) (lf 127553416003606) (lf 7986864231) (lf 7986864231)) (lf 3408249))) (node (node (node (lf 2617319431) (lf 783705505234534416) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 12080234548) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 1071957876786708536) (lf 7047028805) (lf 7047028805)) (node (lf 1085498367919587536) (lf 1153049058962374692) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 783713206245908618) (lf 711654507863588892) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3691421747) (lf 123151745400908) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 1071934784021839880) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 1153056757825585222) (lf 3318163) (lf 3318163))) (node (node (lf 47832447000599) (lf 819741998432305182) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543157) (lf 137998104920076) (lf 4362543157) (lf 4362543157)) (node (lf 15101321375) (lf 90169349013516) (lf 15101321375) (lf 15101321375)) (lf 3195205)) (node (node (lf 8117414155484147122316) (lf 963864884029276204) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 16846258284) (lf 4228243487) (lf 4228243487)) (node (lf 925801) (lf 17181212708) (lf 925801) (lf 925801)) (lf 963849490866397200))) (node (node (node (lf 79791760533807327459983364) (lf 79170072281104) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125925) (lf 1008906378532208694) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124497688531386436) (lf 936857584546742342) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958549) (lf 1098979471933243440) (lf 958549) (lf 958549))) (node (node (lf 10035389090457605750796) (lf 98966515908636) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101716973740181) (lf 14362001486) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 747687700647411720) (lf 135804116066455) (lf 135804116066455)) (lf 3375377)) (node (node (lf 118209782161559) (lf 954849988058906654) (lf 118209782161559) (lf 118209782161559)) (node (lf 105565532897432) (lf 85221681004558) (lf 105565532897432) (lf 105565532897432)) (node (lf 876647) (lf 91268994875406) (lf 876647) (lf 876647)) (lf 3408207)) (node (node (lf 1351843) (lf 8264961095818015064110) (lf 1351843) (lf 1351843)) (node (lf 106115624304824) (lf 1071946881670430756) (lf 106115624304824) (lf 106115624304824)) (node (lf 7584194637) (lf 2097200) (lf 7584194637) (lf 7584194637)) (lf 107213927071788))) (node (node (node (lf 42334217805837) (lf 7084324427007554584600) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 12885524544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523123217) (lf 1130534362313244752) (lf 44535523123217) (lf 44535523123217)) (node (lf 135805928259766) (lf 140753058463792) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 7748434236364146507923) (lf 963856087936253980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 90170355646472) (lf 1499191) (lf 1499191)) (node (lf 696393) (lf 129749620228104) (lf 696393) (lf 696393)) (lf 3490079)) (node (node (lf 1677910037) (lf 95669054717996) (lf 1677910037) (lf 1677910037)) (node (lf 1564827) (lf 882790749048438804) (lf 1564827) (lf 1564827)) (node (lf 7047258181) (lf 8781478919489890746382) (lf 7047258181) (lf 7047258181)) (lf 3539297)) (node (node (lf 127005875364007) (lf 954858784151945262) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943860034904130) (lf 1071947981182058534) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 110620845065368920025317422) (lf 129756331606096) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1597518))))))
set_option maxRecDepth 524288 in
private def p24035 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d72813c3111eb9409603585289ed701347b550058b6e40122e9c5d30a5113762e885ec89b3137426c47878f4e1e1a36cc7a50db11e3e3ce878ea02b09442c0845d20291ca63db872906dd408e2d485c90ad219fa2f8c5870ba218a42f850218b4211ac20c501f8c9a19fa266c1e11eb91326264850f099910461f98410a03b02ac36e874aa03714bc0dc50198a3e1464270501787060a1a808c3c106360dcc1ef46e98f4a1ba2173c3f320210b7e17382df071d40562e785e6a02712a4294430986120e3a808c033081d136626c8528a01f16b42e4500d82be065a104c1e10411402e2d5858b0b91402600d809aa00f09d42ff500586260822801c6291f01400603980ec9fff1bb437c4fbf848a0e3a39fcfbf0e7d3ff60d981349ff7193433e4ff98c1e17127fbc5ad0dcd13a61f9858b0821139e273851709d13df60298f7c9feb1294272460b87e6182a191c5a309ae106a190c32106f60c8a7f9c5890b911b763ce86dc88430034004816e883b0fd420e42fd809a108217cc2fd06e60be27f8c52b1fdf14f42a64f5d80a63d727f6c1590a8213926c9c11d0a5e131a0bbc18b030e364a0b9c177002a05ca7f5cfeb1fda36dc1138de09fdb08ac1198db29fd7335c667822919913fa60ef803103dd19ce1a68349111519b6079812c8bef19cc2b4866c8be717dc2b385f29fcf01ec77d85e504b23f963d887098f361c227f1c6a90aa53c4e3da8f130e1b1cec3864f07897614a2241c48305623c1a049c06701253f86326866a9fbf0c3c185838e9fbb0f1c18d475f8eaa1eb43af468380ce025a340c6810ae21a0a7edc1171fb515561e18f6c8aa7155428685528e4f1e8c39348978cee225a7edc52f07b13f6633f867d0632138a7ebc31509c506f60d081bc9fab14fc2a64fd380ce02527e8c06701753f3e0f1823f00393f362d386049f970f0c1ef4017802e15e27e4c5a508330fb420c4e9d8d1e1a4c74e4fc78b6218127e2c3ed008e106a7e1c2c3071d3f060f085b30af12126330865f10913efe3d386ca8e271e7438947478e8e1e943644fbd802a006c05d4fbb847a0a1a700c6851c013ee62bc86970ca614a27dbc3b707a13ed62e088a08f430e5c1e946c18d821e82201c3eb08053ece3d287469f633ebc7d88dc5041a36da7d8c225043236ba7d7cdb11baa084c6e04fad873e1a727d5c5a70b85193e34b864f0a513ea67d480d70192358a7d4cd3701a2350a04ec44f08c1026604c800b01391c0e1e487029f4f067c1de813b038d3e960cf83bf015207227ccc3b71f313bee1d185e50d410fa62a383d50ef61df439b41d18346074209bc5df1df504c6098800d026d0f9e1f4837107cd1ade01b840c8d6b001c35b86b49f4701ac04b442380a20fd426f85b508453e862c5840a8dcf078418882088d7f1afc3734f9f85960e3a7cec2c306393e6e01b81329f330e641ea4f9787e6077c01c801c9f2b16442054f93847a09923c6c7a50f192dbe5b88b6f0a513e462cc8039081d1d0e3b987429f1f16ac7c44f8d81ea0e3a038c1a700e13e2e03780ba883f0fd420f4f8987ea10827c3c5b10b720a227bec3f51ef91b1e38085470d8e1dfa7bac5350a76270237bcf750ded3e162368f838d861bf27c0c5d10c093dfe236875d0f513df62dc84209ef716dc104420b83c2082a7bcc0f302dd3ba62968ee89eef0ec40dd4f758f6e1dd27b9c127022e00727b8c113024200727b7c5770cd53db611e828c837714bc0dd4f6b87ea108a7b4cf5b0a8d3d9e1fa85b908453d960f085b904153d8e1d583e49ec31d0436ac79d0da93d660d08f588ebb1edc3ae46e58f221b927afc7a70e7d3d762dc82088ec31bb43bb46c38d861d827adc7ab0eed3d661d581bc9eaf0ea479446ef8e421e8c3774f5582b2065a73dc5bf1cf53d4e330839f0d3d3d4639087a30f5d3d3e11e82889e9b16243358f4b8ae2170a7a4c5650cfd3d1e2808aac8b9b1a3c3488de08b97172c2b285cc9e8b378c3498e089e8715c42bb86049e8315942b386049e7f0af416b4f3d8d8a1eca79dc0730bb23ca279cc5af0cfd3cde2d385ca9e6b015c66647998d861e62788c3a11e213cce3d58f249e630ea41ef4f25873a3c92797c3551ddd3cb6192838305213cae0f181e5071d3ca611e826a9e4f057c0c84f258cc21a7a791c3b51e053c8678483d29e3f1b0c37180de9e3b1ccc376c7ad0dd93c6e78483d09e330eb413241d38172074a38fc7330f5a1c7a78bc2bf05b13be677c86269e2b040432d84c69e27178412c4f118bc21a82787c2c31e1b08f41d6838e835b06740d64f0b867e19841e8869d1e131eac3994f078746178477d4f05875e217e08d83d8904b217c05488249e070afc182478182460662381c1a302ae0742305c595082118263d28702818318242b7860a817f02fc00980c08e731b1c39c46b38d661e042b1479584fe1e54387c7b70e1d3c06079801c9dff068c0e94efd894a131a77dc6250d423be63cb87ab8f5a1eaa77bc7311deb1edc37b46ff8efa1bfa779c07304d53bc61b9831c9ddf0e9c1ef4eed875a099a775c36904b13ba61d881bc8de70edc1cb819d052a0f5403b8737035e1b1636286f29dcf037c772c6ed0f5a1b82771c5330a8d06ee0d0811d03750f660d081ba87af0f641b183d69dc306741cb81ac9dbf067c29a83b9038d175e2eb83890a51) (q (ReplayFast.packedGroup 6 0x17942278073121a3bea452c72f0f65223e2f9888f114a3ed4441866103d217947648e3b1d17165c0f84a2d90ee22ec479c507145a23cc6aec39f1ea604143d986c50359354e1f383531aa6153c29588a09aa714f44594d5187ee14a2656c5e51df601fc486c7b10eae118a43bc08f037904b646785cb0782038c84b8ad52142152c2a4887707520f7c1a9864f121a04b2559c265048217b2486c8b311421294457c4c7098600dc3ce412d84d609a41c4838b00da09047c883f70a5204b426488a1921a228427f88ae921b141c7a3412d806a04b2459c90d114213dc459490d89f6141c559464f920609ac134806d0482165c1c483f70c9e19aa481c58f0cd615dc2f648dd8dea1ed479248778b96038c56a8877119f0f041a78eee90ef17cc84b887706a6065c0af908f119e237485183430b8235744c648dd8be623744d8807f0bca354a46ec5c11aa201fc4ea48cf91e6240c46e890d0686170420a8e8a90ef233c43b8cad06862372656c8cf10ee428c656909aa1470d0c51648cf919e426c1d08cad1361233e467839b11b9428684b83c107ca0f9c1c883a707520c9c1a985f310ef428447988cf10ee01742e085e51a4d428684d8cad145a26c4330810503d201fc0d886ef05b5426e4418fb51ab932b602e8cd7213601fc2f28caca13f00d40f7509d80fe2452483c5e51df61ec43ab846308be01fc1fe8906a13717044d850998b1a07c284bc52d1eb142564e18ac100fe240a6aec07f0bca3572849c1f103de15940048206a12314b40de508f80a2107a1f1c3c106a60f8a148c3c7205e0a420dac02f026a06840da85289e030124780508d81ea0b32105c04b041504b607b812ca11715040e85089809a40d2843c6310b8d101625c84048edb012c3b65085805e3ff409a8f2b0f21420e1d583dea10300c40f95071806a41c283fc5411dfd41f600481f4a0f719441664ffd805e3ff2373c04f0dcd41e601a859705e207d283bc033081916662cc8039082141d62cc82e6a0e7162c173460b806e182a396c4630eae1cb2838c58d20df0ba40fa506d80a23e3a2c2c585080541ae2d582fca0d316342e450678b561722832c5b9040d1d1e2d080410042119c06a84190da31d1c02f46b18d621b4404050638b2e07d2830c50d09c9417e2b28f88a0bb0eb4794505b82a603fa82cc58d03e5415e28b854ca0ab16b42c68209040e07d478781f2a0a716640fa505187520f7c827c37d04d541362cc81f284170a142d9820a8edb0a143b6504b86a60f7a1f0c3c107c1408601484590f4b12543b287631ebe3ecc3d2501d808a408413b901ca0930b0c17950478b6e081a822c2450af1410e2b785eca0830f141f24f618b020184014825101023d84201502d8a2e131252bc5a7200525661ba81bc927f14ac26244058b06101209fc13f12b204ec52b413f827e04f449f4e1d9c3a02aa80ac5a90b913f9e1d583d89fb30f140e64f45858a03fa796c1e10b66082400e82c901fd3c8e70d82191c4138962ab84029c3b1b7435c4bd98a7e073a305c4c10c151ede2c5840e8f5b2f5c5ec85288f4f0f1c79647a58806155c20c47a38b3a10623cec591081d1e6e3be85ca8f23021400e47839e8640b23bec6a507cd1dee29f8efe8ee7169c7c047718a5a06e23b7ce25042a38723b6c5b3040d1b9637280068ed716dc7ec476987463f9a2ebc6990bad17362e68f448ecf185480a432387da0c8a04ec4750139070e0cf81c28393067c0e441af833a06ba0d8c19d03610ffe1f583fe88030fac200440787d6101a39dc3291e45072e0cf81ca838f067c0e341c5833e07120fdc1d903f5106e1f6841a83a70f2c0e9441787da105a380c73b0e011bd639d86f48e371df438d47598efa1dea397c77d0eb11c5639787148d9f1cbc36746bd8ee61af23a6c7730e991b5e3b986d68eaf1e6c3ab47058f361c12371c79b0dc51c863d187208e331eb438c47178f5a1c5a3aac7ad0ea91cae3db872a8e4b1edc39246bb8f221aea228c79d08a11d463ce87668da71e9c36947078f4a1c1a358c7a50d61158e3c185628a171dc4285472d8eda142a395c7690a151c6e3b7850a8e331dac28544518ea211421b7c72d06dd1c5e395836e85831c6c16047078e2e0b0235dc719058108ee383823a800f1aec00346b98d72001a358c6b1000d1af635e8006a037068480d503f8b621072810c04520413f262968fd485fb0fd417e4fa5808e3f227d0c53b1f491ade1f986b69f2b0f0c7984ee987e63e5232cc3f31f4112be0d08ee881ff069407f44558d2e1962123c1e3048d081e0f08206840b078410243f787ee11520dbc1a1036d06e60d081b8837f06840df41f583be07d20f8c1df03e107ce0ef81f284070784101440d87e61032166c1e505990fe61fc84ae83df077c0f741cf8346073a0eac1a303a907360d181cca07b0e9434f440f87e6103a205c3f308153dee0278f7a9fef013c7fb4f6580a63d927c8c3f31f2140ee1c1837d063940e625284e0a06f053c00e45598ab217fa136c52f026509a6134837504d940c6285836f20621dba81ac5b11f1140ce2c882e69e1f0f1c78750318efa1cb2817c307071d40b62d7867c9ef7078418c8f7aa057078418985b7040940160f09004a0533c741e74f6780a63d9a783c0f70a5112fe25f8f06880b0fac202502783c2409a7aec1e10626) (ReplayFast.packedGroup 6 0x69c0d180c3034a069c62781e1003a0fcc3e74b4d98f244ec5a64c79849a09445ee4c4f989e09dc1398bfe989f149c28e85150a462d6c13a8b6e983f069c0d180c2981f0ddc1c4826b183e303c59e47d786ee0e2413587d7183e2cf463c8c0f979a094c0d281a70fb611746278c0e98f32cf460f81a5034e077c7cb801d181e0fd422e8c130fd610ac5834c67834a069c63347d786ee0e2413587d7034a069c62d8c6783e6077c2b5801c8fbb0ee41e947db834a069c3ed87dd00391f7e3ef845b08ae2d0a3efcb4708ba311a3e7c1a30fbe1f743e780a916ca11745974c5b98b608341118b0298b72f2c10b8afe989f0fcc00e856d081d1f5e0d281a703c200742b58c5b169a1f5c0f98bdc8faf0fcc627856b0b6609343ee845918f21f5c8438c888faf0fd463383f30fae313a62dd13d049e1f7462d913f044a2d2289fc3f3049e1f7462d8b4308ae44fc5a34c5b849e0fcc22e845b188e316c625913f8c62177c3f14c5b849e0fcc30e87e30c66316a89ec56b07e644f412887dd08ba07cc5ea47d586ee0e241358b3d034a069c3ea81e1003a08942b5913d83e62ce23eacb3d04322cea3e9c1a5034e1f543e9801ca277093c59c47d788521f5a89cc2eb03e144de03f81aea26b16442c784c2a2673c8435051318a5e01bc033852906f206f2897c16302d20072896c243051944ae1e4854102d60742337c5710aca19ba894c3c902ae0732893c54102b2073a892c54102b20742891c3c902ce0732890c4810a66447e88e87610a8d44761d08077035d19c648690f0851f15dc338428b851e0df4145511b823a406a880c3af2201439615590e4a233027c0e55117823a131288ac4970d51444e2968f0484af19841d185e10d3a1ebc3d887210e12095a785c6a90a9d092e33085e521e23c2c3d487af0e521c84125471d8e4a1c72888c5b70409443e10580eaa21b08e414b8768a21712b407f51098096080a883c53b1551441635383e6a207183c3534ed98d4e3b62880c11b036d42d608090b4a1ff0f0c79750fd83fa0d7287dc65521191bfe039825a84ff1bfc13f4f51809e080a388c59303e11bfe37f871085a30b440d842d79ea20b5a87cd0f11e7a06c287bc52b15b9095e15581e904ae0dac16b50f581823b3a879c1e905ad43c62f286a284970dac12582d6a1df0d9c16b50ed889e118a875c1fd1fb943a62f585e98bd215e2873c33b1f6d412e1e0904aa1cb16fc31350e3811a021c00e50e19dea072a86fcf1b0d3d437633290bea1b73c2435050d9914a117a86bc44f08bd435629684af07b200bc044810f0039434e15f90bf873e42fa393c3bd0a72052433b81cb060a1bee39386faa1a3165420750cf80960a32863c3b1218d433625480fea19707f40598286a193125c2a950c78a5a21da862c08f036e09ac13281192181430e13290c18b2607d285fc2d90e421ebc34f50bd874a42ee2ec86a0a1730ea484e50b7894a138a85ac65b05ed42ce04781b6a163154c096c49702594286227846e8d2b16fc34a4a2d80960072181c65f0cc228aa138c2710605241e7c1846e916714fc381464f879628b2250c5b5083904b648383a9025a12842a5852b0a5a0f9c1f2832706fa193c526891514da2ba4391c2bf073e199408582d90e461c8436287af03621a8c450c0730bb209aa327c4a10a960f9c29588a08943241c1d4812d08e221dc45990b10a9212845268ad5122a29b45718975073e0afc7a9832d0cc2113c1e287af0f621dec390875701c6193c16c90a10202042c2648ae88943067c5268ad5122a29b4571839f057e3d4c227853b065a19843d487af0f621cac390875709420b6485081010216131457450b1920e0ea40968471213a41041f283b315aa2aec5368ae3142e25d422780a921622b7457750b18a76052420a8f85039542be08281aca15b1eac7a948b391660f9c1aa88bb1576172c2e0805d19ad22ce56a890708e215244598ae909fe2aea459c8b315c542ae17d838304cd22ce22783a910ee24540ce83a51166196c81e87a90f621ecc3ab86c52142429426284a1094a1cac29b8aeea14b04040d648b3889e22cc7c890a10eae1ec435085d904d2099c043838307120e2c12083f7097e0bea459c4c30992129409188b2a147129426150a187f63b242ec845e9d930fec7c8846100e609a2483c4711d9242942a5890715a92b5e32f869e920f0e9c48390a713aa3bec3d8875715ae2b8a7a3c50908c52b5e2f2844f1e8d241e8518ad7089e27544838aba95af270c56b90950bca0e8c85050a98cbe40f2852d0a515a9429e09483d8a14b429429585f315ba04b43408aef13aa29b42f286771c21429676483e711430d5445050a387b2046c45050a18cbe1a8c3d8875708c6119422783fd154d42761e183e4a1370f0c1464ec99d922b527dac52d1fcd3b2657189d5149a0e8c2f2844f08e23b2433086a30f621d5c7a3d09d08c53b261d185e508e214b41d581bd00e6118c3ab87b11aa719843514add8a7a153a226c44d08c128b605a877a936314ac2a748f3816a0a32447c5ad040911363ab86f0825b11c41e0812d1aa6152c2a4888f07be0ddc1bc83a915aa11344ea85e51df62294479444d889a113c2948aa709ee13fc56e84a515ad23ce231807301c9223e2e58d530a96233c238835307ba28b4447850711e62a8455389b1037a))) (q (ReplayFast.packedGroup 6 0x2faa0a5c041034e06947cb802102960534191841b1f4a10647128bea8837119c2348a570a4e0e2428e837f0a2a148c0d381a305121f5a191d0710082069c0d28f970042161c0cd85ad040e08247fb81ab04de0bfc307862905764084233810300c62e7a15dcc5316fe2e5c0be8746829b41c402081a7034a3e5c3a286cf00be085c15d8ff7200a05345cb832318ad0aee0c38b76829b01043a286cf00be161c2d68ff7029a119c0d58629181e040a0d5c5ad0b8905367fc87a4829701040d381a51f2e0084618821717d2052c365876500be05343a086d50bae2d8c3b68c3f02e318642338494829b05ec0d381a51f2e30c40d184030802155c258841b1616133c5be817102fa2e520a5cf5f0da6100c2eb855716c610643b68467187d00fe0108bad17f62d1c0078ba318f201942c38249049a00fc36586c90d9a3d7c7d98751029605342f881a7034a3e5c63380350356186424a84671866310c5c09139080a31b20d5cc53020630fc202913919390536293851d0a2a148c3d68bd10082316c7fb900517220c8c5f0414b845a2eb203ac6291f5500fe5d68bfb174631e40328075008200fc01e8bef17323fdc1168c3280eb2eb4126802117f62d1c5d18c7900ca017c10b822d00ea2fbc5eb8c331fee41c45cc817d170101d65d682ab045a09345fd8b47174631e4032800f034a069c0a584950ec63ecc20c85a100ea3e5c52b8bde82972eb41168217049a06940d3846708d201d47cb8bcb17be1f7c1428b5880eb2eb4126824917462fec63c8065001e17c403a810397be30fc8388b8c80eb092408081a111da041c3e94065834a06840d381a316922c6c63a8c6300422d1c21883ed008201940a5824d17b6077c7cb8c4b11da1fa43f58075003a00d45c481030d96017c10b822d02f605f45fb87db1875040e7af86b5020610020a5cb49163631d46318b4700ca01042188021034a06840d3822317b6077c7cb8c4b11da26a43f5801d006a07ac5c48a29020a042c02f873f080101960d281a708b2312c7cb86d680c700f4077817d00be1b2c36486cd1ebe1b4c3748713080610040408083029a052c15d855b0aba12cc085806500c606ac29c83b90e0e40c263ccba31f1e2ee20cac15f0329307e31a8b2a981f05f45cf4bfb97462fec5dc4c03845a30ea3edc7db17392fee00786370b950096010802516852f061bb837f07bd210e4218837105e0a6442d4837852a0a8c41b4843905a2f044214bdd9ede17ba5e0c2af10752ec6111822d17a1008e0118021167118b63168f80963f2eb41188b1e97472eb41188afa96df15dc2fa4b4781b2034c5a34b5380c20324235901c963f089457f441b8082106a585c1a5034200d40974a9f8ba23f024dbc3130cfd1b46191817d0da124760f582649197010401f803d18262f948138b92906308cc1158c0b20de2f323f1c27b17c91f661c4837f034e068c2d385ad0512030a3e9c5870a2a148c54f84cb1fe61f3e2b785f48f17161c3c4c6370b85191e2e386351859003e5d6800f1779175e03080c90101003e57d800f1669007e0d381a301860a1410b8b3a801f003c3e7801f0bae191c1188b6b183e0a1410b8bf68c8f08c43238c4b00721b5e1118bda8c8f034c21586468baf40d41188c62803f088c00f8c5b04a21f3c1bb838904d6069428a8523034e3e5c01a858d045a175c89c84cb042e2fac5bb8c0308ba12e44db45d7842e2fa200fc00f01a6094400f85d68c8f11747b045d78eda175c31885ca8baf0ddc1c4826b01ce36d422d8830803f169c834400f8f9e003c0088377071209ac293851d06fe14541c285230bae1f4c14487e3044608c411686d7003e2f7c6468647187d1b5e1c2852316722d245a086478b1a16b48028b6e803f145429387cf0a3a148c2eb838906fe1f4c14487e3044608c41168b0b051a007c007801106ee09ac069864717721b5c22e906b18851b5e12888310dae2f5462187158b1a419a36bc251034624740d088cb0c2a066c2c087670f121e2c36b87430e2a2c7c20346478c8e312c2c0876708ba10ac3c2c7890e86100a323c5a107da09442e785ad16a62f44618858d0b021d9c22e85790f0a1f6432386b296a716b41c285231fee40145a9858d16df15e489c845496a71474209852309d62f545c88be108ba2d3626b89b89617003c00883850a4600e45ed8b5317a11f8e1c4837f0fa60a2428a851d0a4e148c2eb87cf001e00441c28b4d07f61f8c112822116362c2c5a9c5ad0b1640142bc8ff308a92d36579825106ee0e2413587cf06fe1f4c1468bc10c2a007c0cd81a1034e068c58785810ece11743c4878b1196247436b87430e2a101c05d8b1f813e09bc0628081057626d403283b9072e14ec0e486f90dda1c6425981ac8fc72c3c01c8afe8fb70c4421047d38fa61f6c5d147df95fe316c11882070b5a2f6a3edc7d318b6088c11282070b5a2c6a3ebc0c316dd1f562d682068fa7069c0d28f9706ee0e2413587d315e6085c59d82070b5a08c45a447d384a21f4c22e89bc8fa72c3c10b8beb040e16b41188c4a8f9f0ddc1c4826b18ce1f5c1bb838904d606941bf81a7181e2d343ed87cf0512078400e83f30fa61f7c58f8b4f0c2a1f8c3ea8b490c762d4a58fc3f308ba2ec23e9cbdd04462c7a3e7cb4d034a069c3e987cf192e09d45fd81e1003a15cc10347cf8fa6) (q (ReplayFast.packedGroup 6 0x1b5e29f854e8dab0f4c78e91368da73e4481982648da30f640de80671ee51b361d286ed0f5606b485a903c8d93041c35ac3a50359191e1d890d48c5b023c880460786960f5a2f8c37d06e2099a2f4c3af0375018e030802700c504f629c813d038d175e227850a8b3b0a241468067145915861cc8ad68a4f01e40d7451d805e06cc8048ffc81eb03d483d445588aa1474118821f1ae114766bb82171ae511566598cb5043232f2200ccb3041a32c21c2c5070a0a13ec5584103834a069c08141718092030a0a6c8251079005e00c80168207077c018801c80cb15fc2014021977a053457d8065070a155c0078053029a2bec1c28557001e05c4032804b009e0e2428e837f0a46040c1188c63173a2dac20080210bae0a3464684eb192609dc293440198c611ac2348c8d080231d2081c14d15f601941c28557001e012c0278c1316be040c23584691846305c200c5b30c590e161c28c1b04562f321c2c2310dad00862e8814d070a148c03285b302e21b9c08182310446318c5b58b9d17b60fb402080cd0b26155c0078b490032002401080611f8207d417482eb17121154077902b04de02ac36d86dd0d6a1d2c2b084011f22312a081c14d02e2040c5c98c131836232c115859d179a10642c985570e9e003c01f8b3d0d9e0024010805f106205f45bc417182e208cc1188c0a82e3300c60d414d829a161c80a414d82e217c42ab8afb001e013c028804914ae053430385e91826085c5f7460796be085c5ad45e9801e01241bf804f07120a1c01f846b0bd2313c3f145e981ca20fa0b8c1710c6a172a0b8cafb0bd216b40b845e98be2155c007800920b2161c0fa801915f60dfc1c285e9063e181c2e2863502e1181e1c4837f0096081452b828c8bd3077c2c383850a460bac22a85e90b89155e01885568be315742d685f100462caa2f8c55d0be216b45f180238b0e008a2f8c5ad0b0e088c32345d787120dfc81590cf2009157662d8be5179a0844583455b8c2e2a9a2acc55b0ab22c6a2adc55b17ee08445ed455b843e08ac5e545599606084c57f45578b26098c0f9452789ae280228ac09f01c912ce1c483770342069c04a8099083700c4133440188561062191c00901850aee02580c283370e943504171985a085c603414d9846085c5ff414b9dee0f4a081cc1b086e304a041c05320c902065d68231177101d65d68bb904322e9a032c06517ca08c45fb4065842e087c60d40638dca043201fcbad166a034c57d4025807e10fc012403f988610cc6254025884e318a002c4590009008e31a85c4803f161c2e4400f975a0e241bf81a703462fec63c800f162e317c5a3810318fa007c1448bf3018609d40738b6908d620fa00fcbfb001e2c5c63c8c5f00462eb45a38ba300ca01040d281a7044608b46da8c371f2e41c47fb9005188e2e145cd8c8308561b42007c075004600fc5d68ba317f631e4032800f0102018c0418459168a007c01240839886119c2348c5316ca174431485a70c0e0a1410b8bea80c701d40118081175a2fec5d18c7900ca003c2938389034a0ddc28e85150a46069c7cb82650be2020c233814a804b018c5a24023834a069c0118f970049020603a8c7901022d142188bad17f62d1c0078ba300ca05342cd85a120062d3a0a6c0410832085c111822d0e9e2cec59c8b410d9e41c47fb805f166205f4599408180ea00fc5d68ba317f631e4032800f08b202046218431029a17c410b8223045a2fac0cd8bd4829b2eb45d18bfb18f2019401f84590102053403a8c4308622d1c007838906ee09940b88629042e08b45f5819b986241c47fb82ba82e3003c5d68ba317f631e4032858710ce039c3ec85c4829b003c5d6860f0c321dcc629408180ea2eb45fd8ba318f201940078389034a0ddc0d081a71f2e09942f88081212a18640a5c22317bd02060d381a51f2e149c28e85150a46020c31a81a7034a3e5c21889ab049a2f8a03ac03f175a2e8c5fd8c7900ca003c1c481a506ee069c5798b1308b22c3c7cb826515fe17c41268b230c32119c60f89c2807f003c5d68ba317f631e403281a5034e00fc579807515fe3e5c5878a57029500162128029092a40843b280050da602020a5cb13084a00a406b81a703462c8c30c84670b422d4c0b88af70eca1d8c0618f5f0f1a09bc2ac840280eb0ddc1c481e704ca00fc5798bad049a003c5d18bfb18f201942c3807516262c8c23389b482072eb40078ba317f631e452b8064807f2eb463c8527034a147428a8523034e00fc218843d18863e5c041c2230f5900fe5d68bfb168e003c5d18c7900ca161c0d281a7007e2d14020821704462cec59c8f97035600945a1860f0c521e94031c467169d007e234801f165d00fe01f806306ee0e240f382651351018e01f8bad17f62e8c63c80650a4e0e241bb851d0a2a148c03182650f5a316c5d88ff7200a2e442758b4d17c1018e01f8bad17f62d1c0078ba318f201942c38083034e06947cb8c430042066c10b822d17de30cc2d6820704123fdc83881ab04de0bfc5cc8b810c1e018a041cbfb034e06947cb803f00422eb45a38ba318f20194020814b0e921d3c7af86d30d9e175c041805f042e08b40bd8a9d08ce053420084b1020e2c2c081414d98a605345b2410382062ddc3b68b5682972fec01f8bad168e2e8c63c8065001e08b40a5414d8eda) (ReplayFast.packedGroup 6 0x447403b829704721bc437a87090f6a09540f382f9024642a45464b93874e28545f28c3f003230c461d83a1052e08e461b82c3172530de03b83a105ea0bdc0f38c3721492e4e6238b9298c70d2c45c46079e3a181a62fcf0907a929d653a889a98b73c2481e402d88ae00b262bc3c51dfd07562a0816b03a9314e1e28eee989f16d433f427d8bf609f2623c6eb188725cc0e1c1c314d530fe32d8c3b12262d965b2911c987700644e94c3796c60952619c3c51e5d1a8e37a86a298630efc4b94c2d99d6337c1148cf09847148428984c497ff2ffc6678dc3043e3782603c29d055225ea5fdcf1d07a5041e08381ac97c3056c8754bdb999a308c02b8886976f10442cc803304c92c5e1d681eb17c1225619b834d112905a62a0816903a909762d48bfb0cfd00665ed801904ba0f0c54c4afd8a320224038492d874a149a16ec22d0462085c727425d97b6097454c427f814a2a1212ec01907820f1450a829d04ba4424583425d80320f045358b17142900665ed801915310206696822519cd00664968355176e097400c85ad1172015c57d82dc80330eb412e892d07ca0d3c5db81e1047a082459880190d4e09fc317808115f50b766668afd19ae3c3411282dd19912ede1d68bb707c92fae2148d16976f2edc12e823d050e3d3c1d680c50d4e18ac317905d04ce3f440ef801900ea09fa5f1ccf51a0a08646964bb7925a09740d18f4f075a0f94353823d0c5618cc5168baf15fa03645db492d9f2a097243dc2c3063509765ed8c0704ba2a641aa834f040644240278be3125a0a746668d610142015c43d425d84ba2faa5cac3a517291a8e3da86a284bb301c1a7835504ba308c616888684bb0eb41a7835505ba0f94611888704ba015c57d492d93be221c496805702763312616c057199633341068cc898472c5c14e8f351129307e0e880491dfd2ea65d78ba9042e2bf260dc3ad024a02440db427b9b82358413d8dd884bb221c02b8afd199633341c78219056e097466b8a13194e18ec06b8cd4982f304c586822f1639304e5848c0d04663072607c6910d3d302e1c18264980f2f6c1d683df1531300e6018227043636ba601cccb041e33225ffcbff043a086c66b4bff9b8a08cc6654bfb8ad217125fbc5fb15c12fce170838e97df07e419a8cea94eb016453a48a1874a22825f5cbdb15312fa6006817497cb0f141ef427f83da1804301827f0fb52f8e1019109009e073213fc69704fd2f6e1e68bda83db17ac0f64be1812209920dfc52f037d116e22d86a097bf44447b28203009e139a5edc2b317a92f5e1da833107a52f563558dde97a30e6434f4bcd8d56379a5e5c6ab17912ef60608dd897630d440ca41c38142070a5a9cb530a4d2e8e7ff8526971b16fc6ea483d872e149a197cb8d107a0cba42fc033098920f619383af07320acc1eb8733107a217a5cfc04903210cbe5c6835105660cba5cec3b915e52e6e2de86268fd73df427341e583ca0b1a197c399122629ac19787eb076a40a25ccc1ff1e9d2e5e1d683cb2202217c04480910a1a144c0e98b7700392e563508f3d0b0922863d586ed075a1b342c286a107062282387c69904820e3a0e1c19f1dea1c3c0e187289727274c88e89129723055481b4b3587322cd41ea4b8d8d560d246f34b8996a606b25a6c53916992e1678f86fc9703053c8664b7f9dee071a5bec4a51b252de61df81c896ef06941628f0c96d70e945b281ac968302e45a048a59df622944d54b6983ce0bca5b2cf3d20792d8e38486f096bf07ac7e94b5b9dfe019c57f4b598cd20bda5abc115024a00725a9cf1d07a92d3e77b83d4969b0f5477b81c8935717944d54b49876e0ee44964b4780e616125a2c1f9065e39125a1c38306ea0e2459d4b41816e007259ec111003907ce01a81f2860317844dd42c7858a007213fc3ad1e1a3cac163857884fb3e841df827e838709f418081c296630a24598828c965f0f6459781bc96773cac822838e92830ee41da894096730a84156897a96270edc5894b358e661eac2b04b3380964012598c04b04112cbe0178096965706f41ec802f0d052c8e78e83d68ed30ab43b44b1783f20a746e040cb9f5235046e980cb1ac12c4e1da89de81ab03546a04b0b858e0e3a516c3ad14592c1e6b08b071406028c4964b07814202944b44b0382963e9a57fc1d11dfe012405e4af7803605d2579c0a30a760722553c1eb04d128b61338a2985ba0e3a0dfc129037d26d61508f988da314bc36849ab80f6232e23c90ec8e5f179439748778e720f4a433c3b9039120fe09d81c2907b1bb43d58ad715ce14bc3f589128ed30e6477d87690f6a0da439c83d4906f04e40c94707875e1c1a418c5df091a3be4412c5df0d411fae2938ad28fd33c4479e911c8e5f01ec12c470b8e5e1c2a3f1c11b075e06fa3efc3af07b107b61d681ed047a099a3edc6010c0615e23ecc1a122611f5e1cc91328fa7165420547ad854220da3c6c4a5222d1dce05980ea8e9f11d487642578686095a3a3c39d215d0b060ee82c08d77077435d423b83b608ea228c3ef08a11d061d091368b0b0e940d7402d805a1612202c02b08091cfe1d190f08e270ec443b47078a5e429a30ac3c50ef511ae23586150b4209dc2e785fe8dd31a2474e41d38346074a171c3ab037503d617180f48dcb00e482646dd878a449236dd029226d)))) (q (q (ReplayFast.packedGroup 6 0x37066668dd5043e370236ac3a10da9305e60b822d046230f2855cb5707b1416e1cb81ae9e4743741598f229c8f21942428860858b12b416248ed8a0623b249ecedf127a0f5a6adc24f049a356a17ccf9108161adc2ca82f89a1333ec10d8e4685eb16242c682f499d723ac53f807910b92dbe41c8845052a2172545c4f509fa2b9206aca8b01a90b7616e8b6f043208bc6754b6f85ba33c410a8d08904f15a45b7481f87321f72409c81f10261d044134a738a0629ca162c2c520b51f3e2b287ce9ed30ee41ea4e4f9f22393a6e3c2e91b8d3cae06780cd01a23352791c81f054e4372727c4c505e2130a59ec02f167938b61d690aa9a870c9c1e9493d869224f2616c5351ed128a606680c9194d1dbe282876e91571bdc0e340cf9ac2033c6e9476f89ea13f445542e585ca28a210ec19105d2065a107c20f043a3c8c109822b185908761078233043a30b2107c76f1a86083c1138c2c9a87393c1088d088edf1dbc7164917922e4302545ca8b1a86034c66a4a8b81ae036465340d59ba60354666487b89ea13f4545483b8b1a4052024c049009621ea416c82d1075371e7c882eb09910b1e79582c7071d09ce13b82731b8d430648d8929052e208a41dd0c112ee0aa441d482d856620b288bc5710aca19a262fc39918be2f42410c8210566445a410c8210536208a88bc29d125115862b083991e41245e88b89170542207a88bc295055a2082878c535077243ae2a386f70391437648d82a9104524f619b893c94e3140c27e8a70a1ab13f44af50cf8a1e03fa5acc2f70c9a1bcc5ac482d85360a9c4164af780262bda338c5e5074619c2860c29d052620ba85fc52f0e2542d600a800902693c763a08f1d065d42be1dc89728e3b1c7416c50a984d600d486050a786a60f9a742c5f714823a12852cfe9213e06da84ac38f060e0a1a843c5970cd529063308a408f1b14bc3c650818a5e06f283dc0910cab04640db4317862e1952063cd41199a031c6b040bd801602f23afc00b001202ea32ac0f90caa0b32182c3bd060911be465875f08dd231e0ce819f118d419e1cc83291ea641967848fb6a0c705740cb50538b7e20c2826c21f1c9541160f489d09483197c520503783d236c26a9c5e11aa540c61c982d88e7704e439d502980661a0a813d01f0c9a3232810ccfd086633e27dcc5b51f71038624480e0a03b15947b75009877a29aa801c23907361c5a568c00b003604ca180cad10bbe0c02568cad113a12e8e5d18af29c8b0e747224f339e661ccc19f83d684e309c43944fff8cc238627fec39d11ba149a7fcc5930bd91946328866a8ddf1bbc3a34c93874a324a7f2cc890e653efe32b84ad05993a767df8e9d14493efe19f832d14a51a8e33086a28213199408490be9f571a9c85c4fa985422d4e1cb8b529f2f0e7c4124cb199623cf47a94f81867a2fec3a34f6f8ace1832237c44f08f211ba77ccef914293d861e28f4b87520f9279dc3b514d53c7e1ba8c3a9e1b16ac2bc4ef997ee2bc2777c373063d3a761998a1c83ab0f240ea466f8c9a19bc33f4e459e661ccc712c33f07a5129e25484a7059936be1ba83de812700bc0494d7782ae40425eecdd71bb6163c5ee4d7383fa0a1a6b8c23d1e52345e133803119cf16340fa4cdf8b1a09a2658c39d021606b264ec10b21b9325e1da83d299130e9437687ab1911324e4968f3d10492d963308b64991b15943354c898b0a3cec3504c839fa6099237dc03920a50c160a48539060a1bec0e34c7d8b1219aa63cc6ef05b11a8e1d286a30b0931d6135826718db00c48314c67806200bc1794c6394d6311e33b8aec819f033c6664be996922fa404b4259872a0962621c009025d30fe17b803505e930ee146828900963f425a4c0130012025a00ccc3b18862d2400c8355187d2d261548c3a8033006461d8b4900322a62456c3af11592d261568bd4915b046c5a49100913f227c28385011555227e45684ff113d310e5ea82ad153130fe79a88b8980f16247a58668803300645f2c3a71f952b462f28ad083c7078c0f0828897b73f9412d4b938d323efa2f7c56f0bdd059e0b3816100392c2e0e1804f050d2c1e1de8af284ab1a5c58541c3851a0a1c2d982088033006412a8c0703860d3c5ea487599ae332c1098cc8817b002405e41f994d607e450a41c38032301c0e183a717a9070e00c8c0717aa2c1c00c8255180e0d540e183c510ea143460f820317b521d66a081bd199a2f9403b805710e9070e00c81c313a601ec5694b078032301c0398b0717262f5428680c5078a2d6a5c9c019180e2f540398b07003209546038b930fbe0bb41e280c51bb62d6c2a086810d0e37725f2c05711012e4e00c80c501312c1e00c8c0703862a6458389d28387006412a8c0706aa28544e988b904720e8c0e1897296c719743594a758c9a3d24334432f872a0f5212ac32f14ea1aac12a83af17c92d26379908105e52c1e5a4839507aa1cc450a8239188529d653a80c5017e2c1a59cc7a915ad1bce179859705ed0cbe00c83e70de62a641978c631b9d1bce59c86f313d509f611c827c94eb285400c829713a5070e0508c3103861b7c02b80da8de70a8414b89a284ff2d8c12c42559226095450a86f31875095600c8255172627ac4d18077223a09fc14b86f10dc629d406d4c37809205ba12acc3f00322e4c4f589a30746) (q (ReplayFast.packedGroup 6 0x114008857d007200a4032823115ea1e145938685165208647ae8b0480cb16ec609404784de09d40418b04808b00045da40118002004463485a30c7231ca008c1df1e1a004464585930b724582008cf7d05d100160008c611e1a31dc002800118c23c3463b83f50d3214941c6851b0a26077c2cb8fb905d61a2a002c68f190100060008047000a31dc60c82311631001602380010b1a160c2c68001008e1a6434b81df000a15e42d68bf51832085c58c400580224164000804718f6001463f85cf0b42105c2c083ed00720e2c1bc85130a4209ac0228c3920e21e145c384cb190212e420287b92119011660c822d163100160008047000a18bc64340058d323f32000c41700721a6400280450b1a169c03286050c1e18bc0558457185e00045b9876d18122cb2055c62f1935019634c86290bd9011620b804508ae11640328c8b0aae2d2a032c005082e011422b845900ca02ac2ab862b16a902ae20b804508ae07ea032c5a300ca322a022c039008a168c0558c8b183a187c55040ab808a0014032c4130d320e2c1c08605018216cc1434045800a01143158bc8808b183c0028417007201946458c1d00022db43b68bf9042e2c72000c581008a11a406884950f4a1d943b180030f0e3d7c7d986d9000202ac2af82930bcd0196002860f082e00e42bf8413083211a42d287490e963d7c3a8806507fe125401580d10cbe2dea20ccb6104622be2209c76d05d345945f382311609035e5b68b6104322d72002c4170d32077c17484190c1e119c64c85570b2617d45a88249184a116406b800508d22dc459284130d2e146c2908231045a085c6478c4118023fdc2d68b3309d62e848748c9f09ae1fd2233c4170072115c551441985d2105c2d18c9908ae309430f8ad485d3105c1748467083200e423585a30ab6322a2d1c6991ff1106620b82e90c1e106420b84670aae1a642c985f50492168c2ee8459167e08c457a45dd88ce00e454e45a39696307406b80048833011c20b863f05d3119c34c869703be163417487ff0af10ba62c684670d3216b417485ed08d60e2c1c08289083111ae22b8613158110665fe8c210c3209d450242e98b5a00e41c58381153a115c22c82e917fa3084144827513e50ba62ab82e8882f1a643048c4d0b1a105c62885ed0c6a317220bc609189a011c6248699082e183c3098fcd18a9105e0238c49082e3154233841718aa168401c846b0f261d3420c80411621105e20b876d17da304410b8b1088d71824626858d0072077c54e8c1108d6166c2d385ad18aa2fb42e7900688d71a6434b8579002e1fec2ee8c5d0c5e31542d085ff04de09d43ea8bec882f18246268047189200e45b38469082e1d2c2358c10882f011434b8419082e166c2d184cf0cfa3162235c6990f1e11ac62a85a70c0a18bc62e4609982217f61188b108b4b011423487a28b071a642f68635190d0ba631a8b54808f41a42c18c4d0072144c2908c23098632443308691096a1a1c5158c3d192a0ba40238b8a8b07104c34b851b0a421a3c3448c23164e328c10f876b180907ee59082311841011e626858322ce2fe402385a503b20fb4202873d0c123ecc8b187671f4a16bc2678c8f0d020bfc0fd85fd16c5459e34b89b78b6e26da8b2c219175d458e34b867d0cfe133c189876717f1458658e915f97f2085c60e515d801a002418881749847165c611506f806a41ba5bdcb7b20f2309a846cb630e79308e34b9079184541a684685cb0c7641a42d68c099812085c6175151955217ec55d508da2a2172a611cc230cd100e601c8f912119456e8ad8431085631228adcb19084a2c428aac63b0d5100e601c91551e1a112c7c88c4c8073455401c8b10a2b31a14593403980721b928abc5b9160a08645845155887e2eec786c1df0b1a3c3283ac63318e516e634c869707ea16e2627c697189d00e601c838b06f241d2175c69705d5454e5ad80d485d70bac8435075a0ea1e7413551518c762cb2786c6990d2e0fd47864fc78d323f1a846d08d162210d4622508d884e110458a4c8589c61a02345cc850d1630e22dac5b505f9100e1d581b685c30b848464001884a115c2c084190002100a878c3b90a6a0fa213ec0a904f94116051848121e13f161998c9698db14fc1e281d08f0b0bac63647678b4a3f12014c45d00521e143b34db39b66370c1088cce94934114524514f99ee109c67c514d875642028a5c53d216d44d611682271c4d310e00a8c429dfb14ac77e45d3a26a17b434c85d2a20b0d5488251498752412a197c399055e178486d832ea28f0abc1e8514586520f4283ec5ab083938961c98e24920f02a44834205840a080c2b2907c9aef0d4c6bb4b8182262e028a1c52b0dad45061c480210bb20ddc135424b8746092a2cec1e30b3943161d890c48f4b10943d246db87421b6a89cc397227144fe1db83b513c144f61d081aea277004c004809a918713f4461513997f606ba162c11105893bce29a853112e134de79e8efa827b0ee409e4b798d9a16141c18ef28f430ee43d04a2981422de2455c8ab0a8d16e62dc8578818f031c5148caf01a634da89bc5051e57140c4514d639ef61382067c0cf1e5632bc06c8d62a26737f46e9823119a944c61cb83e8a1bb0a84156897ea183046c0cc4b5f875a099c5af826a982f087c5f34c13982e304a0dfc3af037d) (ReplayFast.packedGroup 6 0x9346eb425384a609446d84b2788ee4282592c07b00f223423edc28d0fb60a1a0f1c28d03c61fea224c00107161124132862b0b390256009800901292c8e0a4832d0cee0ef4781414b8296071a57cc01300122be2590cde50d12378258ec3b905422d3c5144b1987961dea58ac48b21e12c461e580b503992c362f28ac096130f2c5564b059dee3e82580c2951f6d2be629f87ff0162073a56bc3ab0a5a424456b83d895eb3bfc60f86d095af31b4550861495830e6486d83d4956f0e4c7c04aad8a7e1dec11981d095570d2c1cc813c920f1bb43d586b51e2a1a7a130c9071f41041e5fd810684bf097c130838e9543019c0178232953f3bfc51bc371037928ae1568b23223928161b08dce93f7013420f40db81b63b940d749f387320ad47b440638d6a018c2c2455787322b5c784855693e314f481c498d80d60fda119c2331e01034611980d0930b08cc85541e584660792163c233058d23ce1198b3c915708cc5ab41678466059a3ffc23317211fee1198b408feb08cc59d47f384662d0a3eec233172d1b4611986d08b3b08cc2ce47db84662a7a323c2330c8d1f5611990e88f7308cc3ed47a5846644ba3d1c2331ee11e4e1198f728f2308cc842478f8466438a3a1c2331e591a661198fce8c9308cc7e04579846615e200ec2330039173e7c4856f07ed167e823831f040515ee28d8521189e32122b1c227130a177c4c642278bca178451b40238046158c0008c0d179e089c58445638002158c58682211601158e0008223045a2f4a22bc8f5145e32c455741d7a0061cca011c023175d00b6000838b06f2099481984488047008c5dd8001044a08c4580402384662f24000869907161a5c1bc8ba903c216b48b385790b96008c7f9857b0b1618bc31d8267005a075c5d98bbf00022e9412789a90446115c58c41d783ae456c7be8c4483af075c0008db504462c620ebc425087a3df458a402d800230645e78c25184230446138c2903ae173c1f5859f0c92158c3a1802d087a2c223c3c63b0b951e1656f8a110bf62bba3bcd15113e91dae2408ee2809308cc1e3823d05863c3c5bb81a72282319c00e80491ae51d9e1d2807f21f11d96119808b0f21040e1198103001d1d8e55884ef15551d466e0875119ae085c6e2475184620864665433b86760a9c1eb474d86921d2e15983d68e930e5c7e2473d816a44a236cc0b507963db219ec393067a0f4a359c3cb11e51a2e2a083f284e7027c1394685869e3e72314c5b9071d09ee1e18f4e84e709cc13d461f811e099230cc3c3210518263048e271c5e08b467146098c12342c1118e5c8c1344d41108cfe8bff0aac7d745fd8bea18f22f7ceef2095179e1d5904a8b67094c1268e74805316040144449871616ca217c42f0892343a2eecb4701d1171670d8e21042e33822e1c3531f290f861d383e0885334542148d1e87e702d41f94429885234b22dcc021175a18745dc45b38002099a2d2c00107160de413345a3970a072209ec13d0b433bdc3ee459b9bd637cc2148dfc8b2f1d5c3bc458388ea151a2bfc08f01d109c615f82708afb11dc87645739e121f721f0c34f07c1119641285df0f621d5c2324305857e0cb433b83048ad70d541f3455f8732437a2adc39f1e363d4a2abc39917ad0c6e161834f07820c6a292cc031b6513ae856877689af14f427044d5857e3272268c53d09c5132e1e2907e897339bc71182531a9912561e18fba88d714b42a744598796449220cc50d07b10fd629a83bd11550fce1e58efe84671fcc1fa83f3083208cc22c84699bd237b421b8cd088b31fcc20c823308b2119e215842919ad11663f9841904660fd4226cdf50886334a119c5730ad60fd42268df3046637ea226c44d08563374226842b0ae615ac2e1863b19a911362b9856b07e637c41198dea88331fcc1fa8419087a1094669441987ea0fcc6f4843119a1105e2218bea85d30ba435a44139a6e1d02203c30d12590ffe1518f98871b43640cd430d80f21132175c3a707c90ba679e819a84ef12e420341fb861a40ba0ecc5650bdd035e1d5909c81a30eac36840ab8156367426a8df88157134c2688da280cb131486884c6808f011c6fe84331be5011e222842d1be90116295854c807316fc2e08ab680230e94790819a800b151435340019f2201147be8001008a3c34055915e80030004008804503be011c0028b210b26455a002c04707ea001401c869907161a5c1c081df191631342ab8593169616e42bc8c1d08b22fe42d88c8f051209d44f84047808e0fd434c869703be2c7459285b10af2165c3478b26808f2c240028b1108ae2c7430985f90bb211c41c58381008e18fc4fd80650512304c026900505d6456459440658bf20e2c1c0828d010627ec13b80d6800b00040328005163a00467868b14800b01940028011000200e40688c4518ca0fac2c0858d03f641c41758b8318de101439e81d918e608ce31d85c483b3166c2d385a90b5a31ac6388bf10b9e19240ec86b283f7000461a8001045a3052068c0651e1a307410b8f7d17f10196002800100ca03446228c551f8e18cc62e40d180ca00140688699008a2c942d886050c662cb2068c065000a000401c80d118d607ec11982eb18de144c29084c3096a41d45564233800208cc61a41fb8022000430e8c1481a33df4055c231182d01965d785fd000a))) (q (q (ReplayFast.packedGroup 6 0xfbc400819f0a6a0ee4380872b02721cc46a18192900306ec1b88801224a1f42400c4f510091f0e0dd911b06e60dc404580850f851ff608d82c522021d940ae81908adb15b48938119021e1efa3fcc541094a14bc0d081cf1dfe2a7c323838120491fc61d890b28adb056489291270ada0dec1b880b107b2433c3b247ef852a156a3f6cefb052a41923f2c5330ff91f862568163022a3d123e5c18f0f8f05440ad87648f872e043df874503991f0651b87bf816202b400e479387961b940e6451989120f2429781cd1dfe058428c876512b21192244c0b1224511962c4901a880f0eac1e2879283c30f140f08fe687d72024186c30d071b201427b87f0861b0c343f3853d07d61fdc1c6852d212e11ac2a6807308e21f0c3f88465073e1f942838f050f8d0e3624487f7080e0e343df440787d61fdc3f887e10d4a1224203838d871a1f32203c7c10f960fac1f784068fc337c487b86591c1a112c66e44898fee12245c587be89131fdc3f0848908f21fb23f0c7f7172e11c43e087c98d4a154a3e1c6a510151efe09690b11fe21a943f78800861b0c343fb47bd8f561bb435a8b3d20791eee29e8ff488bf008c29443ed883a107c2b28009081d0c3618687f908be1fc440583ed1fe213dc40243ed88e2125c3e187d10ffa0ee41f6430d8fe2141c3fc853f008a117c5d487bb0f8e11c43f8830d175e13dc3e48f770fc11eee29f87bd0a0e13dc3dd87bf175f449c0ac8ff5094a16d62da84e29753125c40547a5876212bc04483d901221e92206c40d0816002482f47f99752200a3f0c7bf0fc222943fc47ef89fe1fba1f6c0a307d92ea627f87f0974b159c1fb4ba19e363bea5cbc487091a1ef222fc3eb07de177c1cc88250f621d5c5c5845e9723002c2074b8b890e2e2a1c6c3eb07de0e325c5c4770fd92e1e29683b1095e1f541ec4b85866615825c1c6a51e95154629f852d0aa10c361f583ef061a20f21f6c3ed07de14ec7c281c88e03067c1f883ef0a161c040e34b7182523bf25b3c7310696207a5a5c52d0a992ce615c8b098bbe2b02582c72b16712be62ef819a871b177c1c64af5874e3f0a56bcf5b17a12ab611e83730592099c79486fd80620072221c4431d5610ac75b4443888610dc75146c38ec22d2a236c3ef07e21c62230c44f03921be437e87550dc61b0c23080dd085611b2445c3b1011e3ca219cc33306720cb444549598eca256403845b39ab616ca550c10f0ec9261629f88f382ce0742455c395228d1ffe2a3853509fa25b2385c297047226ac385872e8437341410d8e4a8ff70ec40de47dd816a0a2a0efc1df16e11f560ef8aa08f73077c57c47a583be2c223d1c1df15591e4e0ef8af48f1f077c56b404983be01223b2c1df0ec908ce0ef823281a3077c068478b83be26123c4c1df11e51db60ef88aa82cf077c0b3474583be1ffa372c1df0ff51b460ef87dc8d9f077c36846cb83be1f52357c1df0f71191e0ef87a48ba3077c3d1458983be1e4a2c0c1df0f1d15e60ef86468aeb077c2bc401d83be00722b6c1b703720dc40f0c50d03a1077e2ba856d03c2077c2e48fb08803100410b82231add11762a28bd488331abc74044058a5a3fba16dc53f228618ec02242778d52450a136c1e905b507965828f98830b09b40db40d98dca00d4264405f899a358a020c6430ba2191201ec1eb03c900ee02180611c3900ae20c81d08053377466d80290462382a014ccdb0052372c10b8ddc805337745c1802919b62f146ee80d3019a35246b5803100962d9a014c18519b62e146f78b871b2a00ac6ee80291ad600ec01e87450d9e017c111842b1b7a1c546fc403d9bba00f42d680410f163842020ccdb170e36542d68b851bde2f142c08ff31c2e09dc202822308ba10ac6de8d491bf200c40298b668053061466d8b851bde2e1c6ca802b178a012c3b6906b1c2637e4215804100be1b2c7af84051c2e03647088223005236f46a4803116cd03662c4803d0b5a1e2201eccdb1c06036401e8b8a81b3380c66d80d91bb900f666d8ff71b4600f45c28def087a06145c38d95005616b402f86cb1ebe10145c8418599b62e1c6ca818502fa37947fb8da297233fcc70b4b8799b62e448388b871b792e4666d8b8b9bca08b46ee4b87844637725c1cb831b792e165c28f911b792e166ee8b838446336a5bdc3530d0128de0e781cd0a1a28da0bac00d001205d25b9c6330d592dc60d2878f22812db61fe838c8b6716cc6a7443b8c5a431212fc00104bd09de0158276882f10ec20b427d853209f25b3c00120a91a161e0868496c714ac8514b618b123f823f9c37d0fe52d761e3909496af2bdc5f44985875e26125aac39b1aa51cbe1d1872e85cb000417247f387161fca5a7c2c902a23f7243bc32710ed187e1d8861e84e709cc5a7420d9b9a36fc1068dde96a30ca415f9030969f357c6b382751ac12d2e1ce8526967b196c59e4b478a56103c8514b43813603b2599c52b228644547ea457387320cfc2b98f5296532ca46a28253166634fa084c2bf02112d0662d83d2820f0e5c0834b3f8a7a1392073c53507a644e4398873700e63bd43ac81c90a8e027c23880e6967b040477e4b3b8a6a28a21e8c0b5050d0da66e48ddb041a36ea12cc7b10f6a1c2439c825906d20f4243ac8751b8a08446db4b33849e3502596c5350a762b82594c2531b72) (ReplayFast.packedGroup 6 0x25c40988ef717011236889878b0a7e22cc24687d10abe156c1998a1a891b06ec88d83e986e22d6a16ac49d0aa1037e24680de84f30b541e6827886df04840c942d595da2a541cc886f05aa3bcc186898507d10b5654a886f0f4a036c1b7890f05aa275a1b7c41b0da23ddc1b78ad70fa3291c3328ae485ab243c56f876b0eee1dfc37687ab19121ce435a8bd1075a0f5c16a8a468f4b2bb454a886f17021cdc3ac836e8ea70edc58b46e3876241ea20dcadf139e2294567427981b621bc13c8a950836006452286e313961d4c5b2890a8ea7179c59e46e38836036c1d4883e8837036c20d86e310de0f0c797836f0eee1bb43d58805223a2562371c3c305c63cbc249c6e30ea5106e24980db10de1e944c283a921fe106c77987d10fee151a20dd0ff047a0ea41e18f612096374c31c879708363d5a3d2d0ff07520f0c06b846f0bce1d4c3cb8dd309161f923cbc23d0c6618e459882670aca07d2249c0db10de124c57588090032291433083a90ea6242c6448f250f2e1ecc362858500e63d5c2ec8ab109222e6a3a9c2e30f49124e7d5886f09261d4a3e8c8c5185a20123a9c5f3093e37fc3a98acd0bca273237bc76b0dee2c1a3cac5471eb63bea385c6ed16f109e606d886f0f2a1c2c13c87e70fa2283c565890b12de0efc1d28ba315b51f4643787d1159d1f9e06d886f05c61d7400c8a410f4b17dc6ed475d85c62a2a13cc0db10de1f9c13c80191596242c7fe8a4484f321bc13c80990f4a350213cc3c507523d848258f2f159e2eac2458dd30c663764508890f14d2291c1d28079125a1d741dd82bf0d8a09e23f3c7e701b520fe8258b3c8fcf0b8c1e28f2f0bee1b8c6ed47d1891625c44878a1100f202843ae47a58f4a01ec03c88cc8f4b26e403b88f68e1729ec4378a93091627a438587a511cd1c2e38589a11eee21ea385c70b15051e9603c875d014a2a0a363c5350d8e2cea3cac6a716ad1d4e2f98dff0bbe17844dc446f8232024420140e1814614ec23740db916a038406d886f0e972b3c3b489ce8e370ed453445a18d2e3e7a070c0db01c20c3443789710b422d9a336c0a308f211822d0cef515e62b7a186c3b912e1038607080db10de1f9c0f282b3121e2b3c303883c83cb14b43d240e181b621bc3f380e103ca28dc37886ed0eae1ccc18689b513ed0c364018a01135625e20f2c7e701b60384437871b0b420a8433682a10ed2248c0f289be80770c3401d4063861a018a35cc30d0d71001e18680068d7b0c3435e471b81c22b3c4378769119a25e41db82a10ab61c6c4c440e181c22b3c43786eb907a1bb4399834b0e9519b64b081e515791686336839912562804579834b0b4103864378a1101c22b3a371c65f15c903864da87350dc60a84070850711e10386257807301c22ad2336c3b9076e24aa1b2c3b10e5504de05285fb026d036e45a875301b62a52184c3c3075208f41848f94826328447d08ade81b7243c3f383650d4a036c0988d5d14660e9c84e413186ca1f9c48780db10de24b403c86f10dc604c44b88adf014611e402b80dc826321bc49686f10eae01e41e186a50a7e3d2c84e8099074e19b40828d3d136204c2336ca3b1356262206dc0db159d189677a8fa11579036e352886f125a01e437586f51dea1ed433689710c4a0e941f087d10142015c14e80da8cdb21bc03c86a5034614fc1e2861518da3d2c04c8b3715fe002c0368af715ea19b469e8105148d18965d786250a76280452e83bf107d18965148fa713b90d96437890f15de324c56741378bbe123415281370c4a0d941b1879481c30164070475d9dce16123a9c7e710de2e2c54a875307d602fc3528971175e35b23a9c7e7176625c484b83c300e621bc5778acf15be177c29d80a3114a232c4e78753047a1d7461d85f9164d2ece4378971017e03043c28d67175f02840518a00975341dc35b877081bf028406f86df0dc23bd43aa8f4714512e2e5c587e6972f0ebc3954b8b8f1e2a52241c5fb09052e064da8a10962f0ed44ee478b876e28420f1c23d07620f2c0d181ed04aa2c5c357828d03c602e405b8b770a261e2a5abc0c10f0a385259eca670d022c0e6238028955b32243bb876a946f447449689b893af2b7c89089ce930b120456f49599ea62622249c49309162b3246cc53315bd0dbe3b58ade84f309e41b7480b86622c0a3f3c7e715d9202600c8a450cc22bac4e585e105622f72402cf5311b11fde64487768fcf141445a47e58cc228ca3e8cf5313ad1f168848203009e3f622adc33f0ab51cae296909107b200bc358471b875e424429687df024a1ac45958b5717b11ac61e4898500ce1dea32ac6cb1559142e29d85fb01523e847c18b2687e31bb43d583f088db1cc43d483d30d222f421f8c30d074a1ad40d7882501de009c35840d983de3a2c06c43ef8d5e30ea1f5c6a501ad0e363b28654861b0c341c687e7072e0fac0ce83f107de1fdc23687e507d511b6395845b8dd61dd43d4858508b6151a1c6c50b08da1f4436e838c8a171f141f5446d87d614d4186819d07e20fbc1d2850b0e3611b437a87b30eee06bc2a3845b0fed200e1db8fa88f9b04141a28f168e030ee42b0430d861a1c04404471f8e3e2d42380c7010f99165e2cb809c900306ec1b891248e031c043e2c5050a061f12380c70109fa200a380c2e30fce06ec1c8811d07e2)) (q (ReplayFast.packedGroup 6 0x25aa59ec533138909fe3a0807f04fd2cee14990368c3f2cec32244038756023c30f90a908052cee3e7860c966f3bec41c4b279df6249a2c1c5330ec2160a58bcacd0a8d28ee31d8750934344ec072492b8a66160a3b7c88911523e8443e470b8fce1dba052c0a50e151a6634c8a3a8f9b0024495438d801a0e3215cc9a1018a0ae2369c6d317bd110e1ce87cc85df0bbc22149e9877227a2586c00501b512ce06284b295ff3e5411e83c322820ea457f424b867e092a12cc39504b12c1e1cb8b4082970ee40a54a2d8b4a28b2024c3ad009124be1db83b9125d2c064658e4690f70cc443d4acd8a6625aa55ec08f037d27fe1db89fe848308fc12083f6939b0eb41af857492ff0efc4e6490d93fa1da44bf45098f2a3bec2f2850912192a4e2098a7e946f1d044d349ff852a2c3243dc397192d1eb63d6885c8ff30e5458047e18a8212943f087d90162038c23247ed87321fb23f0c52f0a821fe40458a9e8c8f15043f0887b011602143df8647039d21ee2a087e113fe1f0432387bf10f527fe1d78125036d27de2ef89d4934326844f682b112ed268615282971349215620988328edf1dbc42a487b9dfe0df443d8a9e8f5b27bc4d3910d14fd1c6e3b4898e85730ae43d682ad12f9078e11e81e284ab15a42b8823d04aa2cc2172c2e517c900160028a1a8e17211441580a910d115d63d58574842b268410a421b8436398472982171a19086e10d822d15251b4e041902b0622139a32ac22b1c5515d685e870a84e709cc422449f9f221b4c13342318462085c72b44498462088c71f4005800a27da1f7c6790cf615d2183cacd09cd0bee2c782fa83c707f432a8103071d001651b81e313fe170c00241e393fe28dc259800521fe1b741e1823d075215140f1875f1f7a062461d8b07059a15a47a1825583ea18ac13341e3875243fc11e83c30386002424f80ce800b27fc51b83c3047a0ea42a284b303c63e5489588cf000a09543af8fbd089206247ef871b187600a42f586330c5e31d44658abc84ab155424a8307160d078e4ff8a3709660f0c11e83a90a8a3e540f186a7162e0b9412a81ed07de3e4a0f1ca3713fe08f42658005162e078c5af86350c72232c8994b1786ba3e52495c00d12552c1e58386030d4d2c1e1e1823d07522e4c1c786050c561692259c021007e17642594655859607fc32a4aff85ca09922bac30b0ae92bf62c38cde95af40740fa4a378a8a126c4ff8ad7017e0f1451b4af7878a1b74895835d07bd2bd62b48f4895d719841b44adb8bee173256bc5450936033a566c4ab0cfd2b2e13585930bd92af67008dfc956735a46ed80cd19b128de2a09152814b02940508a36814b25ac052892e936b345c1354215936a34241168214956341b42704189847a0ea48618f5682ef05dc6608189199d29762b290428a47148c52e4aad834a3e323c5cab304d1183632180410c19085610a8cee8c930f0c1d48555092a1e2c7a18f41172619223c5c3c3047a070c2aa80150f152a4e10a8cf48b2709ac2c9826494f3008c1c74a5d8a423efc1c74a3b803a04c40384a378146281a2bac70f0ae90b5e16b8fac9467112c21f8d10939b02a44c44929925227344a449298146029449449ff93fe286e2818860943316a480f4a01894a13840288ff493ff151435589f78a8a126c4658e0493d30ed44a148fd89fa23f24f2c81508f6205a4abc50312ad275e150892e939b02844f248538d5638622ccc59904d116d60ac85410b6a3fb2308c50310a511a676186111d89119e2e884c6889b11a4233844c937f00dc0c849b9877238924dacd071c9a085c72d49a18c762ffa107cf910b16083a01ac26b04d200d434c49898a6a43aa4acc0a1014627fa19cc33912b126160b68165003925e61ad8de692b3224c1a28a18925b198432f8a2292570b342b8820891e323c43c648ff8a1e4182478d0d116f920a627e882891cf0b0c19240178cf619e400b48cd85660a744f7444380022fca048c089012110a622184289197123c240848b15390246048864690f7144403848579efa42247a744ad803612b46a8483f89fa2b22404c0890f2d20163bf87391c491e5e0ae879682630224098450589fa141445847f787ee15dc2b7867e8dcb15041e58eff03a2058c37247e78902122c53c47e589fa252a3d2c4eb0a8d1e5e0a9801c8edf11d442b432b8bf622a2084c32b02111d2e026801c8e3707ec2d086af0511194e15489ca8aa30054004813287f31dbc57641318122007207dc65301f60fe206dc13110de1d2c06d813110de154438d83c317060adc577478b9e860b323aec2bf065a327206dc86f0262036c3a5c2a9139d1b461e184938d4e3d8a06dcaed0da2154406d886f0e3643fc1d48adf155a124a38dc13110de0a7450846d18da22bb224fc797093d1b4606d875d0aa304c443782b31529124e47f88051eb61daa015c3cb047a0ec4371802b0f261b943a28afd1dfd00ae0a7810f005512361ce81ae883702547e84279920631d2098c2790262106c3528dde88372bbc20d83a510de414c567441b921e09e409880db22260b8c249413184f2036c4378a950262106c186848c883722cc38d848c82632a5406d8279026221bc20d830d121e444c3a58f770fa2317a20dc41b03ca243a098c86f152a04c43c5848d96a62b3a098ca9504f2036c487886f091a) (ReplayFast.packedGroup 6 0x22b64e78677132d1906894835102ae12243204789890a23ba07fcf052202022c04280fe823f1e2408f81590321117622e884508ba229c48648ab8a0613f45574835852a20d2448c0bd0d05117622e8891114f13d45864891879a2dbc1cc83b707aa1ccc3d58b3710c9117615083cd08b90e6e057801f0e5d0b461cd807f110a3bec3d487b30e521b1416848858bca01fc5ed8efa90fb0eac852432f87720cba053c0a700860fc2115c3c911e508461088ce51c7a087c70f4213801a00240bc42118422084c1158cf2842339541088d288c432c7c5dc4445888a28cc3104445887211142238d12830736440c18cc08beb00dc207432380160c8a147c58f051e17d242fc08d154d20c62d680e30515204615a8af09017202c15a829b1425202e4f5829f152d0fe60bd83f890070904294415b82b605442c047cf8aca3d0459847c1809e065a3c4d127058a1efa07fc7450a1e14340e881cf06f602c43df878901fd1dbe25285b48e9b44ec3a642a5854a3e223a6c09b0ba2217a397c0af22591cb611c87288dcb3fa407245a38556168a36dcbf714290fe627d83f88d7f0ed440546a38d022c0c53546278b7a11f43134699a02e0c922dac5b5224d18fe56b863e840f081c192465d8ba20642320c0ad0222063a230c35108c1187e04787bf0f82055434c45a787621b8c04781b701ca043c5c545a383d238a20a7cb11016a053c0aa858101c9118616188ac8217042c2304465867e22aa088c111023e0072230c66316a10db615786da86530ccc36a41dd934601fc47441db83b6077439442b185620e8c418427f89462c12135c1eb0039097e22785e5055a01ec4d5872d0eb60db4386872e83a71294295853f03a62c6405b86e50b12217c23241af8b0203b2070c34321e5037e1dc819f057e092a00fc63301d5004606f88b90022007c07086a52171038607088a681e31a947b040e181c20ea43528f611e960df443c876f0df20e9437687ab035e01cc85d826a81c31a948638f4b0766425c039878f04be204405288a908f214ec23088a2803f004445c80df114e007c1f586a5213a0e9c442887911221794194401f914e007c078825f01c103c60e080e1212e22a4052807301e22214444881108f214ec1d982970b4503864428889102221e41d085e501c103c63528f6281c308e414b827e803f1a9424b861f003e19042d38f6f0b91007e3e7801e802322e40708011113a03c445342c18a56131a086cfe5103d03c60868811115203c443e81e510f204a641e86ed0e661d32078cb9d1dea1cc4078410d8c9e431c43e88790772391444883ad19121ccc078c349103d00464538011113901f61d28906802322e4070801111120edc4088803054214b41d88b350ab60f6445881291121004645c80e1218e21e444483b7002201cc1a4913880230edc722889106920eb4722819d073215840088b0722720f4c2ec865d00fa1ccc13586ed139a08dc77082ff0e2e03c416086bf0219038645c80df0d460384453477386ea090c59740e1913a2214070876910210386453889d01c2221217dc2fb08390386070864f10fa14b424b857311221dcc45dc3af0fbe0454407c76503791a8e4538889110a27fc44e45558aaa30ec3af8188865301fc35141d7876e0ca415f81d70ff1203601486870d123822401c89d10f2200c40846219d4a110469043ff85fa03aa17dc9fb054b16c47be828a81bf22e445383ff1176037c2f985df16be2212070c41310f1037e45388bb01be038412fc78f10f9038617d862081bf03842ef82fb04be425c039888910220a9406f425f90f2324c406850b101d0386070887d0f1e097a070c2fb047a0f0c2ef8811192621e484b80731022070461d88a90bf20382310c811192621e217dc8a71176431c17d85df10f2222457c87b111521e6423b85fb0c4216f445142fba18e097e7ca8327047a0f0c2ef8021075221e41d28af9172a1ebc03987211eae2bfc132889103ce097c3308f3e81df1e2c1c182fa80c703bc03149f3864e207a367c65b16e10ffe36788b9113a229c45d8399104a1ed439c83ff111227cc1dc887d0c9e07944088769110927ce59c832f1022431c44246cf91722274453887911762be464987b510221ce41ff88890c9e27cc43e45198912146405686cf08ca16241b9808b0eca059c86648438762023c5da42b98572210a5dfc34f20910d8e1b1852692ff11d44bf4bbb848621525dacc1b036e04543df80e482c302d40b04bb38782124a5d7c09b01c905861e4816103992e662788ad896b702d45858b1082c312240b0876501c92d065ad80ea86132c441f9851b016a0f2c0d184951eda0c2402786030411236629888d8868b0d144324ac3855640da1a2c9bd22422b0a136c345073609b248fc7771255045e0938117123d2c561568395162921561e38fc2902f215440b4b1796822c5a100c2010515164e1e381a1076208f40478f290b26168436586af17312e4e0938117822e2e2e05780b30039078e00081e297030f1c0d083b1047a023c44585a10b261f6a48fc3c7051644b40fe858891832304209891e946f28dc4754b7986c2379c339c3410ce52d9e24c80ea96bf0aac6eb4403847a2d7c2014b65875645347ed876496bf023c57f4b5b8c660a2a22dc3a508b52d5e46788de96a701fc22784750ce319843384b4188ea))))) (q (q (q (ReplayFast.packedGroup 6 0x28ba194c345065214d447685090a8e24ac3c4434583ae11d41a2447b9232104c4994475959a17bc2a3895708ea11ec4aa45ef8eee1b34493453183ae249a284c3b910090d160eb88c884bf04d40d28f0683af097c27a80db03ae2c0440086c3068a2cf42f788d0868b14c403b850906891b0e12f8a1a8cc729fc4528a888bdf001441c89bd131e1b0c2a345e9800a263a298c8d1120a229447d44ed8f26044c0c943f5889e19c212fc4f503ae1dbc3e18005121e097c4e78acf16a62b7a168c239033a0b421d9c33f0da9097e22e868b148d075e0eb825f10da272456c88a51591097e0eb825f07661b7422c87ac8767075c27680da84bf075c1cc825f01b6449422c912b076611741fa90dd07aa42b439943f5879a0fd212fc3cd03ae00142a285310946097c2fb86ab0cc638621fac84516de419c428425f96020014426898f147e097c51c41d783ae15b454541d787ea13f40eb89c922422b620ebc4fd03ae21b2246c3430d290fce1a985ee81cf0d4c07341d783ae44ac54541d787ea0fcc27e81d70dba2a2a0ebca9108ba067450689c903ae29921fac4fd12110fce27e800508b202d446c8909148603ac072847100e6151c3b0848c8653001446f40e782ae065a002c2cf000a039c89b88ab07e617a4464913711560ca453983f501ce0fcc20984f512c10ca61fa876901ce0fcc19443f587ea039e89b88ab0bd2039c116c50311e9039e3b48397077208b429a88ab09620b3c89b817b01ce1dfc6074769a26e22ac2f490ff11d644dc87f8a930ed11dfe3d487b31dea1b143bf40438dda010a3bfc1c700873bd40cf81c903b6010a3b4c50313311d0628189b28e1727dc4de46f786a21f2a366c6ed0e822592194c9e912860ca44b2461193d20f52240c7591602151a1fac3f3124d08b689b822d06a20d5419383f30902046c383819102721844366877f0e160fd2366c5350fe5184686a87e512421da44144481a26e08b41a88355064e1b3429a84810246064409c87f30c2244dc091819102721bdc3fe87e707e91ff64709121149d1bde4c886f713391fce1cc814a89031b3489b822d06a20d5419387f30efe0ef443b848114651fce29a8399103e052c39981390dda06440808ee10ffa411447e46cda26e08b41aa83f30a06251489b83f3045a0c9c1aa87f30246064409c8f2306a20f5c36687330dda204c3b588c112b91fce46187e5124228ac41444818902028c4c4477f89fa29423bac03321a11b363bf87390eea3bd449e465585862f843128110845b2f941164625834e2eea116c5450d5633742a286ab1bce08b46ef43f38c4a44dc588873d07960fcc2868517016a03fc32a46c7816a2d9a32acb0b01ca090c3a688aa8c4b0f2c89b912509ea036a301ca3714fd087e7248d03043e39f22d8c1ff11cd15d62ba88b488933e1c7b540818b62112404045b19cfe1954682423197c608c48268e7e8aeb133c340889700510806301820088b73d9c22d828a860f0c1c271445b850e3d0c7a085b10fe5096e11e83ad1239001627a80050aea0e9c22e825b226e0d5445f8ef307be0dec1d98971121e1b3437c81c70272065a12dc0050aea44dc4e789ab121e104c56740058aea206489b835500c6117431283bf000a06b44bf8535226e241422d84fd1dea2b640e38123106d001622e80630c4a096c002897f0ffd096e002806308ba18944bf86c71066018c22e86250d8e44dc8808073000a046c1df819f06aa0e9c11c8b370746179412d47ff8d8e205a312d13706aa0e9c3ff81ad1e5e0dec4b5862512551ffe0028953000a44dc17187ff0eee1eac59347ff8ffe122c41448198aea44dc1aa8063122e0efc29a83a7103206b4797837b107e048c0c98139038e1be436688ec903344dc03189170aea001440c88fb10ca14d451486f90dda44744de481985c620fa3fec4fd103106b608d81ad22011f563cb818e8c4b1ddc36688c8857b1f540cb425b8f521ec43948709057a2da412d45758ffa018c22e862511ee44dc2ba897f150115d61db80db13fe248c31688c50aea24ac4b348f78ffa018c312845d129a25fc54146258ffa018c22e896114f60efc4af88f7072e1894236495fa26e17a427e8ac492a7249c20988c88ffb1ff4031895312fe140c55449538ffa254c03183bf073211b477a8fa10a062a724a9c7fd14fe018c4bf89cc917f18b458646c789161b1a43bc4fd10b11ff622e806312a61ff448b895f076e140c45f8b170aeb0eb41cc87770efe21dc2ba495f93fe249a48bc45d12c91ff689b85e9226e1ff41db8005122e257c4ff892092bf2cd44af4a818a062a92539c123176128ce27e8a80924313f44904a13906e3b7a4e6c50314dd254e22e89528f97046c3e5910093570d54860478186aa1e020d6c18f010a022c3cb40638a0627d2021c04300c606b2486c0a51ac1167e1a98157209635dc1b9859e8ae31a9c17544f38ae2323222ed137121a117436e84f28caf195c166445d921a1174513490d88ba44dc619850314ed22c627a8a728c3f19dc42845338bf62a2222ec45d1162276a22ec8b108ba44dc30f8a3f053614ca30fc61f09e7291c2798a2e8c3f15b446f45118fe21c4c371810f0a22187a299c533076e44c423a8a389163117445891370c82047c483c6810052278433b8a1091e70cc44f048b1879a1514355829b1bbd) (q (ReplayFast.packedGroup 6 0x9fa0aac597000a133c0aa86a28aab00144b941558bce198400285450a0a05540e7833f15a6096615685e500f6096477d41cf800a274a0aac005014214141cf802b215e0cfc790869e814302840aa911313b6055405081cf05c6444c2d041cf82aa444c05085550b4204740e745a189de290a2aac155014215542d081552226028449d83990a6916868898a268aab055488980a110990ae6277893682ab0014050815504a6160c42041558142055415c83c51e5e165a15cc4cf0142055415c8681026e1aac2cb87070aaa14141508e868aab00142aa42b9800a1c0c2868f051495055600280a1057213bc0aa4597800a292a0aac00502a9160e002801882ab055400c83ef800a1c1c4354155800a28940028399109614d449c40a189de05541f780a1039e0474506415589de165c0aa80a107de22cc0e78101023a160c15088348b2f02841f7878f09de073c08e8a908a672f640e883e986e22caa0e7c52d0a7e1dc41f483d882ab02841f7852d0f1e22cc29f82cf076215e47bb86e307b2004c0aa8101039e013429984ef10da0a842c1c39f0cc217bc5324533899e1a042fb892d091636b42698eba87df00141f78a148907001453543ef8142133c1f783cd0d56151415084830d0204dc7434483a252120c7bb88912235120e00282a1079a1aac1678e84814314cc24180a1125e275c2ad45338142160c7bb83cd16de0284497855a890715cc050c48305c607fc1f784830756028435283e305c60b3c2fb80bf0a6613bc4ac86610d4a363a299c4cf0d020b3c2fb861f10da02fc33280a51b19120e2cb87ac87df141400282b9899e179c3514137800a318a050c0a1026e0b8c11cc4ef141904de05089ed026e095c4bb41379eee13bc4f340a181420fbc050823912a204dc48d8483129104de7bb84ef1295028611c80a105c604dc2778ae8826f13bc17181371591028611c80a10b2e0ae429945979eee163e2778a908473211411c82e30b0713bc4364239873e216c27788591eee446c15c882f00e608e47898b548aab13bc4354547800a28522a2c00510e114d629c8b1c8a672a6c05f80c10a6635e2298c00515c114160028a988a0700145424137826e2b6227ec04d00a23f62276c37103a10dbe1b784ec87df0b8c0ffc4ef12d9075e11e83c70b421abc031c23d078e16847a781ff03c61b2c133400583ae3cac0028063114d09ae1d683510c4a0fbc161904917c209aa27ac23d0aa913ae1ae83e6895b3fa484f81b8891f0f14845448b8cee29520e6c41f211e01340e641cf8e8a073a242c41f08eb013407243bb88f6234201dc0b101d5000e1f8905b000600ea116c9ef0776295204ec3590331010e021873280c7018c0028503013a08b41d48aa31552322448f422d8a06001404e814f00c605ec53b895b072e0ee429a857309fa28bc3bf83ad17a21a44086409d8a0608b404e85030dba13d455a409d8a060274116c95b13ea2aa44bf8aa2813b140c002809d14ee27d45518aa9076e13aa031c005045a023c076847108ea169c072809f13120efc0314475800a08b404780ed08e218b428885030b0624c222ec351009110ee1c9829b21cd0fee7b1837d08750fbe1a88654879f0e8c44243b387720f3a1d0d0c71765098629d8260867707ac3e6430f8a0a227a12dc08d04b5094e03189d881fb03f432b41d782f644da0e4c30f07dd064e0d284ac813b053c22e4005800a02740eb88ab05c60ecc0c989b30a6a12142a387770f563d4c2f441938a0626a2002c1930a06001419d853510c2232c88f40058326027445582e3000a072440a88d71ea61ecc3ac876b11dd07260c9833b0a6a027445582e3000a07243bb87ab1ea6237a0e4c547091e27920e2c5b31b69064e19d83fb074214d4455800508ea036412986f90eee151c2388f250cc21ebc3d98b6b0e421b14080913d00e603a404f81c5039204e41b38193064e43ca129c3a10dda1eac89e82530d410fee04e88ab05c608b219dc1d70a06256a15ec0ed01d60af40cc4329868607a42df8e3121323a5204ec33b134e0cec19485450a62165c29a858f0e3e01ec24585470eee1d5427a850301b61e341fd809d14dd165e19485310a8a0cec0eb8947104601ec27a80db0f1a0fec4a48597162d1c7e2a2833b10b9163e19d8a7e8a8b0cec1948531023a406c04588f1116114c619d8a7088db209c1a2c58f0cd50cee1a2833b065215cc0028399077213f423689871dea3b7c240c1390e3d0d16298833b867614d42a28345000a1d844dc84810e6d1d8658a884c868b1514194834506751d3e77a87418392180e04f80ea868b14d430189ff0f2a043c08c806308e22e2c075433b8a8a075c00283451df61ed439c833a8e3f04740c843459df61ecc3ac83448a8b151419486cd000a075c4b2857309fa28c2366c11d0f1a406c01988f08bdf1c7c2f746038772180a361ceeb08c917be1da91448a8b15140eb8329023a406c2f780050772047430185731471180e77d85e50f521f5c77a832714251516002854509ea1aac2fb87d11c3117be03989651df617943d887570e9e25aa2c1cacd0f4914261b88f1e86530ca43018a7f0b062a22275c805125511ee0f488de876700141d9847b118213ac495447b8a0625521d9c47b11790d16499892b12690ca61a2832908ea1d041dc850307662a8a23ac0050a06) (ReplayFast.packedGroup 6 0x37c085830d148e243c19f86d5159d037e06f810b0d56053c2cb82390e7a04dc34082a71d0d08e6002833f142a1fb4569414f800a09c42cb40df81be042c166814f0496193c459913f08ca1cd43cc82af0a7e011423882e10472178c15c8b9b155108e627b8aa2829f193c459913f029e156c32782950471053e29f8045092e0a4206fc10b01be053c13b827f12d6259415cc2af072a11dc03f85e3089e118c3ad87390e1a1b0a13fc33f07720db42778ac9049203645614277855e23241dc84650e6a1e6448288fb08ee178c5cd88f4829f037c08588df12760abc1dc8f1d1471037e085814f067e092406f8f250f6a1ce427787a112da25d429584970a9a03b4075851700ce1d3206fc10b029e2454464839504ee235448280df121209fc22788fa81bf125c29580450aa6145c12488fb01be238c1e380ed07361d3213bc33f0fda23ea0a7c8df05722932085c005029e2bb416a810b029e09dc32788b30ea6156c1518a1084ef0cfc4878f250f6a1ce43d0897084e30cfc138819d800a244a085c2d5029e0014576890f15de0cfc79287b50e721e843d78721092e25c4459853f14d201140858ae4829f0b541708f250f6a1ce40ce8277000a274c0a7843b142909de002833f04e33c943da87390f4225ca0cec2e11e4a13bc3da87390f52067418288b30c9e0ca413b82708653193c29f88b3092e0114138c725067e0e4c5068a65227e3edc33b8270860b0cfc1708f250f6a1ce43d084f712b50b8627b88f485ab291c0028a4b059b0b3430788df05aa09dc2d042d585aa11c418282e1126e24d44998931060f177c2278b6c85c313bc170430589620b8427b893085c305ec29c834900850b563078fe2859b291c00282cd1495010e1dc83970f42052c0218730859b237c166853f149a168424b8044859b0b348648a4c859b1aa415cc4971276168429580450a2e01f41a487330f410ac650484d513b90a4657784f71575092e27784f7155d025e00c809701b507ee0028f53131506ce596886680d3018c00c80db059a14b40348097a24e0fa489240698032036c16686cd0bee14f4296854f004601a47f7806303420b5431d863316562ea405f837106ea0a240258f7d1f161134294830309560ae44db85cc80d301a4166852d0032036c7f7853d22aa153a034c2cd0032036c29e852d0a9e3fbc03186cd0bee0b5431980690b9a0c9c0c6877107b2142404b824b125e2acc18186610d1e13fc158893680d30b34296801901b63fbc29e854f05aa18cc366806300d242441b88375051a031c04bc5f710922dbc6ed4069859a006406d81910232065c2968fef0a7a153c16a863300c606cc04b806906b20b34296802300c606840fd8291095a20b47d742d585aa0b3216dc2db0dd23a543468ed085b7196c34386e90d223a5a15cc2b91c110b56296801901b612747f742cd8032036c36680a1800a028215cc6890051096680a84e684ab00144d181e9144906260028349068628920a6c0051571018e029846f0032036c36e83b10342053411e83c30bce42e40c480890f2e13d412c82550c563ce42d2826700c60b841c742598786148c7a186a71e722cfa0a6c0530032036c0a6853d0a5a3fbc2a782198d4a12720a6c0530032036c36e80bf0299055631a89b4829b126c067c0cf0a89018e37183b107b206dc40488fe80a70ec400c80db0342055429e8579037605740a6823d00a60134025906309ce138c2908fdf060e19bc2b285a9176e113418182191c11014e0a681550032036c29e852d0a9e15e40ae8fef0d5218cc10080630516014c18342199b9208646ed414d876205540dd801901b614f4296854f04b23fbc31d814d0bee0d642e6414d8bee22cc05f814d15b60c9c125892f017e0ae434782b110423752158c2b11ac90ae605f8d69056220842af42b18ac225620a6c0bf0bee21242e686d31c1211542e0814c84b30554296801901b614f4785424b8bee24b44948d6882ab00141d881bb014317dc5208852805700147424019800a00ac889801909de0fba015c0a102aa092c1f5802b04b2213451c8a4d131e16fc15842598142055412583ab07863ed40878119212e0fac0d0823d0bce16747a182cd14f1092e01582590496213438d8a3884970964015824a84b302840aa802b03ca3ddc51382b90772213429c84af00e628e4517866d147d092e4238a1f144222944c041ff847a1dca015c02b05c602840aa8fb502021e3c0ff839f0cc213bc532896d057e0cb438e8b2283ff0b8c1f585c306a617dc33084ef15d20ca44e4402b85aa16cc26780a102aa1a042c783050cc20cfc240802b1eee06ec88d837106ea07fc58c914305b63f2412c8683089218e433b8033089a38444d985e5154507fe4f48927055a157a015c661067e133c34085f703fe00ac12c82bf0cee0ed42778ca11392092c5644259932e096452d448189ee2182182c58f0b660ee429c833f07260c142b0814b090229922d9c58f02aa22cc2d98f770ae620ac4b28927114a25aa2d9c1550ae622cc0ff406383420ec4257808900c5163e42e858f1eee198c4d342d582aa1aa416a86250b6617bc33b8573128518962d9848b0bdf133c2d985e98d0200a22d9c155014216cc35485f71ffd16ce1e388b30a5a04740dd911b0d520dd42a78517098a364c2ca866b1e8630ea13fc539033e))) (q (q (ReplayFast.packedGroup 6 0x101c36c8486878b101c30783c50bf21b6c36c85990d5a121e30784868b330f2c2b843c58c1e16641e285708b3313ac289c60f0182144a275c60f0d8d02c6058860f09d6166436380c08b33183c05885990d8e1b6a2ccc0b10c1e144e3568e1489d702c43078407078a1b740e68499020e03b407580b50db603047588d23085610dc75390731d81094e37485a304a5121e18085f309323b14083c47d090e1b4a058c60f080e02c428981070546193c275859909ee1e122ccc7b909d6107c32780c11ce210d468045778bf629822b7d14f088210d4731455da04210d42258e6c8a2702c427585128917122c54a45138162101c27b8a94880f101c0a644eba256056408f8359032d0e1e151860f070d12c63dc853f0a5a2a8408c87bf153d101e307864f0ef2030470a860f01621aa21c3c77917790da633b8a5886572e6456f40b1820e14fc30785cb01621c0c2df836922a20cac14f805d19f90da6327860f0182172c70340b18c1e1854058864f0406172c3a8433185d613aa183c4db0fee14a2179c03301d90b267748598848f241420a88f4820f041c1238023059214ac30a80ad016214fc0d1912b094a14a41fb85cf0aee15bc33f89f08593041c30a809f0122193c5038a1113ea14dc23e841511aa27f457c844f1efd091e164864f00221404506410785920044083864f142213e44fa410785e60b2408380110c9e44ac4f0864f048e283429584a50fc2235443d807d0e65091e7f88a0c820f0b24327888906d20bcc3278307066244ac89f8107227e091c4694369860e0cc4895864f0c8e278408489da8663193c5084307859213c400841078662041c46a42f38c9e27ba164c2f30c9e281c183856d11aa27f416489f4860f193c17987b913ea281c4fe8a11096222cc1fe8415083e28444f086810b7a19dc75a86591d410bce32782f3141a193c3b784f714210bce32789f48593121c183424791e6041a105c3b9169907460a98113221506f66f18f4d1bc106963e0820880970db412b8464804b1c2c2f085e515a9003e01281a506ee068c1e1804b171602cc00783df005e00440be8c37069e0c4403a417d96ea2bec0be8b8e8097069c0d180bb00962bec5d68217174d01d62ae81bd0012040a012c1d106a60e241e1802505122cc402585ad02061882012c3c306ee0f9401281d106a6082c123862f00e9091e2e58039177100960e8835306ee081c2e58025041601d2012c377040e172c2dc838907860a2455d81d106ee081c2e58353034a069c02584cd003a003c0198024840f1a9484e41d187860ddc1ef41bd8aba339c03a40d1870e000417940918f1e02442a280d10756191c57b40918f1e091c1d583c501a215040e88091037a144c0db86dd0022101c60f84cb2256120c33181090b2e081c02b8aff0f8a2fbc2a342478f1e0c140e788a50a6108ce365810904a5081e0d0876d00da0b7a0f0c75b0bee0da2068c0d101b600643c784fb0a41059e575859681a30eac0688167037a1434381878c81a3081c1198fd903c202c455080d08467081c042808b0e8a1e32068c0b101a200443c783f8840f0f141d581b7037a143462b81d1015a08cc08c817482cf12240b083c501161d94047808502ce1e2416482470aee15bc33e82068f1b1e3c1c280108f130f141d581a10f12315c0e880f904660e3c2898fe68f130f141d5850d0a362ab47f3459386521894054825288c3164c23047778eb638622c5c58b0a410cfe2828591067e165a2c8c5830a89065600c811b032a036a2c5c34b0a090b1e2c585910c8900f61d6838f058e00f404687768e3b1c7439a83d28eff0cdc350477ba22e3fca3bbc373181516c61e3867b0b611dce3c782b0800b001477c46db800a1b6a3b5c00510151da6002881083f300140fc4011800a00420eec00503b9194e00286528d4700143514763800a1d8a01cc00500711d860028a488eb700145204759800a42ba3a9c005118d1cee0029008860300141804737800a3cea39ac0051d391c9600288948e3f0014618471d800a250238dc00516251c3600288808dd300144bd46e3800a221a36ac005100d1b4e0028abe8d9b001443146cb800a277a361c00514391a860028a528d3f0014563466f800a298a336c005151919ae0028a0a8cc700145734657800a272a32ac00515d918b600289628c4b001449c45ef800a253a2f1c0051135170e0028a7c8b6700144c545a1800a28d22c7c005111915e60028a248a43001445c450b800a22da284c005132913fe002892489eb00144e044ef800a26ea273c0051345135600289d0899f00144e34481800a23a223bc00511f1119600288da87df001440d43e9800a24021d9c00514bd0e6e00289f8872b00145014393800a27aa1b6c00512210cd600289688653001451e430d800a2bc2182c00515a50b8600289ae85ab446c08e87c703210b360048015030b06143fd42b98d523ed435341d78bb217ac01081d6856314b47828068855f14fc3bd87d90f450a561a38335109d09fe1cc829b068e0eca13bc371209d09c629687de8497037c28240a7814e071a11cc09f0365053e4fa8aa30a162aa2085cb8b01c9037e002810b01be053c522890b067e3c943d487b50e4a1ce43d087f912de283c39e8b1114ce04dc39d414f81be042c0a7890f0c9e22cc5238b33067e1d4c3f782b0829f) (ReplayFast.packedGroup 6 0x23444c189ad0eba264a0e4c3e707860f940bf837505d642e432780d7045243242e581c9048e17dc136854f0a1e07bc16bc05f0ea107be10981ef010109b62e5853d16f62032123c52b205a26c20e4d0c90c9e072487b82130f9e103a114c19102fd07263e7840a82ff0f0c06b833082673e1c7c440e19b36365c1128d9e81af012c099877d1f2a08a409680e101ae233c16b817f045e19840e4422f89e63fea0e4c3431c6207a44ea417f825a0b5c7f885f70cc20d0c7188e5f044a1e6c74a41338096035c1e1831302660ea45c18f4f092a1e0c7a0800f039104ce1a9804b045204cc070817f11a23c943d986c521621a943a3888282ff03843308353045204cc008822f15aa05fc48a422f809608a409687c8845304cc07080d70cea0e7c330848d0f3e1eac792882511f505fe0828766826703841e1804b01ae19d41f5908308060c9c0998661004a3eb43d786c10d2904ce02585e700220fac09684fb169614f457740e1919e04cc52680e1080617cc2b18b5f131d03860708b568267038402588cf07d6237a070c8cf01c2233c099823d131d04ce02583c3119e04cc5c1898e8267035c114831307860a1c00782890b5e0c2c467898f0c0a0ea438740e1882628e2025c8cf0b2e0c147a981330f661b14025914900221d1c0ce404b81c2073a00fc04b01ae0f0c00f8daf045d038609987af0e420e7c330819d01c207a40bf422f96223dec1e8417f86d60f3a099c0d7119e0f0c1d585e72106100c8528011062a073c2cb8305063e3bec33087af0e4205fc136404b8786124c7d588cf0096233c35390a70266089e6ae85968097012c4684103844e16ca06bc0d7119e040c1a980111aba141c51741bd9aba004207bc6e501d618c4040401f816a3f6407b831106ea1f7400f909c8267163c28582570e1903de1e380b51fb20c441e840e9801e03aa06bc10306a6035c07488790a022422074c10306a6035c43c80e901ee3fc406b84fb121d035e07b80e901ae1a944678403057217cc0998a4d0cc208bc01281bc845f2e4c0754133826619841cf80e901ae1a9408182b90202100c07b864f064e08bc012869d0f521ebc77a872105b20d9c17b853b0e8106f62fb8e0e826703a484b807301ae1a9420188cf0ac604cc3d88757147215f451f41338806233c51c8efb131d03de081835301d2004406b80230d4a172c2a4854b07ba233c0de81a1212e0ae4042808b01c62d7412283f70a5203dc09984bd101906f628388f481af233c06b90b911a206f406b88cf11be233c07490b9092e0b5c06b88d108f6198472185f721ee091a16bcfe901d9091e33083bb121e23d412382fb0b8238e471a816589e63fca074c0e901ae0672074d10302060c9c46780e906da2934201887d0cc20e7c3b084d5060217cc7d68e410f6217dc16b8709229a0dac37f40e982060d4c46780e902720dcc0ce840310fa2d94008875b0bee05942cb81e91b75059628084ce81d3040c1a98391063a027c0ce801101d205941b98b6507f105961888b4081d3027c08183ef062205b40b2828b0eca18cc07443ef8806233c43e837316ca1d6c2fb8da71b52088c663439182c2067218ec31d02050dce0818353119e43f4059807a863f165c0e783050cc207a42f28da708da369218ec327119e067420185550b2e073c1828661165a0e7c0f485e50e7e0b5c3d4836721c1040e46783c721060f9c7ca810311a2067435281bd922a095c46f4103837a08a40818fcb06ea426c04f83c706e60c7c09c86b307220f9c7ca831d0aaa198479287a90f5e3bd439083ef06ce03821f7cb2d0395038607081ce863b1a9457189d512ea07a41a1853b0cc23c943d487af1dea1c8487781ca85ef095c4e241bd919e08a430785bf0cc20d0c0de422f84ae249a114c8cf1f2a263c46783e704521a9452685e11e221ec43cc8a3f0556189c5174229919e165a081c3e7119e0f1c7e58373063a0a141d486e502060fbc352822f1e6e08a2117cfcb07520fbc352802484530bdc1148e27045e38ea114c229044239e21f7c8cf078e3f2c1b9831d050a0ea41f781030dca0c0430443ef9f960ea446783c706e60c7414286e50c5e3faa17bce5d1d22089471742c3878e432a081c62b0be503462d984650826168203fc2c3078e034482482f70de62d6408186670fe901ee1e3869880ef01dc366807f07dd01de03d807708ed144e2348b4689fb1404557446996c600dc77e4421884211a430986171d9513ae2968b87165d121e4f88317216d10c62bc866d02121a82119c6e3046619aa217ce511d3209d472f41eb833a20f418240ef875a217c0f580ef04c90c96722858e802f014419280170941105e2879056830f10c42cd8417085d060e0c1818702fe331221ec399171110c62cd8431087a109468c44319a2610c474f4453800a43d2210ced71d9e186c76343c58f7e2f6211fc3891005064e47f8fee80e308fc043807108a62b2a0b7c4a502de10847bc8193098a159c20742b5a2260042129c2b50556139a083c4eb0c1e1a9c30780c10db6041c1e284071ec23a0c2438eb909fa3b3c84c829f04a513f621b8d30890f183c27e8f891f1e0764767861d1dad041e08386db0a25041e3078407079602d42cc8f411e86121c11e87db0c1e1ab43078499020e3b142d1c5df0609121e30786ad090e101a2ccc60f0d5a)) (q (ReplayFast.packedGroup 6 0x71c2c2814702860184013800707e21af435c8535014608ec22887170e32192c16986ba80a7431c8898052819f03ac06740f58bd20da455a407f87460a9c5d0404b81ae1aac011801116f2377c5e38f0f032a0a9c28382e0806300c402586aa806300c407a8351078e1cbc03f81fd02220662018c0f900fe0f1c1428631050603dc01881a706a206641778fea806301fc07c828501ee11841a8863101ca2ebc0188fea81eb11c402580f901ea01fc0fe82fb078e1cbc0aa828d06ea0e3400e810f02a206420aac0e322361d6c2fb8ebd1a6610d43b140f98096008c2d3845d049501fe1e3807f1e9e18cc07c407f80961aac1e3807f051203e6318823080ff012c238837500fe0d4407a90a50376078207ac0df0a06170c273857903560fd203fc24306ea0e0c0258be1169e40ec00e838d00fe062406f8bff04aa42642e2407f87062f84122824306ea0f1c0888c3f0de601fc5ac86670d5e16dc2d48f4f0bf900060e880012292080a054c3a91ae2295c2c380f4800306c43538001186643fc1aa914901f2155424185310a8e02a419b8bff1eca44246bd8d7d196e10dc0a640f980023cbc1be83a9229230cc87f8355036218d4317863b04ee099c0758167010e05c40c7812305e2120c2a38663066e197c2174001a29206c41d480011e623f2c1be80f9035e05541028bfe835f1a9c0d8416781da03ac04382ba81f306c435380011e620df41d482671f9645240d886350c7203ac8848bfe800306c4353802303620f6c0b3823d07520004132808d04ce18ac2ec80210b3a2ab41c780f903210006000816703620f6c8a481af03de18cc88741ef800208f41d4909b1662003c2b2838f067607d20d7c167047a06c41ed83a9092a09ec03a80b30c660e3c0d780f9155a06420b3d14903de02340b38ce7040a1d420b3d1490362059c31d8fb117be1a8a0b3c1ef011a08a4075914922123ec412380eb22123fcc0b3424783de02348a480eb221208a427981668453098c673863e83df45240d881ef17be28ec07641efa2921a8a0e8c1b103a2169c047914901da03948848a3b0d4d074623780630032046c880835501b602243ea41b183de06c41fd8544836307bc2a283a9213a151c1d483e309060ea41f283e706aa0c9c84e8f6107c60df41bd819d0aaa165c0fc8531074a0afc330872301521c9c331865503a22f7c6ba837d064606c48618276836301cc2c08b9f020231e40d841ef818a08a40628f6107520f8c0f742298ad6018a101c5450b06080c33085968407080c2a286ab0452160c0f786ab0d46028470c854102b2409c7fa4229867e15142c18978840707bc0f881f38a42141c0a641f18dba1a8a0f7c19d0aaa15142c18597073a1cec2988ba3060907ae1d38bbe83d30ca40f484f483bf198452641dd9f1e138a01ec1df007907261e18b5a835707742e141958902170c20984e682ff073c2f2830482fb1644323870702f30fe400841738e661bb40f5407781323504592807709dd05be137829b04062d1209fc6ef0885042e09d848281fb10c42f140e9874a160c29388dd0af103861a88194813705fc01180e121fe0f0c06b823d0d4a1f3c7ca83a90136193c074800f0166215c1c780fd0216064407c831709ae05e2085caad20de1e4413240e9a18e08f40e18b0b216a0642070c3c301ae08f40bf86a50f9e3e54863809b06ba2ddc12d8aff025e2e2c2ce8b0b002213740be8a2c8137026c7ca823d075214ac0bf86a501c2129424f84c509860bb413c40e182fe026c11e86a5078603a4070809b047a0ea40bf86a50b96127c22640f5835609ea070c3c302fe1a9404d823d01c20ea487f80d70f9e03d429580230b960a442dc838f0c92129c32880af0166119a07ac2790a25038604d8f95047a0ea4295817f0d4a0f0c06b802301c23fc4252812d093e131426182ed01ea3d3431440e98892116a070c64f02e608f429580230aea04fc5c7838f093e060c16f80f5094e130a04dc0e901363fc4070817f0d4a193c06b80eb05020bec08585cb008d042e0b98575027e33146cc82171b3503a604d80e102fe1a9487f80d901d60a042e58fb081370384121824507160e241ba852b02fe193c06b854907ee14a425484a501d206ec04d82130242064204dc09b021503a629580e1071205fc2a4838b048a090c1fb8529094a0bec06b83c30d4a0dd41ef864f002205cc2e5835d1b8e0e2c1c48183097e091a070c52b02fe0f0c32780d703de03842a4802301d200440c18173161602cc0b740e982fe008c2a4864f01ae0f0c87f819103322c2c1ee800f01660e3c09980f9090e05e2070c1ef0a5605fc1e180e901c243fc0228417098e131428d85950ca20e3c1ee819881c307bc7da80e1003600345a140e181d205fc35280d707861f3c07082e503e103860768ff101ae193c0b983c302fe1a940e481c308922e2c01985cb030e03842ba41ef83de07cc05980e483e707bc1e1817f0d4a193c06b822900223de43e781f301da193c2a481330b9617d485b8247889a038609f80e08453044c090810a83df0f0c06b802f03922d9404d80af038507261e180b322760a1c38383ab210606ec87e417f81ae0f0c7b190b907ca0dd40bf81c903de044c0908b8b1342070a0f7d0b907860f940e490c90be6172c175909f06ea3d8c06b86b7216a147409984291652) (ReplayFast.packedGroup 6 0x449445980b9018a0f2c89280db00c207342e580f1047a0ea40a8c49f022103c62e582b70552270c0f581511be901861e58061116644940ab877d01e22dec01482a91159055e03083cb224a03a645980b98d0200a4159848a816f120407485c280c311643518157225202e405b80610cba0b7a030c15708b203142c8800106a6069c6bb865306de08bc7b3875b00c10b7e06282d98b220282169c15119a50b361598a22858b0acc15b8a8e85770b1415d42c99a0a091c73b42bb8576091c1168e6b0f0e39ca15dccf904160aea162d00b058a091c0218e650f0e39a2162ccf702da0aee67d87871a090ad64fd80ea85630ee41db862d003e0e6a157c6f91dea228439889f2855b0b1c7a042918a5a006456e80da850b14944478fea85070d243bf41c591fe2b72030c0611b4103766f882631c1901e603c80a308f2037436f86e11dea1bb41b18af280cb14ac0324137838a082c09b427d93ce0a7442c427b82ca3ec213cc2a9039d07ee00081fa84db17dc135c75b1bb5010e220804284c710fc021405b80b6010a12dc47d008509462398042849f12440214247888e010a11fc4f9008508ee27b8042845b10d402142298866010a105c42d0085081621580428407109c02141f5884a010a0f7c44b008507ae2e0804282ab3e1c0aa41e3871608fa093c127055d07861d882cc81371f8c04d40e18dee03820ebd077059107460bd8672821f043c25840df879a037a046c08d01d9072606287728377031415841b1818a01a20d7d13f045903ee26d80fa83570f1c0f141a7878e0fca0cac0430ade19642ae416d8872010a03dc16d016607f403d418f854e0a6c37441899fea12945584187847a0ea41e1838e82e305c4439405980b2010a0c1c47f0085051e0a390890c8505a6159816882eb0aa4159899a82e321a42fd884482d30adc14e89ec82cf06640bb801081f3064407c401b8b7a010a00ac01b002a030a0b0c445008505567b38f6b050d054620a8042829f08f42f581d7016e1f6a0a6c3cb1f0e04cc17d82fd02d1052e30f886e826f12e409b8d4b049e356209bc24d04a238da086c34d06920cdc4494081808610a47c8808080bb01740214047808e010a05ac2c70821007e00f864f020e0c3409b868b162202d407580e5029641dc1ba8043211e0434820401f8c9e04dc00f8107061a0c2404883cb016a3bfc28685170d162c44072814b04862ebc3a681748297193c09b801f0391052655b8596826f1a2c588864f0d56052409b86811a6a010c84784351d7d052632781610e7a012a0a3c187008504462268042821b18ec22640f587fa010a037c06f0e95026e7ac80688093141c021c04914ee053404d814f008643dc7f886a50296127204dc1490222043447a8747145e026c45180f5021a23d408886c9155d03d607a814d0a56044408688f50d6a040402181eb094a393a07ac111021a23d407a81010d6903d607a8a59029a026c08688f51dfa196c81e88a3028e1ea2013c53d1e72009a088c6f50f6a053408688f502221a9455d8af9154504460a781110299053e27e81488297101c09641498136228a0a3cef512b6441c7d3409b813615ac021814d013643dc2fb83031c31026e04d86a50299026e04d86dd0085026e551810d11ea104c0a3895b13662aec64988610136053a0a3c00105c1044687b8042821b04340a681110d4a14b456e80428223044455d41299ac213ac6cd4111829a04340888aa302521a6c7cb865b0cbe010c5178b71155d04a684b80730f621d5c2be8aa88223177c551410d94ee01260868049070e27d2086c10d009205341e6812911ea0ac4008834b028e010c4fa82a1009227d41db81110ab628ba088c14d02221b3c2af4147821a2182094c10d10c204a455141118092051a086c10d00922aec088814793ea2abc1db8b348223053424b814d1fe2010a086c049053627d2024caa30092043420988f4821b04340a68573022228ba086c14d0086256c1e591251146043447a81d322562abc2ab8a58821b0534021895b0796449445180490c9e21841568607223901264d98049028e256c0a48a2f029623d4021814d08ae1ef437c810c82970ee40a680c5079a0ac4451814b067905260a6814712b608f40118049018a0f341d6814911ea06841588855114629641cc91070d7d05260a3895b0086008c0a482c504d629641dc8043029a1d2419987330ac205420a5c7311dea04320a4c0490292228a086cb9d155101260a388611366256c0a690c711ea008c1dc8e45145e0eb408683270666012452c40a78a760ee40538866828f05343278861028e052a0a8c7bd155d052e1e58043224a228c47a81498dd62a8a0a3c14d03ca26ca0a1c72b06ae333a09ec13d1da61a2476e413d8d1e1a1c76a4043956a04f4021814d028623d407a88b306a6256c0a38abb029221848a480d7136627d413e8aa882930d4c0a38abb0fd245244d941478efa0532021c04314ed050e07a804314ee179c09e8ab4808703d41a48ab50086256c0a688b3027b13ec451404387320ee409e85390ac2228c0a58aaf029229640a188f51c8a010a0a1c2d50031044608883b90e0e1584557411186960ad207cc183002103de1a383410af101862698df6804f27c45009034800f14e41dc819f0732082c58483d5087a2b0462f87310e66176c77a81db0dda)))) (q (q (ReplayFast.packedGroup 6 0x128481f908f0f4d04be097822903de346a02fc53d099a017c268412f9a4e08b4759411396fe1842085c1670d6e0582078c15715dd03a61148cd281c3038475482471a2903860b680431a4901b60368cd681bb37c40218cdc819b37c470281f51bf5020e2d880c2805f020c295802f081641dc17c856501ca0bf405d402f8106036404180d3002214ac066850d0a1e03740bb802f01e6310c0ee40dd810602ec2e585ab092e0ffa017c08301a6004429580cd02ee04bc01780ed092e172a06cc0dd0a960582041c5910106034e0af8351032d020e066804b01a6020c07086ab01b1038618d84230d0903660698083046216ac2e4858d01060832069c8cf0d56034c05dc50d0a1e02ea069c3e10b162f32066c52d0a5e038418740c9840a3432063c66d01ea170a05dcfd709c101860308328800f0e5c7b4832f0e66001c450865681572dcc3188231099a0202051c10702161552049ce691ce60814682407986320b6a03bc1c9018a01ae000807680c3140c79983e880b7160c0d8405786b62f3201fc027007e015c030801080af031489584f101b500fe03080c5056600fc2c885e301ee015c1b08cce807f0acc466802700c2068c02d81e500d60b1444c88e5007e3c3c6ae82cc80d70acc030889d119a016c11e853f004e0534035816b216d01ae062823f01b500fe1e483790d2e00fa02dc2a90566233401383c900c203144cf887f00ae01e44688d5d1302016c06280db07920734035407983a6073406d806b85a6267202dc16b0b6207542a082fd216d00fe0a785a4804f009c1af802700220164667810d004f01ac06a80610392003c0dd806b007e009c02d80930c6218ec03c80ab0192028c05cccd10406347a051c4cd20d60a2c65f8cb9196609d405140ab80f202e4266906b051602ac652407981a60334021807920d634e2049c03f01260266266875080b701840e4800f037601ac01f80270132016a049c09300f202ea049c2290406024a05dcd0f04c6346204cc0f115fa171c2d580c700f3034c021822d1aa9016e0628099007e016c7de875f01e205a411e82c500f2024c02184b7096a330c694813520f23c62049cd1301a6355a03cc1ef00db098c668405b812632e41318cbc807f031401f8f91018a09a4074879c807f01e47914027807e01ac013805b019a016c11680d31a75016e05c80c91976080c65c4027807e07240078061099a009c055805b094a41f422a405b8392003c01f802700c202ac266852b098a130c83c8400804f133415282fb051614f45b18a010c9a009a01fc1c90a5601ac01f8061018a016c2669089009a02fc20f80bb1f1614f4252806d0a520e04144405b80d6072400781bb018a0acc02d8ceb017332a41018caa80f30acc154817500b6267403c88d08153172c088406b8392003c0dd8061018a106c03540a3817203d415989e280d702a40e4800f03760184062809500d50266159809901460adc4a84099856e2a1a035c0ab054a0334062809900d6031e669820319a102ae15989288153072400781bb018a32bc04a80a9008608b40f78d851f1e361a054d07305ce15947c4822d03de3622049c04303de172c6c3406b847a127c04a8371038500a6014868d0d0e3602014cd8d0d22360a007c00f015600a406c806b012601bc60380a88127018406283550bee024a035c00f01b20a5c0e48f770a560ea405580c502aa14f43dd84a502a6031c1ef837d06fe0e040358528818f003c06281c9015603640aa8061017e12943dd852b031a031c0898775098903660e480ab0052003c03080c50efa1a941aa80bf01b243dc0d340d98bee1a1c55940ab801e444457a90150ea1024e11780bf156501ae1d485d320a2099c03580950df9003e0e4800f0efa024c2e680a904ba00a2054c6870d1a378a049c1c9001e1df41e18f2f09e6407c7a6806f80521a34590400f843a07241e18f2f01260ea411e8b830152055429e852300de003c16b8190801f0ea411e83c30a46063485a84e5038643ec2bd800f030d01be04983a9047a07241e18f2f17060554291821d018a02ac103806e815708f40c8893f16161bec0ac8264812707241e18f2f0126064405580d9022613cc3738f2f04f5044e2958efd0582055428b86a50a9d02ae04983c31e5e17dc0ef8061018a336455980d3173e3f446a34093843a0f0c79780c5040e01bc2fb8cd91566034c0498d4680df06340e483c31e5e031408981210156055429e87bb15ea15ec7f08bc300de2aca103c3c303bd055606280db0d0200a415b815681570f0c352820721ee0dd406d868102aa02aa0efc1c91e5e0adc0ef86a500b6337210ec1c907863cbc06282e31f6a425c1f5811900c617dc10e822f856e077a10ec0c50d062aca0e4c1c9016f0acc0628591036202da0e4c00104f1006600c80da82b300cc7e940e98ebe031a05ec18315c502e606282b304f90186074822f017222cc0e48061018a0b7c352882d06b20a741d6912502b2449c1be821d017a320a16fc0b9018a1b5c28785b5054308ec06d40e9817208bc3be8f5501d10a76340890700520a84245406f8a56129485b806f0a510a5e15b829d055225f2117c061053a0adc50b41a7853a241a05cc0610172151c15080010a0902e603081cf052e151a030c06101720adc18641578cee29b2078c2b3056e0aa44d240b98796) (q (ReplayFast.packedGroup 6 0x12c00a80d7001a125c355803100b6031c1a4802b054e13bc07a84ce805739841a8802a80b7196431b800d092e39a4756805b099e197c3bd8eae80b70a9c2f285c28063035c24b80308097005424b830e802b035c24b801500631aac02d40158c6200541e3872f00ee0a2c0fe85d10061005600a8497009501de05980af00ee1744029c07b00a63df43a8407780ee0a04018875100f718ec03d4031892e00c203bc0b3078e125c09980770c7600c403dc01100ba337203bc4970062014e03b801080633c9c01840158a5e00540718b930371005600a83c705860a1c146860100a61294072808b010a26142c4874280a7007c24b85430a5e068407e80e506f226348098764802b14bc0d0801f092e0dd41c58243048a0fdc02980e301160f6407e811703fa18c400a814d0a8612fc088405386ea420200ac07b130a136402a400d80a600440068f7d002a01de08880639f22018a00ac49701260dc403b8015047a003431885ad00962cc2049c49700ee00440ce8015047a00347be81f7093e04442dd86371e5235c47768073010e079c0d587250b0a1bc402e8705046901de00a823d001a3df41d8888b093e18dc0884015892e005402980110a0a151c02e829b1999018e02e8cc919ae08946664015801a125c00a803f00c5005600a8497000201dc0478403012d01de0ce800100a3089c0084015892e0004008800d1efa005431d805080c7007c3e2405180ba07ac66b4015919e0ea485c82eb111e0df40a8400d892e014c031808f001a4534187400d80ee125c2a38063011e014c008805d092e02a40068ce9053615e40df81d7018e33b2006c063011e1454238849700a60044031800d012602a4047805d00ee00540df81d700a233da049c29b0a06024c2f74015801a004402e849708e20ca400a8625012632d2054c063001a023c0298077059e025e07280158762023c19180150309024e14d85c3089e09d4130406388e2125c03b80530126018c04b849703f1025e029801100ba33d431d81eb19e1018e008805d012e165c0548063199902a61f0834f0429025e0de819c8127125c03b854681031aac66e4053892e0004355805280ef1d4431b86311e9e0a2c071827680b702047be823080a7125c00080770b4e067402d805281131cec3ac85ee80b708f41e382c3026602043188f6d1e9e038c57e805a80a7007c24b8305050614142988555089e1e84399849701560c1423887550f56066c2ec863d1d9202241ac821b1efa014a044c1ed20ba20c42e44077892e00042a380771efa083438a823080ef020431b80771f2241cc13440778126018e14d850480b7403c040405385063a340648e8880a3198c07a8304809f444c031403f807e013c048854500ee0124008404f8092004401f85050a8a013c02881c9067e05cc1eb40518e0e06c201fd12b070a01440278519007e1482028c01f07921224028859f002101468958384809f013c8958178809f0f248928051001a013a028c64118660b62027c0e704960b6201fc641049500d615e858a804f0c9c0d6858a801b0244013800d00a614fc2968097021e1dc41ec808b010a1d14276400d804e0244006805b006a03dc2a2400d801a16440314035804e024402d8545003e00d43e180ff0ada2eac01f8dd7009e13bc27a84cf0b661ba432b84a3087614dc39c85d6809f17941588b350d3d00fe147826a804f00fc0be803f012209c45cb8115024a009c0a987bf078a013c075849700a20d7c2e582dc80a300fc0138271024a04541e2815300a21c1c0ca4027807e09c408a8b97075e424400880910152049c0f28131011204345ec809f2212009c6e78ccd030204a2086c091009e0434013c027052a370c10b8cce821b02440868dce824f02a401f8271024a0ebc84880110122049c6e7818b199902a601f8b97030d00fe008803f0152004404883610346373a093c82d0d062c62054c1af015103de00f8142815302a407b808f003e049c0a1c18f0069049e0478fe90116007c04886b106ae0a1207bc0110122151407b83b106ca050c1a3833881ef151429680a901223fa45a4882d02de332458c83cb03fe40a466881330222334c0fa8cd502ee0a247fb8221199d02a605480f7095e14b425681a7024e06bc6538cc9049a20e20d7c05d0021049e07b84af015205bc666877121220dc40798127008637420d3c011007f024401f8f3481ef024400880f70152151401f8a0481530044048801f0152003407b8035031e2812054c0110152017466640a9a18e14b40768497095a004404880a92256069a054c7710a5a14fc54f80ad21220dc43d180ed092e00dc24280a8834f0d5c0e886a91c66088c68641a3812207420b7c52d0a7e14ca093cf9b0976049a07ec52f1fb6203a01ac091003e00d407f817c806b139c1c982930af209546d89099095a3a2c849852f043e1994336400d876242fc3f88713011e144428680111086154456880fd020e0c341e4912b0456003401b803501da18dc0e6811081fb210c00f85110fe242fc048855101ee06bc1ab80fd04660a6c0b7855f0d861994337418781220d7a0bbc631093905d6129830c817b093c05e415782ae37aa05cc0b9045a010c751416b80b200420b4c0051d0505662a5845e82af33541028df282ab15945d280131f11054e29688ba829f04443ce812e829b) (ReplayFast.packedGroup 6 0x1041258544800f0bfc0ce8035061a007402085450a0a155406f8769000d01461e08ef1209501362a38035061a0a7c0fc8e4a8077172c01ac035004e00742aa873b009a06740208545003a15542988b2d00a2151c7d086f90f563d4c01d859700022af418740518082151400e8555001a100c01d874f0f51013601a801d0aaa1cec0208545001a013437c8b2d0e810136376858500e601042a2800d01d900d601a88cf008200d42a280d70a8e0134028819d0b2e007438f81cf05a20c12028c041006a151406b8547009a0eac85285971676073a01ac0350a09013601a8505119e013402b805900a2067202cc3a90082151406b804d001a007404790bf0afe06dc0f08ad10185015e02680350bc600d402085791aba06742a290bf0a0219b2026c0352292141201ac0410a8a003400e804d003e06742aa8573006a165c04f82af0365013603081cf060a0d2403f404b8b560ffa01fc5210a6200fc2a3801d0aaa1b541cc8061004e01042a2834707a61cc43998ef50366027c02682491702067401a80a700950136030852107320d1c1e987330f5600ea025c04b061900fe00e85551f423bd4398827e806b067402085450bba1bb4399806107320d241e94027805e01042a28003001a141401386030365009e01a80410a8a000c00685050732007437c8ef50dda1cc407680730e3a1a8c0138585033900d601780410a8a000c0068505073200d41e9873101d63bd411c402f803a155200fc08f01d9000e282830d0d5a00bc3568505003e00d400e8483007e15540208545185609bc1868003033a169c0e785e10be63a02001cb2d061a0e64020801d065e044c7b4814502821cc43998ef503b61bb40538003036500fe3b48504805f00bc151854680731ab401c403b80b6073a01ac01d0111007e2c5835f17990076026830f00821514083830d001a013401a803f003e1a8c26580ad0076123c0b1801d05e602440ce812b0992196c81e87b30d8a40042c2404d803e00fc0208545023e1a8a01ac035007e0d7a01ac0410a8a007c6298107061a01042a2800d006a2f3200fc0410a8a00fc00f8091033a041c186800d03e21a8c241848f0996058c3df808d00220344330813e803f00fc02085450e6a007c0ce80a10f86015a00fc505008200fc2a2801f0e3606a4026814906490136020854504961dbc050404180b207cc0e480c500d6010402c8583009a165c3308cd88083160c02c85f70a5e3f9c260804102ca058202cc0670a420164040406983de39b2033c0b717a901863ac803f0e6d0136026858302d60b8c049404d818a14b402c80110522006410c8fee8083031424d40398ed600be0608168802f33340f78dd4802b005c00a802e802f00e4017804d0a96008c00b815f032e06441a883530f0e01a402090b500c23e2433d880c80c3064429e84d10222147c4df825e8083057c0cb835100c2064429e80170f76452c2348b630cf63e24009802300ea021201cc15f009a00bc0cb8353007100be026815f00ce00342e5807b0a7a43dc2358add038a064435b802f0cf642d4020407b809a019c006849880cf019c87b85450392377a033c15f00ce0a4456e81c50322065c05d80d30cf642d47c44067a14e0b62030c3130fd5013603d8553012e01ec00b815f00c203b4075806701520c340268f270ba20b24059876a809b03b40758067007e02ac06683ff009a020c3bb40aba06600cc2748411055a1082054c01700f6025c03080eb01da02a40558033016902ae066906b028d02a607680eb00ce057c79385d101c201341638259008d01862a282d9039216447028b7d0306018204bc07b214d024e0e4826c80f7057c03d819706a602ec7f786aa8117091c105816d1a1d01ee0af8f7d00f60c841a981930d55021635b840f174a12fa03dc67b1f1201ec17e80ce80f7057c2028ff10322034c85a4017802e14f4011815f00f614ac25287bb14e642dc33c867b1fc22d847be8f89210e159c00983f70ab214a2020cf89022100e600686a8802f005c00ac15f002a1aaa00bc15f010a40341a9801705b2064426080dc802f40341a98351010a05942798039001a190c045860d0082011c81a856905960f1c7be8016807300e473f8d2d08a605d4116823d1d6e0b0c7c4408b98fa0d143224085a1ee01ee80683510bed01de439825b10d100c61348838805721747e28850802b0d4c0cb400d8062125c00a8505001a125c2a3849713fe0c12006c497060a125c238800d010a125c00681cf092e00ac2f28efb0f621d5c2988471089e118c039901b1726039200ac015092e01dc00684710aaa0244042401580ee125c03d802b001a11c40e0819f077a022c8a6870705c62cb403980150022073c09d83a30bca3bec3d487b11dea1d5c0e584630b26113c15f872d0729022e03b8497001a11c4042c19d039e022c298407b80ee125c006847100f6067404980d7007e021427f808b0669024e1d985090117113c656408580ee125c0ce800d119e151c1df81cf05a2165a03dc0770056125c00684710a5e453438383ab05c60f640398011039e01ec22786710b2d005600a835d0c3101ee24b800d07660f042f28f63213e07a431c805d19c501de24b83048057125c182849708e200340e785e51df61ec43ab866301ea00aa02dcefb060900c624b800d039d00ae86b8530802b))) (q (q (ReplayFast.packedGroup 6 0x233c004800302e2003c48640038042001c33a8002800f00241aa8021186602fc46780c1003e001c53a80a51afe1a446c5400786aa0024060801f1d361a4c3488ecd180e3b6a001c35500de000c36e80bf014a0d5400f8009180e00a2001c0030012233c0134003801203044678c33017e000c0a5800f014a35e2001c35507ce00240608003006a013401583a71e5e0dec17a8381186602fc5e0801f032e05740038529095619a400c40038012000c3468e8e805700ac00480c106aa1a34749402b86aa16ec03740278f0a19dc078857713c1007e0048021093a00243c080608037006c009803a8037006c01e8009003e006c00480110656004c01f80448037009c009800900ae004456c834b00aa006c8958a60804f00f4544401f95be2a244548aab12d5006e56c870112d500660528028802b004c002849c80270024029400b8d02187c01c40098016001400482a08017002c01d8015003e011c31a80d51f22004a00ac0091ece008400589fb083e107481f8201019609ca009c021026e00c2005c00b003e41cc023400b8012008400c802100e90026005802100120684013809b000201dc0198fa30101002600a800b0012102c57a800b00121f4c32c880c8013019c00a803d0012008440e8021074a1294020807d0e6600aa004c02300160054026804109660024042807315ea2e44183400b80da004c31d80b90042004c31d80890c6218dc0058f8f20da006c04a80830322065c41d90b506aa09a441682ba8027016c00f906d002a408c03f400b808212942618015009a002c50c81888017044402781230082129426184f3002a01347c4800b00260574500857b1fc22e9426c4033806600dc02c400b801607bc0218c4a80172c6c1318b0e80130fb4026840d008212942948155081e002c00485ce807300e468e82291a5500e611681ef1d69008601c800505e603b402580210f6e011a025c04120ed00e601c800502c100e6002804b003d00860028039009a0ad2006c00d045a01a2006ccf9045233f2002c00d00e201e4002802100c60042038c079000a0034088400580e2001203cc0791efa00342db8565010e102c08840879efa008403981110bea103c07c915d02cd02060268041094a117a03cc00d0ea101c6038800d801a172a038c06d00f201c483980790042004402e8cd680f30b9c2b3898d0aca40cc7c890771f120fb40268067094a02340d083770712099c89d4075812a107a00ec01d1cce010c67e406d80da07bc0218dec80e307bc074406583060944432405b809a022c01c4055876a2e12027c4a5010100b626f82da80430444010802582ce065c2fa860b0aca083c03c81a4804301c40888f91008e003401281d70082013c0178055005a00840a7812f137e048420480330ba6137452e86e70bda03943c580ef094a17541b880df05120c8c0588a9a805b075c020802d1f22176413482e7010e16545d2805b032212ec25f81e306ee127a02dc5d904d206340ad8e2d06b10156023804f005e044401281d7008200b41a9805b07ba02c424f83890482078c25f84a50322084c0a785df04762b3a027c025009e04440eb80750a2e0104023800d029e04bc0908033115e03bc481404f822200940eb80750a2e3e44023800d0bb209a42f880e305ce00cc04385951e8201940278f6d031a0154815813c804b011c00685f3004a04ba038c11100e201dc08e82e305aa0272027c5d100c900060278000811b0564000405f80be0002045c0d9000102261488000810b452c0004083838a0002032c0650001020649f800080ff064c000407b882e000203bcba9000101d64d8800080e727c40004045808a0002038d113000101ae84b800080cf43dc00040619fc6000202dc12d000101663b8800080af3fc4000404d8a7a0002020c52b000100fe29f8000807b1a94000403b8aa6000201cc54d000100d62a58000805f152400040278a5a000200fc08b02ad00760f7826319ed006e2d58f7d05fa0a2a003cf8f2031000e05e80768003001c00d8001006a01042a2801d033a0e8485f80030906042433140038006165a00ec0030b2e000401a830d020a168c174400588ea3e22001c035000600e44678003000a3d4401a86a70099001601a80050d4e0f82002c003006a03040028001006a0c3402085450d4e028c6d5400380360eb401a80410a8a000c05780708007007400d80410a8a08f401a8003078e0b0c5e5803c8037006c0208545000e035c0178035061a007c02085450002028c0ce817f165a1cec0e386f90f56066a00fc035000e1b4400d401d878600d42b84007800e141200dc547006a0c340e78299006a0c3401d801b0d4e39fa003c3cd000205ec01f4001800e00d402085450002126400f4001806a17cc1808001083200d40ba8001800e004401a800102360ae42b54001806a001c00880010be60c0417185f70eb63b62003c011006a001c882819d003a1d4c00380410a8a000401380d70786015c27f85090b660e940fd8661077a0afc19687a921a61ca477a8101046e3dd40c8813922322c2a02bc007004e0f0c020854501ae0674000803b006a0c3402b81031e221ec43cc82ab0b7e43943118e7908e217e40ec871101d62cc414085fe80af00d412b830c804f151c01a830d053e00ec5c64007804e001c00a8056800f0d4400a800680af) (ReplayFast.packedGroup 3 0x4340800702223d9c0b080050012030400b801d001e05c469782171cb1005e00480c101e2052c01382b71cf5000600080078012172a000c009002e0064002887300020d5400386fb06a616fc00f84a500be21d200fc5f7109238f473e82231a51006600b800106aa001c37d8353009a011403d85f700be00844248210802f00041a9800f002d001e000835301320442000c0090042000400f80188003001c0cb819901e60084011804d0bee0094035800102323e8c0da80fb05b500962fb80f3026a00dc0168110803312740854007832e05740af8199004a044426f82db024613cc1048bfe80072f940108c33017e)) (q (ReplayFast.packedGroup 2 0x600880070002001400186fb1f610006000800a80070d540014001800e00041a9819707ce0034017804708463d9c028400d800a0d4c0cc85e7119e00dc0cb80f3026a0084004849d0089002e003800100423d9c06d800d001e002a002c007022200047b3800506a640442118050800b001c088800105f6) (ReplayFast.packedGroup 0 0x1500060124000400380c2008400d801300120044032805d19a9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24035 : (runProg 6 (evenMask 217) (s24035,get4 s24035 0) p24035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h46 h60 h62 h63 h64 h68 h80 h88 h100 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s24035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4659,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z981,(R Z5560 u103 103),Z981,Z981⟩,⟨Z1734,Z6436,Z1734,Z1734⟩,⟨Z2817,(R (R Z7465 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z270,Z4961,Z270,Z270⟩,⟨Z1186,(R Z5725 u103 103),Z1186,Z1186⟩,⟨Z2039,Z6620,Z2039,Z2039⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7681 u64 64) u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z459,(R Z5167 u103 103),Z459,Z459⟩,⟨Z1374,(R Z5976 u68 68),Z1374,Z1374⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R Z6825 u68 68) u88 88),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3467⟩,⟨⟨Z573,Z5432,Z573,Z573⟩,⟨(R u93 Z1492 93),Z6198,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2528 49),Z7125,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4770,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1000 20),(R Z5600 u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6476 u88 88),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2861 u64 64),(R Z7501 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z308,(R Z5017 u100 100),Z308,Z308⟩,⟨Z1209,(R (R Z5757 u100 100) u102 102),Z1209,Z1209⟩,⟨Z2083,Z6701,Z2083,Z2083⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7739,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z500,Z5215,Z500,Z500⟩,⟨Z1410,(R Z6012 u68 68),Z1410,Z1410⟩,⟨(R u109 Z2323 109),(R Z6857 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3566⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5458,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z6280,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2587 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4821,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z5633,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1833 44),Z6520,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2890 u88 88),Z7558,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z351 u103 103),(R Z5065 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1278,(R (R Z5792 u102 102) u103 103),Z1278,Z1278⟩,⟨Z2182,(R (R (R Z6749 u16 16) u68 68) u80 80),Z2182,Z2182⟩,⟨Z3333,Z7804,Z3333,Z3333⟩⟩,⟨⟨Z524,Z5253,Z524,Z524⟩,⟨(R u20 Z1427 20),Z6058,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2421 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3635⟩,⟨⟨Z724,(R Z5483 u103 103),Z724,Z724⟩,⟨(R u93 Z1580 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u60 (R u20 Z2648 20) 60),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z4035⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4867 u63 63) u100 100) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1139,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1139,Z1139⟩,⟨(R Z1946 u46 46),Z6572,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7642 u64 64) u88 88),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R Z379 u16 16),Z5127,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1341,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1341,Z1341⟩,⟨(R Z2236 u108 108),(R Z6795 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3393⟩,⟨⟨Z550,(R Z5279 u102 102),Z550,Z550⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6124 u88 88),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u49 Z2498 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5531 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1654 u88 88),Z6394,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u62 Z2749 62),(R (R Z7438 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4707 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z986 u84 84),Z5566,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1758,(R Z6448 u64 64),Z1758,Z1758⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7476 u16 16) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z281,(R (R Z4978 u63 63) u127 127),Z281,Z281⟩,⟨(R Z1196 u88 88),(R (R (R Z5731 u63 63) u103 103) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2043,Z6654,Z2043,Z2043⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z7696 u64 64),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z475,(R (R Z5177 u63 63) u127 127),Z475,Z475⟩,⟨Z1389,(R (R Z5984 u68 68) u88 88),Z1389,Z1389⟩,⟨(R u45 Z2303 45),(R Z6833 u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3531⟩,⟨⟨(R u44 Z581 44),Z5437,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1496 93),Z6210,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2550 113),Z7139,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4777,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1004 20),(R (R Z5608 u100 100) u102 102),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1821,(R Z6488 u88 88),Z1821,Z1821⟩,⟨Z2867,(R Z7508 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z320,(R (R (R Z5035 u63 63) u103 103) u127 127),Z320,Z320⟩,⟨(R u20 Z1213 20),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z2116 109),(R Z6721 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7747 u64 64),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z504,Z5224,Z504,Z504⟩,⟨Z1414,(R Z6024 u68 68),Z1414,Z1414⟩,⟨(R u109 Z2328 109),(R Z6871 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3589⟩,⟨⟨Z671,(R (R Z5464 u100 100) u102 102),Z671,Z671⟩,⟨(R u93 Z1528 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2603 113),(R Z7340 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4831,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z5643,Z1095,Z1095⟩,⟨Z1837,Z6540,Z1837,Z1837⟩,⟨(R u49 Z2895 49),(R Z7575 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z356,(R (R Z5072 u63 63) u127 127),Z356,Z356⟩,⟨(R u93 Z1292 93),(R (R (R Z5801 u63 63) u102 102) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2186 u108 108),(R (R (R Z6779 u16 16) u68 68) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3351,Z7834,Z3351,Z3351⟩⟩,⟨⟨Z531,(R Z5260 u103 103),Z531,Z531⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6078,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2469,(R (R Z6944 u16 16) u80 80),Z2469,Z2469⟩,Z3644⟩,⟨⟨(R Z748 u16 16),(R (R Z5493 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z7420 u16 16) u80 80),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,Z4167⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4882 u63 63) u103 103) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1144 u88 88),(R (R Z5697 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1984,Z6584,Z1984,Z1984⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7651 u64 64) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5143,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1347,(R (R Z5849 u63 63) u127 127),Z1347,Z1347⟩,⟨(R Z2240 u108 108),(R (R Z6806 u68 68) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3422⟩,⟨⟨Z556,(R Z5287 u103 103),Z556,Z556⟩,⟨(R u29 Z1474 29),Z6138,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2508 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3733⟩,⟨⟨(R u20 Z894 20),Z5536,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6406,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2764,(R (R Z7444 u16 16) u80 80),Z2764,Z2764⟩,(R (R Z4553 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4750 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z992 20),(R (R Z5576 u63 63) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1762 u100 100),(R Z6456 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2841,(R (R Z7481 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z290,(R (R Z4990 u63 63) u127 127),Z290,Z290⟩,⟨Z1200,(R (R Z5737 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2049,Z6664,Z2049,Z2049⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7718,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z488,Z5183,Z488,Z488⟩,⟨Z1394,(R Z5992 u68 68),Z1394,Z1394⟩,⟨(R u109 Z2315 109),(R Z6840 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3542⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z5443,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1500,Z6238,Z1500,Z1500⟩,⟨(R u113 Z2554 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4804 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1008 20),(R Z5618 u102 102),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1825,Z6494,Z1825,Z1825⟩,⟨Z2872,Z7519,Z2872,Z2872⟩⟩,⟨⟨Z331,(R (R Z5041 u63 63) u127 127),Z331,Z331⟩,⟨Z1217,(R Z5774 u100 100),Z1217,Z1217⟩,⟨Z2136,(R Z6734 u68 68),Z2136,Z2136⟩,⟨Z3317,Z7772,Z3317,Z3317⟩⟩,⟨⟨Z508,(R Z5237 u100 100),Z508,Z508⟩,⟨Z1419,Z6034,Z1419,Z1419⟩,⟨(R u45 Z2383 45),(R (R Z6880 u64 64) u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3614⟩,⟨⟨(R Z696 u46 46),(R Z5469 u100 100),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u93 Z1534 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2613 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4848 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,Z5656,Z1111,Z1111⟩,⟨Z1894,Z6552,Z1894,Z1894⟩,⟨(R u113 Z2928 113),Z7585,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z363,(R (R Z5101 u63 63) u127 127),Z363,Z363⟩,⟨Z1315,(R Z5807 u102 102),Z1315,Z1315⟩,⟨(R u44 Z2197 44),(R (R (R Z6783 u16 16) u68 68) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3372,Z7840,Z3372,Z3372⟩⟩,⟨⟨Z541,Z5264,Z541,Z541⟩,⟨Z1442,Z6088,Z1442,Z1442⟩,⟨(R Z2485 u80 80),Z6986,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3665⟩,⟨⟨(R Z773 u80 80),Z5499,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1628 u64 64),Z6358,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2708 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨Z244,(R (R Z4897 u63 63) u127 127),Z244,Z244⟩,⟨Z1149,(R Z5710 u100 100),Z1149,Z1149⟩,⟨Z2030,Z6596,Z2030,Z2030⟩,⟨(R Z2997 u126 126),(R Z7656 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5151 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1353,(R (R Z5865 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u44 Z2246 44),(R Z6812 u68 68),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3455⟩,⟨⟨Z560,(R (R Z5302 u63 63) u127 127),Z560,Z560⟩,⟨(R u93 Z1484 93),Z6156,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2512 113),(R Z7095 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3741⟩,⟨⟨(R Z931 u84 84),(R (R Z5542 u100 100) u102 102),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6416,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2783 u102 102),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩,(R (R (R Z4587 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z996 20),Z5587,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1788,(R Z6464 u88 88),Z1788,Z1788⟩,⟨Z2850,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R Z297 u102 102),Z5005,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1205,(R (R Z5746 u63 63) u127 127),Z1205,Z1205⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),Z6676,(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7727,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z496,Z5209,Z496,Z496⟩,⟨Z1406,(R Z6000 u68 68),Z1406,Z1406⟩,⟨(R u109 Z2319 109),(R Z6850 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3559⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R Z5454 u100 100),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6258,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2558 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4812 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1829 44),Z6504,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2880,Z7536,Z2880,Z2880⟩⟩,⟨⟨Z343,(R (R Z5050 u63 63) u127 127),Z343,Z343⟩,⟨Z1221,(R (R (R Z5782 u63 63) u100 100) u127 127),Z1221,Z1221⟩,⟨Z2156,(R Z6738 u68 68),Z2156,Z2156⟩,⟨Z3321,(R Z7793 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z512,Z5242,Z512,Z512⟩,⟨(R u60 Z1423 60),Z6046,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2395 45),Z6891,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3619⟩,⟨⟨(R Z719 u80 80),(R Z5475 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2617 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3946⟩⟩,⟨⟨⟨Z159,Z4852,Z159,Z159⟩,⟨Z1119,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1119,Z1119⟩,⟨Z1937,Z6564,Z1937,Z1937⟩,⟨Z2942,Z7628,Z2942,Z2942⟩⟩,⟨⟨Z372,Z5121,Z372,Z372⟩,⟨Z1330,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1330,Z1330⟩,⟨Z2229,(R (R (R Z6790 u16 16) u68 68) u80 80),Z2229,Z2229⟩,⟨Z3382,(R Z7847 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z545,(R Z5271 u100 100),Z545,Z545⟩,⟨(R (R Z1461 u84 84) u124 124),Z6114,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u49 Z2491 49),Z7004,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3677⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5516,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6368,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2734,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2734,Z2734⟩,(R Z4333 u102 102)⟩⟩,⟨⟨⟨Z262,(R (R Z4920 u63 63) u127 127),Z262,Z262⟩,⟨Z1164,(R (R Z5717 u102 102) u103 103),Z1164,Z1164⟩,⟨Z2034,Z6610,Z2034,Z2034⟩,⟨Z3041,(R Z7673 u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u65 Z446 65),(R Z5160 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R Z5960 u68 68),Z1357,Z1357⟩,⟨(R u44 Z2251 44),(R (R Z6820 u68 68) u88 88),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3462⟩,⟨⟨Z564,Z5425,Z564,Z564⟩,⟨(R u93 Z1488 93),(R Z6186 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2521 113),(R Z7114 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3761⟩,⟨⟨(R u20 Z941 20),(R Z5554 u102 102),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6428,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2787,(R (R Z7459 u16 16) u80 80),Z2787,Z2787⟩,(R Z4627 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4671 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z983 u84 84),(R Z5561 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1735,Z6438,Z1735,Z1735⟩,⟨Z2820,(R (R Z7466 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z273,Z4962,Z273,Z273⟩,⟨Z1187,(R Z5726 u103 103),Z1187,Z1187⟩,⟨Z2040,Z6622,Z2040,Z2040⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7684 u64 64) u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z466,(R Z5168 u103 103),Z466,Z466⟩,⟨Z1382,(R Z5978 u68 68),Z1382,Z1382⟩,⟨(R u60 (R u44 Z2259 44) 60),(R (R Z6826 u68 68) u88 88),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3498⟩,⟨⟨(R u44 Z574 44),(R Z5433 u100 100),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1493 93),Z6200,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2530 49),Z7126,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1001 20),Z5601,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1817 u103 103),(R Z6478 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2862 u64 64),(R Z7503 u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z309,(R (R (R Z5020 u63 63) u100 100) u127 127),Z309,Z309⟩,⟨Z1210,(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),Z1210,Z1210⟩,⟨(R u45 Z2084 45),Z6704,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7740 u64 64),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z501,Z5216,Z501,Z501⟩,⟨Z1411,(R Z6014 u68 68),Z1411,Z1411⟩,⟨(R u109 Z2324 109),(R Z6859 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3569⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5459,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6294 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2589 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4822,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z6534,Z1834,Z1834⟩,⟨(R Z2891 u88 88),(R Z7565 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z352 u103 103),Z5066,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1281 93),(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),(R Z6758 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3335,(R Z7807 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z525,(R (R Z5257 u63 63) u127 127),Z525,Z525⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6062,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6938 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3639⟩,⟨⟨(R Z745 u16 16),(R Z5484 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z7412 u16 16) u80 80),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,(R (R Z4047 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4871 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1140,Z5688,Z1140,Z1140⟩,⟨(R Z1948 u46 46),Z6578,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u60 Z2962 60),(R Z7643 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z383,(R (R Z5137 u63 63) u127 127),Z383,Z383⟩,⟨Z1343,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1343,Z1343⟩,⟨(R Z2237 u108 108),(R Z6801 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3395⟩,⟨⟨Z551,(R Z5280 u102 102),Z551,Z551⟩,⟨(R u29 Z1468 29),Z6126,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2505 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3689⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5533 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),(R Z6398 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2750,(R (R Z7441 u16 16) u80 80),Z2750,Z2750⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4719 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z988,Z5567,Z988,Z988⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6450 u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7477 u16 16) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z284,Z4980,Z284,Z284⟩,⟨(R Z1197 u88 88),Z5732,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2045,Z6656,Z2045,Z2045⟩,⟨(R u60 Z3061 60),Z7699,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z478,Z5178,Z478,Z478⟩,⟨Z1390,(R Z5986 u68 68),Z1390,Z1390⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6834 u68 68),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3533⟩,⟨⟨(R u44 Z585 44),Z5438,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1497 93),Z6212,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2551 113),Z7167,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4783 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1005 20),(R Z5610 u100 100),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1822,(R (R Z6489 u64 64) u88 88),Z1822,Z1822⟩,⟨Z2868,(R (R Z7511 u64 64) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z323,Z5036,Z323,Z323⟩,⟨(R u20 Z1214 20),(R Z5769 u100 100),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2121 109),(R Z6722 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7758 u64 64),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z505,Z5229,Z505,Z505⟩,⟨Z1416,(R (R Z6026 u64 64) u68 68),Z1416,Z1416⟩,⟨(R u109 Z2356 109),(R Z6872 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3591⟩,⟨⟨Z688,(R (R Z5465 u100 100) u103 103),Z688,Z688⟩,⟨(R u93 Z1529 93),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2604 113),(R Z7394 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4833,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,(R (R Z5646 u63 63) u127 127),Z1096,Z1096⟩,⟨(R u44 Z1838 44),Z6546,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2913 49),(R (R Z7577 u64 64) u88 88),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z357,(R Z5093 u102 102),Z357,Z357⟩,⟨(R u93 Z1293 93),(R Z5802 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,(R (R (R Z6780 u16 16) u68 68) u80 80),Z2187,Z2187⟩,⟨Z3352,(R Z7836 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z533,Z5261,Z533,Z533⟩,⟨(R u60 Z1432 60),Z6080,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2475,Z6950,Z2475,Z2475⟩,Z3645⟩,⟨⟨Z750,Z5494,Z750,Z750⟩,⟨(R u93 Z1593 93),Z6350,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R Z7421 u16 16) u80 80),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩,Z4175⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4884,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1145 u88 88),(R (R Z5701 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1996,Z6588,Z1996,Z1996⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7652 u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R (R Z5147 u63 63) u127 127),(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z1348,Z5853,Z1348,Z1348⟩,⟨Z2241,(R Z6807 u68 68),Z2241,Z2241⟩,Z3451⟩,⟨⟨Z557,(R (R (R Z5291 u63 63) u103 103) u127 127),Z557,Z557⟩,⟨(R u29 Z1477 29),Z6146,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3735⟩,⟨⟨Z926,Z5537,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6410,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2773,(R (R Z7445 u16 16) u80 80),Z2773,Z2773⟩,(R (R Z4556 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4751,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z993 20),Z5577,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1765,(R Z6458 u88 88),Z1765,Z1765⟩,⟨Z2843,(R (R Z7484 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z294,Z4991,Z294,Z294⟩,⟨(R u20 Z1202 20),Z5738,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2050,Z6666,Z2050,Z2050⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7719,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z489,(R (R Z5186 u63 63) u127 127),Z489,Z489⟩,⟨Z1395,(R Z5994 u68 68),Z1395,Z1395⟩,⟨(R u109 Z2316 109),(R Z6842 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3547⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5444 u100 100),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),(R Z6246 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2555 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4805 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1009 20),(R Z5619 u102 102),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u44 Z1826 44),Z6498,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2874,(R Z7521 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z332,Z5043,Z332,Z332⟩,⟨(R u20 Z1218 20),(R Z5775 u100 100),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2145,(R Z6735 u68 68),Z2145,Z2145⟩,⟨Z3318,Z7782,Z3318,Z3318⟩⟩,⟨⟨Z509,(R Z5238 u102 102),Z509,Z509⟩,⟨(R u60 Z1420 60),Z6038,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2384 45),(R (R Z6882 u64 64) u68 68),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3615⟩,⟨⟨Z714,(R (R (R Z5472 u63 63) u100 100) u127 127),Z714,Z714⟩,⟨Z1553,(R (R Z6312 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u113 Z2614 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4849 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,Z5658,Z1114,Z1114⟩,⟨(R u109 Z1917 109),Z6554,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2933 113),(R Z7587 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z365,Z5103,Z365,Z365⟩,⟨Z1317,(R (R (R Z5810 u63 63) u102 102) u127 127),Z1317,Z1317⟩,⟨(R u44 Z2198 44),(R (R (R Z6784 u16 16) u68 68) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3373,(R Z7841 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z542,(R (R Z5267 u63 63) u127 127),Z542,Z542⟩,⟨Z1445,(R Z6098 u64 64),Z1445,Z1445⟩,⟨(R (R Z2486 u80 80) u108 108),Z6987,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3671⟩,⟨⟨(R Z774 u80 80),(R (R Z5502 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6360,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2713 113),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4314⟩⟩,⟨⟨⟨Z247,(R (R Z4900 u63 63) u127 127),Z247,Z247⟩,⟨Z1154,(R Z5711 u100 100),Z1154,Z1154⟩,⟨Z2031,(R Z6600 u64 64),Z2031,Z2031⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7659 u64 64) u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5153 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,(R Z5954 u68 68),Z1354,Z1354⟩,⟨(R u44 Z2247 44),(R Z6815 u68 68),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3456⟩,⟨⟨Z561,(R (R Z5306 u63 63) u127 127),Z561,Z561⟩,⟨(R u93 Z1485 93),(R Z6168 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2513 113),Z7101,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3756⟩,⟨⟨(R Z932 u84 84),(R (R Z5543 u100 100) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6418,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z7453 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,(R (R (R Z4588 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z997 20),Z5592,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1789,(R Z6470 u88 88),Z1789,Z1789⟩,⟨Z2852,Z7490,Z2852,Z2852⟩⟩,⟨⟨(R Z298 u102 102),Z5007,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u20 Z1206 20),(R (R Z5749 u63 63) u127 127),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z6688 u64 64),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7728,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z497,Z5211,Z497,Z497⟩,⟨Z1407,(R Z6006 u68 68),Z1407,Z1407⟩,⟨(R u109 Z2320 109),(R Z6851 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3560⟩,⟨⟨Z618,(R Z5455 u102 102),Z618,Z618⟩,⟨(R u29 Z1505 29),Z6262,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2575,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2575,Z2575⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4815,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1065,(R Z5626 u103 103),Z1065,Z1065⟩,⟨Z1830,Z6510,Z1830,Z1830⟩,⟨Z2883,Z7552,Z2883,Z2883⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z5053 u63 63) u127 127),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1225,(R (R (R Z5785 u63 63) u100 100) u127 127),Z1225,Z1225⟩,⟨Z2171,(R Z6739 u68 68),Z2171,Z2171⟩,⟨Z3323,Z7794,Z3323,Z3323⟩⟩,⟨⟨Z518,(R (R Z5246 u63 63) u127 127),Z518,Z518⟩,⟨(R u20 Z1424 20),Z6050,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2397 45),Z6892,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3620⟩,⟨⟨(R Z720 u80 80),(R Z5476 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2628,(R (R Z7408 u16 16) u80 80),Z2628,Z2628⟩,Z3975⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4855,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1120,(R (R (R Z5679 u63 63) u102 102) u127 127),Z1120,Z1120⟩,⟨Z1940,(R Z6566 u64 64),Z1940,Z1940⟩,⟨Z2946,(R Z7635 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z374 u16 16),Z5122,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1333,(R Z5823 u103 103),Z1333,Z1333⟩,⟨Z2231,(R (R (R Z6791 u16 16) u68 68) u80 80),Z2231,Z2231⟩,⟨Z3384,Z7849,Z3384,Z3384⟩⟩,⟨⟨Z546,(R (R (R Z5276 u63 63) u100 100) u127 127),Z546,Z546⟩,⟨(R Z1462 u124 124),Z6118,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2492 49),Z7011,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3679⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5520 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1639,Z6378,Z1639,Z1639⟩,⟨(R u62 Z2736 62),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u62 Z2736 62),(R u62 Z2736 62)⟩,(R Z4334 u102 102)⟩⟩,⟨⟨⟨Z263,Z4932,Z263,Z263⟩,⟨Z1167,(R Z5719 u102 102),Z1167,Z1167⟩,⟨Z2035,Z6612,Z2035,Z2035⟩,⟨Z3045,(R Z7674 u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5164 u63 63) u102 102) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,(R (R (R Z5970 u16 16) u68 68) u80 80),Z1358,Z1358⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R Z6821 u68 68) u88 88),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3463⟩,⟨⟨Z565,Z5426,Z565,Z565⟩,⟨(R u93 Z1489 93),(R Z6188 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2522,Z7119,Z2522,Z2522⟩,Z3762⟩,⟨⟨Z962,(R Z5555 u102 102),Z962,Z962⟩,⟨Z1712,Z6430,Z1712,Z1712⟩,⟨Z2797,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2797,Z2797⟩,(R Z4636 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4691 u63 63) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z984 u84 84),(R Z5562 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1736,Z6440,Z1736,Z1736⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z275,(R (R Z4965 u63 63) u127 127),Z275,Z275⟩,⟨Z1193,(R Z5727 u103 103),Z1193,Z1193⟩,⟨Z2041,Z6624,Z2041,Z2041⟩,⟨(R u60 Z3054 60),(R (R Z7686 u64 64) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z471,(R (R (R Z5171 u63 63) u103 103) u127 127),Z471,Z471⟩,⟨Z1383,(R Z5980 u68 68),Z1383,Z1383⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3512⟩,⟨⟨Z579,(R Z5434 u102 102),Z579,Z579⟩,⟨(R u93 Z1494 93),Z6202,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2532 49),Z7128,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4774 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1002 20),Z5603,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1819,(R Z6480 u88 88),Z1819,Z1819⟩,⟨(R Z2864 u64 64),(R Z7506 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z310,(R Z5025 u102 102),Z310,Z310⟩,⟨Z1211,(R (R Z5762 u100 100) u103 103),Z1211,Z1211⟩,⟨(R u109 Z2110 109),(R Z6713 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3310,Z7742,Z3310,Z3310⟩⟩,⟨⟨Z502,Z5217,Z502,Z502⟩,⟨Z1412,(R Z6016 u68 68),Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R (R Z6862 u64 64) u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3572⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5460,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6296 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2591 49),Z7315,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4825 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),Z5638,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1835 44),Z6536,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2892 u88 88),(R Z7567 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z353,Z5067,Z353,Z353⟩,⟨(R u93 Z1286 93),(R Z5796 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u108 108),(R (R (R Z6764 u16 16) u68 68) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3337,(R Z7811 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z529,(R Z5258 u100 100),Z529,Z529⟩,⟨(R u60 Z1429 60),Z6066,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2435,(R (R Z6941 u16 16) u80 80),Z2435,Z2435⟩,Z3641⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5487 u63 63) u103 103) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7417 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,(R Z4083 u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4875 u63 63) u102 102) u127 127),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1142 u88 88),(R (R Z5692 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1950 u46 46),Z6580,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2965 62),(R Z7644 u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z5141,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1344,(R (R Z5842 u63 63) u127 127),Z1344,Z1344⟩,⟨(R Z2238 u108 108),(R Z6803 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3417⟩,⟨⟨Z554,(R (R (R Z5284 u63 63) u102 102) u127 127),Z554,Z554⟩,⟨(R u29 Z1470 29),Z6130,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3690⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5534 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6402 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u62 Z2754 62),(R (R Z7442 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z990 20),(R (R Z5571 u63 63) u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6452 u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z285,Z4986,Z285,Z285⟩,⟨(R Z1198 u88 88),Z5733,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2046,Z6658,Z2046,Z2046⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z7704 u64 64),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z483,Z5179,Z483,Z483⟩,⟨Z1391,(R Z5988 u68 68),Z1391,Z1391⟩,⟨(R u109 Z2313 109),(R (R Z6838 u64 64) u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3534⟩,⟨⟨Z594,Z5439,Z594,Z594⟩,⟨(R u93 Z1498 93),Z6218,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2552 113),Z7170,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1006 20),(R Z5613 u100 100),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u44 Z1823 44),(R (R Z6490 u64 64) u88 88),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2869,Z7516,Z2869,Z2869⟩⟩,⟨⟨Z328,Z5037,Z328,Z328⟩,⟨Z1215,(R Z5770 u100 100),Z1215,Z1215⟩,⟨(R u109 Z2122 109),(R Z6726 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7762 u64 64),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z506,Z5230,Z506,Z506⟩,⟨(R u60 Z1417 60),(R (R Z6028 u64 64) u68 68),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2359 109),(R (R Z6873 u64 64) u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3595⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5466 u100 100),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1531 93),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2605 113),Z7395,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4837 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,(R (R Z5649 u63 63) u127 127),Z1107,Z1107⟩,⟨Z1871,Z6548,Z1871,Z1871⟩,⟨(R u113 Z2921 113),Z7580,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z359,Z5096,Z359,Z359⟩,⟨Z1304,(R Z5803 u102 102),Z1304,Z1304⟩,⟨(R Z2188 u108 108),(R (R (R (R Z6781 u16 16) u68 68) u80 80) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3353,Z7838,Z3353,Z3353⟩⟩,⟨⟨Z536,Z5262,Z536,Z536⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6082,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6973 u88 88),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3649⟩,⟨⟨(R Z771 u80 80),Z5495,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,(R Z6354 u88 88),Z1606,Z1606⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩,(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4888 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1147 u88 88),(R (R Z5704 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1999,Z6590,Z1999,Z1999⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7654 u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R (R Z5148 u100 100) u102 102),(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1349,(R (R Z5856 u63 63) u127 127),Z1349,Z1349⟩,⟨(R u44 Z2243 44),(R Z6808 u68 68),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3452⟩,⟨⟨Z558,(R (R Z5297 u63 63) u127 127),Z558,Z558⟩,⟨(R u29 Z1480 29),Z6148,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3738⟩,⟨⟨Z927,Z5538,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6412,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7447 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,(R (R Z4559 u100 100) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4758 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z994 20),(R (R Z5580 u63 63) u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1770,(R Z6460 u88 88),Z1770,Z1770⟩,⟨Z2844,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z295 u102 102),Z4997,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1203,(R (R Z5742 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2053,Z6668,Z2053,Z2053⟩,⟨(R (R u60 Z3074 60) u64 64),Z7720,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z491,(R (R Z5189 u63 63) u127 127),Z491,Z491⟩,⟨Z1396,(R Z5996 u68 68),Z1396,Z1396⟩,⟨(R u109 Z2317 109),(R (R Z6847 u64 64) u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3551⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z5449,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u29 Z1502 29),Z6250,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2556 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4806,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1013 20),(R Z5620 u102 102),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u44 Z1827 44),Z6500,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2877,Z7533,Z2877,Z2877⟩⟩,⟨⟨Z334,(R (R Z5046 u63 63) u127 127),Z334,Z334⟩,⟨(R u20 Z1219 20),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u44 Z2150 44),(R (R Z6736 u68 68) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3319,Z7785,Z3319,Z3319⟩⟩,⟨⟨Z510,(R Z5239 u103 103),Z510,Z510⟩,⟨(R u20 Z1421 20),(R (R Z6042 u16 16) u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2386 45),(R (R Z6883 u64 64) u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3617⟩,⟨⟨Z715,(R (R Z5473 u102 102) u103 103),Z715,Z715⟩,⟨(R u29 Z1554 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2615 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3879⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4850 u102 102),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1116,(R (R Z5662 u63 63) u127 127),Z1116,Z1116⟩,⟨(R (R Z1920 u102 102) u103 103),Z6556,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2934 113),Z7620,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z366,(R (R Z5114 u63 63) u127 127),Z366,Z366⟩,⟨Z1323,(R (R (R Z5813 u63 63) u102 102) u127 127),Z1323,Z1323⟩,⟨(R u44 Z2199 44),(R (R (R Z6785 u16 16) u68 68) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3375,(R Z7842 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z543,(R (R Z5268 u100 100) u102 102),Z543,Z543⟩,⟨Z1451,(R Z6100 u64 64),Z1451,Z1451⟩,⟨(R (R Z2487 u80 80) u108 108),Z6992,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3672⟩,⟨⟨Z776,(R (R Z5505 u63 63) u127 127),Z776,Z776⟩,⟨(R (R Z1630 u16 16) u64 64),Z6362,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2714 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4316⟩⟩,⟨⟨⟨Z255,Z4916,Z255,Z255⟩,⟨Z1155,(R Z5712 u100 100),Z1155,Z1155⟩,⟨Z2032,Z6606,Z2032,Z2032⟩,⟨Z2999,(R Z7662 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,(R Z5956 u68 68),Z1355,Z1355⟩,⟨(R u60 (R u44 Z2248 44) 60),(R (R Z6817 u64 64) u68 68),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3458⟩,⟨⟨Z562,(R (R Z5309 u63 63) u127 127),Z562,Z562⟩,⟨(R u93 Z1486 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2514 113),(R Z7106 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3758⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5550 u63 63) u100 100) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6420,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7455 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,(R Z4600 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4767 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z998 20),Z5593,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6472 u88 88),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2853,Z7495,Z2853,Z2853⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z5011 u63 63) u127 127),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u20 Z1207 20),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),Z6690,(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7730,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z498,(R Z5213 u102 102),Z498,Z498⟩,⟨Z1408,(R Z6008 u68 68),Z1408,Z1408⟩,⟨(R u109 Z2321 109),(R Z6854 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3563⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5456 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z6270,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2578 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4816 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R Z5627 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z6512,Z1831,Z1831⟩,⟨(R Z2888 u88 88),Z7554,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z349 u103 103),Z5060,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1254,(R (R Z5790 u102 102) u103 103),Z1254,Z1254⟩,⟨Z2172,(R Z6742 u68 68),Z2172,Z2172⟩,⟨Z3325,(R Z7795 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z519,Z5247,Z519,Z519⟩,⟨Z1425,(R Z6054 u88 88),Z1425,Z1425⟩,⟨(R u109 Z2409 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3632⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5480 u63 63) u102 102) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u60 Z2645 60),(R (R Z7409 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩,(R Z4011 u100 100)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4858 u63 63) u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1127,(R Z5681 u103 103),Z1127,Z1127⟩,⟨Z1943,(R Z6568 u64 64),Z1943,Z1943⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7638 u88 88),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R Z375 u16 16),Z5123,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1335,(R Z5824 u103 103),Z1335,Z1335⟩,⟨Z2232,(R (R (R (R Z6792 u16 16) u64 64) u68 68) u80 80),Z2232,Z2232⟩,⟨Z3385,(R Z7852 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z547,(R (R Z5277 u102 102) u103 103),Z547,Z547⟩,⟨(R (R Z1463 u84 84) u124 124),Z6120,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u49 Z2494 49),Z7022,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5526,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1645,Z6382,Z1645,Z1645⟩,⟨(R u62 Z2742 62),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩,(R Z4336 u102 102)⟩⟩,⟨⟨⟨Z265,(R (R Z4936 u63 63) u127 127),Z265,Z265⟩,⟨Z1169,(R Z5720 u102 102),Z1169,Z1169⟩,⟨Z2036,Z6614,Z2036,Z2036⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7675 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5165 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1359,(R (R (R Z5972 u16 16) u68 68) u80 80),Z1359,Z1359⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z6823 u68 68) u88 88),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3464⟩,⟨⟨Z567,Z5427,Z567,Z567⟩,⟨(R u93 Z1490 93),Z6190,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2523 49),Z7122,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3763⟩,⟨⟨Z979,(R (R (R Z5558 u63 63) u102 102) u127 127),Z979,Z979⟩,⟨Z1723,Z6432,Z1723,Z1723⟩,⟨Z2803,(R (R Z7462 u16 16) u80 80),Z2803,Z2803⟩,(R (R (R Z4647 u63 63) u103 103) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4705 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z985 u84 84),(R (R (R Z5565 u63 63) u103 103) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1737,(R Z6446 u64 64),Z1737,Z1737⟩,⟨(R Z2836 u103 103),(R (R Z7475 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z276,Z4974,Z276,Z276⟩,⟨(R Z1195 u88 88),(R Z5728 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2042,(R Z6628 u64 64),Z2042,Z2042⟩,⟨(R u60 (R u44 Z3055 44) 60),(R (R Z7687 u64 64) u88 88),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z472,Z5174,Z472,Z472⟩,⟨Z1388,(R (R Z5982 u68 68) u88 88),Z1388,Z1388⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z6831 u68 68),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3524⟩,⟨⟨(R u44 Z580 44),Z5436,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1495 93),Z6204,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2549 113),Z7131,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4775 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1003 20),(R (R Z5607 u63 63) u127 127),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u44 Z1820 44),(R Z6484 u88 88),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2866 u64 64),(R Z7507 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z315,(R (R (R Z5028 u63 63) u102 102) u127 127),Z315,Z315⟩,⟨(R u20 Z1212 20),(R (R Z5764 u100 100) u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2115 109),(R (R (R Z6716 u16 16) u68 68) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z7744,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z503,(R (R Z5221 u63 63) u127 127),Z503,Z503⟩,⟨Z1413,(R Z6020 u68 68),Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R Z6869 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3575⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5463 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2602 113),Z7317,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4827,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1091,(R (R Z5642 u63 63) u127 127),Z1091,Z1091⟩,⟨(R u44 Z1836 44),Z6538,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2893,(R Z7570 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z354,Z5068,Z354,Z354⟩,⟨(R u93 Z1287 93),(R Z5797 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2185 u108 108),(R Z6776 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3339,(R Z7814 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z530,(R Z5259 u102 102),Z530,Z530⟩,⟨(R u20 Z1430 20),Z6070,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6943 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3642⟩,⟨⟨(R Z747 u16 16),Z5489,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z7419 u16 16) u80 80),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4879 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),Z5693,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1983,Z6582,Z1983,Z1983⟩,⟨Z2982,(R Z7646 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z5142,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1345,(R (R Z5846 u63 63) u127 127),Z1345,Z1345⟩,⟨(R Z2239 u108 108),(R (R Z6805 u64 64) u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3418⟩,⟨⟨Z555,(R Z5286 u103 103),Z555,Z555⟩,⟨(R u29 Z1473 29),Z6132,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2507 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3691⟩,⟨⟨Z883,Z5535,Z883,Z883⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6404 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2757,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2757,Z2757⟩,(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4743 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z991 20),Z5572,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6454 u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2840,(R (R Z7480 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z287,Z4987,Z287,Z287⟩,⟨(R Z1199 u88 88),Z5734,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2048,Z6660,Z2048,Z2048⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7708,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z486,(R (R Z5182 u63 63) u127 127),Z486,Z486⟩,⟨Z1393,(R Z5990 u68 68),Z1393,Z1393⟩,⟨(R u109 Z2314 109),(R Z6839 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3536⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z5442 u63 63) u127 127),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2553 113),(R Z7171 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4802,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1007 20),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1824,(R (R Z6492 u64 64) u88 88),Z1824,Z1824⟩,⟨Z2871,Z7517,Z2871,Z2871⟩⟩,⟨⟨Z329,Z5038,Z329,Z329⟩,⟨Z1216,(R (R (R Z5773 u63 63) u100 100) u127 127),Z1216,Z1216⟩,⟨Z2133,(R (R (R Z6733 u16 16) u68 68) u80 80),Z2133,Z2133⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7767 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z507,(R (R Z5234 u63 63) u127 127),Z507,Z507⟩,⟨(R u20 Z1418 20),Z6030,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2362 109),(R Z6879 u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3613⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z5468 u100 100),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1532 93),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2612 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4838,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,(R Z5655 u103 103),Z1108,Z1108⟩,⟨(R u45 Z1873 45),Z6550,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2927 113),Z7582,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z360,Z5098,Z360,Z360⟩,⟨Z1307,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1307,Z1307⟩,⟨Z2189,(R (R (R Z6782 u16 16) u68 68) u80 80),Z2189,Z2189⟩,⟨Z3359,(R Z7839 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z539,Z5263,Z539,Z539⟩,⟨Z1440,Z6086,Z1440,Z1440⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6974 u88 88),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3651⟩,⟨⟨(R Z772 u80 80),(R (R Z5498 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1627 u16 16),(R Z6356 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2682 49),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4893 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1148,(R (R Z5709 u100 100) u103 103),Z1148,Z1148⟩,⟨Z2001,Z6592,Z2001,Z2001⟩,⟨(R Z2996 u124 124),(R Z7655 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5149 u100 100) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1350,(R (R Z5859 u63 63) u127 127),Z1350,Z1350⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z6810 u68 68),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3454⟩,⟨⟨Z559,Z5298,Z559,Z559⟩,⟨(R (R u29 Z1483 29) u61 61),Z6154,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2511 113),Z7082,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3739⟩,⟨⟨(R Z930 u84 84),(R (R Z5541 u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6414,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2782 u126 126),(R (R Z7451 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R Z4575 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4760 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z995 20),(R (R Z5583 u63 63) u127 127),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1787,(R Z6462 u88 88),Z1787,Z1787⟩,⟨Z2846,(R (R Z7486 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z5001 u63 63) u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1204,Z5743,Z1204,Z1204⟩,⟨Z2076,Z6674,Z2076,Z2076⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7721,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z492,Z5208,Z492,Z492⟩,⟨Z1402,(R Z5998 u68 68),Z1402,Z1402⟩,⟨(R u109 Z2318 109),(R Z6848 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3553⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z5453 u63 63) u127 127),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z6254,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2557 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4809,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,(R Z5621 u102 102),Z1042,Z1042⟩,⟨Z1828,Z6502,Z1828,Z1828⟩,⟨Z2878,Z7534,Z2878,Z2878⟩⟩,⟨⟨Z340,Z5047,Z340,Z340⟩,⟨(R u20 Z1220 20),(R Z5779 u100 100),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u44 Z2151 44),(R Z6737 u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3320,(R Z7786 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z511,Z5240,Z511,Z511⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z6044 u16 16) u80 80),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2393 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3618⟩,⟨⟨(R Z718 u80 80),(R Z5474 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z6320 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2616 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4851 u103 103),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1117,(R Z5666 u100 100),Z1117,Z1117⟩,⟨Z1936,Z6562,Z1936,Z1936⟩,⟨(R u113 Z2939 113),(R Z7622 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z369,(R Z5117 u100 100),Z369,Z369⟩,⟨Z1329,(R Z5819 u103 103),Z1329,Z1329⟩,⟨Z2209,(R (R (R Z6787 u16 16) u68 68) u80 80),Z2209,Z2209⟩,⟨Z3378,(R Z7845 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z544,(R (R Z5269 u100 100) u103 103),Z544,Z544⟩,⟨(R Z1460 u84 84),Z6102,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u49 Z2490 49),Z6995,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3675⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5515,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6366,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2731,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2731,Z2731⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨Z261,Z4917,Z261,Z261⟩,⟨Z1158,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1158,Z1158⟩,⟨Z2033,Z6608,Z2033,Z2033⟩,⟨(R u60 Z3009 60),(R (R Z7666 u64 64) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5159 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R Z5958 u68 68),Z1356,Z1356⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R Z6819 u68 68) u88 88),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3460⟩,⟨⟨Z563,Z5420,Z563,Z563⟩,⟨(R u93 Z1487 93),Z6182,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2515 113),(R Z7112 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3759⟩,⟨⟨Z936,(R Z5553 u102 102),Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6426,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7458 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,(R (R (R Z4619 u63 63) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4769,Z35,Z35⟩,⟨(R u20 Z999 20),(R Z5599 u102 102),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6474 u88 88),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2856,Z7498,Z2856,Z2856⟩⟩,⟨⟨Z300,(R Z5016 u100 100),Z300,Z300⟩,⟨(R u20 Z1208 20),(R (R Z5754 u100 100) u102 102),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R (R Z2080 u102 102) u103 103),Z6696,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7735,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z499,(R Z5214 u103 103),Z499,Z499⟩,⟨Z1409,(R Z6010 u68 68),Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R (R Z6855 u64 64) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3564⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5457,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6278,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2586 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4818 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1832 44),Z6518,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2889 u88 88),(R Z7556 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z350 u103 103),(R Z5063 u100 100),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z5791 u102 102) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2180,(R Z6744 u68 68),Z2180,Z2180⟩,⟨Z3326,(R Z7796 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z522,(R Z5248 u100 100),Z522,Z522⟩,⟨(R u60 Z1426 60),(R Z6056 u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2412 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3633⟩,⟨⟨Z722,(R Z5482 u103 103),Z722,Z722⟩,⟨(R u29 Z1567 29),(R (R Z6332 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u60 (R u20 Z2646 20) 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z4027⟩⟩,⟨⟨⟨Z163,(R (R Z4860 u100 100) u103 103),Z163,Z163⟩,⟨Z1128,(R Z5682 u103 103),Z1128,Z1128⟩,⟨(R Z1945 u46 46),Z6570,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7640 u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z5126 u63 63) u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1336,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1336,Z1336⟩,⟨Z2235,(R Z6793 u68 68),Z2235,Z2235⟩,Z3392⟩,⟨⟨Z548,(R Z5278 u102 102),Z548,Z548⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6122 u88 88),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u49 Z2495 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3682⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5527,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6386,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u62 Z2748 62),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩,(R Z4340 u103 103)⟩⟩,⟨⟨⟨Z267,Z4955,Z267,Z267⟩,⟨Z1172,(R (R (R Z5724 u63 63) u102 102) u127 127),Z1172,Z1172⟩,⟨Z2037,Z6616,Z2037,Z2037⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7677 u64 64) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z455,(R Z5166 u103 103),Z455,Z455⟩,⟨Z1360,(R Z5974 u68 68),Z1360,Z1360⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R Z6824 u68 68) u88 88),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3465⟩,⟨⟨(R u44 Z569 44),(R (R Z5430 u63 63) u127 127),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1491 93),Z6194,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2525 49),Z7124,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3764⟩,⟨⟨Z980,(R Z5559 u103 103),Z980,Z980⟩,⟨Z1733,Z6434,Z1733,Z1733⟩,⟨Z2810,(R (R Z7463 u16 16) u80 80),Z2810,Z2810⟩,(R (R (R Z4648 u63 63) u103 103) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24035 ok24035)
