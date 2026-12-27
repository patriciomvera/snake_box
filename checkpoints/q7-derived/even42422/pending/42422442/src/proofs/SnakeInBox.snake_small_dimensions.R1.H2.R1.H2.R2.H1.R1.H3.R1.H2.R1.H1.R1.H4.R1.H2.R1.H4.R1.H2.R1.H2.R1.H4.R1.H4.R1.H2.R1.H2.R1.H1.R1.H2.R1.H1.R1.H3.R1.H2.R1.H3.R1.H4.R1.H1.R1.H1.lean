import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s32087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 9076843020541638803512) (lf 57349)) (node (lf 11745419399) (lf 1080987068958376032) (lf 11745419399) (lf 11745419399)) (node (lf 614467) (lf 8855256906177794457646) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 140754334302278) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205143287027277830) (lf 3342697) (lf 9076870068527682142312) (lf 9740205143287027277830)) (node (lf 61026049777679) (lf 7527136352371890192400) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052438445024641036) (lf 9298113881832055013440) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507057823949) (lf 135247849455624) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1187982) (lf 1008895936929988632) (lf 1187982) (lf 1187982)) (node (lf 134702591025301) (lf 8855256894083166552088) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967054535) (lf 698140415144149006) (lf 14967054535) (lf 14967054535)) (node (lf 7852564533) (lf 8781695092272004923406) (lf 7852564533) (lf 7852564533))) (node (node (lf 48929945329673) (lf 1008913530592428078) (lf 48929945329673) (lf 48929945329673)) (node (lf 516139) (lf 1080963973643681822) (lf 516139) (lf 516139)) (node (lf 794717) (lf 140754334023716) (lf 794717) (lf 794717)) (node (lf 141303419248833) (lf 127554355527716) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1204359) (lf 3350935) (lf 17181474884) (lf 1204359)) (node (lf 15570763942) (lf 7822104113566684741648) (lf 15570763942) (lf 15570763942)) (node (lf 117111478853765) (lf 9298167915131978907694) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927751) (lf 1130538760896692312) (lf 7449927751) (lf 7449927751))) (node (node (lf 5167751181) (lf 3187075) (lf 5167751181) (lf 5167751181)) (node (lf 62125695688749) (lf 8265096187314162008080) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854107422429315212) (lf 1080987063388209230) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 140750776483848) (lf 7584211023) (lf 7584211023))) (node (node (lf 5704458261) (lf 100060054863902) (lf 5704458261) (lf 5704458261)) (node (lf 65424633258023) (lf 8265060162915189489688) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108004269683425430) (lf 1130485979774369812) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 974963) (lf 101165002326036) (lf 974963) (lf 974963))) (node (node (lf 172045) (lf 900827140072210486) (lf 172045) (lf 172045)) (node (lf 2056363) (lf 954875276826345502) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 138001057775664) (lf 794719) (lf 794719)) (node (lf 3482023) (lf 17181229094) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 8781623065464292442182) (lf 4630683653)) (node (lf 59926672416811) (lf 6420241635954756255760) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490512007) (lf 9298113875234985246772) (lf 13490512007) (lf 13490512007)) (node (lf 7584161893) (lf 9529573384) (lf 7584161893) (lf 7584161893))) (node (node (lf 25840603766799) (lf 89619861585936) (lf 25840603766799) (lf 25840603766799)) (node (lf 7717953587) (lf 1080947480969068568) (lf 7717953587) (lf 7717953587)) (node (lf 64327135158341) (lf 118757658394632) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856946281) (lf 78074720927756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087049461892) (lf 123151745310750) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322663) (lf 864785690750451742) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272217) (lf 1130538756333289492) (lf 15101272217) (lf 15101272217)) (node (lf 1693418338862825528) (lf 9003056024455457079316) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 794689) (lf 1008913531800387648) (lf 794689) (lf 794689)) (node (lf 16980123837) (lf 7527055302971760164908) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 1130522266074546232) (lf 843877) (lf 843877)) (node (lf 3162391) (lf 14496235568) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 134156257230956) (lf 4764852231)) (node (lf 130304812884109) (lf 8264925050528321617936) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107668906181) (lf 9298167919530025418806) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 1062931982679457800) (lf 15772246187) (lf 15772246187))) (node (node (lf 95667109314694) (lf 107212584501272) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864357) (lf 8855220865286147522584) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 882790748511567884) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753663541480) (lf 81373390077966) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12282159251) (lf 918841537910636588) (lf 12282159251) (lf 12282159251)) (node (lf 4362543129) (lf 1135002771930857502) (lf 4362543129) (lf 4362543129)) (node (lf 2056413) (lf 137999715532836) (lf 2056413) (lf 2056413)) (node (lf 141304224653533) (lf 127553416003606) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12148121765) (lf 1080976073842098252) (lf 12148121765) (lf 12148121765)) (node (lf 12953575599) (lf 7822320301741961707564) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 1130534361507938372) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 140753998102576) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548869) (lf 3424565) (lf 9076897063737167347768) (lf 548869)) (node (lf 15503515783) (lf 1135039058432458864) (lf 15503515783) (lf 15503515783)) (node (lf 1663171) (lf 7822284274044454305838) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 15838961772) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476770955) (lf 3309933) (lf 1153056760107286632) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 8855301925681393827856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124504285601103884) (lf 1080973869248528456) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132507057627309) (lf 12348489736) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5570207763) (lf 1080947480969371672) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759972) (lf 7822284261949826400280) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564253847) (lf 828747553117241358) (lf 14564253847) (lf 14564253847)) (node (lf 139104664576181) (lf 6789077440436839301140) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48932092846089) (lf 819754099167117364) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548467) (lf 105558351282206) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 891803996086911014) (lf 8389369933) (lf 8389369933)) (node (lf 1157563658807279808) (lf 135250937036836) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1335435) (lf 3506497) (lf 1153049061109858372) (lf 1335435)) (node (lf 3020251147) (lf 774698303697960976) (lf 3020251147) (lf 3020251147)) (node (lf 125907840311429) (lf 7379562419573154644020) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 1099009161364930670) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835723) (lf 3416479) (lf 112711552835723) (lf 112711552835723)) (node (lf 35737416605713) (lf 9298167898639304491024) (lf 35737416605713) (lf 35737416605713)) (node (lf 12322848423038629232654) (lf 9298239993616737894484) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449927759) (lf 15972810760) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980840614172431630340) (lf 107215269134366) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 1008889885857792024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 828747553519894548) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805928259766) (lf 9076626827968315326484) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 253977) (lf 1008906378532118582) (lf 253977) (lf 253977)) (node (lf 4362575925) (lf 116553870327838) (lf 4362575925) (lf 4362575925)) (node (lf 778271) (lf 138004547862576) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 882806686598234160) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 127557845188696) (lf 13221601413)) (node (lf 59926403915789) (lf 7379472327789397770256) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 7379562420672666271798) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 828743699054886920) (lf 16175145191) (lf 16175145191))) (node (node (lf 43433863536651) (lf 810727101253836816) (lf 43433863536651) (lf 43433863536651)) (node (lf 12148170899) (lf 7379472332187444281368) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 17181138952) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792662171752) (lf 9395634188) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 30238650343447) (lf 138549404860446) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 954857684640038942) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307448473) (lf 747682760361295894) (lf 119311307448473) (lf 119311307448473)) (node (lf 2072827) (lf 1153055654958497812) (lf 2072827) (lf 2072827))) (node (node (lf 417827) (lf 918844288233209928) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 7527082324569524437036) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 1098979474550980664) (lf 843843) (lf 843843)) (node (lf 3391773) (lf 16375513136) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 17181868148) (lf 10134610055)) (node (lf 1062952877763674252) (lf 7379508356586416799760) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296258756) (lf 8265042170506912530496) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722662989) (lf 140748494503944) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 26939175854093) (lf 819744752580083736) (lf 26939175854093) (lf 26939175854093)) (node (lf 93091568025198314593337380) (lf 7379508360984463310872) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 16845471756) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 9529851918) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910037) (lf 1080958479508570156) (lf 1677910037) (lf 1677910037)) (node (lf 101717107974297) (lf 918833285130780702) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 1130512369127571492) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131196) (lf 17181098006) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15369412773) (lf 123151745400899) (lf 15369412773) (lf 15369412773)) (node (lf 4362543153) (lf 7822338316140471222316) (lf 4362543153) (lf 4362543153)) (node (lf 1990819) (lf 1130538759554515012) (lf 1990819) (lf 1990819)) (node (lf 3260711) (lf 108863999754296) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 8781541999571487998020) (lf 155659)) (node (lf 12416508069) (lf 6346364587667236257808) (lf 12416508069) (lf 12416508069)) (node (lf 97926090784102505085681668) (lf 8265042160611307880494) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 16375832692) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 1153055660998295662) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 8855337954478412857360) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 9298113886230101524552) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 972885277557686280) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161191059) (lf 94568939094046) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 7527172385566955733016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577618071) (lf 10403037198) (lf 16577618071) (lf 16577618071)) (node (lf 139104664330421) (lf 90169885884436) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101165338640532) (lf 954862087988478004) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564851) (lf 1135012667535654942) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 1130522264866586662) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 828753594659766310) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 118760544075846) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 864770297587548176) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 9298023803242437673012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 140753461534830) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 810731499300306968) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12470512450370236071954) (lf 85222217662472) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 132507192058031) (lf 1044953867785797640) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516071190661) (lf 109964249595934) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957911) (lf 8855392002071987912728) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385241) (lf 10403086356) (lf 5973385241) (lf 5973385241)) (node (lf 7986815065) (lf 118757188632596) (lf 7986815065) (lf 7986815065))) (node (node (lf 4362330137) (lf 1135014320695902262) (lf 4362330137) (lf 4362330137)) (node (lf 4094074925) (lf 1008922871206674462) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490649) (lf 135250333057072) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293449) (lf 1107986671322202160) (lf 3293449) (lf 3293449)))) (node (node (node (lf 882795696851353733) (lf 3457359) (lf 135254426697816) (lf 882795696851353733)) (node (lf 90673421238059478307651596) (lf 8264916043329066860560) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259986953) (lf 900819986267308086) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145161) (lf 1098959680723648520) (lf 16175145161) (lf 16175145161))) (node (node (lf 81605370723237347941498886) (lf 954842291477176336) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8929043885775664726162) (lf 8264916047727113371672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 698140415009931276) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 129751768203276) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10256632915856673923090) (lf 810742501865848876) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1515577) (lf 810743593928343582) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 10403102742) (lf 761939) (lf 761939)) (node (lf 1711436585663037532) (lf 91269531746326) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1466531) (lf 1080973869248479299) (lf 1466531) (lf 1466531)) (node (lf 532543) (lf 7527091331768779194412) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 140754334187576) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 1062968266563715120) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 9076843038133824847960) (lf 13355901063)) (node (lf 26941189349415) (lf 9297969740255699828752) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302231115) (lf 7822338327135587500096) (lf 5302231115) (lf 5302231115)) (node (lf 59930162339885) (lf 101158828245000) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1140957193) (lf 900827138058944536) (lf 1140957193) (lf 1140957193)) (node (lf 101716973740197) (lf 8264952076524132401176) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 1130533258238197772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16309182643) (lf 107761669537806) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825410071) (lf 810743601377476654) (lf 3825410071) (lf 3825410071)) (node (lf 12953526453) (lf 1080962874132037662) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 1062939682415673380) (lf 1728667) (lf 1728667)) (node (lf 210014640652382) (lf 972867685371478052) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 8412526040113556504708) (lf 1008922871206674499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304824) (lf 8265096202707324796972) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 16845946950) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 130854232637496) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 129755526299716) (lf 1204357)) (node (lf 12349391012) (lf 7084234350616960499728) (lf 12349391012) (lf 12349391012)) (node (lf 117111747322053) (lf 1008901980485697582) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 2097307) (lf 7449944167) (lf 7449944167))) (node (node (lf 5167521805) (lf 3408249) (lf 5167521805) (lf 5167521805)) (node (lf 1071961176664260750) (lf 8855355968876922372112) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097464516) (lf 8265096220299510841420) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298226494919463764140) (lf 13288128520) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 98966985670686) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 8855337958876459368472) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577519767) (lf 1130534357884059662) (lf 16577519767) (lf 16577519767)) (node (lf 1135041812513849524) (lf 9932505108) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118759605084310) (lf 1008913530995081268) (lf 118759605084310) (lf 118759605084310)) (node (lf 1466539) (lf 1008916274136809502) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 1107976778201088038) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 108862791794726) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 134153707094086) (lf 2483101701)) (node (lf 15772016811) (lf 954842291477135376) (lf 15772016811) (lf 15772016811)) (node (lf 98531217785703672605851654) (lf 8265060178308352278580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 140753998405750) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891648401546) (lf 3441023) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11216124835161333661712) (lf 918817891967811608) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728659) (lf 138001057775624) (lf 1728659) (lf 1728659)) (node (lf 131957436268718) (lf 1099009158747635720) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 810731505810817156) (lf 116559171977246) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669479) (lf 9298239960631389061144) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 1044920335634071572) (lf 15101272277) (lf 15101272277)) (node (lf 7852597305) (lf 134150351650836) (lf 7852597305) (lf 7852597305))) (node (node (lf 532505) (lf 954868679756505152) (lf 532505) (lf 532505)) (node (lf 8389107757) (lf 1135030259721961502) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942040) (lf 891813891691561016) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162383) (lf 1044942872669356080) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 134155988795496) (lf 2617319431)) (node (lf 130303739125925) (lf 7084333429808762830864) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745161) (lf 1008906378532208694) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 828744798566531080) (lf 16040960235) (lf 16040960235))) (node (node (lf 79174434898054) (lf 1080971122617221136) (lf 79174434898054) (lf 79174434898054)) (node (lf 64325255864371) (lf 7379481339386699038744) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400518164) (lf 85221546786828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153054011731837160) (lf 8707836057283482812428) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10268893331) (lf 878301994438541356) (lf 10268893331) (lf 10268893331)) (node (lf 4362543159) (lf 95662746484766) (lf 4362543159) (lf 4362543159)) (node (lf 1558297154291384394) (lf 1130537656955863062) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 14020088509751603462204) (lf 7231952421693516349462) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10773348927599370608674) (lf 954875276826345539) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4228243487) (lf 8265006130714777223212) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 16845930564) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 1108016358136594480) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9739988966106397196292) (lf 3342691) (lf 9076897081329353392216) (lf 9739988966106397196292)) (node (lf 61027123601455) (lf 8264961079325340647440) (lf 61027123601455) (lf 61027123601455)) (node (lf 1053954476615417994) (lf 1008911876090347584) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873101) (lf 118753161773064) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731948684) (lf 954852741401444376) (lf 9731948684) (lf 9731948684)) (node (lf 103916265447589) (lf 7379517368183718068248) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 1130537656284774412) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852679253) (lf 130851414065166) (lf 7852679253) (lf 7852679253))) (node (node (lf 1677893641) (lf 900827139535339566) (lf 1677893641) (lf 1677893641)) (node (lf 864792845495992472) (lf 918834384642424862) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810525) (lf 1098968479434702884) (lf 1810525) (lf 1810525)) (node (lf 1720439936224313406) (lf 107763145932836) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10846928735012479320070) (lf 1135023662652096579) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 140750441922744) (lf 8264952088618760306734) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 1130537660177088582) (lf 7315693637) (lf 7315693637)) (node (lf 3522863) (lf 8781623057767711047736) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 9003083065844430651448) (lf 90117)) (node (lf 15503581351) (lf 1135030262339436640) (lf 15503581351) (lf 15503581351)) (node (lf 680003) (lf 7379562416274619760686) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 14496784472) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205143287027277828) (lf 3391851) (lf 1153052362060709992) (lf 9740205143287027277828)) (node (lf 91277957943850287122169894) (lf 864770298527350800) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124496039062568972) (lf 8855446067257749012544) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057823917) (lf 17180262408) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1187980) (lf 1008889885857701912) (lf 1187980) (lf 1187980)) (node (lf 134702859460757) (lf 7379562404179991855128) (lf 134702859460757) (lf 134702859460757)) (node (lf 16577716441) (lf 738675560569667598) (lf 16577716441) (lf 16577716441)) (node (lf 7852433461) (lf 9003083042754686468110) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410057) (lf 1080959579020197934) (lf 3825410057) (lf 3825410057)) (node (lf 417835) (lf 1135007169977434142) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 91269867372582) (lf 6241820749) (lf 6241820749)) (node (lf 141304157569248) (lf 129753378816036) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 1335431) (lf 3375425) (lf 8560262135479863541828) (lf 1335431)) (node (lf 15570763940) (lf 8264825971336519286800) (lf 15570763940) (lf 15570763940)) (node (lf 125907571875973) (lf 7084369478396991160372) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 1130537662458789992) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622097) (lf 8855391997673941401616) (lf 35737416622097) (lf 35737416622097)) (node (lf 1062970472097415308) (lf 1135030259721961550) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584210991) (lf 14496235528) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801155093) (lf 107214597963806) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633159703) (lf 8855355973274968883224) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568620961942) (lf 738675560972320788) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 974903) (lf 7969822183543728963604) (lf 974903) (lf 974903))) (node (node (lf 1279072875734794252) (lf 918841538581725238) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 2056347) (lf 1008918473160097822) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 138001863180336) (lf 6510338079) (lf 6510338079)) (node (lf 3514795) (lf 9076870032243798425638) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 1153049061244076102) (lf 4630814725)) (node (lf 26941055082509) (lf 6641602564839673528336) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035937878814244998) (lf 8855446060660679245876) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584161865) (lf 1062927584632881160) (lf 7584161865) (lf 7584161865))) (node (node (lf 43432789811215) (lf 107212047630352) (lf 43432789811215) (lf 43432789811215)) (node (lf 7717969971) (lf 1134990677302820888) (lf 7717969971) (lf 7717969971)) (node (lf 46734814781461) (lf 130852286480392) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946225) (lf 8707502790911056789516) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954862087250813060) (lf 123158389325854) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135801968320663) (lf 900814488306286622) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564270233) (lf 140747891441684) (lf 14564270233) (lf 14564270233)) (node (lf 1693418338862694456) (lf 1153049057888632852) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 4362280977) (lf 1080969471201927232) (lf 4362280977) (lf 4362280977)) (node (lf 12685058221) (lf 8264925065921484406828) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 1130531062167699512) (lf 942181) (lf 942181)) (node (lf 3211543) (lf 15570108464) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617434119) (lf 3440987) (lf 135255768875116) (lf 2617434119)) (node (lf 846771849111306380) (lf 8855220860888101011472) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044953874296258756) (lf 7527172407557188288576) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9224444023324234301610) (lf 1098960780235292680) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187857) (lf 774708756306296856) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 9297942723055982067736) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 1130511268005314572) (lf 134704738771141) (lf 134704738771141)) (node (lf 140753663525096) (lf 90169483231246) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12282159239) (lf 954857689941966892) (lf 12282159239) (lf 12282159239)) (node (lf 11511056563710617616408) (lf 819754091852234782) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1810587) (lf 828752501791981604) (lf 1810587) (lf 1810587)) (node (lf 141304224653501) (lf 129752439291926) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11611185285) (lf 1135019264605519939) (lf 11611185285) (lf 11611185285)) (node (lf 12819292335) (lf 8265042159511796252716) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 1098986071620747332) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 7305793459875714990136) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 90119) (lf 3506485) (lf 108864805060676) (lf 90119)) (node (lf 100617059360903) (lf 1135039055815114819) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 8265006131814288850990) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 16846258284) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3285391) (lf 1153052362329145452) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 9298023783451228373008) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886871749) (lf 1135017065582280776) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 972878680487821320) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5570224147) (lf 1134996726496591896) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424759956) (lf 8265006119719660945432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577667223) (lf 1130504671069667342) (lf 16577667223) (lf 16577667223)) (node (lf 134706483601589) (lf 82473304375316) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 101715094462613) (lf 864790095440904244) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 954868679756480542) (lf 1548459) (lf 1548459)) (node (lf 761933) (lf 11141341222) (lf 761933) (lf 761933)) (node (lf 141303352131776) (lf 17181212708) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1597579) (lf 3522881) (lf 1153052359644790852) (lf 1597579)) (node (lf 7181017131) (lf 783705503086919696) (lf 7181017131) (lf 7181017131)) (node (lf 8412670172896167502018) (lf 7822284277342989189172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 1130537662861443182) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446957) (lf 9298239956233342550032) (lf 62126769446957) (lf 62126769446957)) (node (lf 12322920488879339945998) (lf 9298240000213807661152) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449927727) (lf 16375513096) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516071190675) (lf 109955994902558) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104703966975552176150) (lf 1080947480969461784) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 882790749048438804) (lf 6510288981) (lf 6510288981)) (node (lf 7986913385) (lf 107762072190996) (lf 7986913385) (lf 7986913385))) (node (node (lf 253969) (lf 1008913531129298998) (lf 253969) (lf 253969)) (node (lf 4362575917) (lf 123151745400862) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 130852286480432) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 1062950674377408560) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 129756868477016) (lf 11074183301)) (node (lf 90671650296583557193433100) (lf 7527046280379342618640) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 40136939708425) (lf 864791189248278582) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 9932275720) (lf 15638257865) (lf 15638257865))) (node (node (lf 43433863536647) (lf 878301992559493136) (lf 43433863536647) (lf 43433863536647)) (node (lf 16308936883) (lf 7527046284777389129752) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 17181925384) (lf 64327403610133) (lf 64327403610133)) (node (lf 13577312605488510992432) (lf 972854491231944716) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 30238650327059) (lf 138546787147806) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 1008900880973791262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622395033) (lf 882790749182656534) (lf 123709622395033) (lf 123709622395033)) (node (lf 2056435) (lf 90170020102166) (lf 2056435) (lf 2056435))) (node (node (lf 1351843) (lf 109962102161480) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 7822230229749414133804) (lf 4362592311) (lf 4362592311)) (node (lf 843811) (lf 1130537659237564472) (lf 843811) (lf 843811)) (node (lf 3440925) (lf 16509747248) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 17181884534) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 7527082309176361648144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 127557845983430) (lf 8855337980866691924032) (lf 127557845983430) (lf 127557845983430)) (node (lf 68727060930637) (lf 891803990382395400) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1140973577) (lf 864780748853870616) (lf 1140973577) (lf 1140973577)) (node (lf 93091568025198314593337364) (lf 7527082313574408159256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 972862741059141644) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 972855590743572494) (lf 16443662515) (lf 16443662515))) (node (node (lf 13745439023113) (lf 1080971124496269356) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 98961281417246) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 11007123492) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 8781623039076013375510) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15369281669) (lf 123158389325902) (lf 15369281669) (lf 15369281669)) (node (lf 11806208975238779568176) (lf 8265060173910305767468) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 140750642962500) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 118759604551736) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 1153030369411907652) (lf 77978150488493595035746308)) (node (lf 15637733541) (lf 6420151563962208682000) (lf 15637733541) (lf 15637733541)) (node (lf 97926681079912863791333380) (lf 8855337970971087274030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 16846323828) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 3482023) (lf 1153056760509939822) (lf 1155085)) (node (lf 855780147877691534) (lf 9298059812248247402512) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121509793800333) (lf 8855446071655795523656) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 1044942872669356040) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013723795) (lf 95668450738206) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 900803493592891416) (lf 1499191) (lf 1499191)) (node (lf 16577716423) (lf 16845488142) (lf 16577716423) (lf 16577716423)) (node (lf 134705544077493) (lf 9002749779680795328532) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118757524684948) (lf 954870335466537012) (lf 118757524684948) (lf 118757524684948)) (node (lf 1564843) (lf 918844280247222302) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 1071947981182058534) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 11140464678) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3227973) (lf 127556637229126) (lf 1089541)) (node (lf 11611234443) (lf 900799095143383056) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 7527172400960118521908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 1130538762775740532) (lf 16577847527) (lf 16577847527))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124826914795126800) (lf 819738698689265688) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1745107) (lf 90170355646472) (lf 1745107) (lf 1745107)) (node (lf 131957436268774) (lf 1071975465952673800) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117108257235077) (lf 112161125400606) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091751) (lf 9298113859841822457880) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 16845537300) (lf 6510288969) (lf 6510288969)) (node (lf 7986815033) (lf 127553281785876) (lf 7986815033) (lf 7986815033))) (node (node (lf 6509813785) (lf 918839882200670272) (lf 6509813785) (lf 6509813785)) (node (lf 499765) (lf 1080980466318344222) (lf 499765) (lf 499765)) (node (lf 141302345474265) (lf 138005219033136) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326217) (lf 891820483057057840) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3539279) (lf 17181638744) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 8855211853688846254096) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745221) (lf 8265042165009354391606) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461640) (lf 738672804676943880) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96216999387275) (lf 954870333050617872) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 8855211858086892765208) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 738675560435449868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 130851279847436) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10256632912558071889926) (lf 810742495423397932) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35737953558581) (lf 819750793317302302) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 16845553686) (lf 761931) (lf 761931)) (node (lf 1711436585663037500) (lf 828744798566744086) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1351717) (lf 1080973874818842696) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 8264961094718503436332) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 891820488761327684) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 140751984590896) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 1153049062452035672) (lf 13356032135)) (node (lf 61026184060971) (lf 7084369458605781860368) (lf 61026184060971) (lf 61026184060971)) (node (lf 7181279307) (lf 8265060184905422045248) (lf 7181279307) (lf 7181279307)) (node (lf 68726792233005) (lf 107756703318024) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175837705) (lf 918817891968114712) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973740181) (lf 8855247886883911794712) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 1071941932861472780) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 118756785979406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972893719) (lf 819750800632234030) (lf 5972893719) (lf 5972893719)) (node (lf 106115288703129) (lf 1135006070465789982) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 1130533259848810532) (lf 2056395) (lf 2056395)) (node (lf 210014640652350) (lf 1071946878650023972) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 9298113870836938735660) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 972886381565771846) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 135252279214136) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 130855037943876) (lf 1335429)) (node (lf 127555698213028) (lf 7379382255796850196496) (lf 127555698213028) (lf 127555698213028)) (node (lf 125907840344261) (lf 1135002771931119662) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 2097403) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217707533) (lf 3424633) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664227982) (lf 9298077826646756917264) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990904631520952460) (lf 8855446073854818779212) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007367613317292) (lf 972886377069330440) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1677893651) (lf 98960543219742) (lf 1677893651) (lf 1677893651)) (node (lf 65424767508519) (lf 9298059816646293913624) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568621060294) (lf 1098963530759962638) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1103514964915290292) (lf 1071938082557001748) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118759605084308) (lf 1080962877555081268) (lf 118759605084308) (lf 118759605084308)) (node (lf 1466523) (lf 1080973869248479262) (lf 1466523) (lf 1466523)) (node (lf 1135030266232471756) (lf 1130538757541249062) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3350935) (lf 118758396592166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 135253218738246) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 1008885487810887696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736542807803314182) (lf 1008905279020580916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 140754334695542) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891447050372) (lf 3473791) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 83568118448152) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 107762541953032) (lf 1744981) (lf 1744981)) (node (lf 131957436235950) (lf 140753461166088) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 954846693886673028) (lf 116553870237726) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802102669463) (lf 783720896249823262) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564368585) (lf 1071941933398343700) (lf 14564368585) (lf 14564368585)) (node (lf 7852466233) (lf 135249863294996) (lf 7852466233) (lf 7852466233))) (node (node (lf 794649) (lf 954870336271843392) (lf 794649) (lf 794649)) (node (lf 1024061) (lf 6641611587432091074604) (lf 1024061) (lf 1024061)) (node (lf 140752589668572) (lf 1130512370469748792) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244303) (lf 13288128560) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 135255500439656) (lf 4764803079)) (node (lf 130303739125901) (lf 7379481334988652527632) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502125765) (lf 8265096208204882935862) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726091) (lf 891795194289242120) (lf 15906726091) (lf 15906726091))) (node (node (lf 783705509597364358) (lf 1135014318145765392) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 29140480991253) (lf 783709903281045528) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530437) (lf 137998104920076) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153054011731837160) (lf 9003074034455920082956) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 100615582834823) (lf 900814494413422636) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655833) (lf 954858784151683102) (lf 3825655833) (lf 3825655833)) (node (lf 1827037) (lf 140747891458070) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 8781478923887937257494) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10773348923200854310916) (lf 1008918473160097859) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 516143) (lf 8855301941074556616748) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1130522266879852612) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 140753461166128) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760533807327459983364) (lf 3178857) (lf 1153055659521900632) (lf 79791760533807327459983364)) (node (lf 61026184060943) (lf 8855256889685120040976) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 1080969471202017344) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 127550328537096) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731948684) (lf 954846689523949592) (lf 9731948684) (lf 9731948684)) (node (lf 103916265447573) (lf 7527091320773662916632) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564352199) (lf 1107970729880502284) (lf 14564352199) (lf 14564352199)) (node (lf 7852679221) (lf 134149948997646) (lf 7852679221) (lf 7852679221))) (node (node (lf 3825410069) (lf 954858789453594670) (lf 3825410069) (lf 3825410069)) (node (lf 499763) (lf 100060793061406) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 1130537657895387172) (lf 6510321749) (lf 6510321749)) (node (lf 141304224686305) (lf 108862657576996) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10847144907794593103878) (lf 1135023667417153620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 140750441906360) (lf 7084369475098456277038) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693605) (lf 1107994370387132486) (lf 7315693605) (lf 7315693605)) (node (lf 3178801) (lf 9002983986652628320312) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 9076870042139403075640) (lf 155653)) (node (lf 12282290311) (lf 1135030259721961539) (lf 12282290311) (lf 12282290311)) (node (lf 1614019) (lf 7527136368864564609070) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 15570526312) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 3195245) (lf 9076897090125446414440) (lf 1006739467)) (node (lf 91277957880799342247591950) (lf 7822284257551779889168) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12249124504285601153036) (lf 9298167925027583557696) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091597) (lf 882806686598234120) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1204243) (lf 1008913529116033048) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 7527136356769936703512) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967054487) (lf 747682759824424974) (lf 14967054487) (lf 14967054487)) (node (lf 68727329169461) (lf 9076870019049658892302) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5972893705) (lf 1080971124630487086) (lf 5972893705) (lf 5972893705)) (node (lf 1414164371881738282) (lf 900825483422728222) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8389369941) (lf 1130504672680280102) (lf 8389369941) (lf 8389369941)) (node (lf 141304157569216) (lf 130852890460196) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1597575) (lf 3408193) (lf 8781623064364780814404) (lf 1597575)) (node (lf 1400875) (lf 8855121781696298680336) (lf 1400875) (lf 1400875)) (node (lf 125908377247941) (lf 8264961099116549947444) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 1130534364192292972) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743115) (lf 3375485) (lf 95117487743115) (lf 95117487743115)) (node (lf 62126769446959) (lf 9298113855443775946768) (lf 62126769446959) (lf 62126769446959)) (node (lf 61028197523471) (lf 8855446078252865290324) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 15570108424) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3556941829) (lf 105564055535646) (lf 3556941829) (lf 3556941829)) (node (lf 93694038668630720082395158) (lf 9298077831044803428376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568218308758) (lf 747682760227078164) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16577880247) (lf 8781478922788425629716) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080563215) (lf 954863187500105782) (lf 2080563215) (lf 2080563215)) (node (lf 9224227824150015983770) (lf 1080976068271767582) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778319) (lf 1269808) (lf 778319) (lf 778319)) (node (lf 3547567) (lf 9076897053841562697766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3375437) (lf 1153052359779008582) (lf 10000375941)) (node (lf 59926672416805) (lf 6715389541134645952528) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 1098956382188716040) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 43433863553039) (lf 774698305241579536) (lf 43433863553039) (lf 43433863553039)) (node (lf 92487031301390908245950482) (lf 6715389545532692463640) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 134150821412872) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856913457) (lf 90169349013516) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 131952334995486) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 918828887084204062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 140754333892628) (lf 123709622493385) (lf 123709622493385)) (node (lf 1693418338057388088) (lf 9003074038853966594068) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 303139) (lf 1135012670153392192) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 8855220876281263800364) (lf 16980091061) (lf 16980091061)) (node (lf 827459) (lf 1071957876786708536) (lf 827459) (lf 827459)) (node (lf 3277079) (lf 15838576688) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764917767) (lf 3490139) (lf 17181802604) (lf 4764917767)) (node (lf 1062952877763674276) (lf 9297942718657935556624) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 118760746303684) (lf 900825483825446976) (lf 118760746303684) (lf 118760746303684)) (node (lf 1941613) (lf 11006148616) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 783715955561054232) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 6715425574329711493144) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 891797947766325260) (lf 119311307415701) (lf 119311307415701)) (node (lf 1990771) (lf 91268994875406) (lf 1990771) (lf 1990771))) (node (node (lf 819738705199775878) (lf 1008900885470511148) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115288719541) (lf 864790088797028382) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 882795697320525860) (lf 1827027) (lf 1827027)) (node (lf 139104664527037) (lf 130851950936086) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15369347237) (lf 1135019269370642508) (lf 15369347237) (lf 15369347237)) (node (lf 105565935550638) (lf 8855337969871575646252) (lf 105565935550638) (lf 105565935550638)) (node (lf 1925283) (lf 1130537660042870852) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 107764488110136) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155655) (lf 3522869) (lf 7969885260326791331908) (lf 155655)) (node (lf 127005875364007) (lf 1135039060579942512) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 8855301942174068244526) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 15973179502) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3375473) (lf 1153055660864077932) (lf 13624270987)) (node (lf 96218744414351) (lf 900799095546380304) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 8265096218100487585864) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 891820483057057800) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 1134990677303123992) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 8855301930079440338968) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577618119) (lf 882790748645785614) (lf 16577618119) (lf 16577618119)) (node (lf 139104664461525) (lf 7969669061156398088212) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119309428007063) (lf 918841538447507508) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548443) (lf 1008911876090232862) (lf 1548443) (lf 1548443)) (node (lf 1024093) (lf 16845684774) (lf 1024093) (lf 1024093)) (node (lf 1157563658807279808) (lf 8707836070477622345764) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1335443) (lf 3547567) (lf 1153055658179723332) (lf 1335443)) (node (lf 3154468875) (lf 810727101253795856) (lf 3154468875) (lf 3154468875)) (node (lf 7822338331541218279556) (lf 8265006135112823734324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 1108016360619688046) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787525) (lf 3473789) (lf 112709673787525) (lf 112709673787525)) (node (lf 62125695672337) (lf 774702701744472088) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364644899552838074382) (lf 85221546491912) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 16509747208) (lf 7449731119) (lf 7449731119))) (node (node (lf 117108257235091) (lf 109962102112286) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407757334) (lf 1134990677303214104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 1130511268542185492) (lf 5973385289) (lf 5973385289)) (node (lf 7986913369) (lf 9002893894868871446548) (lf 7986913369) (lf 7986913369))) (node (node (lf 532511) (lf 1080963977066709046) (lf 532511) (lf 532511)) (node (lf 532541) (lf 131948912164894) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 138004682096688) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 1071957873766367280) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 130856380121176) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 774698305979777040) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333745223) (lf 8265006136212335362102) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175145189) (lf 972858889278226440) (lf 16175145189) (lf 16175145189))) (node (node (lf 43433863667727) (lf 864780748316999696) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282388627) (lf 774702704026288152) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 698136016963354636) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171696) (lf 108861046964236) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 30238650327047) (lf 138551552344094) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076653869361651826838) (lf 1080958476085461022) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627771322520) (lf 1130511268676403222) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 2056427) (lf 747680004737122326) (lf 2056427) (lf 2056427))) (node (node (lf 1368227) (lf 954873077803057219) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 8264952087519248678956) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 1130538758749208632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 2097200) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 8781695132953935151192) (lf 13355835527)) (node (lf 1062952877763625100) (lf 7822230214356251344912) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 127557845983428) (lf 9298059838636526469184) (lf 127557845983428) (lf 127557845983428)) (node (lf 68727060930605) (lf 11140382728) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 26939175854089) (lf 864774695835664408) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025196665124454420) (lf 810731501045317656) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470204565) (lf 1044920335097200652) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 1098956382188994574) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945346069) (lf 1135001675037114412) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719513) (lf 954862082686615582) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728715) (lf 16845668388) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 91270471270436) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517413499013) (lf 131948912164931) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744825) (lf 9298077842039919706156) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 140754334285892) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 127555697705016) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3309881) (lf 118760409858116) (lf 1106053)) (node (lf 15637880999) (lf 6641512492847125954576) (lf 15637880999) (lf 15637880999)) (node (lf 97926681115941660810297348) (lf 9298059828740921819182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 16510050422) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167489035) (lf 3252619) (lf 1153056760912593012) (lf 5167489035)) (node (lf 1071961176664260774) (lf 7822338300747308433424) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886822541) (lf 9298167929425630068808) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 1071964470836232200) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161436819) (lf 95662008287262) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 7822320290746845429784) (lf 31339772796967) (lf 31339772796967)) (node (lf 14966907031) (lf 972862741193359374) (lf 14966907031) (lf 14966907031)) (node (lf 1135041812513980628) (lf 1153011674492731412) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 972878684850667668) (lf 1008905283517022260) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564827) (lf 109956397858846) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 1098969578946330662) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 1107976775717486630) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3293509) (lf 129755660517446) (lf 872488965)) (node (lf 15772000427) (lf 918813493921300496) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 8265042163909842763828) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 140753864188020) (lf 16040911047) (lf 16040911047))) (node (node (lf 918813498284261508) (lf 3383707) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91882494649641645491191824) (lf 864774695634059288) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916691) (lf 10402267144) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 140753058463752) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136316053) (lf 5235040286) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015777091735) (lf 8855446045267516456984) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288921) (lf 972862741596012564) (lf 6510288921) (lf 6510288921)) (node (lf 7986683961) (lf 129752305074196) (lf 7986683961) (lf 7986683961))) (node (node (lf 4362330129) (lf 105558351306816) (lf 4362330129) (lf 4362330129)) (node (lf 8389107765) (lf 1135023662652096542) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942040) (lf 882806692436803640) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195149) (lf 13153894448) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3162451) (lf 129757942218856) (lf 1006706695)) (node (lf 90673421238059478307602444) (lf 9297933711458680799248) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166948361) (lf 8855337975369133785142) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 747680004065902600) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387271) (lf 1008895936393117712) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638579237) (lf 9297933715856727310360) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974708232082422267924) (lf 1130493675819008012) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419363561) (lf 134149814779916) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10256632915856673923078) (lf 878300894926897196) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 31339772813337) (lf 864786790262095902) (lf 31339772813337) (lf 31339772813337)) (node (lf 778323) (lf 1071941933532561430) (lf 778323) (lf 778323)) (node (lf 1711436585662906428) (lf 10066722838) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 29140078338053) (lf 1135017070347386952) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309023) (lf 7379562415175108132908) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 1130512371275055172) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 1099008059235991600) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133852209159) (lf 3195235) (lf 9003083083436616695896) (lf 40133852209159)) (node (lf 26941189316623) (lf 7527091316375616405520) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 9298077853035035983936) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 108856349163528) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3288473613) (lf 89620398850072) (lf 3288473613) (lf 3288473613)) (node (lf 134702322573477) (lf 9297969744653746339864) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 1130534357749841932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 127552879132686) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 819750794189783086) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622745) (lf 864791188308672542) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 1071946881670430756) (lf 1663131) (lf 1663131)) (node (lf 210014640521278) (lf 101166076067876) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 30239724199943) (lf 1080980466318344259) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231151800) (lf 8855446056262632734764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 1071965573368102982) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 17181376568) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 134153572876356) (lf 1597573)) (node (lf 15570616484) (lf 7526956208386795044880) (lf 15570616484) (lf 15570616484)) (node (lf 112713432342661) (lf 8265096203806836424750) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 1071975468972752984) (lf 7047274567) (lf 7047274567))) (node (node (lf 3020005381) (lf 3449251) (lf 3020005381) (lf 3020005381)) (node (lf 35737416622125) (lf 1080943082922950672) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062962225558880396) (lf 9298167931624653324364) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 1044943972181000200) (lf 1957999) (lf 1957999))) (node (node (lf 3556941843) (lf 107214463729694) (lf 3556941843) (lf 3556941843)) (node (lf 65424767508503) (lf 918817892102406168) (lf 65424767508503) (lf 65424767508503)) (node (lf 999917878626533526) (lf 1107970730014720014) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1135041811574325428) (lf 1107966880112836628) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1269907) (lf 1135006073083625524) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 1135017065582231582) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 140748629696550) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 129753513033766) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 17181491270) (lf 2483134469)) (node (lf 1417261) (lf 1080943082922557456) (lf 1417261) (lf 1417261)) (node (lf 12027736546106338197510) (lf 8265096207105371308084) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 9395339272) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401540) (lf 3506559) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3691421747) (lf 954846689523646488) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610195) (lf 1269768) (lf 64327403610195) (lf 64327403610195)) (node (lf 131407344877742) (lf 140753863868424) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954862087250813074) (lf 116561319460894) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 100617327796375) (lf 810742494416699422) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368537) (lf 1098963531162615828) (lf 14564368537) (lf 14564368537)) (node (lf 7047159865) (lf 17181081620) (lf 7047159865) (lf 7047159865))) (node (node (lf 532497) (lf 1008911880586788928) (lf 532497) (lf 532497)) (node (lf 12953559221) (lf 7084333445201925619756) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668568) (lf 12349300792) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195157) (lf 972886377069330480) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1543626759) (lf 3539285) (lf 17181769832) (lf 1543626759)) (node (lf 130304812884133) (lf 783705505234534416) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 8855392018564662329398) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 10066509832) (lf 15906726059) (lf 15906726059))) (node (node (lf 95667176464522) (lf 89620398456856) (lf 95667176464522) (lf 95667176464522)) (node (lf 64324987412517) (lf 7822203197156533583896) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530389) (lf 828747552983023628) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507124990184) (lf 1153051256375050252) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10268893319) (lf 900827139401121836) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 1008901980485435422) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 747687708499165220) (lf 1810643) (lf 1810643)) (node (lf 141304224719069) (lf 107762206408726) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10773348927598900822020) (lf 1008918479804039244) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 516127) (lf 9298023798844391161900) (lf 516127) (lf 516127)) (node (lf 1892547) (lf 1130533261996294212) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 1108019656671526960) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205138888510980100) (lf 3211625) (lf 1153056759033544792) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 9297978747454954586128) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 8265096213702441074752) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 130849266073608) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731948684) (lf 954870333587488792) (lf 9731948684) (lf 9731948684)) (node (lf 101716973625493) (lf 819738700300075032) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577667283) (lf 140747891376140) (lf 16577667283) (lf 16577667283)) (node (lf 8389566549) (lf 17181032462) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972893717) (lf 1008901984982138926) (lf 5972893717) (lf 5972893717)) (node (lf 499755) (lf 954863182198259742) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 1107975678689460260) (lf 6510321741) (lf 6510321741)) (node (lf 141304224686273) (lf 8560181053094384680996) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10847144912192639614982) (lf 1080987066810892384) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 7379517380278345973806) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1130538759688732742) (lf 7852564549) (lf 7852564549)) (node (lf 3211569) (lf 9076770962947600744504) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 1153052358839484472) (lf 286725)) (node (lf 15503646887) (lf 1135030264486920288) (lf 15503646887) (lf 15503646887)) (node (lf 1630403) (lf 864786791201767470) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 16846225512) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3244397) (lf 1153055660595642472) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 8265006115321614434320) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939107644646129676) (lf 1008916274136858696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091565) (lf 891813885987192840) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1543675923) (lf 1080953530968047640) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 864774696573861912) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577667271) (lf 85221681004558) (lf 16577667271) (lf 16577667271)) (node (lf 139104664576213) (lf 1153055654555844622) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5973155865) (lf 1135002774548742190) (lf 5973155865) (lf 5973155865)) (node (lf 1564861) (lf 918839882200645662) (lf 1564861) (lf 1564861)) (node (lf 761941) (lf 882796796832153638) (lf 761941) (lf 761941)) (node (lf 141304157438144) (lf 134151425392676) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1204363) (lf 3440961) (lf 8781695121958818873412) (lf 1204363)) (node (lf 3154485291) (lf 9297843639466133225488) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 8855256909476329340980) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 1130537662727225452) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787531) (lf 3391869) (lf 112709673787531) (lf 112709673787531)) (node (lf 62125695688721) (lf 8855446040869469945872) (lf 62125695688721) (lf 62125695688721)) (node (lf 12322920488879339946054) (lf 9298167936022699835476) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449960495) (lf 15838576648) (lf 7449960495) (lf 7449960495))) (node (node (lf 5704687637) (lf 105557613084702) (lf 5704687637) (lf 5704687637)) (node (lf 93696104730989123407855654) (lf 954846689524039704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 85222083657748) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 9002839851673342902292) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613777367054) (lf 1008906383028650038) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1548349) (lf 1135019264605519902) (lf 1548349) (lf 1548349)) (node (lf 6375989279) (lf 2056240) (lf 6375989279) (lf 6375989279)) (node (lf 3383707) (lf 1153055656166457382) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 1153056757825585222) (lf 11074117765)) (node (lf 59926672416781) (lf 7084324422609508073488) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964805) (lf 9298239976024551850036) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789404873) (lf 675621309442588680) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43432789794827) (lf 878296495001272336) (lf 43432789794827) (lf 43432789794827)) (node (lf 12282405043) (lf 7084324427007554584600) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 135250333057032) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695729) (lf 7969732107153134878732) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 17044108140563) (lf 131948912074782) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651925158) (lf 94563234840606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493337) (lf 738675561106538518) (lf 123709622493337) (lf 123709622493337)) (node (lf 1693417238545760312) (lf 9003083046053221351444) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 319523) (lf 1135012667535679552) (lf 319523) (lf 319523)) (node (lf 16980091053) (lf 7379508371979579588652) (lf 16980091053) (lf 16980091053)) (node (lf 827427) (lf 1130534360702631992) (lf 827427) (lf 827427)) (node (lf 3375389) (lf 15972810800) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 17181818990) (lf 4765048839)) (node (lf 1062944631225090188) (lf 7084360451406527102992) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 127556839325892) (lf 7822320312737077985344) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129722712109) (lf 1071946878649925640) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1140973581) (lf 810737553325326360) (lf 1140973581) (lf 1140973581)) (node (lf 93089501971846011145191444) (lf 7084360455804573614104) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771093) (lf 10403020812) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913395) (lf 828740400520232974) (lf 7986913395) (lf 7986913395))) (node (node (lf 1253401) (lf 1008913530458210348) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 900818886352863262) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 891802896575283236) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131228) (lf 134150485868566) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12148056197) (lf 116553870327875) (lf 12148056197) (lf 12148056197)) (node (lf 1581121) (lf 9298059827641410191404) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1107993270875504708) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 9076680890955053170744) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548871) (lf 3359031) (lf 8560181070686570725444) (lf 548871)) (node (lf 8486322024707295297670) (lf 684626310210977808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 900815588220796974) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 16846274670) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 3408241) (lf 9076897093423981297774) (lf 13624500363)) (node (lf 105015105872015) (lf 8265042144118633463824) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 8855392028460266979400) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 13153894408) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 1135014318682636312) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 9298023787849274884120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14161600663) (lf 891797947900542990) (lf 14161600663) (lf 14161600663)) (node (lf 139104664461493) (lf 9002686729286012026900) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119309428007061) (lf 98966985883700) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056381) (lf 1080969471201902622) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 972868789379727398) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 1153055656032239652) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3178821) (lf 1153056757691367492) (lf 1597587)) (node (lf 7181033515) (lf 819734300642754576) (lf 7181033515) (lf 7181033515)) (node (lf 8412634141899923931268) (lf 8855301945472603127860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 1130538762373087342) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446929) (lf 783709901133430808) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728595) (lf 85222083428360) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 2097160) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283283) (lf 109955995164702) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 8265096191712208519192) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972287513) (lf 891797948303196180) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986913337) (lf 108861583835156) (lf 7986913337) (lf 7986913337))) (node (node (lf 794655) (lf 1135007172595253302) (lf 794655) (lf 794655)) (node (lf 8389140541) (lf 138546787237918) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348696) (lf 138005084799024) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260681) (lf 1098979471933243440) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 134154915053656) (lf 13221798021)) (node (lf 90673421184014633310388236) (lf 7822194185559232315408) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933166964745) (lf 9298023804341949300790) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241481) (lf 1071938082556772360) (lf 15638241481) (lf 15638241481))) (node (node (lf 81604190059559036492267526) (lf 918841536031588368) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16308953267) (lf 7822194189957278826520) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 698139315498287116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662138928) (lf 118756651761676) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10256524826167014998022) (lf 783720904101576748) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653868811560468630) (lf 1135001672419213342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 891797948437413910) (lf 778333) (lf 778333)) (node (lf 2072701) (lf 7305658333195195957270) (lf 2072701) (lf 2072701))) (node (node (lf 1400995) (lf 1008916280780783688) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 7379517379178834346028) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 140749837656120) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 1044953867785797680) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 9003056061838852423768) (lf 11208417415)) (node (lf 1433647) (lf 8264952072126085890064) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 918839882334961728) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 1071947978161569800) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3288473615) (lf 878307490654584856) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593222676) (lf 7822230218754297856024) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406084) (lf 1062934733606715404) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 8781478919489890746382) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910025) (lf 1135014320024813612) (lf 1677910025) (lf 1677910025)) (node (lf 12416639129) (lf 1008905279020367902) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 1044925283906158628) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 11006246948) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905692565637) (lf 138546787237955) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197728441) (lf 1008900880974069804) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 13288824902) (lf 7315726437) (lf 7315726437)) (node (lf 3375405) (lf 129754720993336) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 127556503011396) (lf 1138821)) (node (lf 15637880997) (lf 6715299469142098378768) (lf 15637880997) (lf 15637880997)) (node (lf 97926681115943859833552900) (lf 8265060175009817395246) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 16846340214) (lf 1892455) (lf 1892455))) (node (node (lf 3020038157) (lf 3375481) (lf 3020038157) (lf 3020038157)) (node (lf 1071952929991475342) (lf 8265060158517142978576) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629901) (lf 9298239987019668127816) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368015970476) (lf 140750642249736) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7748434236364146507923) (lf 107214061027358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 8265042148516679974936) (lf 31339772796951) (lf 31339772796951)) (node (lf 16577716375) (lf 1071941932995690510) (lf 16577716375) (lf 16577716375)) (node (lf 1135041812513980596) (lf 91269397528596) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 972878684850667668) (lf 1008905279020490804) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056383) (lf 954873077803057182) (lf 2056383) (lf 2056383)) (node (lf 16980353237) (lf 1130537658029604902) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 107763280150566) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 130855172161606) (lf 1409359877)) (node (lf 11745452171) (lf 79170071937040) (lf 11745452171) (lf 11745452171)) (node (lf 12027628456416746422278) (lf 8855337974269622157364) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040911015) (lf 140754334679156) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124835161333678096) (lf 900803493189894168) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1990867) (lf 101165472088072) (lf 1990867) (lf 1990867)) (node (lf 1080995317913796782) (lf 140753326931976) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136283269) (lf 13086867486) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 9298167903037351002136) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973286937) (lf 1130522263658627092) (lf 5973286937) (lf 5973286937)) (node (lf 7852597337) (lf 130851816718356) (lf 7852597337) (lf 7852597337))) (node (node (lf 204817) (lf 954868685058244672) (lf 204817) (lf 204817)) (node (lf 499757) (lf 1080987063388209182) (lf 499757) (lf 499757)) (node (lf 123709958095064) (lf 1130511270958104632) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244301) (lf 972885277557686320) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3375445) (lf 130857453863016) (lf 1543577607)) (node (lf 95119232770189) (lf 6715398548333900709904) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 8265060179407863906358) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355938164705535279146) (lf 82466593488904) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 783705509597364358) (lf 1008913528579162128) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638579221) (lf 7084333434206809341976) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 747682759690207244) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419347177) (lf 17181016076) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 100615582834835) (lf 819749701120606252) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655861) (lf 900815587817930782) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 1098963531296833558) (lf 778315) (lf 778315)) (node (lf 1711436585126035516) (lf 1107967979624464406) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10773132750418740527108) (lf 112155421147203) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 516151) (lf 7527136367765052981292) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 13154607172) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 1099009158747635760) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852274697) (lf 3309923) (lf 9076870059731589120088) (lf 40133852274697)) (node (lf 61026184060967) (lf 819734302253563920) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 954868679756595264) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623630434348) (lf 393224) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 3288473609) (lf 83568118751256) (lf 3288473609) (lf 3288473609)) (node (lf 134702322573461) (lf 7084369463003828371480) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 1098963530625744908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566579) (lf 129751902421006) (lf 8389566579) (lf 8389566579))) (node (node (lf 48929945346057) (lf 900815593925050414) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526425) (lf 900819985864507422) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956932425629850) (lf 1130534359360454692) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 210014103650366) (lf 9076626836764408348708) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 56628540203047) (lf 1135023665269669972) (lf 56628540203047) (lf 56628540203047)) (node (lf 140750441922748) (lf 9298167914032467279916) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 1098987171132375110) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 8560262128882793775160) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 135253084520516) (lf 1138823)) (node (lf 127555698213028) (lf 684626313432203280) (lf 127555698213028) (lf 127555698213028)) (node (lf 125908377215173) (lf 8855446057362144362542) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 1130537661385048152) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167489029) (lf 3539321) (lf 5167489029) (lf 5167489029)) (node (lf 26941189365777) (lf 1134986279256702992) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062970472097464460) (lf 1008922871206674510) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211051) (lf 1071965570347876360) (lf 7584211051) (lf 7584211051))) (node (node (lf 3556974613) (lf 100066497314846) (lf 3556974613) (lf 3556974613)) (node (lf 30239992635415) (lf 7822338305145354944536) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568621060246) (lf 698140415546802196) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2023543) (lf 140747420860436) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 864791194952532022) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 112155421147166) (lf 1400987) (lf 1400987)) (node (lf 6510338127) (lf 140754334040102) (lf 6510338127) (lf 6510338127)) (node (lf 3449251) (lf 130853024677926) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 8560262136579375169606) (lf 2483200005)) (node (lf 26941055131685) (lf 1134986279256309776) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503794375) (lf 8855392017465150701620) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 1062926485121237000) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 3557187603) (lf 1008889885857398808) (lf 3557187603) (lf 3557187603)) (node (lf 48933972369429) (lf 2056200) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974385) (lf 140753998102536) (lf 1974385) (lf 1974385))) (node (node (lf 7822230218758660702340) (lf 123156241842206) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418983) (lf 819749693805658142) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272265) (lf 1130537656821645332) (lf 15101272265) (lf 15101272265)) (node (lf 1693418338862825560) (lf 1153040261795479572) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 794641) (lf 1008911876090257472) (lf 794641) (lf 794641)) (node (lf 12953559213) (lf 7379481350381815316524) (lf 12953559213) (lf 12953559213)) (node (lf 140752589652184) (lf 16845832248) (lf 140752589652184) (lf 140752589652184)) (node (lf 3277077) (lf 1044943972181000240) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 130857722298476) (lf 2617368583)) (node (lf 130303739076749) (lf 7822203192758487072784) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906183) (lf 8855446061760190873654) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943819) (lf 972859988789870600) (lf 16040943819) (lf 16040943819))) (node (node (lf 95667176464518) (lf 83567380250648) (lf 95667176464518) (lf 95667176464518)) (node (lf 31339638464533) (lf 8264925054926368129048) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 1130504670935449612) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753663541484) (lf 1153055654421626892) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12282175639) (lf 918828892922937388) (lf 12282175639) (lf 12282175639)) (node (lf 3825639449) (lf 1080959575597105182) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 90170355744804) (lf 1810635) (lf 1810635)) (node (lf 141304224719037) (lf 108861718052886) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88255274414894044026257412) (lf 1080976068271767619) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 900814488709169196) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1071964473856475204) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 140753863868464) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205143286557491204) (lf 3309929) (lf 9003083092232709718120) (lf 9740205143286557491204)) (node (lf 61026049810471) (lf 7379562399781945344016) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285601153092) (lf 8855392024062220468288) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127639725) (lf 134148203610120) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731948684) (lf 1008889885857439768) (lf 9731948684) (lf 9731948684)) (node (lf 134702591025317) (lf 8264961083723387158552) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564352151) (lf 698139315632504846) (lf 14564352151) (lf 14564352151)) (node (lf 8389566517) (lf 8781623034677966864398) (lf 8389566517) (lf 8389566517))) (node (node (lf 31337759285257) (lf 1008901980485607470) (lf 31337759285257) (lf 31337759285257)) (node (lf 516147) (lf 1008906378532012062) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 140748495478820) (lf 8389402717) (lf 8389402717)) (node (lf 141304224555201) (lf 118758262374436) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 12282355879) (lf 1080987063388209219) (lf 12282355879) (lf 12282355879)) (node (lf 581699) (lf 8264961095818015064110) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 140750777180230) (lf 7852564517) (lf 7852564517)) (node (lf 3244337) (lf 9003056044246666379320) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p32087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x148a89dc07322754826259851ea40f1ba430885eaa40b132420a50bf880a42fa901c039006a3b1241fc3ff0876053c38e883ea403189421d51ff90fe47f603f834d90ce1ec21a5c34b07220d3202ec05d010a004a44ac71505961a6a3ddc8950f7547ee00c801502c947e60e381fb232e01fa8fbc1530fd21c7644587c4862301b4221430d86220e2418647198b1e461a34dc71d0ba61c6234bc69b0ba21a5a8fac5930ef616ea8f9c8ad0fe7224c3f951f18dfe1c0c64051ef8f0a16f28f6c61503e11e76156879ca3d7196435a51e98dd2184438b51e78b261e128f2c3e30689478e2e785d10d69478642388a9109d477e06286a51df1474641088808fe347443f841db838a00f412481daa3bb1ba487c51b5821a04fa760d1b51d8203d477451db810e035a8ecc087016d475e3a48786a3ab1ba438d51d39f8a3f1c3608fc2a3a322a445b51cf839a473631d820ea39706dc0d58ac0a3930f8489751c7872609928dfc4050b1e164421945bf837e46fa2dec5bf0ab616f28e2c8bf103f0e14416881ea3870ca48e0c8b91027227440951bf836e06ac55f51bd8b9e1ad28ddc729068614728dcc3e10d691db60df876ca36f06f40db81ab156946d607780e71d9146ce04380b4a363067c05a51af810e0362179c2f3027146b60e782330061462e02d918aa35742741bb8138a35318ac35951a7863607f28d2c3e107e1468e13786b6a0f318a421cc3ff08713ff683c87390e6e3ff283cd0090e7a41e28d0c2c70749467e397872d1fed46761c6839f04c5466e026813aa333073431b85eaa32f1ae43d4519580fa45de3d487918f2245da538d19514e21bf453651958dfe1c0c552519380fa1f663ec919191461eaa3ffc8950ffd463e32281fb0d7221ea8c6c8a10ff5461e2d585b6a2f345e48c3807ca3170ffc21c807d231320e48c3c8a10f514616010802701b1460e3958e16a30308c4149517f899e22ac42dc89d10b545f6544917b835a28f2376c5eb0e961bb42bb517987fe45de41c843aa2eb11843295173954e06ac5db41df838a44740ef5171879a0faa44dc8ab0e861e7e3cf889aa2df15fc3a8516d87fa104a8b5c8a1107145a62b185750935459e0e281daa2cb06f40db8b0ca2c703c407b8ec89e1305e40b781831e11458650781ad1431457e14986b69963457c6588169195d457e0bc816f1a3d45763158652a2b71c443b55159821a04ea05ec4710afa120205cc0b9002e02f28abc5950832126a2a9c70d0e0e17aa244c3b90ce61d5a241c4830aa61222294c57b0a5216ba3b6c1b7037a2c2a1fdc5990ed9050e3a4876b0eda1ba430585ea827b04f400c814287f30fec1c383f8a2ab0134216479580261e543c95153a14621a28a8c6070855453e2fa81daa0b70b3c1d24ff3858e0d1a7f6c04d027d3fae82d8feb1fda1cc47f9505ba29e412439a905aa29f1cf43999050a29b0f141e381f0a29710140e5804f0061452622e9140a28f183424884329a3308c41314d179a32345c2bb51458c2a013c217483590ce20d28a1c8a30fb14506317913e8fc304340258305027d1e6e3cd87e08123067c048513f880e110a89dc407227542de0f1803090a342dc428513d8cb21aca89dc63d088544e60e6820ea26f044c0b25135821a0592426c84d116a21a2899c12d026600c2898c5e10e2d44be1188298a25b1654278512b839a18f410747b7912a1eda894c3c107ed449e45a884c8f7f222c3df4887912a221a406c6e90e291e963d2880ca24b164c1e291238e921db2419c8a31061003e00780010bf219d42098887112a20ca3d0c7a110a1448645487f0a23f4294435511d906a219c3ef511b8b32128288cc3bf21c5445e404889d0f95445641888a310f9444e0cf80d8a2231bfc1da8754a21f196434950f5a1ea1b32886c809113a22aa885c63322061ca2459c8b3116a2012884c2310529441e3168652a20b173c39451038bb6178435951018b9e174435950ff8b4a42b287ec7a3115d43ee049866521c543e63198728a1ef1b3c87ac8b3116a2232448c7a11121427e1db909e951b2a340d58b94a1930d5c86450f38eea43c685188a4a1df22dc85290daa1db16943508770a1d70efc1f850db8766436a874c3bf06ee0fc284dc3732135439e1ae83eaa1cb073c0e883a4a1c708c413450e18fc6228441750df88ee15da86ec749078e1a3c3b750db8b1a1bfc3aa50d9879643223e4c8a90f91435e0f083c304c5201e4548806a1ab10242058576a1a70af417550d1884e00c2867c071088543363368250a13f16343368756914f0b1c3d3c23107860e923cec3b90cda1b34446888f0f4e1e7442688a70eae153c84f50cb837a06b451950c9857a0ca2863c36f033143162c68754a18704d40cd50c18c0a194a85fc61108611aee3eb86b991421f8a06fc6b90bb21aea06ec0dd003e037a85ec8bf07d620ae3d2882a8ff31e943fc50bb8d461c8c3b950b98d421694391877090e71e4443985cca16f224c45d50b58eee42ce14388bb0fef224c3fb50b18d4642be2d48776a15b1a843bb47f5916a1fd2855c10d006142a625984f2a14f1b343ab888f214b22a445347d3916a1f4a3eac8710fa9428e45a88b2a1430e241a3509f8aa612aa84ec37121370ef41f847cf878609923d1c7a30f9d3b4e7688ec90d863b4a84cc4750931425e331839f0aed) (ReplayFast.packedGroup 6 0xc28bbd22110811d960758ee28ebf101c301804908ba171624a842e8a47124c24685768a1b181c92c433f8a1a15da040cf81067e0202274c15f03310d062fe8f86867f171c2e0875f22ee48dc7bf8341067e3e248bb92371efe085439a8f74882309bc189820e867f17043af9177246e3dfc2e3833f06833db402c84e8867f148c3af9177246e3dfc0c48001236a1eac4518831039a17b43af91770c5e101c6b68d6b0ca611747bc803b0bfa3e1c37485eb0cba1044394833f06820e92208c5ed0b8a1d9438b8715078612ec34b847b082145de2e08f7b00b6469c7bd875f0bda46448ca8f6d22ee3de4202805b0bda3dbc90d807d0066480c24a921d085d486e2e385c10f62219c3f581fb04de09dc7c291eb8da247aa8bbc05b007645dc03e520fa4723dfa8cac523039a3dfc7bd805b241d464602d85c50b82491c8ca475f9f0617e47bc8405232218bc3af5191a3223dea8d3c62d249e486a8c8c05b1f0617e47bc85f71f0e17b48c88f7f22ee061400051778b8a17048bb5191880a1184271881508623c4402481a11d890d8e45188750b990c0e01380ba81033e041818363246e3dfc8c88f8901023dd410a8f6d038e016431384e989d21ec443387eb03f64944137862f1ede09dc8f58f848107189c8d34081a46e3dfc8c887351f11000604080010105464691b8f7f0c5e101c9298f6d00b213a43d588a31062495c7ba84eb2321496622e8652a4a7148c92c805724a5496691b8f7f09d21eac451883124af18bc301873b1f163e1c36b92010ca612ec22e8f7924ab0ff401d8414a4a31b4492b52438da218ac35b522f8da244f21b1cf8106c60c0a907c18901021ecc4108843245e083c90791b50ca548be31883ff087618847c286d10cb207fc35b522b8126040a40ac40524850d8e7bd805b06c63dd410a8f6d038e18a440a923503f60c4c9179247243618b47c586d72456495a917c05b245e01f2919c6d10d6d205602d83ff24150d8e02d92391efe491c03e87b31042210c1b192311ed90d8e02d92391efe491c03e87b110ce200440a87b31042210c3d588a310620ffc30181cd0c620d8c1898359041e09bc7b782b1056e08f435f91751ef2104c23d86950cb248ca1b1c631248e0ffc30191b522ea3de420a8413097611ec1b18f890e5e3e1c7c5875b2427484c34843638c6246d47b7924706c605d42858f4a86c70ffc30191751ef2105425d8f8b24023e1c3818362a4031ba43ad8714a36b1b5c7c543039f023e0c90092371efe0c0c7b6805924a23dd427487ab114620c492a914108ba3de41fe803b082a104c90884c909d612ec23e8f871e223e247628301064601147a5818b2369495e7c282771edd13ae1fe84ea89d3101c6b68d6b010201f40bb8181006600ec9018f4b1e223de422e8607086210bc25984e9091a14542bb525580b2071c3d587b11146219c41887eb03fa17243138f89228211747bc84eb8076105490884c909d63e1c1808f10a4a348dc7bf8059031202043d888670fd6016439a8f8b1f12494418c92538a323d2a928c1c703fa07e4311826f1f0a1b5406f43038606148e10a8f7486073e0c1818f6f246e3dfc0c4862f227e11743278f790076020c3d587b11146219c400883107fa148a8eac239074946467bc875f88ba110a3aed1911061198601d921089d700ec20a921109763e1c30291d486070c4c91b8f7f0312073431784070e6a1cec7c58f891f0e0d0c19f83410c0a1ba47a585eb00ae02043d488a10f82054c3748d6d1ad6041c78884eb0a1a144c2bb8661074a0c0c3af871689d713ac3ae8714a483071c313832303f948de317840708be110a900cf811ef649047c0805b248e01f43d888670fd6480418992351eda49443108f85246e3e2a928c05b1f02493e923917886c70fa41b15243809a490a91ac1c70c5207f2900c05b248e01f43d9882110860ffc90092351f11148e1f48631039a3dbc107826f056e0ac435f866f0ca6148c2098f78a49b12ec27284151ef148d67c59235249618847c286d52205492e1ff843aa48f00cc01d8037248d4926040807d02d600cc01d92479e223de42729245880a181c921c461086145662729158a4833dec7bf92391eea490410a8f6ca4833dfc7bd805b030a48bc040523f90ce1fac0fd82771f0a48f636a8f8aa47709d40fd523980b60ffc0c487350e7602047c58f891f0e1ecc3748821108648c47b69235087618847c292378daa07fc06f523587fe43e4919cf850c4210ea918c3ff0c5210ea917c629245b0ffc8bb521b9ef63dfc02d8f89244e20e445087a9243548ae31481c707fe43e42f086b5087609bc420922103f548a60229158a44f0ffc9005225802a009430884e30861488e272813a907720cc41d522190ce1faa90fc63321f2178435a45058bc21af2004c50509fe15da003c06f1eda01c47bd862900d23b8c0008007001209d40fd920ba4161fb290ec03b1ef211847bf84452432486e0c28080a43303dc7b7521784ee07ea90ac6932427178438a521187fa17f42638414a41f080c0ff846508d6148e7b78e65088a11742308f7b1efe0ffc02d81890a463e1431080f7241b45dc040520b9042210c21d42e385c604a2291ce651efe062402d8f6f05223b8c07680810f6620844218e6500b60ffc7bf843b0c4a3e2439486e90e763e1a290c5210aca)) (q (ReplayFast.packedGroup 6 0x1e2002c00500ba01647c08011080e001c2228d6d1ad60c8c7c484431efe11540bb8f790c0e10e435f8f6f010200540368431085e3b8c2ca80ed04ea140c289833e8a0712342458ec524063e0c03c82470f620acc433880089bb18bc222913e800b00147b7427989ba15da002cf81002218bc2038007088a140c7c482791efe00142fbd0cf1e95001602e81c700b2189c0fe87e911161f143f188a10f52001213cc05d038e01642818f890c4e07f400885091e9605bc7c092470fc622843d4805d00b209e2281c01100ba01640e385191e96110c7bf808100da3b8c13a81f90fc61fa4450888b0f521f1402e8059000b00440bb808100da3b8c0768079000a054a221c507002101767c080110c5e101c003844500ba3db2208c59509e502060088007088a45047c0405d80e6110a008ce650022014c7bd80071f02113c2258f7f1ef2491c1078f1100ba185c318862b0c5a3db47c28f89038e3dbc13b82b703f63d2c3f1806911423b8c3d480ed082101767bd800708963de42278f7f00223e041078f11248e014c02e82151ede3db431480811f120adc7a580691dc603b42e587e311421ea420840818022014c0038f7b089e3dfc2258f791f021114303865300ba3dbc10a8f6d0c52009400a843109b610bc2ca92251f0e008c1ff80811f1513ae451888484f303dc03c4081838e1afc23d86071ada1b5436b8f851f0609dc32a85f703f61f94451888510ea19d42e682470dca3b142f5848d0a06425a02ecf75000e3dec2278f7f0022014c7b7821900de01ac7a584eb00ba3e22008cf7b000e004413c80808b8f22843dc45c3848e17e423e921a84f33dbc0038f811cca016c22592471ef2083c78882790c2e18c43158f6d1f0a071c13b81fb0fc622843d480f7082305e403c42b780b605ac08382b684f339947b780f71ede39947c08007088a112c7bc8607042a3db431481c70ca6083c788924700b605e413c42c5a31a0aca15bc32323ee48d213cc079247e1ec2040c0811efd09ce0e3924e802300447bd420f8c0e083a008c0110431031e123847d014500460638f7f0022016c73240c7800e02062278e6480bb3b8c7b78f810c6207347ba83ff000e1114225924701da05d47bc8079080a181c8ba87ab11461e4c3da87bd010210c48a88815009211ec7888ec501fa041c042805d0146234412381271f06232433c9207061900467b78f811eea031c2858f890022181492940119f023dd40038e6508963de4008817f1e22083e2728814802310147c08007088a18c473292470ca61afc0e68f75041e10c48a8804908f63b1407980790f561ec44518867110a1ed4401880107d20adc208872f0d7e3e2c36b86d51f063e1432a82470cea19dc15980a30572170c2e383bb04f209cc862801106ba2294162850d916a205c1c2420f841e3dd2275c31d000e11147c0844b248e05d47bc84050c0e083c218881500923c44762810701e6054c03c82e38f8a222c3d7420f89c6494a063cf6f1e963e0431881cd1eea001c2228e650896491c0ba8f79080a181c8ba86bf01ee01e43d587b10f52228c43388a10f7a20043e08081086220540248ec5018e0c4c107826f236a495c15940c79e963c440838f751cca05d40a94081897613942718f111f0e041c17140079f020204003850d00da3b8c73280711e9601cc7b680531ede48347bf817701da031c00083230f561ec47c488a310ce20c43f585cb0b82188c2758f851ef248f421c520d9ede03b492487b110ce1fac2e586272417141c7c4450d80e201cc732805300da3b8c7b68f751e9605d418c80c71edd10e6317850c818f071c07682750002465c0fc40079f02020473280c71eda3dec3148439000e3dba3b2c3c3061d001e0348ee300a603b42e587e311421ea4003807c8b97071c91d44399cca3d2c0b780c71ef63db431483ff00a610ec41c88a10f523dbc732834181ee0002063c2151eea3dec0298e650eca031c7bf818906823db49058f4b00d23b8c0758f7b0c5239941ff805324190d06732806b1dc603ac7bd8e650eca031c7bf92391ee9031e7ba8053018e01bc0348f6d1dc6491c0c18629241d031e9238f7500a63d2c1a080c71ed90d060ba925a818f3dd47a58175248e0ffc0298015004201ac77180eb00f61eac06388a310620d0409d44378c061964368869486830d04926414f8c42129421c40c79e22041c0358ee300a61ea445087c10f66208442187ab11461e4c1ff843b029e10dc2e580c700251d960ae8764a41f47e413a8f6ea4170ffc90547659ef649747a58e651eea0ffc029920f0eca4942907ce651eea150c907525da4ba3dea92dc07f232e496a92ed25d03311d960358764a4bb3d2c0b38e651eea014c923807f0f62219c3f5925b1eda01ac7718f6f01da014c7ba8f4b02ce3994923807f0f62219c3f5925b1eda01ac7718101034a28ca92dc319246913e637487288103020473244f589ea157427c408380ce020a92cc3bf04c5495e1238f82907b101421840d181a21eee3dd883ca4a71cbc7c352519eda482e0e386290632482c0fe524f83f60adc8c6d18d0fc5489e1c58292a4430f7c1a2838907e1486645087c08103486404045c5880a01242e2434189ca139c1a08f78a43b0c04273871a8107489c8bb81c70105486e32a8674a34f0c0409e5195820e054a8c8c5dd0bbe) (ReplayFast.packedGroup 6 0x49d61d88583014249ce09381a2a4e3163c2dc526f86ee0fe2429c5390b711fe63fc8852a4db1e7c455526b8e3e1dd2934c821115d499e23c8576a4cb22b44248484a4c7098c11a8690a4c313cc277925f809a35aa92ec60b0e2e17843484f4f87ba069c3ba81450e3e0d22735c1ff0525396e05084849cab0f7c1b683f480cb3d3c72d806700ca395272dcf4f1cd6018c72d4f4f80ae016402d8f4ea45b48b403f525b8c0200f292bca1f14260334507525380aa03b403c525182fe45643ec8000a15701a4855524f8c5207ea926c85709ad492601e80f32325491e1d2810f05a148fe0358f8aa47b021c081523b807203cc8c99206a4730a44070523581e200027c1cf830f5548c603687c4a437011c0814f75899a3dd20ebc2df03ad46ee30a91baa42f1f640ee5215847a040405c520f8dd60b42906c0450281482e024842ca40f17d401e52058c2a013c219520187be426a8fcc61d08a200e48fbc5f5087147b601d807ea3a317842e8871aa39b17d430c86c5225600f2072c03500aa03928ddc04f107910e621c807c8a03140427d8576825304a40ee51b589ca2202264c60109913b8e0268ee28a27188c289519f80e245028c7c60122d9463623a8662a3130b1c1a444a38c5e0c42094c4a3025145d603e919703f501ee02a814f231201ea8adc3df213944568b691150c8900f601e824322cd456602082df03b9455616383e3069145462ad851ea29f02bc24e514d826a42a28a3c159022d45161f0909ca257450c43e86448acb15942db50dd8086180426482df21b320dc3cd81dca19f019c3148512899313241a150cd88a643127b6c62b1ed943163009167223a0d0a0a3c1470025425e1df83f10fbb0e4c13447bfa38a1dca251c7bf0fb9127624e855f094541e6314806722d6492a7c5c2910c6e44e213cc4e104f13e261b683f09f0f0f7c1f948198fe62062068c061029e09ec0684f85858e0c1a7c1c83322d93e0627684329eff176434847678b261d9a7bdc58f09e13de62c88498825f04bc08b4f758bfa0d0a2b3c5670b753dbe0d78c349edb1b543294f4b859a045a41dc83b24953c462b385b69dc713b485f4d699ace35a42bb47978f2e1faa762cd6d0be6010443e8833068509ce0d682728863017c2184e658c3e07ea6b6c5f30c8922868bb88a6910b22844424d6b8c1a10ba45ad10122b922a63c083f8914722dc852909e9143210c3dc81fa913b2c2c0d68abe9127019c91848838c7646ea41fc065107d21e602c91f88f27187c3c940818bde020243bc74d212d21c61dc90cc90df015421845c38d86170a179c10f05e5219e395919e90cb07148a748638e92456a430c60722e907660e281d883af07140eb41dd838a077220bc3fd082d20b61a990d883f3071c0fc41fb838e07ea21ec3ff087910ee229843a8fa320b43e8481d90e22072425c87110dd2086438884a8f3320843cc47b390421eca3cbc8670f2d210643388409093224c4244809913a202232bc8a90cad206e454881a8f1f22a43c748479152211a42ac8b510a9203e45a880e8f6b228c3da44b1914212c2009c8a10025195e44186568b9b21e42e6485f90ee17322acc8630ab1215642f8558903b21942ac481b90c21562258c85509610e1640d8384903320741c2478f90320e12009c78f00251e5e3cb80128f331e6400948d18eb6182c90a414f80c2053a464c5390e31229e03392348623101c188488b839647b20edc5fb03b52216033907887f71d241fd4881880a455243ac3e121d521660e5914c907310148a34831880a454208bc19d022d1bce3a586f28477073c11d4479881211e20f8c1cb03e110b6202842c8867101421946638e9a198a3b5c7490ed51da63a487688ecf1d243b342d183a20b423b7c7490edd205e1dd90c4885f1014217442b880a10aa40ac0732255200e20291448fdb166486e47e387320e4c1a3426d8966146a133c267071609b221dc04108751f1631a913e8f83196434845c58c1a17123dec3e3114d1ee641087ec8f630cbc1d247af8c66141487c4793838e09dc362918e8f230ffc3c8887a8bef22a442c443b87fa17cc9024415838e0a040fd434387fa10520fec1c703f90396072807c867f01bc0e68343239900160028f6e800f182c90040058bee399400380050c7e08740028793067e3dec21d863d000a1cdc27c8f8688771ebc002433f800a11641ff861d00b610ec0c2833e8f5f0ce43c9c7311f1119de01b818100fd17de00280070e7a3dd2289c1c7242d116e89d834a8863187c2e544138be618643628644800f001c7bf418d81e601f2003c0071e961424002863f0446001c7a58e651ef6016c00284510c3a0ffc0c68413087620e445087a902f23c4407b807d006600ec8ac8f788827016c21840079cca05bc003434181ee01f2003ce6500ae001400384450682116c7bc83fd0be600ec03f87ab0f66228c41088311102104c23d920b000a116c7bc85f3088a186c322872b0d7e1b1c3628f8b1f0e3e0c7c2860b0a0719643ad86908683001c2228e6500ae00147bd83ff0c3a0d0221cc7b323a21912003ce65000a18fc10e8439000d110e8e887b28873015c218c00507fe1874228834188760cfe0028451107222843d4834081031b1c32240118eba01fa003d13b1ef500167328f81002218bc2038007088a00142fb405da32e))) (q (q (ReplayFast.packedGroup 6 0x16341dd83bf253a21d41f888a916ae4ab41ef8b9b0d462ddc3918773116e42943ab8665256602bc84b529d89822e1494e92bb86d62dda94ec4c106a22e1495d8ab7253a4c6e1b88b66a53b163494e530d89822e1451981b7156e4aee83f8b9b252b0ddc454507f877e0ddc43a83f116ae4ab41c883df0d462ddc3918773116e4294946881721b641d65cb86f525b62d9a635d15b24f22dda624d0f50d9a155c95d888e96070dac1f84a1b8b4249e2405c7230e8513060d48a1b101606b458192b50a821302601d0f3251929fe1e392d0898306ac53f92b50982300c63585bd0ef60f742d48c6d077616343aa88a521461dd493c871f1892057c2d5851f0aba16da619c5910b6d300e2608c031865400e055933a986731b41dd858d0eaa229485190ad18c9300e35f84c10b2630cc6318c650b1611c42d486a1215a22dc45d881b0f4212bc25384ab086a02fc0668c03046216ac28d851d02be4a542e985db0dd2440c329907520061cf483f5295a1f2220c14b44c1898231b437a86ff261a1bf498d8c28a15b169c1ee90ac89831bd41e3859325a230cc3b78c6b18c61994632858b08e20f742d486a10eee22dc423881b08fe4a5425784c109de319a99cc223267208629a0c1e1060d4c061639300a67f18c4329533d8d461dda99dc0a500614ce631882310ca6180c132533783c2086299ac2c7061530ce057868f18654cce11883e303fe0864110829503ca4572998c7d3034d4cbe38f930ea65b183441e52a5844a4a92995c70525ed202e0d6880aa653229485193278b5249e2936c5850e8649b43aa53258d4243d2991c56d093d4c86934847ea63f11c423f480b94364ad450d880b261a06a49838b02a63b4c3437a86fd2637319c09a856509e54c362c7859318ce1bf4636480b943606a4581880b06ea30a2405ca1b03522c0c4058c67256a151c1d98a1b18ca169c98682bd03522c0c1ea83510e461dd445b88b9100e204c1758329023205140c9480b8b0e286c98682bd024e0d440d583b314fe0bac40593198f464c4298bc1f3064d4bde1da92f6a62b15042de52d18b264b42989c7230eea4a243a05311a456068a987c15f0a3d4c3650d92b7035a0dbc624530b896a045a984c0d505254c1e2a09186a5a31dec96853058ef616f2981c8a522214c0697d81e10446086431890c0a5ff169c06681a6a5ef0bac40488ab0ea94bb61bb8198951f06bc0d58a8e94d30cfc1104a1b877e4bdc53492ed07e20f7c1c983910d7e0fe43c185a907ba4bbc39187751172204c97e8f6f06ae0af450d83270c7e07cc11052fd83c24bec97cc75b04c9286e1df8a6925ee0fc41ef92ef0b520f74391877511721e7c409839114361d143a085270dea4bec97c8f6ea5f7078418452f9857a0ca40a28198a5ef0ddc50d52f5877e49fa978c4b30a394bb650d926f14d24bd45348a1b25da0db41b992ef186a4bc297ac77d25e706bc64952eda5e24bb41df83f107be4bbc61ac5a924f222dc85281af21b630d2976c3bf07e20f7c97792ed25e306bc64a52ef835e314a976c3bf07e20e442d49279116e429494681af191b323440b81350dea0c2a534ca1b14d249ba975c5ab0a8216e2974c5270b7929a650d837714d143be64b8c55186e43bc93c4a698f021dfc2d483bf14d2325c1f8839107be315493c88b7214a205c86d86f50dfa30dc1858135191d29a643a85a907ba29a45888776a5cf426c971c13507220c2a534c8bd0faa1dfc2d483dd14d206ac54992e3034e4b9605f8100a5c70514970c54103314b6623884aa94d322dc8528a69077616343ab8665212d30ce788849e94d3024c45b90a50f920efc1f8839125be30cc05783bb0356205c86d858d03461bd496c8a68a5bf162433592dd87761d5a96dc135061530ce85287c9102e436c1dd858d03461bd461992d982320c2a969c06b00614b3e35190f496231a8c3508c0e943706a458b81a9259e2c641df83dd0b5206ac50d92d316220fdc1fc927f07be2b6457c80df0eee3f6c45c8813116e0d441b8872315d20af41d9878f25af09c41934b11a5a61dfc58d83bb0b1a1ddc45b90a50eae19ac58892d5815e040a969c6a116254b3e1df81a9162e1e042de92cf1636164c968c68722454b3e1df878107ee0f7c57c8527115216a49678b1510a7163c42952cf86a24b3637e92c8962f06bc58b52cb915e212c2d752c98e464a2c93c516fa4f21bf445b90a522dd4b1e1ad872324f21bf4298928aa58b1a24961c0af04d14b062c29110a57f1c8c19452bd86021a6a643c0cd190d43d687a8776a577211c24252b7a56e4ae60dc81ad156d4ade58181a917094ad60d781ad18d14ace5cd866b17254ac6336909f23e60932957c7f705054a0615e9280a55b0f6c1ee8b56a5570f0493f485190a2129a954c5a5254f11c494b52a583a6098a951c6ad0eed4a8637f81271e914a7e2ec8652a53b0af41da86ff2222047c886d10d05d54a6e45b9299a14a444294bc77710a212aa8e3d1c707e14a5620692950cca11fa94ac40d100612040498266a527024c0d152918e461bf42d283d70eea43c440b528f8b0a1bf43aa4e5b8ce6396a946c6fd102d4a2e3a192898f3e22e2943d0f124f1208641088bca50b207445e528390b6133a940d1c50ef149fe1f083f6a4fb428c93c527b8b4a49e61eb92778e461dd2429c5ab10a5) (ReplayFast.packedGroup 6 0x434c55b41e9913e0d441178b9b125a2e145ca889f045e2e6c0f48b9d125a2e142bf83510b422ddc5b383bd18d622dc85281f696ef0d448888357114a2ddc85183df1f120e241c593390eea1dc4956869d2689227e1178b9b03ea2d0c0f48b9d077224b45c2889f156e4aec5cc857f06ee168498d88a5115622bc85188090f4649e45bb83df07e2426c1c58b670dfe06fc519934905de0464093819b0a7a2e5a9a4c1d3043207fc95681032692024c16d81a2a6731c7c0af8348a63708bc5cd892d170a07a45ce889f156e4aec5cc83770afe44445b383bd03ed4aee94a8ab6913f08bc5cd892d170a227c869c1bb172b22a45cc48a3a5ee43f40d1489f925a2e1495d892d170a08bc5cd88a303ea2d0c0f48b9d07721c8c98d811f0dfe0af444f48a38a6a14c45cc8b970f02214a117c1f5168607a45ce892d170a08bc451931a96af22e445592790a9e1d5a451c3510cda0ee437f8753115620241bb836b156e2ddc08f90d2845f07a45ce81f5168624b45c2822f07e20f841ef8b7711461c8c5ab422f83ea2d0c0f48b9d213e22943fa90a3070e0e241178b7726720d1c38f90ed17292d5e5ab92ad0d461dca99cc1f303fe2d5c956822705424ce29a4d0a30a1a1ddc113869d16ae4d160ff8294845f07d45a181e9173a427c45290a307ae08ba99dc2bd07ae1bfc1ab872305d21d0419381d30c7e07cc10d53338f46068a0f4c1f516860edc0f450cb8efa0fe20f4c92d170a0f040fa8b4321961dfc3be8b99173606ec55b934516ce0dcc99d83f122b60f241f08b7716ae4ccc11386a3116e22ec3c787f7050607cc18a821904423eb40f48f6ca68b24b45c290cb0efe2e640dd8ab7078207d45a1837726894d1e2bd852b0b5d4d161f88f8907920f845bb8b5726660af411391c4a6770a841f883e116ad4c061b983f8a197432c4968b85078216643b586f526022d5c99d92ad125a2e141fc892d170a0d441bb837106d62adc5b38b770e460af43b988b71172201c3cf82eb02fa1d0a9a1c0df21054c069558b84a19724b45c990cb116e4c045cc8b850efe0f049598b7707ae1c8c1fb83e116ae1dcc99dc6ad17294ce63518282a603432c45b892d170a06ec9808ab6a667168493b530187823e2450d8b76a19707d45a180a1125a2e1442393010efe1df45cc8b9b0afa19bc865530f844e0a841285301925a2e141fc8377156e4c042c981bb17314c060fa8b43125a2e149808b99125a2e141fc837703762ada980c7c907821dfc050858b03460fe41bb8ab7023e04845b38863172d4bde33985890eb14b8685190fe925f1624244492d925a24ba95cc36f0431439e1c1823f05d1432e2428471172941fe2388484925b4ae42a081f516860eac4968591172602842bc8593173a122445787a3034604642c78b9724ea2d9c95c907586ea066a496d307257120a62d585ba89830f441b1c6a10b4a43d20fac1f507ce4adc0fa90cb03ea130449784c106c60d440fa83ad105241d45ce858d20fe205c45787a306de0dd45bb8b67057a24b497b9187024e163c5cb507f8dfa2e5c498c58f260d24b62a38b970206049c9494829898207d45cd836306a20dbc1ba8b7725aa2d9c4148b92913f0bac3a187a5113d20a62c582bd0796059c5ca8723045e1a842d28471116e22e445d881b10261e844168327094e042c314883e86c713040fa836320fe2e7499c81c1173220a41e38931125a040a269c85b09a524c61ae930116cd24b62c980af1726162c04983ad125a4c3c5b389310232049c0cd8547172d24c61e381a30f96202417582e70dea074c3b7822304321a3499f492d904a1f240d181190a82066a414c4c103ea41fc5ce933903822e641e38363126224b4970933b012602bc8018b930b160dec1bf82bb17364d0c5b382bd16ee055c999819116ae046415281a30f4620a4873534382564d0299dc10326714b8699d8b77057a2d9c970806f266d4cee0ad92e0a673432c0fa529d8416479283fd07f03ea0ebc2608363253a4b445cb928d116220ac987c3c317364c0498682a516ae078499c530186b24c045bb530d87a20faa968c54721854a76260907f03ea1d3c1b183e7253a151c8f7529d97362d9c37f835d0b1a1d3c5cb869b024e3ebc97b82a5057a2d5c9998b76a0ff07d4260892e86c7130483a8363173941d60fa84c1078e4b44497c1c117310d8e26081f503822e64983858f172e4a3445290a306c519ee341867b0bd50d8e2ad855d07a20d8c3ba92790e3e2ddc2a0930e92571bd440b464187a21dd21b1c5a5172908be87f8b9483eb13045c283bf0c822e640dd8ab71f122ddc1eb85a10b021c8c3ba88b7214a07d45cd837703ef0fe41f8877d07222e748888817251a41d20fac4c10c822e645c283bf03762adc0df8f8916ee168411e907f173a4a741c8839307c22d5c1bb83f903ea4bf45b341f587ae1c8c3ba88b90f3e204c45b892f12560ecc15e835703ea1e3c19387010df608bc0fb827106c639c43d58000a53b13045c28641173206ec8748ab69f130f7c7c4464189822e141df929d173a1dfc968859317361dac37a864116ee4ace1ef83f68c834bd45ab86a3255a24bc495823d0e461dcc45b88b910261e7c0fa8b67045b0dc41fc41f5900e0ecc15e83570f1e0ba417583270e8208b401f811d03ea190400987d722cd4a762608b85261a)) (q (ReplayFast.packedGroup 6 0x383464a85630ad615d42b888770066334c65685fb22ce1f5c35c867519ae1b9602c85128ceb19543618cd30bf600cc8b387db110e19d48a1887d0fae48646778ced0c6208540f58cdd19a6071400d801d071a0e6c0268607199e0c1c2f582df0dca254c5dd86ab10e533be30c864508ae114422c8ce119ca33ac0268509102a333c6688313195f015c0b59194978309ec07482b29113027c025888919e6068469d48898ac615d40cf819d2296128404f838d073e09a4025803303ce339c444819f033a452c6eb4889848e11f42fc85c317822f244448277106a45b420b81271a4a32bc10984571a7132566b88c9519dd35c612182471ae1345e68b827b04ea364a68bc5750ad6158c2b88d0504ee345a666c19f01c1027e6d28e09013e091c6734c978ca2119a4b4c19f01c2444c13780e322e9257e8cb807c813f38241c6839f04d215d42b1809f094207ac0ce819f12be258401841eb999a339a04fce09071a0e7c1348c970aea06742b1819f080a452c01885df2256127c4af90d3088a17942ef85e9033a067c0f589690cd2339c65e80051bde027c7b7512b833e067420280310bae15d42b1849f085d434e89f845d0439325e0ce819f039a00c470485630aea101425090d3192d43be8958864a1a7158c2ba8405094209144b08ce7080a33327b7c05b2491325e2038405192e091c4b08ccd88fa375a64bc19d19c2339466985f90422084c66e8cad19da00ec22b805b0d8e1874322887d10fe20cc1a6834300fe12ec0b3817f0276333a64ac24519a532460719112991f067c000925301c6036466648638b2e0f14431468183fe0dbc1104197826a0dd40cb41eb8ca208740e5803103d617aa33cc6790d0217aa646c60d0c1613ba645c5a10b02206a643c4b30a7613c2633c207043931961828be498c708dc14c4c55880a102424c4c538afa41fa61bc7090e1e17aa1bec227018a0df2323c5db0b9e1c6a1bec29f07b61ab485a42558c8e10fc231424f84aa0df41274c35837e30a60d78a30982b405c752844b206508be0ff829683d308bc0f492b69823196c23c41f58b12499497b41e9845e07a40fa92b497cf0eac14e8c1084030e2c1c3820126112f9630981f097ab080410c429b86de081410c429785360e4c14b44898afa4b2c24441f5845e07a40fa81ad17aa4c1c2bc859118c6164c636858f18ce19cc05083b717ca229445688af10921e8c0d18be718c93046113825097cf169c238848790aa130c24340fb812603ea5f2c58d076e06b43aa8be522224c746144be5835a151c9468c668fc707fc3f18294973b05740cc4b778cde1302546c593260d292637f8703192108be0fa81e9045e29245464b198b262c62588c69d03e60f8414a4a918afe4442546c377151a2f944548b76951b0ddc5468a911622432c5ce83bd1edd2e761bb8f8907e20e441e48f6f076e4bbc0d785a90e4632543ba88b7214a4a3c6464b11a5e62a461bb88a9186e0ddc9688c8f24de16a48ad877f18aa325c943928c951b0ddc1698a8d24de1e043bf8c970b5243bc0d590db07be3e2454888a507121f4c8518101017e3d3a549c70505d52a360d78a8c951f12e408b4a8d85a60ddc64990cb192a0f742d48a8d07120e1c61a90db25de229485193390ee92a361d88c511f123044629822715b129260f48b11151e29243508b11151929260fa81e916222e745244a5b8782448a524ca49215e22dc85281ab14b60f8484f8a9317c30f045e7c77f07ed2e760f481f5045e2c445248227054216ac2a08b9d018216f43bf90af152622dc33683b9214a1d5c5e3c5790b6d2e761ee82870fee22ec8574a4983562922588c22f03d207d45ce8b1117fa2f9c60a8bbf0d4642bc45b88b9100e4294409879f06ee321c5e78c8b178e4b449468be099170ed499d4c87a2b6436c5e34c1587ba2ff45f38b67178e1bfc40b88a525c22f7a5fec77f24dd2c469378bfd173a2c443bf88b7214a427c6288c150542321a628c37723492c46588836d0b5242b493c8c5096232ff48d28b11215d134e26988aa97fb2e741c383a707160f041bb8c8b213e163445288af0fa6428c3d18bfd032242c608c931097fb05141ee85a9215e069c34e86a3017e0a640af927917f942be1ee90ae864b0af41924c8ba1621a8464550b18b520f743bb88b7117a1f243ea81030202024c05f81a7028a06640c88547023232442c381a2990f16a41ee82270d461ddc45d87f7050e03346454c6b8a8e16f25cecb9d06ee0f0435f8be38f060fe25cecb7706ee46940d78c1107b20a8411385a90d461ddc45d87f7190e0a1a5cdc36d23492e561ec90b096ef06bc5f147f9850e1fe42554b6787c2426a58dc3b724ea1c143e888b125ed2c663bf9122962b16243ab4b1386021c5a56cc723057a47143ba4ac9847e0b9a44fc33700de44d2117c22f03d207d444f81a915922b6458d909f114a428c8568b1295b30f741e0877f24fe2c4c5888ad921fe089c15080cd21650e161de83f4845f07a411781a9163108be0f485a9113e1e042de88a90a4e0d445b385930b1e08bc1b2838503522c6c9668b14845f08bc09e869b03522c6c9508b1496cf07a444f8b178f0220a257cc89b102d2ba63a192890ee924b628687ef0499227e0d48b16870b06a457c422f83522ba20fbc813070907a64968b85045e2e6c44f835103d2) (q (ReplayFast.packedGroup 6 0x200691a8ce68f6f18641a6887f0c8a17d4002450399e635d469d9207030200f224fc60d080a06740cf86930d2e1794868443b8ac615c46da8de31bd610ec6f343018a4e002c206873d0e6e1cc418085630ae232dc6628cc9198e10ee30580070dd21d6c58984f08603002c6d287310e6e1cf4293803b0a060c0441788330d7245ac43e8413087635b435f87b7093e1ed44008df6893f127c31a86391c591ede02c81fb054e01f221dcda500161cf42818301106621f420987310e6e103429385630ae2185c30e861f0f6e13bc64684f11002127c21d8e2d1c623714374875b162520062b585711bf6362437488828f6f002c44f87b7093e10ee3698e390a3210ea281c03b0e621cdc2f987ab069a20cc43f8343082612ec44f88010c2e187430f87b7080e140c3698e390ffa38d2281c03b0be60d0c25d87b7080e140a400c34d10fe104c01d85f30f5620cc1a184bb113e1ea48b58d6d0f6a1afc40087b6913f38b471880071c51200631a8659080e0d3443f84130f521ae43d588330be6140c02c91a303f51ed602d924a893f067c24f8d991c5a33ec91c80e51a39127e28c913d19e61ed46aa443b9ab61ed467e4301807617cc206843b0686484425d8301093e3372180c30101e648d403e8167100201646ca91a71a49200618080f300fa016c91a817702ce06740cf81cd0422227c697805110010c066678cf7060204f40b3818b00fe015c668489f913e04f41808d569113012c0a04801880e00c2330c03b031248d46474503807619848b6834308f612ec281913d1c51140e30587fd1c5a140c71c47fd8c161ba40038e311b3a1f6632c91988f6f37ec6ff80071bed1ed60bb92348f5b0ce4394475d8eb60e7c1c688d10d36170e0f6826289d724fc0d689bc89970c4c45344a1833a067c8c8449f830a48d21f9c1e30d290ae630186d10ca5002e0058da483d71f6403c411b8a7a13c2005c00b1c11028e3ff82b8813f015c0b58078801732f40058ce6801f18a44b4400b801603cc123809f00660e341cf82690aea158c24f800f03d6381402786c7000a071490387d70fb61f7c3ff834d056609bc66680fd1a2201542659252801f15d42b1849f01e6091c1c6839f04d2003a01ec7df069a48d2007c1031495002e0798247001e027c019838d073e09a42ba856307360fcc0e981c50bf600f43eb87df069a170c24f800b07fe016c92480790896375c708804d061e34c41728bc9012a046c009400b8aea158c24f85c30bf600f43ef834d0fae071431580f3048e00cc1c6839f04d2002c22280a300f2132c07e923109421b546ff44cb8066292c46281eb012a0134009811b1a61028e02a84ea801717ec01e87df069a1f6c3db80f3048e4924072800b014607ac6888def08ba48c2250c563071a1dbc2fd803d0fbe20d41238033073e09a46fb84cb0aea158c43084a11ba611f420b86fd17d9132e6fb81d3071a158c1cd85711be611546e9804d061e34bc27982e509962f2a2e1c5fb007a1f6c3db80f3048e00cc2e180a30016492422286051eda386233acdef089e380a2e1c5fb006607ac02685c3088a1174924805b1bdd170e23d85fb007a1f7c1a6883109c634c47018181246a494c22784eb9a2248c46f743f3801e03cc123809f00660e341cf82690aea06742b1819f03b600148a5804b0c12079c10b84a109d607ac315838d0ac62f241f991230daa430422285c31a4a34ac69480590bf20d7c7c180788b87158c2b88127023e2fa4565854909e10fce5e4838d072a158c2b885c3024e047c5f48acb09e215247b683f317ae0d746e745c397920e541cd8d290e2e0d5c374834717a113ae2b1857509420e342b8876f09ee07ac5e48bed17d21c140938d3c88731d7403e41db84260012063c19f2471003e1cf83950cea0a64137809f033e003c0638cc3195a1b0c12382b30ffa13ac8a185c303b632ec0278cb2801f0e7c1ca8675052a0a64137809f0066003c64a84390bf6459c3ed87ff0f5a0acc3618e0c8f5b0e7c1ca8c910531003e1cf83950cea0a5414c809f071a09a42ba819d0ac6067c8a584a1001e031e07180d8801f012c0cf819d229609bc019800f018e1b0c3d687b5048e0acc3fe880109d60d342e180791a56059c0b5817f1a9636d443bc33723f51ed6670844b12a51eb6361819f033a452c03e87ab0f5a20cc3ff8888818f33cc6ef824708fa079c0ff821117922f441ab8dc4801f067c0ce914b001621dc00780010f561eb441987b50ffe2eec67980c71bbd2eee36188898566091c67085f903d645b2007c05700b6067c0ce914b02ce2224007816517760cdc697817f1b712eee02b800f04222eec284817f031234d2007c6c30caa33440078d4a97771b0c32a8cdd1b6a003e123847d001d222669d817f0422371243bc05b088a254c44488771be9254e222887719c92226361824705661ff427585c31ba621de31e8310887300cc2ba856b0ac615c464a8cd31aea03cc361843905661ff440084eb069a170c6b2804d1a46221c91a8079088a016c43b4887833a059c0bf816b1ac6351c19b81648ceb222433a800490ef0c446b444398c2e18f43188d671ade016c2f784510871110e221807c8ceb19d44448e0d192a1b0c0ed87db110e1ffc5e085c3033e21dc0708d0c90ef027c026819f01c2068467f4675871a0e7c134809f1112) (ReplayFast.packedGroup 6 0x1804021919322cd171e2ba8563033e02e405980490931004e0e385c70d7207ec0fc80cf0b92052c0094cb599662e240d48b06996706e40d68aba995b038c06e4c95802a0382648c1af170d17be2f78644991f01ac0704c8d835228ea632cda51c1a144c6c54c358b1a4b725f6c10301b923ae47581a912492c4e58981c1035a28ea5f4c19d24452f5e36182c584ee0b1428946b781aa1ada5e4cbc919b203c465a4bc981ee03d46564917835e245a5e0c6c513a52eee0d48a10962730d454349bd8baa175c01847b7835206e40dd8b8c893f049c0ee441d99ce090c00241eb835e27020ebc659248504de1cf8395137900f648281a91285003e22481e8801736941cf8395033e04dc65e8def093e002c706800f052a362c070827701fa34442528a5c801f32f409b8def00b62c4c6d2849f19ce00f4702819d033e07340078005048608546de81d703d600c42028dd708961eda0f5c05b083a01342258dd683af36f46988bc103d6075a20ec24300fa49243d586012286375c0eb8bc8801f00f41098e0480172eec0058659007a04dc70286d10c561adc65e8def00b62c4c1cf8395083a0a4c0078d8a883b002c01e8e05073e0e3420e821304c510763688603086e10748b44bbb807a3814005844508bd2c4e0ce819f0566452c4a9475d8c5648ba330c3750431117e30186d122b91076202862b033a067c0e68031083a194a09bc03d1c0a2c4c10a84dd026d076e70184551bad04de00581370dae386209bcda51776127c8a48b13026e33f46e781db030600020edc7ab228637ac92d82131afd04de5dd914108be15d42b191490936067c0ce84071626073401880331b4a002c2b881db19ba338467586610f5620cc9088cf70eb61d7492e813709e1076e5dd914108be45245898da51bae36f470186610f56450c92d81da9777450422f85750ac6452424d800b16260e7c1c68cb719822eec664873b198a084c3ad82630d2d2f4669a81891a512eee36b8cc8962732f46738b1309ba2eea5e4c04d1a612f06698817f1b79017602c805d0a252eee6d2849f1626002c30184070aea0e7c0ce838d0ac6067c5dd849b17821964368869504c6072c85b4bc1806a362c02c807d0f521ae42898e0c97774524589c03d1c0903a666b8d931b1203a468249bd852a33324a9c03500763382462cbd9035e2d023fec7fd113e291c1508a88913f0a741528a528ffb29043fe8a62910744c434947fd855629623dbc6012491140e301929f0d29110e35d8512856700e401a8cd2828f012c632403d997a0e341cf819f033a00f421d914b04c60acc2228da508b2114424f8e0319ce480c0028def038a090c90392310fae1f7c07e8d110a120d344628a29010a01546a8814724a50ace01e819d033e0acc8a5843b997a115c6eb42b3807a369465e819d033e116422b8451093e375c7018ce7240638340028def080a1b1412192070fb61f7c3ff834d056609dc6c581cd0a1200c46a8804d07e7027c69843018f5601e201ecce70c7e06740cf8301229600f40c0c46703d100f62ba8563033e0674180914b0936002c30781cb0302101c018803d0cb20fca01ec3011b4a32f424f803d033e06748a58e031c1a375c36287b68603369465e849f007a0c044418005240e47343fe87df069a140c706430180b648ec00241819b4a32f401e800b0d7e127c0c0843b0886220c1808004910718fc2ba856b0ac615c46b4923b239a016402a80571bea36246878d4f1f160cdc11148019ba60c046b24443893e06740cf914b1bae00d46f7861d00b6110a21dc03d0876380a3fed23b239a016402a8e1d1b1e031c68a443b8016369401e8cbd0302127c35f843b000a18fc0058da5197a00f40c087fd0dc21afc24f84070aea06742b1819f0396452c018849b00961edc6ef8d2b0c32200432285f11bc61d6c30781e703c61c5c2f08698900300d443f834d11051ede2038035100221fc1a687b71107027c2848d509003104c6b6861b0a0e38b23fec6bf093e10ec2038035033a067c32c86d30c6a140c3d5834d106621fc6bf81cb0c1e452c3db85eb1bd635b47ba861b1c221ba470a47b7833a067c0e58031009634c2281c03501ca01f402c80570a1235240638d008877090c903923b0fb6015402b87ff056609bc2848ccd1a01060624f86bf19d610ec2818cd30bea00e43db834d10fe191430d850703011ede03e80570f6d140e21d8407033a067c0e5860f229600c467080330096333c281809f0f6f142466845038f560d34419887f1eea104c6b68cf719e6186c30f865919f6335c3749198887706740cf8ce50876187402d914b19c200ec221c4431ad9127e0798ce68877334c672830180b647e2074c08501d2034625280d0807b3694005839f033a0e340cf8301007a32b465d860d2296098c65991cd1986196439b8cc519921d6c3698692867318d489e403d9b4a149c005839f033a0e340cf873d0e6e1cc421d914b04c6060401e8cf71b9235e491d91cd00b201547148d951a360ce47c5418199f635f491d91cd00b201547168d99018e347201ec19f033a452c202803d000e33f46bf923b239a01643fe403d833e06748a584ed093e373c67e8d7f030200f4903449f89da1ba40cf819d229618341c6839b0eb61c5c183849f0d7e1b4c28187b7100206060ce816702ee060468f833b02c9))))) (q (q (q (ReplayFast.packedGroup 6 0x32dc6d2839f072a014c036829301d204de31791ea81d3127c6eb8c650076257a072cd5d1b0e00e421c918e81a302146d2801300162f2402980251bde32dc0724085802600040ce8085006a00dc06889530566333c107821719d6337409b8141060a03a209bc00101a2021401a8037199e254c1078ceb0566085c66e84ed01d31cec67b40d1810a00e40028e090026021401d819f04be33b2042c0e9010a016c6d280d1026e127c03e87a922d634440a78e0c826f01ac8d780e300b601f43d4916b1c1a188492540d180b60e7c1ca829501a204dc06e80e322f104de688843b1b1503a6000862b0991021670480010eba016c5e4807d0f5245ac35c8da500022fb404280e90b82188467992490426330a074d18b1c1a129468840d18c4218a46c94085886a03a468b924e80f745b488e9166806711ec06840139b4a00540058047008a01240198001002604dc40081db0bc2085441b805b0f3602140bf807b00fe1e443d4916b198501ee6ef8d0d01da01ea042c015001601140198d3b068233fc31080848f37371468486210f351e463c8817f23fa1f7a41bcdd31a5e359c6878db90c0203b492845e1802a002c024801303b6178423281e88bc30004009813703b600540058047008a01240cf911301c202ac05685e10ca207a22f0c6311c12180c34a86970bc2194c10a838d07360c1c8d288370a7e1e2a41bc38d0ac61dac643871a9003000409b8631099348bc70441378992004c70480010eba005400580491b0e362422580331b2604dc3108d050f3703b404244c98026382400081db0eba132233bc629110913260f98033002a04dc688843b80b207cc076807d0f521ae463241db802a002c02480d79bae112c6f74013802a002c0008013246e01140248dd71a6201240ed8059008e00cc06b87ab106600142648e0281af19dc70140139b16004c00080150016011c022804901ae085421d47918c02456226ec1270242285221dcdd71a6200146de90dd1c05035e00a92368027005426e80019c12004c00084450b8a10ec70240038396011c01840019c0a004c704819f000200cc01d80390f21000600180130002035c3cd8407196e01246eb40d780a601cc06b400180060004400805301af01b46d280d71b152006000879b9b1601646d2861f12d2035e68880ed12be21ba063c0ed00f900060018407002601cc65b80450002038c06b80ed018e444c67f40d781c601cc88980eb1a0d031e06380e3080e32dc02380730be6383441b86190d8a21f443f8ec522860d3406b807f22262002063c073018e369424fc0ed1a210d0669380ed19fd00060098003080e32dc0228d310006101c65b8013008a011c2f9879b00e6382400087ab1066450c1a08343093e031c002921510c9127e2038cb7008e17cc43b849f1abd21de2098e0c906f38342098da4800305e4000480180aa34423cdc01510fa21fc4199143069a0d0c03e800100ae059c06b8d1f10ee14245e840d7910e048c0ee4003802638240018da501ae00cc01d8039006e33ec0cf80bb04be3594691860d0b8a10cc272846a8f23339c05d825f0009035e704819f01ae1e6c07180b501660d0411e825f106e1e44002479b9a0237ba1a0c47b1001035e7048659002a0d043cd847b015a035c419880199a2339a1a0c047002a15d42b585630ae208f405580d7228621946b480f71a01035e06b87ab0681035e0cf805b00b201546c48d0f0522035a3cdc047008a012405c80e30f361eac03e800100b6016402b81671ba634bc6b38d891a9e17cc92888771b711e6e70491430f3634ac4008d650d7e17d40ee869505ca182c6f1479ba28620cc70485f3068612ec6808d2f1ace3dd40ee8df705a6048c30580010e361a541a686e90d7e21fc6fd861b1ad91e463cd88648007004c0018da501c637bc706861d1c121b143c88ce7236202e40198049008e08f46b285f521dd1e4630e805b0f22104a001c013033a33bc0e68da5000634046fa86190d8a33f420985f310fa21fc419834d068601f400084bb00a6015c0b38d4f02ca0cdc6dc817f245234ba67ece09033a067c6e98405009200c467e805323ed340602d861d22f1034611e80ba80070734704819d033e00cc001803b0072340c67e80d11a0201ac01884051bad33f62ba856b0ac615c40cf8d6919fa374a681c19f1bbe33f46ba4d01833e343467e8d0299df33bc6d24cfd892a097c05d4cef9b16004c6778e0c99f707a424a846699df0164704819f0d8a144c3c982c50fd617cc11e834d00fa00cc676c0bb19cf12546eb4bed80160e7c1ca806b052a2fb2009c0131bde3814676803519cd33b6005861d08a2014c5e4917899a317cc8b64cc39a06053c6ba4085894a462a009c00b00e601b40388053002a2f246d28cc31a2211147048e05087611646a88ce71b164cb47018035010a09d427280131a621ea404f4cc380a601cc072c07100da34446a88ce71b16039401a808504ea330a072c00101ca3342074c0e91b0533962db878297d301345f44cd182de33420cac15f032907ae0d681ea99c324a40e0894299b306fc5894cd791aa334e0d5893e999b06a451b4cc7a36e45824dec19d033e26f2662c19d033e178c2f28030825317fc17281289987004c3d44cc18d76459a65dc39f071a067c05a80b9008e099265bc19d033e073403980308b93) (ReplayFast.packedGroup 6 0xa4a679ccf311593e0616683a48703229486d428983a60ba2142c28907020a127bac2250f1d3dbe30482669527049c5494d9d9b3a436a762c58d024e4caa735c2bd116e22e440388130f3e0bac194816d0e8539962c68e39a5364c9a71ac6050e2d38b688b82ea9c5300a400d80b49c3b011c02283069c2b0f842524e1187a243fa706c3ab0499381685186409c07005409d4dfb8616012c1844df787ae0d8a6fac299052a01ac8d74df3803e005405b4def805600740594d0d83ce34326f3c3c50e22165c3b74de3877a469264dc6731935377e21f846a9baf1824302830c9ba714ec25984192259373e30586929b93073c0e682949b8b22443654dbd84060a5a6dcc74d23a936d6259853b1b4b165420c84ee9b3b22942d2927c9b33005406d4d958dd2441438a4d93896613dc279853b0b89363e25c85769b1705140f983449b13456c3c34d87860e184c18547f987b6031435685a508e21fe2128c3b904a247cc3ac423b84760e923fac5990d0a1dba190c3db0fea0c82688c1311a21360e034816487a722dc6ad427f87a6428c407827f0a1935fe35183db2166221a6bec3db050f1a8c1434d798b2a12626afcd5f049535d631d87289ae31e8c45e4d6f8ab613c26b4c4b90a39312615383db0d4631226b3d1db002a46ca6b2c5a5252d358e04992a49abf074c69d4d5d82b64a7217ac39905ea09926adc3d32175355e21992050092098a6aac5dd0bc61aca36dc77d0d0e1b6a6a8c6a118f1353e1eb92e09a97112474c4d49858e0d12009c01304c5351e32485ea8f7f0c543df4d3da1461dca69dc119060d34e631687289a6b190c3674d31917a1882697c6ad194134ae23784848f7f0f4c18d827d0f7d34a63bc86ad18f1349e0a483289a4b05141a74d23846a099268fc399061d34761d7875484ff09fc3b94d1b83c2099a68bc68904cd34561e292fc9a23079c1864d0f828a0642686c131060d0fee34283fa9a1316949514d07809213c2682c15d08821482241c40f0905339e0e88ce686430c84141427f870609fc19347a7833a0b243d34d038a860662680c1ed02620c3267fc6fd0a6249b2632c92f24d2319267ec1d3060d33ee87e881699ef1c541854cf38132212483f4ccf8b2a333a643c651190d33be20c849c98cb16243398c6499db0d645bf4a0187320e2c18449fd93fa28042f54ceb8cda2faa673c2c9006133762ca8419179213ba23ad317052908ee23a847704750f3e024846c87970f3c1e58b7e84d709ac1874cc58786331266cc0490865335e24887a6999f106424c4cc584ca330e17883a4996f0bf41334c8783fe0882632c09b20fd2fb63f98be697a307842488306979315b424c4b158cd62c5258cc237093d09ae1cc826a8d6308c413246af8d5e1ac42f5496987764ac24afc3d726250cb6224832c8bdf187c2f749538762439a44fc5a122dd222e02190cc910f0f6c99e48858546227a068c0d11c0921de06a810086fb16941be409f806e027a437c3c325f520ee02190c48b97017c2e544b1880612c2310c5a90c4120de021918e9003019c927479b87724bda1bfcffd0e561ccc3988ffa85ef183c1bf42b985ee0ae2139c61104e51e462038cb68ebf0f0458c475d809e222a33bc5a1264919d640185c504c518861ee87748bc30f1409a8711061517060ff91e48643428c3b983210a1913b61c9838704c913261529170894b1df4894449f87c639aa248c3990712117e0f0826488770a5414c808725a510e61d7928e883b1a3c1fd43f383c2088a1bfc04704be07c21a0c48b092215da196c03b0c3a48b430e803b0be614c441d834286570cb41bf832a8573043c90742b380b23992139c04d1f01000e0ce819f0005076e3059212829f489489f413780d2038207ec1ad18e500060008cbc81d30ddc10c40538c02014a072ccd919ad035e057869081a337bc2248dd680f7019c33b4053808601ea019c0430c02459a009c68901690006704839f033a0e540cf800100263694019844501a2014c0e6863101d2383406b84050b8a00c45e4806b053203f4072827b1a2103a622282b880a738240008033088a117c01980d10cea362c6d28e0d04ee382401980d11c1a0e7c1ca8295088a000406b85c5041e002c5e4805301ca03f40348c650fd60d340748035006e333a074c3f31aa1039606e8a5d1a2212946f740d19b4a004c0008e09073e0e542038cb701a2002c038806d052604dc68b8d8b01fa0e541cf829317920e6c072834514ae354418c8dbc81cb03f45e48217233a107452040d1806611146d2800101ca0344029914081cb038c0768d1100da444a068c033088a38242038013196e00043178da50c060e7c0ce8395033e034403692311b163834018829504ee188c48986530d7e09ca068ce09080e004c65b8001073e0e5414981370066111470485c5000203948cf80d081cb00ec6eb40d1880e004c65b8da51b16383402e808582de3542019c0851bde034400980011c12101c65b875f029e039488980e301d2375c2038cb7033e067401881cb006600ec03e87ab106625a42e0916d08f602ec11e85c9000900ce0198d8681d301646c540e5880e004c65b80e500b2015468240e5872a101c0098cb7073e0a4c6d2814f198a03440008e090ebe18bc91980e88067067c6ae80e5006617220a7c0d1000238243af84070026)) (q (ReplayFast.packedGroup 6 0x1d343a581cb080e4dc46e1860921654dc631f8220a6df138c38a51ed88ae47b29b6c39d072e0d142b4856f044234e49b6862f0a49332e6f6844b19954db60e5839d072e0d1411086091a721d343a585eb0ad215bc2038524a6d70e3c1cb874926d30fc43c24d398e9634e29b3cc2923f228ec0d68a86913b49b444e9365835206e45c653639be211246ec53618dea19943a8535f8c6a1af26e0c7330e6237029aec74d0e96072c20286150bd54d6e420889280f709dc03d45f18be617c46f2533d87824cf29acc24522cd4d5e00f84789d8f091476351ff8c2242a254cd1ff155619cc54c51ff8cde19b454d41df8c02077a162c03b0c3a47fc6b6418d80ce0b1201ac03503194d5602c807ca6a722dc8528c34a6a343c43204e758d422cb2739ce73088e39d29a7c11909e94d362ca84ee83bf077c20b534b800a41a41708ff49c0700847015349815e099a88ed11d082d4cf63bf876aa153163c29c90a8a67716342d7911f102d4cb61b98be2a6570b1c1b492da9137226c68e5329877e3e228c6c2ab07d50fee1e0877d07f51c3633e918c8d171a2c386876ea64b16b498ec78b0839471611391c5110d134e960870509a54c6e1ee81a6990f0dbc643432d80b60cb25eec3ad17b93eae1b78faa9a230dd46884d0987b63422989c39f000219941c682689e9f00e40024dc98b523d3a21dcdc908752b661eb8ad897f70f5c5fd530f835e06ec470530983762aca771c3091dc60c1a97dc5ad25f54c0e1c3834897bb0edc5ee528983824a2297ec01f002a02ea8a3c12b228d4bee0f581c112510bd630382f4a5ef3ed473b844b1f754bce3088432a49f04640c84eb1803e00540594e878c7a17aa661c49519853a1674284491d0d013e027842c9d37493c7794e91a01a3a4474d8eb0a5434a8427b52ef878a1dba970c391070e0c2200cc027003202da96ec111027540fe0e592dc97bb0eec5ee412f896a04ba811c457202934063438de685eb012441e41ed878607b468082f5060d40368069023089640fa96ec1cf04c93a6e2248e9aa01b114422b900ca5a746ec24e52d18cca00028a3c4b9228d35260af8d48a59b09141218ed0a577200c21588810c220c3295bc64922714ad60a2851ca563181c41e52ada40a0c22135c3df07c22052027c04f04d54a9e0d785ad0b7e06ec50742f587860bd2952c3c5186e1dba951c5990931227e339889ea2f30dd409a9178a50f072c94352a190060c32028c1e700a14a7e70e80baa53b02b4018412f859204ba94bc5d70bca1a628a3c2c9228d4a260d78924a50f073410c527d8176040a939d031209211447514c9183823242936c1af038206ec55a4cd98c1a10aa661c60d19b10be617c8cc2a4bb064c17e8198a4b716b40e0876d03762862135c3c300920134135525180d201ac6a44c29837e0704614524f81da3a8a921c5db0b9e1c5291dc5350a562af27b8c52b176919860f086609d973b2c1248f70a47314ac5d04d8786161ba467bcd8719ed48de1ac8a16a4670d6c53941f58ce60ee40fa4d6387661f24403878f0346358c173522f804200540a047f1a61e1fc44434dc59b8a22ea916cb4b03522b42912c5970aa61daa911c66f0142093a90cc88721e22c5290ad0f10ead0b7637a82dca4270af48c8515d8c261c5a61ecc3d22ba311261ec6ff18790b461b5837105a1458e30781f081eb458c71e80f51ced366600b8d98a423005c00a80d8a41f0dd40f38218a3171694062918aa407165c89151fd8766161c939510fa21e4c0a8f5d1eb23f13eae0ab8faaa3f306f40d58b8ca3ef169435092a6a3d70fe41bb85bea3cb4ca496051d583562d72441c36d07f10e161b883849033220c40c81a2a39b01bc89b4c3d8dfa30f28d8c2bb23c9469e1d482eaa34730ec1a98c58a33b2fe41a98bfea3330ebc3ab51958bfe459a887c3b502a14436886910e9cf739e473d844d1ce91bb631c86eca1a7173c869519386ee432a8c8c22707621e3a8c7c5892221349e15e83551a4d462e35692d8a21f0ed43ac45058bb6141216ec11905d50936890878f05ba0932675d10f0cb246f264dcc9b193a2fdc3378caa9937326c3358cea9937326c5fa441d878e1072885c4b3221502c60f180b0a2f315240cd5175878e0e928b7c1e504cd45b6308871a9a8f19346a3516984c619643078690a2c316542bb848d09ed45763818ca6a2b31bac38b40b18162098a378c6f109720b428a5c5a517553ff68a58ffd1859452e1ae83571899452615e82e8a27b07fc1f19108a2633bf47e680ed1d5d44b67578f3d1f4241ac81e82b71ed144ae0138019016944a601380b4a2271e0c97a4b0387be2c0a0aacc5902a30af413f400d82aa00340a8510b8a7a13ca87ed0fd2581439e0f18222a1bb072c0e6821aa1a7174435e4e2d824e38b2868c1e30162099a697cd2f183e43363508c189a5f1a8c6974f758126074c45b8f7504c543161df83f684ff1c8c13f4fe19fc2442c7ed479787fe1e5a37dc6fb0e02173285bc1270e060baa859c62f0bd50a2637a82889ffb0d64612481985be0b5c40c824a91070ec44414ffb8dd2191c3944207840e087a16dc2db04951e5e033879710013ebe05f82929f570b342e04f8b86d60fe2441c7c70f9a14343f983828f333ebc4418faa87070e0c16a824a823b047409287989107182c4414f838416) (ReplayFast.packedGroup 6 0xd12477c8fd0735238647789290372238247ec8fd005e007409d8f3c91fb23f4090803d0b261bf448748fd91fa06a449e499383c20c32478c9c9014225721cdc96b073616ec01e439b880a23c486a8deb080e37fc1c6839513260e6c0c78cc907ea112c0f5854b03d10e6e2028deb071a0e6c205830b1a8613dc1b984cd137606b449e499391e243541c6876b080a37ac2058c8d1a8613dc26689fb0dfe264a646c4051bd6101c6ff802f003a05046648549150f112c0f448f192d623c42038e01080a332c2a181e891e323c425d802f003a10146f684cd02763512478c96b006a0e3c1ce802f003a23c4543899302760c3a478c4051bda00d46c080430bfa102c27b8c8d05a623c422290d9068523c664b853911e1325e2038e01080a332a478c8f10376273a646c02f003a04e2543c0351b0200bc00e82d305ca04fc6a249e1a2a616ba477c1ad035223ba4b5c9e112d6194454340e781ce03ac71f4c899c8603c47614c55880e101423249e1880e101423287eb150d25ae37c81e892c325844f0867312d52586335866d12c12a1e37c8407080a118c0f449eb857a3b124c2c3e123011f6e124898481471f6c0dc80a2807b4c3c01e49a184863b624c2c47d12c122867db844b1f79224e806844f08b211548074879888e113474946f98df221e20efc04303bd21fe2f185dd0baa179c4fe89dd0cd6281a43dc4531d3921e67518407080a4054225903090bf164462a48438b6216cc2bb47eb8bba175432946f98df2101c20287ea9083115c6a547eb9d1e111c74c46f988aa1be23f0c3c303c2347c86b47b5858e0f0c9a047b386d235223d8d0a31a111eb62c6932118691eae44886c88f531a8482f47979a1227aa3c9c407080a325a3b6c6fd26751cce2d985b121a91be62038405089e402a376c4cd082d0cce19987b08cbb196432e82988caf173c2ec86948c8b456c44e463b8bea191230ac4b31ade4bc22f8ce9b1dd603ac73c45ef877219b42bf87568a2717ec9ac44e78b1e16da239c3f907e20f043c141eb83d63382218c659237a1a421a1c04306850e8e2c9933c865b01645eb42f78e9a46a2162c74b0c761eb20f3c6ad0d4632220c4ccbf0896376201bcd331b1a383c6d3803702f203dc02e417f8b7e4a9c6468a2281e71db492d8a2303722a1a041ccbf08a237c2040d3631c0d01f60e38796806b01f46f881cb006a020430982110426381c6e38dbe81031d343a584071d0d01fe29d84ee80fb32fc01a82131c0e00d403e935d0c7601fc39c873d0e6638846e18e3280ff00d403e935d0c7608446dd8dcc80fb114430e805b006a0844218807f1b4236dc6e5808103ce078403e83a31ad901f601d887d10fe20cc1a68cd100fa11ec07180f301da337c8ec8d0a80ff10c401a821100fe0cb40418e1f02fe05d46ac87330a1638ca0bfc45100b60b1435f936b1c6d020e02d874b0e92184c040830502fe47b43d588330e2a12ec041417f865a05fc0ba8d371a42142c3998d4081031d2c3a4915c80ff10c46f2807f02ce06240bf81751bb634b46a684e70fc101fe2188de51b46114430e805b0f6a210c42087b310fe01fc91a8081006e338c6ee8d2d060a0bda218c035042210c439c8db6886300d4108845100b600ec218887f069a01f439c80f71b4110c630e8d6d0e720e8e35f8d84806b00d46c6407b85ee040a01accbf10f200d43f5807b08a24d6a041c5f308ae495203dc87900f6072c3d48083080a18543a68573074615a42b08df11c261bb48c1408380f61ea401a86b910f621e42f8808308ae3762041c61f0c8a1afc02c8da71be21e4c2f78e0f0672382a01ac05910f200d422284511b4e10c42898e0f1be248c4689403580f61d2c3a488a110f200d46d3847310fe0d34041805910f200d46d3887b22d6144c159826f1bc2195c4498dd48caf1d349af44738be20164289861f03fa0c4c159826f0bde191435f86570e561be401d83fd05660a9c13880590a26187c0fe81c726aa1eac1a6883319a211cc92a46f98e9637a487c8de08caf037c71544738df2217c239865707a51ea63a58749114100d66d380590a26383c43c935d00b201ec3a587490c6626143d480351c2e26842f7872b1972364417b915d19f136463a5874922ba389a65cc6150e9a1d2417f81e11c4e33e424a8698934321e403d898520f221ea3d4d0790f5126169ae86330c6a1d2c3a48dfd0e5637e4450c2ff22b917be36385ee810700ec041487980f6085c703408381ee4d5203dc22100f619249b58e1a80f7072c3048dd1197e32e49b6874d0e964d742f58df1072e0e746ec803b089622841a3807b073a0e5c1a3808310f2194439189a090f34dac6cf407b87420e5c6d98d9b0c5221e43288d55052a38bc13b807b0d42261243cc65313420d6c43c8e3b04ee1b5471748a19bb2112c3a5838f072e1d24394850b02be0c4c4508d91031223c432893691b3d228645088929ba31d343a584072165004600892549b8f1ce47094dc38c2a1d2c3a4936e9b8318bc1104dbb8e921cac6e08dcb09c6490a65cccb91b6e4d749b88dc30c9236169b58dd09973088465c93731b76112c6c283a1072e072c3048da126ea1924325862b052a371c13b807b18271a8460953759b4236143a683a10e960e5c2f59375052a371c13b807b12f21a843288984a6eb355436a8dd0a6e7))) (q (q (ReplayFast.packedGroup 6 0x60405b8291080e101481a905f20324154224849917823f120c0c181016e0a44332840b0db224a439946d98efa1b62205c181093225820c0c665016e02040f582910fb61b7c3be840b03021be4293885f12de16842d7886910d6428c8529279222225648ad895490bf02040f587db0cca0a4436f877d016e060437c85270816217c4f285a10b5e21a443590a3214a49e488889a322b6263242fc5d5016e1f6c33282910dbe19cc3be808103d6060437c8527081616842d788692146286c4d8801d0056456c0f880bb000a02841228ec88fb702dc3f5473392ba272433789d28b9309241218fc4816f1724399801d005602dc2f185d50d2a0a4407a88cf118e23640508ed28e67194424c45c99992040a24cc2910bc6175437086dd0efa1a620c0c9c912ba19cc4ea40d1880e37c43a485e30baa1584202840901a212643498189080a10242b08499071e0e5c203840507ee1b5c0c040d18e92178c2ea869901a2382c00e802b016e00d420280051bb21f6c67440d18bc61d242ea869901a2382a06dc035000a09146d340d181c600d42038405000a37646f88da7048a062465f805b0b9102062f185d512d6036c3c0877f0b6616c4040869310be25847048e0b21a9020606883bf12d6036c2d885b30f021ccc332800121aa020429f896a810317742ea8407080a194c04081e88e67230c42f8cbb07364352068c3bf12d6036c2d885b30efe1e042f185d5118602bc348839b0e660e5406883f087370e844cc40d181b60fb43c0877f0bc617544b585b30b62230c05786910522101c2028c5513024424399821501a2060206dc0250056036c1cd92f513f50e6e41485930baa0a442c885e30d321b7c4e040db90521644015801d016a164c2c785d50bce1c542ad80db19960e6a06dc5dd004a179c01583bf25ea0fdc06d83df1d821ca4465872320d50e6e14885e30baa1a6436f896107364232506d0f1125d0a4614881eb141a355442f86d3192f16444144a0d992e355414881eb0f02178c2ee801d005628340818cd10175283650688cf0056007458bc0b501e928366aa829103d6325c3c085e30bba334414881eb162e163c50685e30baa007401580bb0d32040c2ea85e70e2a03d446d88c711a6028433986fd1db52c5e6aa829103d62c5c64b4cd1a5ea1af2506cd55052207ac64b87810bc617741e08a0c999715044b54c97852207ac4b588e10a96325c0f448c3804a002c86a838f074200d4131429191864c3c2ee85e31aaa1af4080829125f649bc1bb86d50441332600e802b017532de0d78936992f3554203840512521b5452dd021207a112c75749cf877a273a506d27f0d792776207902c929b07c4111493d9d2e277475045f38be6010c88a491d96ce253449e891d21fa47f2503c3b913fb485485749dd88923ad24e0c5e30baa1a4c2c8906512c32584506896f0cde27924d5c2ad0d99266601a8264930300d41d0838f04c9259e2f185d5081210146f7849b093a166434948c3835e230a4a1c3af1629230e0df88c29253101c2028929182a1124496c4511d1d24a6203840520162104819490f888a153437c49058b5e4a64435440b8afe15f44f241eb83d6102c4e048d788e2499243fc72320c507ae1f381ea8ed30f1c34387688f2f32dc84b440b992e102a2cec5970efa1a1c52d440b8f2e281c86585e70baa17742f189fd08161e5c50383c1125a2604494899910fe00bc00e86b50d46167415388d7121e27742c58943120a04e41af8f24928724b44c083db1252266443f8f89128626ac85782bd06ae358c45b459d8d46266443f802f003a3c6c7d6813906ae4ca44d5440b8f2e281c3a4892d130224a44cc83b310fe178c2ee85d5005e007420485e70816259c0f88cc913fa0a8435a83db0d463c6c7d68dab1ee6050416a8597238a16742bb4cc98f2e432c5034cb9a1e242ba3cbc929133216344968981222222948518796925b24b4494899910fe1754017801d0bce32e450387170dfe3d249378138997324b49554c8d8d0e1ac2496c929191a24a44d583e10bba179c3948723125a325e1bb803c925b0fc41e0892c991b0f842ea801d06d607fc1f88875071607c414a821b0daa11ca494c3bd06e246944948c55804a00ac4fdc0e1020125a611382a112d127ce3be886290ff21fc01e49cf86ca3e1a43fc87f03d526ee742845108ae3f8a477c78b23d521fe43f811911de17742f383770322057c4d587290e4624b41de909b072214f467b487fa32621fa496ca070baa179c4cc87170dfe0d5c804487f90fe24a646b81ab128521fe43f89dd0bce17542ee85e313fa23bc49489f3024e26645b389810d6a1a8c2a185e70baa17742f189fd080a273c329840f0c86409a494c53d11dd21fe43f8a0711de04644878967076e24a44cc81270a7a27ca494c90f12ce0f042f385d50bba178c4fe837316ce4c044c083db0542089c49486650eb60c3418581d3057624b2494c409080a4a8a487c409080a1a3c057911a90ff04643a7887f121e27cc093899906e60ef43a785e719ee0e441f8490f8baa179c202840b0b2a13dc996871690ff1d3c2f385d50bba178c4fe88ef0d2221fc48789f30a92194c4e7864320a9243e3a785e7023212ec093899906e60ef484d839119ed23be37c8c55139d1246248886e87370e6c477858f007923f6163836507be) (ReplayFast.packedGroup 6 0x5bc0bc8f0c921f23c472681691cbd23c60be818502e6391a009c3bf0036073c0e58029002640fa073c0e7191123867258f2f08963caa466c1ad0356233246dc9510dfe25b246cc8e70dfe242a469c951023e238a467c99d0e0627da465c6fd1321231e0f1821891871c448a648a383fe3fca3b6c72314f118d654c8a4b14a619ac52a462b8a561db2231c8791d190e861a186350c56118a1cdc03507420e6c13186d3087521f600f80150169219609a90a890c70b1c1b4830a90bf161440d483784721c323f5c29d22e118ce302880c8bbb04d44c9425d846244bc14990e30bba098a0fec03900b233040fe425984b209741d2431d863a0c647ca431b9eae0c6c7a64143810e011400e40c78c66448c32c814280ab015406346358cb218d41a1426d8b5609b23ecc5910b751ec60ab815b0bcd1c860248cc3086618443b746af8cb6022c23c401d803a42aa34fc01d254919ee00e8ce68cf30074912443b803a10ea31dc01d0fb1187600e867a8c3700743574619803a44ca30bc01d0cf117e600e8c368bd700748014569803a46b22a9c01d0aa5050e00e8142868700742f54031803a00c217bc4e51fd900de1a1863f006e0bda269c58509a510c63d888a486870d0c7034413803a4a1c6a343438e92386c01b838f072e0d0c32693688687007401a874d0e964a1c2f5863104310cee301833a83cf00d40f38d6119b609246d4433b8dae1a4a17bc03504450ace0d48a248107112491640379b4e0acc01b8e1b006a0d0c20982f7000a381c041833b10fa450c4328039197d0cee7058df10d8e187431d42f788260cec3a687490c1a171434986990da6381c00e82f70d7e00d43a5808312b62f7c33c821d0c2e080c31d8bbf10fa1ab48a1920719e9104e01a80db0b8a00141218ce8868700dc1a140db81b6382a1a1d13b0bf1079e01a834303ce35ca1a1c245048633c219dc03507420e3c13185c507350ace01b82b31c0d0b163698cea85670cec70d80350e9a1d240028dd9008618041598e0f0c321b141628431082617cc43e847b1066450c34c834303ba182c25d8a491c2510c62b48dd8858b00d40028dd9008608f4432914310fa15a420942b39bb200d4002874d0e921b4c65f8457086208f434b8ceb1b9e11ec1378e13106e20bc35c82b3058910c622b86d3006a0014021874d0e92014c432847b0fae10c434886b904de182c1598e13058b1cac16245f9806a087219dcdd91c1617e419d861b0c3e0b1670b82c51b1917e601b8e0686770cec2b4c457197d0cee01a80050d8e17e4021824521dd00de10a803683cf091c66a40379c361d341d08397006e079c31792310daa457a0f3c33b006a0e841c78569072e15843a487eb052a09946d38e0f006a00146c68e0b048a09dc3618bc5129e079a19dc3a1072e141c14a8da7073a0e5c284834f05ee363434f833b1c2d1a7e2848d5286770714707862700c60c8c0fe87b904ee25d44b98dd10e4217b432685cd0d3e300217bc0350009079e3268dd0831309145eb40379c360cec00e8df1006a1d341d0874b071e0e5c0f386d50dae1924326829504ca17ac65f80371396256c4bb86ad10be36b201bc189041e00da0f3cdf105ee079c0c4820f006e32fa0f3c3a1072e0a540f38e0e8677386c19d856f0ad2146a0f3c1e71826303a42fc0351aee091471247eb8dae339219dc5690ade34e419d851d1be2007469c862d0e9a1d2c0f4836b0312475c30385390bd6006c41e47db896614e427747a7803a0f8c11882c70f7a1e9c0cf93131c3a00c49288f828f270eec05088a28e670e641c583068bab175437cc8c50db306b45a545e7803a029c94e45e39e1239240b48e588bbb007430787d880070074001800a8663066c198819281fb324407e8ba28bab06bc0e08b40889306bc0dd8aac83d70da48aa401d803a07ac4b585410891007600e92fa8a53218c680878a8937278444344998ac215a42dd4449803a2382205c3bb0345102615383db259d10161ef840485231684443408187c2442201ed08f1f4a09dc7ee402b9f2a0a047ec4025877e314200ec03d003a0efc628808103d6007401e83bf1f121024012802b01c232dc2ee85e70e520a4448b81af12461ab43918f04881300942ee91390bce1ca41488917035e248c49b87230d5a3f6413a8fa2880f278450d440586ca46220c0d153268d02de1ed91c4805f1bfc99d401d803a1e4c01e808124de1e0c01e802f0202009401583c118a20382017c02f12ce1e4c00e403d810200f200ec1e9003a1fac494401d803a07a437c808103d600bc1fd80250812101401580b71af21274049854d020203840d7891c816f02dc0f4401d83d202040f5802f07f600742048405005602cc24d849d0b2a19940c088db11a6168461a911f0a510606012802b01a3036476040b7880e101449486d714b5016e225903c805f10140c0802f203202dc00280430c02101c81a801d00563a9c7e2844b00b6492405d8ed0816f0a440c0802f20be101c81a84052032102c05b85d5003a07c410b82131f8a0ef47ce8ea704ee112c8d28978805f178c2ea86990d2a432c04085e30baa1a542ee85e70d320f0420586d725661ca405b84490df2060400080d1080e00bc00e840906ee08541b8890f0272165c004912c8893007401580bb11e23b5a205c5e30baa102c24c86948817)) (q (ReplayFast.packedGroup 6 0xdd468646f387be129234cc2cf0de50e6e1e3868f258509363b2824c81d3006c01680e924fe0f841cd869881d303a447281a912251d961e387648e5302bc68b40e581ca23340e88924886310c486d45e58e9245d206bc5e50bae073c0e5826301ae40fa126c24d0d6b13ac54686938d2623aa18ec54b0b79093618e824d0e92248c015431d87820fdc95583df0bca177c35a88a3079217a4937822d07f21ca41a8831d037606a449f8913123e24641d190bb0e460ecc37a8e6a863b239418e86a32125228e4a2926f0352241a43fc353057a469a3b2c687207d1d4e1e38c8c8d7b06fc669469987c2248a2f9cdc5215d074634981ad075a17942eb85e9129217cc2c693071192164449c8715251a1bf445787a30d7a1a6491581d1039647f40d1891902321d9235ec933003600a435e8911017619cc0508eda8d7b073c0e587cf04ce246404991fc8d2706e40d688dc8be706b40de88c087db0d9c451433b862a3e8a18ec72311d10c6e29f85bc850f0a0413d8f9281b7089c351832080ff177c2eb81cd0396194c10e403d807a243c47c403d8242047c4c84039807200f418d8f52807b0c8c18e8f9080733ec418e8f568057232c01c83df07c200f44b9895701b601fc3a7802b0bae17a438b824d077207340e58fdf1f4e233c13b8cb90ea500f603f874f005600e41f083df0bbe175c2f487290e2e00f44b883570e4640241f69094807b175c2f4807f0e9e0a1c38b802b007217a41ef85df0e5207343919095007a0fb436a90dc850f01fc3a7802b00720f841ef85e50bbe175c2f486b50e521c5c2f285d70e9e1a4c143894f130619b443f4287839a1c8c01e40db80fe00ac01c83e107be0f244888919123e244c15e8227077203a446e83550a1a0ee406d407f805600e41f083df079201fc4888919123e244c11382bd076203a446e81b386aa143406dc80501b501fe015803907c201fc4a780e907be0f844b98971057a0f24472814906aa06cc40892be83670f7c1f0897306aa0af41d8880701b7047c175407f836600e41ef83c900fe0cec06d85e90bae0a1a19dc5d70bd22674143c3a30efe214c38d407f80fe06bc4ca407f80720f7c1e4807f24de00e4126c3ed250d036e4b69213135d01fe03f921301b506ce2d4803907be0f2445b81b313121c8c3bc86ad131d06ce01c83df079206cc1268287035223a2143c811116e16a439187791a4e1ab447a424d80720f7c12688b70b5200e41e49276849b175c2f489af07461dfc635871a836716a40d789650eb2269a06dc9650366238a03fc9a7036623a2015c6f500720e1c0e681cb067600ac4a8870312c6165c3b583ed043100ae37a833b074600e41f083df070e00ac3b7859700fe036a015c33b0bd200e41ef85df0e52199437a83a307c20f7c1c380db00561dac2cb807f8b4201fc0d7891880ff0ec4381897b00fe2692015c3df07c21bd41d180db079217942ef877d07da46e42d0802b135a26244b982a1110e0ec4113824d116d00ae2d081cb0e46286c45d87f70be607344b8899b044e0a8401582868be71c8c1d8835715b23ec411f8f7681b724fc4d3897d01b6265219dc03907c20f7c46d833b0be619941ef88d311ce16a49a992788be717a41ef85df0e520f8435e891d121619b42f9490b933a25244d789870b520ec4480c2bd016d1af61ef83e10676234c35e81af122d239e37f89888d7b17942ef87810d7a1b7a46cc4db0a45234e37f89188eb30ec403f45f3a0c61bfc3918988867726744a489af130e036e1d885a900ff089c56c403980721d6406d909d00721d242eb85e90e2e1d641c783f711a61e0c35f833b01a200dc2b985610ade4a5c8ab9297092a01fa19dc037088a1d242f281cd039635ec6cb8daf0486091467c8e27252e0cec23d84951c46379430f85f291a700e41c783f70eb2175c01c87490bca1e0434980da8eb342742eb85e900721d2438b88db1c2500e601c83c10eb20dc41f848cb86e24a1a3acc039003600a401181cf03a20f041d2800b01760fec2b180010cca1dbc2ba85df0bae17a438d8759218210649514759839a072c10e405d837e47aa01cc03900ba232c1fc83bd0eb1233e7ef82451f1d1d662eb801b005a17a40e580e923561c5c3ac88db11b2233c78a82451e3d233e467824502f239a2467c1791d051d660e58fdf1f1e1d647a448cb80ba0fda3acc24511a501760e781d100ba0e9402e83f10036008c016909d01d20dac8d581651962242c47488e71cca2372068c8cf0dfe232a01cc00121ca034401c805d87de4a1a01cc0e9077a00e4016801b02720fe41a883a7039a072c10e836b1252017448588d911d216343ac82bd11562024549885311f101762f285d7039a073c01180290352017434986d1052a038408088c080bb047c2eb85e90e2e24dc7a24039839a072c10e83f906a20ef41d385d70bd21c5c1b5890112aa06ec2f285d7039a072c75e8fdf211a3e3c7d3803900ba1a4c36890909203265448089171406269c08f858d057a44324aac1bb11b124de0d486ff129124a647381a9123103a60e681cb01d1034600d802901c602cc071802300520342491c1cf03a20efc81f92d1074924764cd86ff1411245e4ca86ff140513ae94484ea921f049c473417d921e05f40c281871c91243e4878e8b02f63932487c18302f23c8a478c8f1121e) (q (ReplayFast.packedGroup 6 0x2502268c3ff07ba25021fec3ff0aa2240c090858707fa100c30e88570a62134230ec3ff0806100430e45518b0e15441ff840308020f7c4a089a90f6316a4391881d1a6115461ff85512136265a2a8c58707fe1c0c093855112811af620c846c8aa30ff4201855124991ad611380228d271e8445d8d088cf3051446644d79146204c26b461d90aa16944f444d791721882267c6430e7d0ffe26b85410a4e0ffc30e84cf024219e230ec4d70a8214e430e43ff89ae150429c83ff0c3b23ec0d4893a87ff0ffc2c584d70a4e0ff420184d110ae133c30e88c1129519e6460890c899f133c2d585930b7518761ff858b0aa3100c2a846178efe10721ffc4d70a8214e429385ab07fa100c20083ff0fb2276447985870242134442b867913ad154620088d487ff154426b85390f02133c4fa893b07fe279a267c4d70a7215443bf87e30a4e100c20088c1099e215c42a85a513dd133e2c3855109ae150429383fd0806134426781210dea0e8c48645518aa2249c26b85410aa206a447643ff8b520ffc20086b489af16ac2ac86930aa2100c200861709ae26d44e185a50d7a21544e388c9114a1ec226bc61709ae16f4464877f0f0227d450589091181185e2d585590aa2185c4da86bf0ab216ac30e85b98b261dfc2dc46178c2e1a4e2bc86930b71185e35085a507fe100430b884f094d1a4e2a886930efe162c4d946938b1a162c4f145598b5630ca2a8c5590b2216ac2db85ab0d26149c2a08551123d19e62d288548ab31a4c48e867913be16ac48c86bd13c6156446489d88d271a4c467859303724c1c47b48cf923a248c2ac88ce92471afc1f3878510a61a4c4f345598a5a156248cc6790a82246248fc1b9119223ea48ec4d703d124660dc88f291eb16ac47a4917839600c421384f0920b02bc3478d1a91b71c443f648cf93de1a4e2d283ff08021a4a33cc8c90cf11af62c989048cf3236c48b893b0cf227d446784d7139a14dc47d85a9260a4c1c4fc85790d79245e26b89138a5a07a2484c52d13a1236e33c88db035a251a46dc8db035a24ea46dc559119e236a482c77b0b71236e98281ad1295233e29385410a72233c0dc88fa919f16ac33c8551919e47d42ac855091ab16a442a48cf8372242233cc1ad0b160f4449a84030802169433c47ab8a7e239c8f385bc8aa306e448644d78aa224d43d585511296169426b8551080610042c6881d115e10e4464893a8fc716342c389f889af15443d5894b0b1a1f8c1fe8403119224ec37e928d118222ac293853110b6237c26b8119024e066c1b9891a918316341fe8403251a1bf48bf48518b22239a3fcc78121891f8e2a889268f634a344dc461d87fa10044f789d70c3a27b23d6d09901a115462a887ab8b26239a3d3d09900fd1a4e3498e108d6b42b4349c6a110a115462a886930b52100c200858d10aa206c45288b70d6a205a35ec4030802215440d88a5116e347435ac72d0c411a7e1a8819a8aa31544349c5ab0a7e2f1c0d689c7063627bc2d3840308021e0450583dd0cf34a1487f4551835a232418d8403080215444dc878111ce27d42bc85910b5220744ec88af25bd15462d485508c3b19ac3d6455987fa100c37e858522fe10e22a8c58507fa100c20086fd2506156226ac4d50aa213620fec32303f9186e1188389059a099487180470061186630c90290896410a30cc45708a2404a30bc4010806206a2fcc35906b60d5c57345eb8b261dba2e4d2cd0b9117a61d5918c8bcf15fc94d8a1a8bbf0f8c1b587e28baf089c14f87f88aa71eac456425d84ea017c0fc401380260972275c013119d050e0098142892f004c3d843a180260e82063c013018d0d0e00987a6849b004c2f3401d8026007210dc0130d3d07460098678839f004c30e41cd8026186a0e5c0130c3103a6009861681cb004c2fc40d7802617aa068c0130aa501fe00983428063004c018406380c64902029c1ad146900f60d28abe805b00fc46d402b8afe14cc2cf890480470f6c85a401b8b524b22009c013049a00ac35a40138bae006c0e7802d0bd2072c01180e50056244c1df8013047a0994714849708f6125406b837706e201fc09c8717088a364c2eb85e90e2e006c0168139039600f40688f1300a63cb206bc02301ca00ac1df81cb039e09944898e29092e004c2ef85d7039a086c06b88e70ca5035e35e88d5035e2302014c54709cd008e0e881cd0396008c4e284eb0d26245c10c8375133e0d444c582bd12623b144db402380560efc06b80e904de008c01489fa83a30f9c48c81d109d5245e0e681cb122d24661f386b4922f4ae43494913839e072c92c802a922319b42bf90a6921f0334485c2271af9241e810905d08ae3aba47cc57f25964b0247ac4b30a72147a475c1e50d6123a62cc876e91cf14fc8c348e5808e46ca471c75b03b523761668a8e91b7041c094401180760042469c337065e045a467c19d0bd64c4a461c119034509761f182310526082c3a483c704ba17ac0ce8f8084bb0f1c3a483e304624c4c82d825c8b9317247644259806a09623c9c53d11851bb62c58792808301043764879889e21e2136c53904d91f6e2c787da8d17166434548cd8b524c6a357c48f0d5d20661db88188f7f0d5c735438385021efa0f6c13103d9013e66c804e86f70dec1c142f9806a0be2465c1bf23f1228e1ea8d268ecb) (ReplayFast.packedGroup 6 0x42608484b105691fee2038b528a6b14cc29a8ab6896312c43fd428793a20a1c77482771dc927de569892f167115a6335866f15a907be06b891104d2099c11a856903de01fa19fc33f0a3527d63508b5893a33f1c7cf82751df118761ed861c923f0f5c48f490f8542243a154c9d101c60aa2485c2a112150cf619e91cc92970f1c4a545fd8462127a1f6c3e307d901062fe804093e30dc434d42f990ea08c41f09313077e0be21d0c659074127be4c08cc4825300fc094434387860d0a4f6c3c70d0e1dba4f4c0ab02051416282871a81cb0f14072876a93cf19ac8cc49e5a14634245c449e3853a2b4a4efcae325be2b824ebc66f13ad277633286c88fd70eac3f549278382249a4edc0d721ad27661ed86ad13c21dda4ebc2a10d99249e0dd8b0515ae2c1c4938ab493ab1c8c57b49d3953a1a8c52e49d193a230341568bbc93a30a9c14f8bda910b1a8c63d42a9855e22141548bc4859f08c4167461b8002186c98949cd8ca226d24e5c62f0a35272636b8222938f0dfc83749c5866e149233ac3bf160513c6401867504c907f631381fc884b165421284f093873abc7b4816b1e791b6e1df86870db6085c13249c18b3e4b624dfc64d00fd26e6305830e887b18a421e49b78e5641a235dc6bb0a2526d61bb8220859f082c16780030749269610689a493672ebc2f38b7a91cb08c41df88e48ec31d8433f9266936301a489b461b8cca32ea167c2cf041a186a4d7c703176926b60e5819a85f30be413149a98d422b6a4d3c6031edd12de0768efa868312dc1a0453b8ba64412068c53b01a12696393834a934708cc04840d181a210fe21f864b08d11a6625b8698867f0cfc28e4999902a26624cfd13b13312676232846b0092193c21948dd82c223724cdd13912e926666e089748d331c9434c4975844225d410c4997844208643048f6c932747ec43e8992932b115441d48e5a2322394132498d818226324c9d12902c926468cf851a8ae3173c7bf456f8ae215ba4c7d1d30d8b263c82a86c520bd263e36186c720ad26360618c1a9317498c13349898182031455d498784d2183c131456f8ade1bc41d2447f88e215f405e90fb08fd241e22c84531d1d016e4838eaf2042194c317805a8f27165c3c949838aba2f224bfc1351ba513e631684f892b70f0c5e8404f8856184402747138e26256a4bec4b30a3601c4904497b8c5e14824bcc599043512a62cf8471095125de08c8dd292eb182432946c1a0ba1b048324973833a363a26ec4dd1442047c536497188d61194303843292db48dc50c436186c248ca4b5c6270c0207f2151c2a3055e2b8232fc65f011a11e22fcc96d0bf225aa4b6c5f912d925be0b181610061168e2d18b9e92db0d841ae8ae492d72bdc1af8c2292cf47c461886fd185525962ae915092c728e45188439147d25862958a3892bb0b1c1a7492d896e1492420cc15108224b4805493d87a20f6c5fd46198c3224f24adc4252699256689d92312211255e01384b924cd255650d8c4a92a3057c0f5494f86ea07845ea493382ba24ca4a5c68721c525260ae8192928f0b342f249458a562e2a4a0c57b0afa2e8249dc5431a0900e60d78038926b057497640398b5a4d9c0bf83bf18a216b40bf936706ee06fc2d6936702fe24d451f8039145a427493783910726345201cc93b147a28ac14888b910261a8c1ed85a107664ca4517872315b20af41ab8329064e05140f98271007224fe90f8fac926b16b49b3817f077e24d249dc3bf126a464c51f49359f1228bc50d88b7214a4a3449a881714720dcc49cd09b0dea4b8a49bc921171124d651685e7145d24ce0ac803092631c0c494ca1b0e460d5c945492787b2033430e492583020a42491c543173a00c2490c59f268d15560c08d0889a71554269491f8e46470c50d491d8a6616ba399c73325f20c3248dc1e121ae099c3ad8a0092331abc2bb4333866623540e682948407080c10e49158042005409f42dba2420ea41e6822705b64642488c68d0cfe01fa486c3e3268924266b88774880f168420349038a9630ca47dc69b1dbd23de1ac90bd24f523ce1dd858d0cd633cc58a48ed881e1202431c3c310c521c684f91f310e1237e38e800c91ab1d2c82d46fb83c21f3a1fec3fd0df504761fe811c8b9b0ff42e6487387fa21ca3cac3fd0f291e7629b86430e891aa635280c50f39189635487710c4a129a349c6932315233e1dc891091830dc41f9485791661882427c95307d51ec69348c528c37073c30d461d8d5a4aa22a8d28f09a343c450d44038dea1042200c6fd13b90ffe308842a87fb0ff40dd81c1035e16042018401124e237c2d08c8b103a22dc4578a1b12420ffc4a583bb21b6205c947891b0dea24ec1de932a87ff0ff40d781bb11be070449384030802322c45b8a1b12420db41ef83c107ea46943be89150522251a1fec3ff07fa26fc0d6894087fb0ffc1fe89f10aa2240c29e84d1128216a430e85790b1a162c50289db07821e4c1fd899713fe1ec44bf88871172204c4278f89033226a40a287232191213e1ff855106ee240a3d8c3ff0c3a163450283c10aa23144481461d87fe18744d4840108061ec44a0461d8802100c1ff8551120625042d4881d117a187445283fd13e214f41b68195026a265c86d8a050782469472a897f0efa221c4ff47e386ca378a2a8c3ff0352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf7435084711aca02fc0668ad7002616a487f88bb0f42129c45c879f0b1622dc42383c713aa2acc33290e30bd6024c37a8481099e1eac0f444cf888e133a536c81f06c629b452483c70b160eb465a84711c22169435083d11aca22fc05f882b0026278c1ac83eb15a2199436385eb0dea257a568ce11116e211c559c47101f61212536c26f054a037c3518fc6949306b455749e3835a2aca458caad014241fc55d433386662c141b1c1ad15710cce458833322ca2892199c333158e2ad450c82ad0cde0f741b18b06866729241998a49036a284433784c1143d22c6458831f863e2b02476c58308e223b2458c8b1160e11c43508ab507ba4b946b248b1835a2ab41558332903f06b4561479b8f36278c586479b854a0a8456344a58d4610ee2388ae486672b0455a8aad16ee2aea18fc1ad161900f601e817e84f742741c986fa84a30c7c466403d957e227401e84a504a22c842c4827b15fe4c9c45b90a522222bc4179c1e106e24274276936125c109ee1df8abf07be456c1f88af1076a444445288af21461e8c857869d16521ab456f82310666024c055843b05e6068a128cb21113a2b441dc86730b1229b457886ff04a21e6c45288ab11621f4c851880904f62bfc1ea8357057a254c40f427b87720f7c581836b07120e2c6e489fd017e09ec34e829915bd094637f879b114a428c57386ff0f36229485183b90ce61624128822715be27f4310869d0e3e177a128c6730b12028412844a5913a00f459b8e150efa12941fc83930a0a2cdc44e803d15a21df41fc8b5906e22bc25acc89d007a12941ef8aff0e46385456f8abf0b520f244e888b716b21de25cec11925252d663568b2895cf4c9c57f4ae38b4a342454cd1c1156d0b3e56c82bd159109666af81a2807b2c8401e8b2908e2288c59a86a104b22bfc1eb8d6501de03ac73b4259913a19d454e403d913a2a741df8b3516422b8c1f0823110ea0d442c58b2908e200f459b866b07764b7c00088ab115a2024424907f0126068488c82f904c62bc40e982cf04b100f643a8351166a16943508a99117222ec40987a1095602fc4c2801303e62bfc391803d06552b8e5908b2908e22b8a572c0cd1ac92b8e59a8adf16520f6c3528d65019a2afa55bc72306ae294c15e92d6953b2cd45908ad10cde162c0508b2920fe21148518a99a15a2afa549c36b11512a3e70287c6930f08944c34a8d99b220c43714a6da2b62bfc50693268ddf1bbc6ba4a5387662b62525c77f25551026204854f1891292615582af1421282e1e3868d0c0a1dba504d017209211547524a05862204024a3c23107c6251a231ce911126118a501c95f15f927fe4ff8ad70546284a4ffc2a5054e28624f9c099014228424d4c6a3135126e64c583991371275e58390ad21e24b7a46ece7516711ff66028d0918dd0aa615487fc911f0d9c99a428984ca0a243b7483b8112261a3f1c1e11a7517be37086dd0d0e1e1a2d1c59f0b45032e00880ca88ff0ee42a84421881a1192179c11911b9026e06b894a802349b400881af03760bcc01c8a0f155a026c23f8ac10cde108223fc47f1c2a2b0a23fcc6515750bce0dd81af002211fc2f782f3035e06ec56081bb035e2ab433780a108432aec2d0857d0d42314c4228847214621ac44790ed0b5e1cc436442f384620f0456085a107c215f43f185af0a4e48ec29a92ab10ea12cc2cb835105e609943b782110dea0dac0408ab323ba1c8c4af8fcb0d8e418a179c5970cca1d6c00084f309de179421082f28fc721a48518a1b1566004c05f883b0d422aea2f7c1af037611fc3f18aad15862b042f788ad109219ac0508c5315751f8e00885ad222511fe0088e15002206ec0d78ac308fe2ab449788ad109219cc15a80a118a511fe2d0857d077e2aec1dd862b157a275c29387e31566286c2f388b715621f2442390a505f211fc40b8093081a1bd49a781a28fc70eec43a83bf07c215f43f1887706662ac406b809321b6237445781192665275e2d0840726762acc37f87e3156119a63508668930f0f8c8d04921880e2e0a11cc4370d2a08e414a48cf81a6035401842cf85760b9a01ac035059d20ee434912713820ad2334c0bf13810cce1188d192626261c01a833289a31a9415088ce819706ec06541f58dfe07d2008c1bb0022032e0d78ab880231b6c26881af03762b043518291117622442be85a1117a212c2d787a1116e211c06f8abb08e24b642538435019602fc29389d7254e14d4490853301f2024c62980bd0cd2103441d801108d239f4733821304ea39ba493cb2b165a0eec90c44d189a21b6a44fcd25034d1b6e0dd81af155d184e0d78ab089a306ec49384d10efa0fe425283930a0a16b40418227094a0f7c2d081af15660edc56c8ab113e62af42aa8aba8a0b1df41e087690d0e1674132861305fe141436d44d189a206ec4ff85ad010605fc50181af15862acc44f8abc94032b0c5588b1b157913460dd8a01140a06bc55e8ac3156613449464a05940206ec01c8a03835e2b0c55983bb143622dc85288170dea286c45e884b116e211c3e485a10afa16bc2938abb0afa11c430e80bf01fe024c24081a3081a4d3a500c1bb13ff249c8ad857d035e2ac45619111114a428c6848aba93f715f44f0c59f13b11dc62d089e10ee127e60df8a3e93a30f6c90944b18726129215ac1bb1575) (ReplayFast.packedGroup 6 0xa740508227075a162c3f58823104a09fc19087c92242072416186ab0d4e068c5f3824b0ce200fc43987d703b9096661283c50142089c14e83ad0b160f343f8835118b2342445b87c9224209643c747f18fd6208c8518d0918b1096615d825882ab0b6c0aa8bd306a60af41d483cd04fe208c8b88ae317dd055616d815487fb072c0c9415587520d743f58823214634240aa42db807a0b6c36c81ad01420eb45b783690b162eac68488b70f92057c92781a285b71b642c583cd053a089c0508819058220943f542c1853a0eb43e482db034508e611c80fc823b04742e683fd05820ba211cc7f1171a08e43f88c8519060eec33585891aa227f23f8c239035a2edc5dc858913ce22c445245fd8a7a064a261c3e9200d13060528933033108e6260803d0472130c5c68569189a0f541e3878b0e46188445b88b9100e204c19e8c2d1ffa0ecc15e8895065231f40a285970a7a1dac16e8192898713045c684c11906302c1ed84a518f108e65c684c31816162c1058c8317b219bc3c58239189a1c8c31088b7108e17f211cc0010e920f8c1b781ff1f561a0410c860904723b7497e8047006207c442c883a89872e345ec8c830cde16a410583b70fe1130626086ef078e0f443c581ad0b160eb45d584711c22169435092a9116e02fc3e48847103603e40498481034641fc261866524062ec2260c6ef035a2d2c155866f09822eaa479c6a30b52237697280229163428c7088baa84fb1c8c52982bd04fa0c9a19ed1470679227e35182a51fb522561d990b690ff0ecc8fe87031c591e5613480f9073208cc1a2cc8f068917f683f8c788ad307fc7d585fd06de15a23abc0d300611bbe0d68bb68b070d645ff456981aa034c4638030899f0d8c88b91fc85130f1c144433d84620cf21b1c12706c513261ae85e888030d7426443018f2a0c021d0cd0f025704ac098803086c71c0c43f433d929e276a199c39307220dd468a422f825600c2105c0a117b100f601e820b03ea0cf411784cf08020d8c3c0885306661bf42b4927f25ea0ef41d04569845e133c20083630f02214c19986fd01ba10ec78389f11151100670a8a7f0801133e117878110a616ac50f86ed06c6283c19986fd251a22948518d09264e284c50b92f522b60e8605c89f311f508be19e822f124e0d8c3358589074206ac4798aba8743283c50f83bb0741121e1ab910e8877262456d80c3155d10060d58aaf1576175c55643a18d4227f21b1ca2703562b0a19eca1d03562ae2199cabd03562882117d1cb144907d6105803d045e1e042d591f50b7a14fc42983f906a2149c0f481f515722c9458f85a90dfa4b245498afa83eb1e042d588530b7a14fc54691f503ea1fe497a83c9066608b434d8401164e133c56e4333845a0cca0fac7810b56214c2de853f151a47d4197927f077a1a6c0fa83339666103c599869b027a2bd438181271e5907d61998b27159e07d457743338dfa103c80e41f5814211c40fa432f82020ccc081422f841600f411785ab0dda2ce459188c91662160c56085a9165611c4197928d114a428c42a8d09215e188493d84af15c21a7438f8b0107c221d404091c9067a25644e2432f96722b4c4fb88a5214649ec580915b16362bca117c20b007a08bc55c8927164a2c7485688b70f9242941978acb186a199440b86f50776163437e9111163e2bac8548b9d0f2d0cbe4938b25215a22dc852866d07721d5c2c2889e845f00f4105822f124e0d8c11883bf11920cf40f484f1065e199433590e3165a2b0c5998093215a2084476432f806e07a41b1887506a208c497a83e1077e000446e83a507421a74350808115762c9c19785a90c861bf450143a191ba16240f484870876440455e8f6d112a190c37e9058867b2324118887507c20efc2d5853f11ce15742b08563074a0cf404091012206355c1d08265042e11b219ec32f067a1bbc28f422f924e15a446488dd0b1208bc2c483bb162a229445688af214621243d188b1215a1884566872324ea2bf48ad8aec845f2af4593822f159d237646e8b2d15862ccc23890ad07ba160c45b8d65108e02fc55949278b561bb62c9877f0b75121e2c4901b081e2af421dc3bb13f90d8e1b18ac315762abc1dd85a524310d8e4d485a907ba42bc45b90a513be10ec4934333a5fa021c070422f8d42281a105ccc7045e2c14199803d0b16280458783bb0b5623245848363251e2b1c45287d321462c1c23885a524f6342442a8af715ae12bc1f18ab5215e188434e871f221244bc10580bf119a29b40a2853f227614921b1c67301422324584858b0dfa24bc37688a5115a212458384710b4a121a117c22f06c5227e4648b1e845f00f4199822f1192275452483d114fe207c44f8439114a428c65985a524f61ddc4f1869d227929b62d585b712ca058406b810293af103c7f349d5919229fc40f889f087222948518d091965227e0d68abc845f0ccc117803c899f11c435690211aca103c0668abc845f275c6598a01103e24bc45287d3214623241e884cf0b4a49ec52487770c82278c34e871f07c607fc11783ed052a02fc44f89d4940316ac8fa49d7835a2ab244fc399113d27565008aac899f06b45568673125e02845f688ac866700f41998cc7063e133c4ea8b0513ae2ad24eac4cf06c60ebc58a88a52146384465a44cf94da2c145878b07156a)) (q (ReplayFast.packedGroup 6 0x49740668678845332946498999237626ec29687448437008c59a81f700460274641837100fa317c8a28c1f06b61c8c5db8621029222e445e88130faa0cac466828104ea052a0fbc09d0046320c10d8bf518860ec41e08c511606307c0fb8c5e8437008c6218b35013a320c1e08b0318be1c8c0a641f7844e32842d28ad8829b135c5db40e5857a07dc451407d813a008c0e38c828047090c1e0802318a2008c12183c106ee2c0c1f88391079201f40728bc316961a8c2d48b95117622f444887d5057e2fbc06684a5034e2fac0a281990322150c18281e911d2190c4ee40e587820ddc1f883910bc20f241c9926f160603945ae8bff183a1c8c1db85870c4222dc45d87c9108e224415f814d0452305c2cc80df01921c341159005047e19943638241043642043c78631067508fe80290630eb6423c39c86c884570ddc85882588453161c1db866f0142120c0d181e90232150c83a414d83a6188445b91212446305c2cc80df01923eb47ec8259060a4bbc7eb86650e7217ca072cb030542089c4798b7f1ab622ec3fb92e5121501f612183c100460ddc1f883c91606037c064807d01ca0a845fc8b5d17fe04741d885a9215e1c8c45b9005100e096408c82ce80fb3eb408e807d179a0d5c5e9411d97f20d5c5ff40e5979a2f0c5a58bd30b522a645ca407d844e23cc0728b6e804701f412191450106090c03e909d07920dc408e814d157e2b7c57f85a9172a0a8411386a3076e1c8c01188bb0fee0756141838302950536092835b0e460dec15086a3029724fc7d8412583522dfa08ec24322b601f6041824305aa4aac1e091a506a20f8416c874907420ec4581807d03522eac5bf811d023e169485c872322062b6445b90f9044a201c1678db1248e3c7208ecbab16fe169485c82bd07ae1c8c56c88b9044a204c23a407d876209bc2cc8abf11fe2bfc1ee85a9057a294c3918225045608a4310856f116e22e44038813112a0c9c1948b2f03e605340a5868b052a440c87c81d522920b9c37a8701023204944748db5023a13dc03e83391eda187c3ae8f7c83ab08a407181d5047e0c0474042d585aa020a06dc35501b50b561d082ef075606a45ae8bab16fe089c16a43ab87622afc56f8aff0b5224021d0c2ed15e10dee0d48b5c85b32a7416c8bcd05de2f4c39184d716950b6654e82ef05d219bc0d48bab16fe42e42c580a105b10d8e2d48ad885df071c12142ed83522dba174c1a917450b66410907e85af1efc3ba424385b2090c16b809d1aa22e3485788bd0faa0dd408080bf01a603541d088cc848702745c685a907ba30b45ec82d7076e35448578243116e22e46268ffd100e204c15e8723112a0ca463e81450a7a0ba417782ce85d31e2c7f042438f1602745c682d9185a2f6416b83b7215e22dc3e4880702be0d8c63e81270e0647f4174824305da07fc1b791b086c70b5c1a9c15f0a7a431a174c1270e0607fc1b78f1f1fbe051c10c42d9813a31e406f8c0b17b20a84350878b1fb50b5e04e936516150b562d28a52857f0f14184822304321c3c38486311aea44e449d8652840f152466e41c787822c0a072cb7f13a20f4a06dc35f1849032635190cc818f4abc45d409d8dde1b640dc81ad05560eb41e8809d175643fc45f882b19da0faa04ec1ad07a202741f382390b320aac1d683e3175643fc45f882b07d60d442648b6f0192440c880878b078a031c891863b1fe503260d6809d157e0f441f3823917561a8487f88bb112222fc41584c916de22dc89083c507ce1d243c580e51c62261a04ec207075a037c174809d0b060f1435180db111a0f9c11c859905561e2c89186650d9902761e883ad01c6467406d87ef013a16948d1409d8d46089c15583ad110e008c45d87f70506071c02f809d0706309204ec2ab044e1a8c01183ad06a6316406480b7057e0b5416c837b05ae0274180836285d30aac986882321460ba406dd0a30556036c7088c58840f0c840d683e704722d74351822707562dbc45887ef111a03961b483c50b320aac1f3878b2246199433e86cb1c1a039431f81d3040d0eae5ae83ad1162208c20043639d72399c0a38e4e86430f9c44e42ef8232064a174ce1118310b6e3438b6f06d21bec0f0895b05130a6c119812a846b0fcc11a8709082500360068155047206b414482da8587201c161878e8513165c4f686f509760b4c7fe86870b160ea411e8b7f16ba0af43918151100a211444b82e9234e0a243a18741034208944458ad90aae120216dc2d31ffa0ea45bf8b5d17620544402836285870894144400d835a00f41b7835d062600f40af800d049714f40cc400d8b160ea401e8bb1024e1c0c0cc81910a4e150c4408b99081e3ea47ac84d9001a21742fb87c30fa21e9444c914323fa0bbc903874682ab1b6401e8155049606b45b78ced007a02841d58b7f06ea162c3c98bb10e460b0c0cd82590a8607a495d89d6858704640d187c7214609fe8a5864084b30644285819a84971b641698ffd035a0f44050858b07522dfc15e8723099e2ec42cb84b30a7a092c08c81a30f8e1f2c3e4850d10122094173823f07d5092e15e83a9032613cc0a286f5105a204440988070f1e209c4274155807a08e40aa824b07c606b45b781ff0f65092e16981c986de07fc34082190c9a486c0f8415582aa06b45ae41558baa0b6c0aa825906b2) (ReplayFast.packedGroup 6 0x57c0c84281835e07045aa427f96c214ac3c98b5a84ab165420c84b31b6a0954389870b01d21e9a13ec7b90b9909d6356888484870a84121426986b6202a10dc7ed0d1e086c9a442598b2a333c20c8cef0ada2e7427b42518b3e247211dc5730475090e2d086a30cde43d211ac0af0d124b4c394420983fe49bc628838b041108ce29e89ac84130ddc1f089cd132e0a520fac3d925fd05562ca8916829b14f40ca413b885200c2092cea3023b241c504409d9d4a49cc2268e98813701342174023802e3252006c02325aa027404d822d01360274011800d02ce0f1c0f0837112361ccc055812505920472092c3711a2a0e4c84e411d8276379c388891b10de035c165891104124cda06dc74900261ef406a84ea813b00340b383a1013a026c08e80231c2a003406d812505d20af41eb8723029a135c5d590ff23ee22e405f8813262e261208ec09b001a059c04e811d07421df401187690b3a00340b38ffb027a036c0068023023e049439181551e51047600682ed013a008c00683c701b60dec1ed811f0766049417481a9057a05442c58bb70f8e20146ad81a31eea0b9a04ec02301360f1c581409b8f6e003601192d5023a07d48c98023023a07d400686870df60dd411a8490801b008c08e8687001a1d4c0e9807d1ffa026c2cb809d185a31345c6872307660f5c15e82430c41027608e802313da1bd40d68b7f17562dbc2d283a90e46452445986408137008c006811d00fa252c049809d035a2dbc5bf84cf176101f600980d5013613ac4a3400d801a08cc049807d1ffa24f4011811d0d0e16a40d68c79181630b4626809d0d5a0af41d987230b2e1de4121c2c3116d08ce0068023023a1a1c1e38269044a01f449e85a9035a31e46058c2d189a1c8c35683b3250100365c6800d174501f60fa802306de01f42d482330126056c07e8191035a046463c8c0b185a11c406686ad0766162c0d187c7224e12aa0adc15b048508ce0fa836f0046047434383c704d20e4c11980f9026e1e52121c15701ad00360068b6e83ef165c38389ec80fb01f45c6411d83ee047210dc2ff08e507de96a8022823b07dc0fa926f004607dc0fa811d0666426a08ec023078e07dc0fa810318a2024c01183c71f120ddc87483c901be04745db8ca1183e317c62185a90d5a34241ab88b91f5a204c55b411d8192086c3918773117222ec40987a1023a2e8c5d58b6f16ba169496c835704f9047606487230ee622ec3d088b9102616a41218c1717f2306408e82bd25b2069419442438b52032439187731172204c1218c39094a30ea10dcb7f043642ba121c72304730d5c55b814a843722dc3e48c2518ae0ecc8fe858b18b6068c08c853d033507de011931d047107263be83f902ab12c4282409d989a31f47fe821b185901f60fa83e70472008c5d1800d05b5008e011807d07f61be404e83c500fa008c3fa87090e1e1a141fd889d03922e341db8c7902aa31343918621116e22ec45e87f70faa082c0fb8c0a84170f7411386ad019a1e3c128828a82ab008c03e83fb013a31e43428de718fa161c1db836902be06440aa81191816342445b87c926210726011807d013a0f143fa87090e1e1a140d68bab03922d740fbc1cd106e1b74324897883931694113829d0d5a23720aac3c50fea1c243878685039a269441b897880fb01f40aa81b382ce020a0aac07d17d6027401181f501ca05545ec40e58efa4c0203ec02300fa02743be822c80fb039403e8c4d171a227439183d50b521dd445c879f116e1f24639809d04160edc2c581a303661e4c63e41b3823231cc2c5820b108e31e423888ed103631a425f84c50a861a7c3a1407d81ca2e349b28c73076e02740fa81b318160da44a8815f0e3e06443108119116e1f2403e41b383ea02741db836918e6057c0c88119036601f2072c0e51139027604e80232326175404e8023232607245b781c9035a30b20e4c09d0046464c1218ffd013a07240fb8b8d189a0f5415e82590b521c8c3ac8c0b0eea22e4409853d0652051408188770326029c0e54259813a072413a85970a7a12cc081810101a6096213ac1f704862e346058c4d07aa16a439189d1116e34a20fbc09d0392090c0728ffd07960ec413a81ad16fe0af43918bab0b4a2b643ba88b7100e07dc4a981190a7a12cc201427587960fac41190a3035a2dfc391827e84b34bf405d81cb1a0d03960b380e4848702741a981c884570b34096c12d2615072604e80232326072210dc2bd10fd072610d83b103923ff41158c7d171a31343818127057a08fe391885705d508ae0e481ad16fe2ec491584ce8393072410dcc2d035a2dba0e4c21b013a008c11581c9181508ae0d681c916b9086e10d8c7d0206024c0d991fc845325cc126421b835a2ec42c3835d0fd6209491582c083671f1c8518d0918f103960aa80fc813b020c04e8023113a0fec1e0877d01ca165c3b586f5074200f41d882bd07ae49fc1bd8227036503961fd83c10efa0e841eb803d07620d5415e927f0e460dec113850d01ca201444a8bb0813b008c44e83fb007a027409241f78762201c564878e813b008c379889c80fb082c2c581a28047008c03e8c5f17ea07dc10d83b7013a320c5b38c1f07b6089c1b9909d07222edc39185e10c4222dc45c88bd0f1e1e7c3ea82bf045608a418b88cd019a3282115c5431942))) (q (q (ReplayFast.packedGroup 6 0x21ac4a284b0840f168400881af07d6135c103812b045606bc0e08b55002210c4248422b825630a4248838302ae179c209420789ae0a0461481af0b02070410381e90a66101c4ec8b7504562d5226bc1c109ae06bc0e08b55002212446148d09116e1f2426cd22b0801135e0d78945035e30a41c18581080e3eac5ba4281835e0fac02d85ad0baa160426480bf0d420a0464880a10cde27048f0907e850330a426481af038202fc2d685d50b42016c1f586a105022d5406a80d3002212442c0840316ea3eac1c1428185021ad2268c199032215240a0422b8706055e0ab822a899f2dc4148827e880711d420381450a4e0ff420144c9820230a221fc6730f6224ba103c549083210fc2ca86850f5a081a262c53313b112fe5c985a3174e00be299802e88ef067c23b44bd8832374c2328441039512c62cf85ae895716842d744a5943622cc8a44401a3fa1002248c1c1035e2d92241c1af16d511de2ca857708ee055223ac357057a247a231c9d30d5a1a84531443b9a9e2292214c6a10ee10e861e08c5080a348ac8fe40118b0200441d0926c80230b4c0288010882707045ba440183822e2a1f5c1c11711014602883eb228e0e0a028c37500a10f162038b7480a30fac028840103d214cc1e2819a8803451c20084291245100e0e0894480b707045c740518742149c2d685d500a2046402d43c582320e842d685d500b7100c2d080930b5e21ac3e483b703450146028853d0a864aec0f4852707d6040c0c8850900b6296a095c1c11721016e1f583a1192216b42ea87870b4216bc4358847078a024c08080d312664a7c42092f7008e0e6416586d70daa104c0028663048a34aa028c5ad07421e2c29e8543257607a41f5805125fa016c095842981a6040202dc5430322142430c8dd700b5100e08183ea80a303e402880d501a604aa028d1470322057407c80510ead1006098819a87d70e8461443d3a1e24a321e6c1bf14510f2e2d683ab8f0649ba1d4c1bf14710e86169914500210e6e50692788707040406a824d02050dee169801086ab2d3c9468b48847715d411d433f86ea0b1c0ff8fab1aba483c01880d316310cce9468b8a865724b438a42ff841a2572173c23701a611dc0538090859f093424e42c187c211ca141ce9108c6224c43c887a84a71574991421b8c96193c03f418184620f0c2e140e58876495a008c18104fe086c14181af08f600441b9857d077a09fc07283f107221684129813505820c2c0f486f506aa14cc99d425388f60044072920106e60ef41f883c904a61684167857d05ce2df450d88b7214a0bca173c3bb05ce15445bd42cf976a15545d7425388f600441b9833f04a60bfc5a7425388f600441b9857d077a089c05083b7059e094c49742cf9ee20cac5c1425384a622ba141c1af05060b3a129c7a31186094a167c47b059e0042141c47b00220dcc1de828307f20ccc1f8428388f600443c985a105062d344928b48850711ec008879306e60f6c2d0857d048602841db8bb30a560cac5c0815f0506101408c871f1212068a195c57d080d094e49783b90ce6094a17fc3bb167e15445a4421b835e06041de827f04360dcc17f832b06f603945d3915b07e22de41c88a1b116e429440b928d0dea4b6c5d0437b86e616b45d28291117a212c5f185a10f26250491c85ae86570dcc1de832b01ca456c1f88317072607a4962833f0b020d541bd8b4716f611fc5d4435586f62eba195c581065607a41aa8bad06f714cc4f043558b4214cc24d432b86e60c5a17fc2ff037e28d217fc32b07f627e41b982ff067f14f486142ff837e28dc4b082fe865700e419587930b0206fc51b896113c10cee0df8a3c865727e40df8a29147a134451b43178a860b04081810104ab050c0cc421b830209fc10d82550b020c5a12ac0cb0a4e48ec12a8534862f16840dd89d915750c060dd8ac285ff16842bf89d884374a9c10d85ad0f0608b2176c9e11759086e06585ad05de0bb4224839b0726086a177c1bb15810bb61ed85a105420a4445e884b03762aec33b93470cca379c55e42e98d5a1a8c5d642bb93c228da129c8a5115a14343f982bb19fa094a173c57d08e234244ec88b7214a217c25e881685ab205419f4181835e070416a8b87019609fc0c08b9105ce0ba4299917917090ba64fd8b8885cf2e2c94688af109624da0c0c0cb0f260602105cd09116e22ec45e87f70faa082a16ac1af05a90b6606680c1153d0b5616a827f03820b6216dc52b16910b6616c85ad1722227416d84b3026a14f44bf841103d21bd429985a126750b6e16c8b9117164a344f288a485b307043428de703032e2c2d083db05b206043bb42d98d5a2e2216ac27f1852070416a81af171d0b5616a82d9035e149c9368945026a41d216cc1af172216849368b8909a218ac99d8b4117161bd41ba85dc85ab49b43c982d5035e251216ac1af0b42160493685ad17121a942d7886910da449c44882d501fa4b9496c42d586ea0b54482828085ab1b3c31f864303d2150c23581990a323faa140c281054a0a745a64281971e0a845a0427f84fe06bc5a8427f8db609fc14081af06e60ef47c48b5321360e441dd855114362d6c45b8135214a24ac18542cf8b5a4cb2161c59522150b062a1819a84ff1b6c13f8280857f06fc515427f835e09fc15f920116a50afe2c084068507) (ReplayFast.packedGroup 6 0x14402d802500a2016c00981c116ca01f45c8802f0ad22dd41dd855122f22e2a03ec05100b6004c0e08b650b0216b406d8529128a0f12009c1c100262e4486d88af0f4613640e080131722179c5ba90db115e1e8c1d98157005e152402d858102be064c08c81330346233c07d40138382014402d858100262e2c4a287031252104c03e8b8f09562134053401380a2016c0e083c7076600bc2d685490b2e056c3c591230ed6199433f86f5000207442d0801316ea0d5c4af84a50c7e074c101401384620f8c00985e501a603540e5833082b71d4c0fb81e50ca207342f7405b80b600bc095c377062d02f60a2833a80b706bc02d837b0921016e0288103015e040405f8051014a024c0e0802f025604dc02d87c70f9a1f248519127109221ac3fe80bd12a904ae04981c100a2056c02d87c70f9a1f248519127109221ac3fe83eb017b081c25480bd0a4e10d4210405b876616048fe81a306860464115402f83d20724017802500a100be2d081c9005e1604299805b080e16bc43590a5048601440e081af02562dd486d8333102e124409a86f510c5090e2c085a10b5e21a48938407005e029e3a78051038206bc0538b75002619a45c4405b835e016a0e4c1c9005e014499481af0a66160415d82ed16bd072601785330b0207040d78b8f09022d52017c1e900a200dc2c081c1035e09fc01792d503924ca45b38b6305de2da20e4c4910a660cbc1e2402f80a207240d78581048606bc0e08b910b4200ba13fc05106aa4b540d7853304fe01441a2932907422e7c1778b7a874316842c089d886ab07240d780510b020d14121d3290485072602881af038216040e48e1500fa14cc1e241c980a207241a2c5a1035e07042c08b89098a2d521a1cc0918ee1874638433b8a920ff2177c57d05dd0cbe1b4834285df14cc20342db8d863f3215fc4352569055623b8154850306bc17742518d7e27fa104c33b22e5081e2be84b0823b149c08e4181815606020dfc19d128d051e13f8bf882371d243b0410b833a255a07ec5a50c49029e2d680fd035e07045c8932500a3029c0a3811b00a2081c08581e9014e06bc2014147835e0f32085c1af02360f040a380a70022059c59e8581079a2d145a384710b3e09440df8b4d0d42082445c88bb117a204c3d084a7038e2cfc15e835708ea1c8c1eb83270c5220fc085881c841342e4684820884a3029c08d85810a66101c0e38b3e84132cfc5cd8b3a828f029c0d78011023601441e6814716862cf42c08b47005609445a788692146071c50d8b3e837f385419741478202040c0438549097903e62e48004814f06bc02880a70a9203e408d801106ee1944111875d08d9029e05381bf0022029c21f8533028e16044fc9111115e212c25541bf837e28ca053c11b00a2029c103c5490202040c1bb8254814f046c0a3858101f200440f48533014e168416d828104120afc25f8489175d029e08d837700a2160400881010206029c103824307be3e24104849707120d12140c5a10a660a04244892085b716845b9848916d10afe299802b13c22d82121c9b30a6600ac4904207890614cc4f0827f080e0e0c0ab8b62828f046c8c980f98236014407c82070b5a0ddc0a382c1057d051e19d82910d4622ec44882a11a6a07a42a48199028a11d40af81bf145d03e608d83cb040e046c1e0824301f22d7c2d0822714a62c0c5c040f9848601442cb811b078200441bb8b0301f20b6c2938147033503e611182190c6244e4010801500de01ac26880f90ca61a2c97e42db82360f0458185810575051e099814722c61dba15dc5a109361fea121c3a10235081e008811b00a20f2c2c08b71074209fc26782a10d460f6c45d824311222da410385270a661b3c0f4863f0d79081e26788bd1096081a028c051057606bc5a442bb835e01440088b3d0e060b6c2bd83b3024e0f3415d847f06a90aee0088b3d02360f047c48929167d014602882bb035e0ea2264c2e913e90aee0d782bb00a200440df8a3f145a258409384c8857706fc0d7811b078215ec028896118a20aec51544c989a623e219dc1af067512be2578ecb048e3b1a257cf8d13423f4221fc1bf14590d26081810104ab09540cd4051835e0d24028811b087e14cc5cb84af06ee340a257c14502be11d45be443f8a5601421a4c051002214ac257420789622daa028c1af02360ddc21f858109ae004410383b100a2057c104819102320d24548847fa63222ba1a4cb6113c22eba028c4c9152222bc3d185e700a22df2103c37716e62db423f83bb040e16840af83df16060824452838904fe428c1a483db24d5135e08d83cb087f046c8c981af02360f04581843e8903168424d443f8022046c2c0843f09ae2ecc5be87230901135e1e089311702135c2588b7a89af21a4851829118a22d4a21fc3c116e2135c21f8b6289af16841b691a5093609fa21fc723087d13265da8931170511fe5b98b6d08fe2d8a140c281174d12be0d78b6c890310a45d4443f88522daa206c60b0e2d100e0088b3d169e00ac5a3440182be431a140c5e716f108ae2a48192840f4a3c5b9411b9852132405f81c10b02004424881af040e32442d685d501420fac11585a10c3a10fc5aa812b01a603542cb81cb023607a42a484030326057c5ba411b88e20944434886b10aa211c2578481081a046a115c4010f92)) (q (ReplayFast.packedGroup 6 0x16f48f385b6887710ec84f459d8d8e3f6a2ccc0490205165e2d292c68b2b1bf42c2889a825b056409645838b561e043ec4581835611fa2bfc1ab08ed15f60d583428af706ac15d45758a6209a2264c6350ebe13241bd866f09a50e3614d819d071a233c06a800b160601141268d83196200f214dc377053515ce3c0927e873f002c001839f071a000433282650b8d0a6e1f0838d07e108be754816f1ec902a60a881e101521ed4052829b045d0b3e07482ce85c7181c30686e2813f027c1718cae8adf0a9c0d684208ad311240d684128aab163424342ef85da19ac17743cb815e12748dd934885ff0f8c39382fe85232dc40d68c2f03522bcc1e58291262900460088d2e81930044064400d8022003201ec01100791546008876c8a6b004461e45338022326a296c011233914ae0088abe8a53004453c451780222982282c011178513de0088b5c89b3004456f44d780223082269c011154d13460088caa899f004464e44c980222a5a262c01117fd12fe0088c24897b004462b44b180223132256c01118c112ae0088aa08953004464c44a580222ec224dc011165d125e0088c5a8923004463e448980223072241c011194d12060088ba288ff00445bf447780222dba23ac011171911260088bb6887f004451d442980222c2a210c011190910660088c7288270044641440780222f32201c01118710ff60088a6e87d7004457843cd802230b21e5c01118850f160088c448753004457f43a180222cd21bfc011166d0dee0088a5086ab00445e9434580222fda1a1c01116950cee0088bf086670044651433180223282197c011193d0c5e0088c588603004451142f980222aa2177c011182d0bb60088c1e85d3004460c42dd8022302a16cc01118bd0afe0088b28857700445d542b5802230ea153c01117710a460088c430b521dfc62385ab03522bcc1488541260e30fc2ae928d114a428c93c8621265e309a148c0111192310a144d24321810a1e53884dd1e910a062a2920484ff1a0c8b74275802206e401e424394b607a2101c1b9036900d63328683000200d20fbc23122d2438a0ddc1b503562a2a0dac011190a06d42a08b0f03522e420c0c017002a060407041b5802206ec6368c850b5630cc63a81f71902103c29681b483ef004438c8c84837700440dd88e7190906ee5c881bb0022321429f8b9103ee188438f872312ca057c62741f78022321429f858f190222dc3e481030202024c12a91fd06ea30c20f6c8bd0faa22ec3d085a7019a1ab40fa82bf0959073e30187c0836b40540da888103423cc20ddc1a9161d02f608080bf01aa034c05e81a6836b40549058ece80ff1d2c3a6807e82a307841e190d705123e12058c3870fb902a61e1837521ce07b43b286490596073a012c37721d249bc1c88393004a078468a87cf13921e0a012c3bf265243a4012839302a249bc3c181b501c608240e082a7072e0e541bb80a91ace44ac0588543033606642f88045028224cc2598597011615dc0fb85170e6a06ea0fbcee701d639c2058c1e909e2266497b40a9a1d20e4c012932906ee0efc05880a90fda071c49982330332191c2a1899a837700940a880e3041207041538fca836b00946568ec082a3009407181bb265200941bb90cb038207dc87381c7036a038c8ed801106ee26d48e781250a7a30f4062c0c502a107de8748393004a49bc1bb83bf01c61b5436b909704ca078c10981c723b60a1a0e3c3770042057449a81910a7a05020ddc0dd1d8106d6874802524de0ddc1df8393036a038c0dd80dd04261b5414381c1802247520ddc37721961a6c1df932924de00948748393036a45742ed853d126a44e411041b5939209920d7c1b502b7056c5b686fd16e5056e37f89ae82a339fc0758eec824b04944e3837f1ffe1cd484241258dea219c1bf90710e76400208ec66f170d034687f88bf105617a2065c125023a408c50440c581ee03bc722407d80222d7403e8ba2814f0d5c574407d8d262eaa01cc35702a100ae00888ee802731e4008c013035e01f406580a7056a034400881bb156200e41dd874f0b02090c01588af03d21e8c91580c481a3004c936407d802606ec03e80390e9e06bc2c08aaf0406090a065c013254d014634490d08073004c95380a7007216b444e83fb02b500e60098039254e029c0d781bb0b0216b444e815b05020f8400883c107e207dc1a88b0303820af450d8723116e201c44a8abd056a10a406885348073004c0dd807d254e06bc2d6889d02b62abc14083c1052222dc01c844913a22c0c9844039837616b444e807d0766029c05787ed0d1e071c84b86f5269207041a881d30949004e009803900a1004605380cb0021080e45290a31a120ad20e8c27503a103462cc84191b6a0344101883684874444561422b976638445d4420d9ba60b746da4207a1c2105a101c659213100d611883e311aa073411883e311aa44241068035039e09920e8cc0d0d42301a060ca3f01822d8209fc98d03a10446088813e83ef06ec30940c5835e068c8fe89771579030606280c1175d0796318834a83a30b6453241c9823e049c59341c1835e4c220adc1af0601055e1c4930281f703a436f40db8d1e453a065c0af05f101f60d7807c814f004c065407d86f62ac202dd0a50f920eec61a81a30cca024c84b402f85d213245af4013835e) (q (ReplayFast.packedGroup 6 0xc64180833700de44e41e7800d042a0cdc037913702ca009c05d8231020248fc14783a5077e098436e802b0f12167218cc21503d244ec04e4317962e02da18ac42f23fe10b2180c2151bbe18f404e81e880ab41240028fc11e623bcc75185f5007e485c02a4185a096061475342f994e62a1454589eb14cd0bb6080936685d305f4861803c85a30b4426c82d9835213da168c2d921b6229485182e9098a0f7c1b68f8907120b4427b42e9a4f60ba216cc2dd035a13da13dc45b0a4908e611e866d055a1e62058c0e30afa05fc012c0b1004a02da0e3c0390701031e15d8d0909ed02c6006926f0f0602c446080b124de1b5c13d40b1a4de0efc1bb90eb234a031c1d581e304721b5c0588101014a071c0704239877e0ddc8d289b50297040c08080a5191d031e006926f0f060ddc8758393077e09944e4926e817b12fc218831680731c8c1eb8357057a428c40780390a1a1dcc19384f7044a2c4205bd36702fe0bb417c83c1016e314428b40b7887e4d9c17682f902fe0b6405e926f0aa2188445c88130b521afc1e0852907aa09bc351837707e20e441c980b706f6345411c83fc816f1a8c13786bf076e089c15080b7018e0c540a542ed8776163416c852902fe4d9c21f8e39264e0ff445b83bd06e642949468755127212aa16cc17f26ce10fc1b683df22b60fc41fe838907820be41ef836d21b6229485182d1a6721882063c3db018e1de2160c78106390a16324829084e315040c9424b8b1a1732104c02b022a02f4104824b007a0fec0de8428849702f401582092326232a104c2a7035602f20fbc3750cc20fcc03592b6817b07dc2b781f7022a0dfc25682f906ee0a9c1ea80bd078a0d5c15e85a90e461dd445b88b9100e204c1948145112a092c24140bd805602f41a28b6709ae0a9c19983b7041502f61df83330b4a1c8c05e8b672136135c1c982a70d5a188496280cd1176133c3d092d8817b0f141ab82bd25aa1c8c1eb83330b4a0efc10484d707c208c41538621116e22e445e880710261f5444a83270652120c0f981450a7a02f4149895909e2034c06a81cb0c2908261d98357057a1c8c1eb83330b4a1ab43bc88b711721e3c409832703e609c41bb926f139a265c7d641f7822a00ac0fb800d23260c020fbc00d1625023e04783a4822b06a415381a9001a06dc21f402b822a07dc159802b06ee08220fbc4d1041207dc16c84490ad20dcc7328290841315a410482c105d908261048449019a0cc2104c26f00220a14104826f01be003416884130f12130a168c00d17c50a16168844904de07dc16c90af117622f43fb87d5050a233406f83191f590b46137801083ef07dc2b483df08e507de0fb836f074206e420941f786da04561d081a90891044e023878107c22f841df823110ea044c131821125aa07dc14a4113919221d41bb9145027a0efc023878107c22f841a380af022a330c1fb8603022600dc29f846c82270f841a38be1008e1e041df914510ea0ddc464813d015e04541fb85d30cca000401e8231074a1bc416881130cca000402388f10b6216cc48c411590ea0ddc057803d015623248a2813d04620efc023834707c209944c08211052a0a4c32f838d01aa233c1d29137022a0f8a1fbc03d0cca1a44000874d0cba196c6dc89b10de20f8e42188f0870b0ddc0cd420184464cfc10c404787f20ddc64b831b007a192c1f083f7068e0804320838b070a0fe497a810101a6040c05d91fb008e0f8c10a9141052a10dc0f488e102d205e432c8e611cae091472943e38206040406980bb008e087489d863a823f047c1f14659823e06a459e464b8636325c2cc8853085919061f0838510a604f231dc84103d118a6787816f1ca1170609e827924e10d1e314834722b60f841b583f111520e2432085c10c7600f4464850b027a05f2324c6ff0e0632a2320c6290b220f840ff836b1f162c0c1c59345220208844738f6c8c77057c2e0462b880e24bc20146299f160dac0ff800d07c20fc41c5934504421b543c1462583520a9a30fc59300190f8e09083e28c3b06a40ad434786d60d1a1f1c1a916d90d1e1f191a5071207fc1a34619835211da20ac6230829184e30081dc8bef047c148459d8d8216722f9c649137d17c634d813d09ba29c4793444b9fca3fa42258e888bdf0f441ed82dc8a0b1afc3c4801101be14122f4c3c304ce26e413145538aa630d204ec09d24e611642279032836306a40dc8b8682e705cc0c3c02f036207420b9c173030e05c47b541739ff205cc7ad412f84e6043c09792ac8acb15742b245e78f0a1f622f0c8c911ce20f22eec593141517560dc81a9171d0a0614088028b9b19ac46b92de8b9300449a1459da116167484145678abe159a2e3c55f1e21170e4b29306829b04d40a645b9835200f22d7c5ab0b7116b60db803c89a71dfc41444d1801a1342159ca3d03522894269917d05662ff42a08aab1cca29ec202c36d09d10ace8bd8a89080a0acc45b90a509a60e8c555829103524a34512886515450ace1598290880b2a2414885ad0567188438f872314f610140af82b28b5b134c2d586f5116e42940d48a250a8216e440b8aaa8b4f108415284d68a0b3f6c2d38505113e23122d3c2a105560b721d5c00d0755168e2d18e731cf1168e4508455089e3eca2d0ce7b0b423ef422c8fbe8b43113c2288fce8b3f) (ReplayFast.packedGroup 6 0x6b45424139835a2a0a08dc1ab171d017602e80b680ff04d41b9819a80fb11dc23f807f004a0d0c1d8803900f901fe3c587870d7e0c0203ec07d0b4a0aea03ec8a508fe11dc1ab82bd07ae1c8c56c8775044a22e4409832703e601f429590db044a225c446847f08ee0d5c3918209054e1afc3a4800d0f1602dc1e0802506860ab411384f707c20a5414d869d074a01fc69a86f1090207a408d87410c7e26d208dc6f50e0612942a48da480fb11fc39183d706ae0af43ba88b910260c9c0f98897100a046c0d78209054e1c0c35f879d001a12943c581e9016e083424082bb00fa47dc1f08fae82371c8c3a786ff076a1e1c0d7854f02361d5209bc3bb0b1a06a423f84772222046e01c88a4821f00f42a38830821707440e1846280ef01dc0f440ffa37e178206dc25f0d29035614192310dc102368db81b900e706a45184071833605f401e40278c8607a2010c08d01fd00760bb89951eb9000e30f8003230e0032001c101001a187c4f49307003a008406a80d3001a044c00180db006206fc01383790bf201c429f850900df112c0f4402780420354069803100e6000c06d861f0e92042c0108231078e19fc22f401d80e6009c01080d509d6034c118800301b6003430f83c70e92043c09e81810cf600c400e92dd0aee11e432d85eb00de0992087c00d0c3e4c1a039c5ab0019009e29c800c8043003429c800301b6003453f861f021e04dc01083a3260e009a010c61f000601cc08780e100da0a0c5058c8f026e003453f80210046036c5f0811b02821c6c32386e90dd6194c1a7854b06f201c208dc661004d01ce039810f814a040a039c00d0c3e04dc0708c8f00da134c039810f0cc2003453f800301b6009a087c00d0c3e000c1418a0b14fe191c29f8652804f00f406f802680e7187c001828301b6003453f83c707461dbc0eb810304be08641f2836f007a009e0c3822e8043009c01080e080e3064401e85f90bc501be2b68479022e0c148e84003800601bc27180728007000c08780710201043e006877f07f101c603880738206187c1e380af0e4101c6038818100e20034001810f11b629fc1e38103007a0ba40a1812f119e037c0b940718006043c1e38073015601c2087c255020501ce006861f00060f1c08180a5015e00f42db817d0ad609cc09c876f0042043c12f825b01c2179414782188007000c081407183c63464011400380060f1c055861f001a1dbc34685e080df187c1e3876f0cca00043b587ed001a16c408180a50e42136c08d40038c3e0f1c00184e325aa1c8408140038c22003430f83c7020602bc055872104e610bc26f87110e0e4c1c12b83790436022403982110006035c038806e80073d2c1668335000501ce1e3821d18ce01cc46981ee84af16bc00640038436022410e807104ae000c2f2421b878e085c10d867f1a4501be057806e863b06e463f43199d5205e479b417f801a05fa18bc61f0b2605fa168c2d109ad0c3e1a080e886031d3c10442ed86c225b216bc2e310790a0e233863a84cf0a0c0f4417f84ce05fa16ac5a91afd03ce133915b01e5099e05b936701620dcc133837d0af50a6620781e8851b12cc29e81350821099e6f181c0846f14dc0f441e78a9e06be1eb82d6812306bc8438091212906be0d7872b0e6e41f20d7d0890e5a41ca048c73120f501fe33789aa80df23c401e4055a3763b8a00cc06f042a00640ac80550206040404380910061015600c8215066e07cc0a2835100aa01fc98385ab0052164c1bb8375035e0be41e8809d114a203c0d68a2f064a28b20d7c0f50197330c062c0cb08da07a203fc019042a02dc06280f500fe24ca02ac01902b2085419b806f06a2015401880c5260e16ac014859306ee0dd42cf86dd0d3a022489d83cf01ea079a062c0b701ea02461e78049019607a202ac01900aa02dc07a807f810e0ddc176405580fe01541cc8019042a0cdc98385ab0aca171c2c882d504220ddc358859f01721b7491f809080ff006410a833700de03141bb82ed260e0dd42d580290b261a6c03f40c5842a0cdc91f80870dba03d405b85ab0b7a0fbc2cf407f87160e1c1a8807f05320ddc1ba869d05da4c1c2c981e7018a06bc4b341e785f20f4404e88a521461dcc8578723145d02760d689628113027423581e880ff44e41bb863700fd0156037839f00320cdc02a8089010e08441bb826505da156405c407f85da1b742d5859e80ab03d405b93070b5615942e3856105aa08dc048828f0749006610a833700de0c04108831908da01541ce8749071e01fc306841b083e18444c08267226a05948c2830f00323b040f384dd149e295452187051a7d099e10a831908da0c0402a807f0836108c306833700de0594013898124f9015618b8215063211ac28a8055066e01bc0b2802723f60c7423683012272239c61981031192040441c80bb051e0a344f7811306f1015619b806f02ca44d48fd8317042a0c64235851508da08448c288e7186616f4464859310724bcc4c982671d8201541b88781099213745388f4480ab085418c846b066e01bc0b29185062e145461989931d820844464803d226a11141bc82d300aa06e4198c53115090c5e19b8215063211ac18e850f0a2a11b418b8523066e01bc0b28103230a3b0405b431da3f61e4218bc33700de0c748fd8165004e0c5a18ec103042a))))) (q (q (q (ReplayFast.packedGroup 6 0x7340d88151204108d667d840a840b0bfc07041bb81ae163c2c881cd01ae164407d803d046e035c2c880fb007a456c2c781ba83d718bc50241cda416040a0ddc1b1202a054614c813b8352034207dc0d70a82057c1b4819881d306ec0b940d781e605440af836901ae44ec1a585070331035e0a89201062e1e1c09d815f01ae15e42ad855d0a4a147438f87270e4a14f42cd823501d203ec5ee86e30c661a7407492010bde451c68892b1059e127410280930f660e1c4478119034634f43e3413b82a2057c8a383692402035c18b82c70ab615740f58d5d05fe1e1c392913f0a3a14f42cd80fb05ce0b3c09d81cc82a30b7c18b8d8881af0b444e7889d00560c5c16282d1139e451c19f827b0e4e25d4102850501ae054213dc15f058a156c2ae827a85bf273c44e42d1862e1e0a162c36506d22272145c00d016d098636f82610205029608189e9014a24ca03fc53d00fd03361ec80cd0d5a342445d88bd0fee1f541458d8b03e90af60d482be8547287c0d58aba84c700ac2d5802b04c623245984263863e00ac131829122b62c043768b39251a229485193271581098e1518b31024e00ac18f86ed16720a8c169869b0dfe098c79c42a3919200aa131c8c902790846374916c81030f8411883bf010237d4108826284a3094415982a31619096e11382a110e1086e174821b001e096c7de429f870e489a12ac1b7016d08fe11f83770036095407a423f81ee03bc720402f835600ba0ffc53b02490656465802505a207fc11c81950232232c1f0909b0d7e08241bb8c5107f20e9c2bf8581057a0d5c37f823f00f907fe11c88cb004a0db41688c5107f207fc643838b0589065614f88cb003606ac27b8377228a0fe40ca807c853f232c012829f0af90b462be829f0381006e2a1801a847300ac15680b08037149c11c854105a200942be8581055a0a7c10481c1228a0ddc2bf83f90dfe0d5c00d807c85a308e42a0802506da3e241fc857d07160a7c0e081ff058b265c486411b837a046a127d01f20762a1c756423981c615049b3422d83560c120a3c2d1028d08ae14282af12cd079e03c919700c5075673b81e91f6904e609c8a3682ff1ba4406817f0e3505b61ba834882973aa482b8257206d02661719100812f025c5a4822b171612940a58bb514fe02645d9414b84562e2c04b8b49094a0efc5818b7d0e461d3c0a5857311524a545ad8371157a2db40ad83b503ce121a0a5c22b1716025c5a483bf16062df45d981d5157a0ddc62890e916b60e442c68d5b090e22dc5b687e300b5025e0688a39012e052c5da816d17661aa45d4416d8296034451c8097053e08ac5c584a50f0222a41b889f102b63f7a0a5c22b171612943af86650efe0f040688a39012e0a7c0b692b31766052c5be409784562e2c2528b5b07c2025c5f08bb4812f08ac5c580d11472129404b8bb3036e4a5455e40978cda034451c82ad0d7e0ee43a7822b17162d6c1f0858d213e025c0db88ad115e2af43f987a321360ddc12781a316da056c16f8238845703440de8a3883ab03440db8a388133034451c84a50ebe1dfc20e866525ea2e845ad8099081105b60688a3907f638545d08b5b0bae2ea20a5cdf7175103460ea8b6d058a2df415e83d702962ecc1168bb504562d2433680d117160ec40ad8b5706ae1c8c40488130f3e0ca4175880b02da0464293838515790b160a58bb3045a2ed41158b490cda03445c581d5068e2d6c35182a106d6056c34d8fd707f20b147ea422d82962ecc1158b4901a22e2c0df8b5b0542037c01784a50efe3f6a068c1d516da0d741158b49029603445d9422b894a000c0a5822b1716044c5ad83bf176a16340ea8b6d1606121c5be41d582962ecc1168bb506022e2c1de909d06e22c0c8a283c916fa2d6c3918d5b116e22ec85287f703aa2d24193c58d05e5075635183b9044e0a840ea890a860308b40a5822a845b12941168301171508b63bf822c860312942c9832683af1bd439f40d181a22ea20a5c4a503ae2d240a58b8b0f0208b40eb8b49094a052c5c587f907be2df40898b5b14fe2ed42c6848716d9075e25283010f022e2c0eb8332860312940eb8ba10b2220a425241d783ae2ed42c4892f175222b423888491cb5075e25285ab03ad052e1f381b902e62af4180833d02961982180c3e702e6000c5da858d16da436c45290a306022df493d8ba88603000c1808bb486672e842c8832783724c1c55e422b97662ed41f384a50b56179c5d08943114a428c115430196da0f440dc8abd094a057c0f78ba90e3e44442d290f2837716a41ee81ad180606ea0b9c30102e628e2180c1ab06010c96007901c860b06f45c44301837a2e2a174cfb91f7e08347e7421b9f6e086c7d942cd94ae297452f929114c90a6e222924a83d311540f4428f88ae07a212dc45303d101d603a81e884af11440f44225889e07a210dc44d03d1083622381e883e711640f441558a7a0552097c10d025d07be2a085c283c7199426440a986de02a20a8c37502a103461e880d0821f118408740b18162232a0b3c1670119017e02f8414839f1b440e741d7a3ea00320e8d3050019070e0da8a8a837f292c00641af862e4bba055c0ab0981061e303809a827f07a42d188310b41030609f80c0830346ec141417da41212cc4c841778a5e07a20aac4b312fa48240ac815482e7) (ReplayFast.packedGroup 6 0x1814834860320ca182400281c50b9e17b445a90670c46195402f88731dfa1b9c188906b207a132c29d4041846e0392019c043082d00b6122832c803b019c21e401b82d6085430486070c0619343278005039a006c0b785130fae1ae40ea864f0c9a181c10a816b0c12001400e80750036181416881cd0c0605bc28987d70d7200b43ef8835150e3cbc266804103f208e4019402d9d1e3e5c80586e5100202cc80d401b803a1824002816b042a181c30185ed0a12006c80c8e8f1f2e3d7412281fd0a0e407a00dc01d0a1210d403a85270c12001430186050116006c8308151005a3cd200dc215003a1424045805900ea182430381cd000a05ac302864f0bda144c12287df069a20d400d80790066105c2838077099a08aa03bcf171e1607f479d4033831600cc05b405980b2015c7a8401b8b9e17b400d807701da00f423d841706223b8426684b68117007403a8609000a05ac30186051d4e3aac7258e5d048a0b94266810703be04a40c5803304a900763048607039a00140b582150c061814326864f0ba617b400e80f901163a9c7518513098e1f7c41a8417031600cc11c80b68117007404281e91f36412c28987d70d721b9482692311de609742e583130c4e43e4828401d810a405480c8e8f1f2e144c12287d70fbe1ae41a686e5203648c477885cb24a6189c0bb901f0a320072042c085202a3a3c112900a810b02140f48a872061021674c820d1d4501d60c78085011601d20fcc609000a05ac30381cd0c9e180c0b785130fbe20d42f68033082d01d6304800502d6181c0e6864f0c0605bc28987d70d7201d401e416f863e406203ac16b042a181c326864f03aa193c326860702d6085403a829f0dca09448f1826f03f607e4313831304fa093a045c085031e182430381cd000a05ac10a86030c9a193c24e816f2452022a0b7c47b0bda12ec0b7829f040e1f94372825123c609bc40090352016447428942079066450c20b8513203105be2f68e8f040e0752045c215010a019430186070c120734002816b0c9a193c045816f1d4e1aec0ea416f80ca01dc14f816f063e2a1c1228bd7116a40da0b7c16f1eb90a7e7cb8a871f3109f62e986e521f20946171901a83ab3a3c74c8e6d052a2004059c26f23c5022e3038603093a063c327854d1ef2022c0428609039a00140b582150c9a17b405980e3079604f4169837103ba1e6c3eb87df0d720d3403c8e99100239b2059c04502d6180c32680b3027a0dc417d88eb04a102160c786070c06193c28480850abe13840ea8f790a990216284818f0c12181c0e6800502d60854326864f0b9e021423d913f0a0e09f40c785cf0bda00ac2a684bb053e0ab450280b6853f459c3ef8835082e3a3c7cb8f5d03fa407a13ec8f51c050216327818f0a1200dc01e827d010a32f213ec64f0ba2173c14f41d5831e00f4270854d0b660baa0b5c2150c12181c30186050c9a193c2f680051f6a3f240ea8fc11f2639dc17485091eaa00b478c818f02de14247aa8fc51f6a071413185071f961b9c313896b00c6199c13e402d899a05ac01642a980223f6a115c16b1ecd03e675581e9209d00ce0c5847b042a1824301864d0c9e001407c823d1302186c01987d70d7208ac15482db116a0a5216dc5d10b9e44fc2d5801f08f214042db42a98c0e17442e781d51f8239dc5438fbb053f44fc9ab85008457193c3268215031603e42ee89a708f6173c2c7887d227e0ba4327864d08f6062c30286070b9e269c43e913f05a21824002823d00661f5c35c82150c060a548f188eb07860a7c53888e504550a5614a8e991cda433c7544295950e0b8c3728f9881f3182423d82990c0e180c30285cf01f211f416d875f0bd602e41c3838b22023b2414a82a885b711f423d863505b602e418e42e99cee2a1c7dd42db862244fc6f98ec081f33f14753831f062244fc3ed8ef71be603b407c8a4e8317193c14c86070c0618142e78305031606bc174833305b60bfc19442db8c06193432785cf078623ac8f1906705b60ca2199c18b06e2181430181af0c9a1e1217fc66f0cd61f6c5f942e98c9e19340c58371006e181430181af060a18243c6847b20ca38647e6866b0a66169c2768cd68317193c301830503160724006847b063e19ac15381ad08420ddc2dc418b8c120014182864f0532181c30186050b561f6c17f831f05a211f4335866f063a0ccc1748045027a05042a0818b1ad10cce620800317950ba617482e5150e392a194ca05063f40d45438ea6863b38f45438ecc862f3d8c0b78ea6860b181c302864d0c9e00ac17f830507460dc416887db05090c163278299060a19341b782630056181c30287db06390c1617f864d0056193c14c86070c0a14ec12787db0e463172180c28505a10bfe32781c98b9e281208fc58d012630d445787a3081604648b0811f03922bb20d2cef9034a3d92175cf6902de3aba08ec1b903520472174cf2f05ca40e2173c299202d0b8e543903685bf2a1c7af42d1a0723aac543901c8347068c0d68587012d0b3e1478ea6858b409480882251d2909ee3ad9260823b2d0408e8b8e811f023c2bb41cd800a3d3c0218e8e837714640924151a09640d42848f6281f7414c81081e91d5d035e06b859101f600f40dc815101ae164407d803d22b601ce8db807282a3035c8ad859101f600f42c781bb0b66)) (q (ReplayFast.packedGroup 6 0x429486d837e806b01f4145809b016e0d1c0a38035080e089c23b83df06d62c0c1c480cd056902a6063800c8137017c44e4035813600d4322409b806a01f405b809b25aa0d1c05480c9090211dc052918e819301f405b92d50b7102a603e80b725aa00f414586248137227401ac09b00fa02dc1459329038611d43c380a9079a436c45290a3215e040434e816b01a61b7c1308034815301f405480b6818f057c681409b81360c82052d0f1018d026e1f3801300bf00340af836f1a05004e06b801300fa11fc15d805f016e033c44e927b116e429421c809701360d0c4978481070636748a38476813704040698877039602942fe405f8026035c27b807d016e017c35f889d01920a741a1810103ee026c23b40c980fa0a2c3c38fcc80bf033c00983af00fa02dc145802b0f12035428280df00be032415284f70b1a27f433286c705de4d242e481e1042e14b480340d5819e004c1d7818701aa03cc0d688f7057503ce009802b0556035403e889d019e02dc06b82bb06860cf46ce847681af06b400940d58252004a058d23d0201004e067858d077611d400985a50962227403e828b0f0e49ec6ce88b7079a4294947875509221bd437b853d096604d420884f3083202c42ad847125be0e6c7e98f3f103607b408440cf80fa0a2c15380b7035a06d2058c89d0a4e01f40b680b681331664958407d8af6232c07a80e30b7e009475891af013202c40d5837d00fa44c204cc0b1119616fc7c4838b093e0df40e0407d813201f204dc2090aaa11fa04cc3731bc613da02fc0df0551017608d82b28023006c02f400d801a4c5402e800d0022057c04d9367019e00ac1a981030202021c04c8243140a01b4102853520d102662e28049256220f404c859c819f003402e93670202040c1a980cf00920b5a067c2430946035204dc00d01ad0176441800d8802150402e836d001901762008541001a10042a0802500ba14f40af809b11fa087c1a5875d0a0e0a0a04dd13b050646ec111405d880214f42a0801102be0dbc00d805d00be003404d922122760b4204dc3df0efa426c29a405f80520794329405d841e0642006c787001a4d9a014c01b220d004600885ab005200442a085ab00ba1a6c2c985b680bb026c008c01100ba003402f869b24021e1a02fc00d02be14f40ed878680bb03cc02e815f26ce0db47c492210782055c89d80fc80bb004434d91d10c8e1d6c9b3877d00564304359898e80230dbc067814d00ba0034441869b058e05fc015833f133e004406f850500be0f0c02a417f829a033c02e800d0d360b1c0af817f0696055c89d8055048505fe0bf86330c161b8a0a6c0cf02be14f40a6913b0a42065406b80fc832b057c29e85210e4a065c00691e91c6a099a0a6c53d019e057c1a5872501ae053401581971c6a1c5c20691010b390536067815f06961c9429e80d7032e38d420686e281fb14f439280b7032a05348f48e350435035e006805c819f214c0fe8369038a1a6a04dc0d7260d025605b806105661e0498a809500c20acc05b8781077600f40d48a2f0e460d6c67f8853012d025603082b3152602da030c05300c20eec58a88a5214602dc51b9327035229dc0ef803c80c30eec58a88ad112221244529127214619ac2c58471215a1a842d2824b01fa342496c931f0d92129c04a800f00c2033c3dd829a80a728d42d481ff1536081c53a9279116e429440b928d0dea2a540fd8a6b00a62a0451a80b7035200f41b981350a8e026c27a420783f629ac029915b150107fe0298a81016e28d45fe85b883f728d40fd81ad150107ee0fd803d035228d20fdc0b703f6232454a41fb816e07ec0ef8a7483fb150427441fb946a07ec8f28a9a83f72ff405b41f9814e291c0d68a28838b164c97540a7838a295405383c1179e02da0e2c1c5016e293c51481d5148a06a450881df8a8210120edc36d033107561e99326838b232405b40a7816e16ac1ca839707920f841ef8a41145229142d48723014e1dfc3ba8a55116e42949468a4f0b1e14e4259857708de07b452640a7816e214c52792e907be29143918a290b520f240ea8a43038a029a0eaca29016e075445483731775075651483e114820acc5ca88b7214a07549468a5483ab28a41f08a41172a22e43cf83df148a02dc1d18bfd0dea09a450841c5816e1bd437f83a314a9063e1a180a10901062e11889590525061e1ee83d108e905ae00986ad05b905463bd81d10d0a159c7bc84610dc5032e0658102825f1bf404b4129835a11fa083c01b1ed903e60f1869720c5026e1de80b701f2026c0948107059204bc18341298b1e151427284db09c64a82083c107077a466c183830d07220b2c30883f50efe1c52083c54b0a8e4aea04dc09b00e209cc02684330c0e456c0ff409ba2b601c413981070136061c0ff4107816e163c47380b681f302dc464920481db0ef41b8909d03c24b840ed91c681b7384435090f68167183c06d408b8036194a03cc493045101de36e898f0055017e8159045150e3aea021c6c300b1006e00d86090c0e180c302864d0c9e0014021805f22760164168816f00de0b8445a80750d860a440d792e1213a1e1203ac2511d51019e14f8e6c80bf182400d82188087181c32780432276090a02cc2e91f69010e00d864d0c9e182400286070c0a17b48108fa12696010c0ee87d70d72) (q (ReplayFast.packedGroup 6 0x63c0f04139845a04e2104c0f3126614440fe42058b0a1d420ffca83038629cc21d8a4681ff181c07f41fd80fa067c86f41e181e6022c01489ca839f12cc0f040b5982215da055c08b005225ea04ec0cf023e02a403f807d013a07f436b85710116081406780a9023e01fc03e81fd00be02740ff86d70ae2022c232840111c61a5c0e780f3033202ac05a887502fd02d608180cf08ca06640ac8401030e205406e89a3118e248a055c159019e050c0558045241a097c05a821925c2318c40a41fd823e017c04e81ff0327033c062409d819e064c0cd801903fa027408f807d00be081e902821c813b07f402f811f10721664661807d19b24814067819b06a2064c0af80a900fe063c079863f08ba1b5c28d86970e3e17a41bb80f505f229c43a08899214a02720fec0cf033602a408f807d00fe031436b86030ae207f43294205823e017c06781ff03fa03120ffc04d107107f636b8377028d05ce489817283f742fc09241f780f62812009d125002507be3b3801283db09c4009415182a2004a0f2c2c1002507867bd801283bf185c009410f821e004a0edc851002507562c1801283973de400941138226004a0e3c315002507169828012838317040094047808e004a0dfc1ef002506ce1408012834f20a4009419797fa004a07fc0ff0025065618d80128323159c009418f8aca004a0c3c5c7002505fe2cf801282db4bac009416b9526004a0abc6ed002505364818012828f1eac00941459866004a09bc8e7002504be1368012825b1264009412989ce004a093c3a30025047e983801282371d7c009411590a6004a088d1ef00250426454801281fb47d400940f38b56004a06bc5b10025035629c801281a7151c00940cf8a82004a066c53f002503262c78012818f152c00940bf8ef6004a05ec781002502de3bf8012815316f400940a58b76004a050c5b70025026e2da8012810716cc009407f8b26004a03ec591002501e603c826280f7195c001857080f3004c01e8851002600f408180ad0202164401b85ab186601e403684fb0f8a281425091410aee1abc4c74079802600f42d58c33119216444148037020601e403d8107013201f203cc0130b56040c05681010d7e0a0c07f8495091a173c2e8898f0d6e01e203ec6a100e901ee01e8101017e02bc03d8acd15b62aec11382a105a901ee009803d015e02b42c886bf119e2b3465a819d037e011c4648b2d0b62239c25c82890cda00dc8a2811e80bf232400940398aee09e4088402b9eba3d7c0078f60804b11a4133401380be01f40158013004a0a2c889402b8106026c01580a508ed00ae01c805e802701ec03e80b700be0d1c00981a906860094015807d05160a9c23f843b057501ee03d82d9002501ee012802b00fe01f405b807b0105026e0d4801281070454009407f8366004e012802b00fa0a2c009837f0a56017c01c83eb21b6229485190ad057d00e61b8803880bf2274009c05f002501de39a9062802701dc937801280f748ac12d4077804a01f414587828073009403e828b17c500d603d821c804b1afc01a820900fa02dc0098039013601dc0d483dd004a12f401e93270b5222dc05490a5251a12a2012c077013600d400986bf0412009403f807d016e06a41dd801307520afc99388b7214a205c61a86f50cca451426c820b010602bc3cb87e0804b01dc0d486bf006a0824012849b03aa0ea2012c03500ee0f74009809b0d7e08242c683bb00fa02dc0128b6706e6040405f85a9017a4a3445288af0fa61e8c0d381450322046405040bd8676122424b820b065d02a684d839106e60ef409a830b03221bd40a288170202229405f933080ef00d404d80390d7e08242c683bb08fe120405e8817186a1bd40978665015222dc3e4825908fe205c09780a911721e7c45b87c9186a199437a872300260ef42c6828d0a560d6c11b8745228a0bcc1b8909d0c7e020c1c8807706161ebc08c8fb1048e102a05ec03508fe031c452409b8d7e00d410483bb0026026c23f81c708ed026e35f80350412004c09b80c90232033404d8e650751026e35f80350412032408c80cd21b622948518127007201f405b828b264e12f424b809b017a0e0c0a340cd8d7e00d41048013026e00e403e828b08060fac25f9327116e429440b86f5058614d2064c6bf0412163403e80b7019212fc99388b70f920282064c58d00fa02dc86d88af0f460286915840a813712d429e812d082210948ac403988f600d4009809b114a428c01c8025007a06a4054847e8073026c45286bf006a08241dd80130192028423f803908ed028623d86bf006a0824009858d013622bc3d188a5214602842058119019204dc01e9327097e0d5458d84970a7a0e12050c47b031e02849938354819300d400983bd013622b442488ab0f3e2294851847b0d7e082403e80b70192033401e837321360e440808103010e4a7a066c1a908fe04bc2ba8096819311ec35f82090b1a004c03f803d010606a4050867308fe49e42ab8484813711ec01a80130d7e082486d8817251a24bc37a809b010618ac19d83bd06e64b9a063d0a3015349ec15d409b8d7e00d410490db0026009401e83270c3100d604d915b006a01f4145809b016e0d1c05482a7014b029486d40a9806a01f4145809b016e0d1c0a380c706da02a2063c07d05160af468488b70352) (ReplayFast.packedGroup 6 0x3cc0ed804b0266031a025c141009a012c012913b043d029e067819b033204c402d80c5014e076c10481fa811f033c0cc815f0336029c0128519024a0ae4287815d00b603cc0648135026608cc0cf80d3011e0efc5f2822281a7033c053802504d60882053c0cf0332057c0cd8273009a049405381350a76034c1f08a6881a743a44a640a7809a14ec219405b8ac2047a017c3730692005c017801701be016c11f8fc680b70dcc1a480d3002e0dcc1a482b321360f241c880dd07f202dc8ad80df077a02ec06c8d951b0e0c2408c81d300b63bbc781873b1dfd016e1fc80b701821dcc45b82cd0b1a25a402d80a681b30dcc1a483f9016e456c00b80df017641dc802873d0e76420484782892486076c49d91390cc203e2069c0d306e6005c06f8ff10e6a4132069c017005f00bc23140bb8f2604d4069819b06e602ec00b8784818f08240aa40bb819205b205cc1b7199902d606380bb016a036406380bb002e02e41a88109196902e605c80e903522eba074c1210dfa3fd483492bd1e79036605c807f034d031e05c81148177005c05c803d00fa069a05cc0bd002e32d205ac1a9012d02c697e91fb06060592048c0bd0329021600b803d019a051200cc0170206023200bc0f3019e051400c808500be10ac905827f00320034042805f085614ec042801900be0ffc41880cf0856173c2168015002e33649058803012202f405080d9227e04fc0b98e9b095e07e2042c0b10032033c0c980852282467c067894903320dd491740b1819e032425984ef00320034079819309f205f200cc0c700be076c00c819b0332022428c8651018a0134979812481130224232804d01fd006606381c500be00640f692bd06ea063c079851d0882079405a80b101723aac07880eb1daa46bc77d40b183ca031c0e2805f06ea02d40588102816b02d44b340b9837e1c7c063805f038a079409c85a501d228c49a889628163031c00c81ed06ea04640df871f023e15e40ed805f038a0794049920d225602c404b80b9036a2d9467d91fc8173025c05c83bb1a3a22bc3d181a281732ebc5b991fd0b4a2a3a058c579035a08d40da40458172011405880ba8033031c00c81db00be194410380c482d31c8c2ca40d781ae05a472e81831ebd059e7ae82df1cb9056e7958e4b150e3cba0a9c0d50601035e06b8f32803f054c00f40d782b63cba024c049107a13fc9058509020200dc03489bd0a46035c02482d702cd060e12b8f6082df166441e401f803e3a220a9c17903063c8204fc153013e05bc0f492b10092013476881a11e6907a60f48ea7044a035482541e9813e40d20a9c09f1d4e415412b9034820f286408d8a26820b025451f409f813e04141679054813f0414317913b233e0c4404f8ef702a6033c083829702020c5c07241539d4e07a482540e781aa07c434d82190d320de204fc09f01c603cc31783112282039c052807d10f9027e08a919f228244ec0548507019e418c7018eb71f3a3d8c79a8323013d041608290552032450400a805f25610416753901902a60414284831682a707cc825410583e6412c06780d50a0e14248dd90631ec600147a7913b00ae17d47ce832300c61f943f491430e3a0774657815305a63cd408282f683ef40bc8238a871d7d062e05080cf0baa01e20b3c5cf011604ea0adc2571c9504ee81e8eaf04ae4172085c0bd01510286085810302760282016c0e3206a3a6481b802d1f3104ee064807d2415042e06281eb010902d60d6815a814303cc05040b389660782038d13b0315010e317808a805708a4162820d0455003e0d885d50cd6080a004c075008605ba003c00700e21424004800f1ad60a0c0838503011618c403a823d0bb215c4033875b05a2016413b80210fca1f9c8a187ff047202cc10b80f500de0fa4158402180ce01d414a86e51d1d00260038071010600dc00b86650002002200fc17b1c9500266088008801f01c436b800f01aa3364141400f800e14240384007800e027401e40078216007c05f86d7017a01c406b808302ce035401081b9036a003c63886fd016a182c003832a801f059c00f80bd017e01c404186d7021606e40da802101aa149c332813b0dfa081414c88ab10b6135408c800e80431994000803700421402007c02b02d2003c7994167803e02f40b341b382f205a4731410b803e02f40388cd9048e034c04640b5a0b20c9481c401f803e01c406b8083006e07dc08580b50c06441c0838503011618c411e857100ca1d6c3b181b3049e01d403382d10e5e01bc10b8059088608e60e69195000906ce0d98d6b0b8a34646cc40b5816a0a0c01e80d319b1042e038810b019e00f2085c1f70472041c0458dbd0ae202dc085822e847301c406b801f010600dc05ac283236a33646b58cb109b6005c05a41f7803e091c11c828280431abc0108c10803f07dc01b807101060354067803d0496007c60885011c0632c2125c071019e44fc2b880b70119082e14285f71e7101c6125820b018a200c30685c500e2092c12880b707de262c34b4251849633640648111031e09ea125c6d7049501c692f807080bb009c02e424b818a017c66c400f9e5e003c79542478b3235aa11cc6d700f6022a0bbc29902ee4052116c0bd220d02360468cc684572a1c7594229a0820b140f48e9e844f4acc1ef90a0843704e4350805c8417)))) (q (q (ReplayFast.packedGroup 6 0xdc40c881c1050e03cc00b8009017a029403e85ac8013002c0de8008801703cc000800906b2001400b800b007a289c0a285270e46165406a8a20801706e4004c0010626001400b800914320bb40e1805f06622a1437e872315f100260028017036e2c3c02f8b0907a649ec05a400581e603f2001c6f5024d0006000804b00121a740028079007a033400a81510152061c00c86d3215e333c45b90a50006016c9478076800b000400280cd003d001608180050002076c0048001001e002c19c80cd03090016004800101be0d1c88190f90226012c002818f01e6076c058851e802b0004025809100f100260808103010e00240708001002a076c97e4015820602bc02f81010206021c00480e100da008c00080cd12e1002600480150041002600480290dba017c00080cd019500a600a81030002012c03c80cd03b604dc02f80c5079e003c41c85d50d8a3f1200ac04b008e02f403c8113068e017c05b8103228a04f434d804d002a02c2010c1470001007e0d48018802b076c000400b800a000400580c900fa2674081400b826e0002004c6510001001606680008007038c0e1804b0406207a000c0010142012c0818101010e01b491880050a12281489d80d509f6176c2e7821d0442486c0188009006a04f40f8871b0dba000c026807880130bc417e8116800b07ac000c029002a0014045800100f6046c45a804b00f232d42ea800f0f51001605080150052022c000807b116a002c0028009003e1e1404585db06e238d40a9401f8016005401488b50116000403d80050012176c00d804b00f204540c5871506e204f410540058096005403c800b005a040a000c1030142005401488b5003e00ec0198037015a01f404586310bb6006c00580f30096001410081cd0042056c90e87e505a2450c2ff851303ba000404f82d3091e00e201dc00b00b1007e005801f00b100ce014804b002a01e40058217005b00ec080401f823200a4025801500f200b410b801e805b012c00a8079001600b40bc8e8e805b001423d8029002a022c31888b50016180401f8033005a20ba01fc03f005200540458631116a012c03c800b024607743eb802d8d720082014c00b050500560058283002a02f401480450362002c050801502060404022802d00de085c02486d7013e016405e80bf0106006c35f804b01c64b5484c80ad0be6039c1698005048a17ec05181d8808b012405080150202040c04386d7013e002c02c80d5017a02fc041801b009600f496a8983213202b405a805b0be61694073805107d201bc10b8367008a149c5678ac502d22b52028c0a101aa002c079804b01c6070c584928f0dfa229416890a30c6649e4292896f15ed012600a86d7013e0404081800b00b202f40258215042601bc1f4802d007a4b545638045848a0012014c1010206002c025847b007a00a410a803b80de00b60b8817b02ce050c0ad4029809611ec01e80150dae027c00580590daa038c014816700ca05c40378217045e019c0c480048053012c23d803d0202040c0058143005a01bc10b8028805b012c23d803d06a2007a014c00b00b2005436b86d501c60014042802c802b090c005c00b014246d42cc81c6801703cc01b80290142040c08080150a46002c035821d01aa46ea00ac02902061714025801500f21b7408085990142136c25c816f119e434a00ac10301e600dc01d80290b320284025801511b2148c02492dd01ad0056080804b17d20054005403b814203540e4816e8053028406a8098802b01a46584013813a005431f813b00263abc14790210a0e41ac395814f20d1004e00a863f0276027401b86391d5e0a3c8108e1920d626dc2e785db09c6191c38a842b00fe004c2458500802b3abc04e80371ed2386482e803b041e3cf44e1810f002a40f4014906b008a18c415b8fa0808b005443080f3022a0c3c0448524805300dc70c810f0c0e033c316802901e6045418784fd0a464ac48dd9065008a3b5c02880050492203456a8acf0dfa41a201dc09d1ed24084121803b0c5e029c89d850706223e848358efd064602e403180570fd2030c46f405780ae079a05cc09d0486141c835811522763e848a090210076033c7b481751386018c7fa89150fca085c16991430c260012053c243016a010a04ec0fb013a414c82e81f31d5d02760798115013601f44184015a282005408a92b0812b01f4049c09514f9023e04786a10171023e35082a2801f0474001800e810b10d435f86d50dae0c6400f809f042e08540028067048a063200ec8a722ee007200cc1d1021602140da858d002e2ad404788af0f46027406881210816024c00c409d81e604a2047c10b010a03cc0da928d02522e2a042c0a101e606e4042408985ea094a03bc1ad1611016e1dd83ad0369002e0ce800b049a0e7a026c61d036618a2025c0cf004a005c088807f023d01160f78013042100be012803702e6012c09980f3018d0096067802f004a005c0228377019e07840458631097202cc10c88890335011602f812b06ee0112017d145005d011600b81db019e066c0cc8159032e02740448519009a011402d8fef00ee412a02dc0f503c50136076920d212d00961bb80248097033c07981cf084e031a012c0250176029a012c04b019e06640cd81970d3604340a0804d03760092025c08f019e06640cd810d00b6) (ReplayFast.packedGroup 5 0x7c04588310c62003c049872303ed007e000800d0006422400f872322b6024a00dc0f3000200140068003004a00f4159801b013608dc2ae81e1004e41ca00dc003000e006c010809e804701845524021800200140018053056619ac02f8aa4803700040028003000e0034012803d00a60acc25d809f03c6009c0bb8015801a000c418804f003d0036000800d00060054039803c802b00140798014801b0034079800507ce0056067817e801b09d4001c0f3028a0004067800307ce0232004c0f30289000e03e81370002000c004800d011900260028001056600240668037004e005405b801b00230014066836b002203548ad801f8002009426e801e803703cc06a80cd02c2058c28584ff03fa00c400080b7004a19d401084dd0036007a010c00506d60f7c1de82c707da37ec02a823b11a2072a00fc001004a29c434d813d1e81006e0008005016e009445a828922b6177c538813d08c63d1a00ac001000a03540668025139e004c285813d09ba3d0c0458631001d0026079807d0136001400082b3004a02dc0048a27141e163450f90ad116e4294888915b142900260028001016e0acc0ed8027046e456c004836b000200947fb80150be10026000835f035228b2001c0010006006c5398005000229641598a31172a22f43ea88bb0fee22e43cf85a91506243c0fa8a470292002450c401b80020014159802503b6118c06f801f004e008400a80050156010c00d91fb107a00aa010c00101ba41b40208f00803f00140798001004a076c06e80df08c603540ab8ef901ca030400f81a5146e28bc2cb8096803f47ec284814b0033491403a4003800a00040018019004a29cc518821b0b5242bc45c879f001303cc002800100fa033c04d814d004a01743c287230fda1bd44af873f06a200bc0044019800a000411882b3011a023c43a83e103be0efc04081db220643e445a8071004e04bc00b85530cca06041324017800228fc0d48a268007001400082b3002e023404781f903b6000c85788bb1122009c36486650cda06a40834003800a00041598a0f146e28bc21d82370b4a0f5c1ad8723147e000c574401781e605340028001056600945418a31215a22ec44888b90f3e1a845238a7303fe0edc02e87230d9e1b24332824106c6299c05d81af02e6075a00ac0050165003e1b582268017006c1164009819e0662002c005002e003c00580050012005c00a81d50b5900560db8af6801f05ac8db400b837a001600080090016001453980170372285a002c0f3000200240058005017a0254052400b8002005c0b5808c801303cc0008009017a042400280a5019227c400b812d0ac6)) (q (ReplayFast.packedGroup 3 0x1445a401b800a098a00bc00501e605fa000c0012421000e8ef8002802b06dc00140138356000a008c0f70005003e1568002801b03bc001400b855e000a003c00501bd000e0068007016e009400b8001000a003400180610565001e05480cd01e600340ab80050002006c06a8003001a014c1598027001e001c00880130016022c41888b50c62005414c8022802b000400282b32036407c8058f970d421c8c00e4013800a0004001800d00a60acc82a866b03c62a9400a82e680230014000801b0566009c001800d004a00f4284804300223d8408281490125003e00d80d500261424285800500020acc013800d0006) (q (ReplayFast.packedGroup 2 0x2aec35080030002002406680d5000e001400e8018800f00540128009019a006c0138ea500223f0a001c013002a009455d801b0d42002406680270006001c00e8fc3001a3bd2003c01500260f84012801b1f8e44bc0078aac800700540098abb0036001c0018aae801300540128009007900160028042803b) (ReplayFast.packedGroup 1 0x6000400b4003819e000c00a803c8007076c0008017002a033c00d802700020054009801b156a2aec00580da8003004c00a80250036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32087 : (runProg 6 (evenMask 217) (s32087,get4 s32087 0) p32087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h63 h64 h68 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,Z7721,(R u1 Z3 1)⟩,⟨(R u84 Z968 84),Z4696,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5528,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6600 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3800,Z7838,(R Z166 u20 20)⟩,⟨Z1167,Z4850,Z1167,Z1167⟩,⟨(R Z1946 u40 40),Z5736,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2772,(R (R Z6827 u68 68) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),Z4102,(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1349,Z4998,Z1349,Z1349⟩,⟨(R u107 Z2220 107),Z6106,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u60 Z2961 60),Z7159,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z580,Z4404,Z580,Z580⟩,⟨(R u29 Z1474 29),(R Z5254 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6400 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3310,(R (R Z7540 u40 40) u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R (R (R Z7747 u40 40) u64 64) u104 104),(R u65 Z25 65)⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z4744,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1753,Z5579,Z1753,Z1753⟩,⟨(R u49 Z2587 49),Z6648,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3866,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1205,Z4884,Z1205,Z1205⟩,⟨Z1975,(R Z5828 u103 103),Z1975,Z1975⟩,⟨(R u63 Z2795 63),(R (R Z6855 u64 64) u68 68),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4207 u79 79),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1375,Z5024,Z1375,Z1375⟩,⟨(R u107 Z2239 107),Z6172,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7240 u40 40) u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4476,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1497 93),(R Z5278 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6452 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3335,(R (R (R Z7611 u40 40) u64 64) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,Z7778,(R u1 Z44 1)⟩,⟨Z1099,Z4799,Z1099,Z1099⟩,⟨(R u107 Z1800 107),Z5636,(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u60 Z2639 60),(R (R (R Z6740 u40 40) u68 68) u104 104),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z308,(R Z3982 u79 79),Z308,Z308⟩,⟨(R u29 Z1261 29),(R Z4933 u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2144,(R Z6002 u68 68),Z2144,Z2144⟩,⟨Z2841,(R (R Z6893 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z510 u78 78),(R Z4235 u79 79),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1404,(R Z5211 u79 79),Z1404,Z1404⟩,⟨(R u107 Z2275 107),Z6228,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7280,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4536,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u93 Z1530 93),Z5422,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),Z6508,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3422,(R (R (R Z7660 u40 40) u88 88) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R (R Z7809 u40 40) u104 104),(R u1 Z101 1)⟩,⟨Z1141,Z4821,Z1141,Z1141⟩,⟨Z1858,Z5700,Z1858,Z1858⟩,⟨(R u113 Z2726 113),(R Z6774 u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4056 u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1322,Z4975,Z1322,Z1322⟩,⟨Z2175,Z6062,Z2175,Z2175⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7045 u40 40) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u107 Z554 107),Z4336,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u60 Z1432 60),(R Z5233 u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2316 109),(R Z6356 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3198,(R (R Z7371 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u84 Z920 84),Z4608,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1581 93),Z5466,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6556,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,(R (R Z7687 u64 64) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3566,Z7730,(R u1 Z7 1)⟩,⟨(R u84 Z972 84),Z4714,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5535,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z6610 u40 40) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R Z7842 u64 64),(R u65 Z226 65)⟩,⟨Z1173,Z4855,Z1173,Z1173⟩,⟨(R Z1950 u40 40),(R Z5764 u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2776,(R (R (R Z6831 u40 40) u68 68) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z415 1),Z4107,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,Z5005,Z1355,Z1355⟩,⟨(R u107 Z2224 107),Z6126,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z2979,Z7177,Z2979,Z2979⟩⟩,⟨⟨Z585,Z4422,Z585,Z585⟩,⟨(R u93 Z1485 93),(R (R Z5260 u79 79) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),Z6414,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3314 u127 127),(R (R Z7544 u40 40) u104 104),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R Z7758 u64 64),(R u65 Z29 65)⟩,⟨(R u29 Z1050 29),(R Z4769 u79 79),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1757,Z5598,Z1757,Z1757⟩,⟨(R u49 Z2591 49),Z6690,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z283,Z3875,Z283,Z283⟩,⟨Z1215,Z4896,Z1215,Z1215⟩,⟨(R Z1999 u40 40),Z5848,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2804 63),(R (R (R Z6859 u40 40) u68 68) u104 104),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z483,(R Z4212 u79 79),Z483,Z483⟩,⟨Z1383,(R Z5031 u103 103),Z1383,Z1383⟩,⟨Z2253,Z6190,Z2253,Z2253⟩,⟨(R (R Z3047 u124 124) u127 127),Z7246,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4495,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u29 Z1501 29),(R (R Z5285 u79 79) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6476 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3351,(R Z7633 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R (R Z7797 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z1114,Z4803,Z1114,Z1114⟩,⟨Z1821,Z5653,Z1821,Z1821⟩,⟨(R u84 Z2661 84),(R Z6753 u68 68),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z316,Z3997,Z316,Z316⟩,⟨(R u93 Z1286 93),Z4956,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,(R (R Z6026 u64 64) u68 68),Z2151,Z2151⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R (R Z6974 u40 40) u88 88) u104 104),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z518,(R Z4246 u79 79),Z518,Z518⟩,⟨Z1409,(R Z5215 u79 79),Z1409,Z1409⟩,⟨Z2283,Z6242,Z2283,Z2283⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7291 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4556,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,Z5434,Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z6522,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3452,(R (R (R Z7664 u40 40) u88 88) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R (R (R Z7816 u40 40) u64 64) u104 104),(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),Z4828,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1868 u68 68),Z5712,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2746,(R (R Z6805 u64 64) u68 68),Z2746,Z2746⟩⟩,⟨⟨Z356,Z4074,Z356,Z356⟩,⟨Z1329,Z4981,Z1329,Z1329⟩,⟨Z2180,(R (R Z6072 u40 40) u104 104),Z2180,Z2180⟩,⟨(R u113 Z2921 113),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z566 16),Z4354,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1442,(R Z5238 u79 79),Z1442,Z1442⟩,⟨(R u109 Z2320 109),Z6368,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3206,(R (R (R Z7376 u40 40) u64 64) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u84 Z924 84),(R Z4631 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u16 Z1623 16),Z5474,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2519 113),Z6564,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3503,(R (R Z7697 u40 40) u104 104),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,Z7737,(R u1 Z12 1)⟩,⟨(R u84 Z1017 84),Z4736,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1734,Z5546,Z1734,Z1734⟩,⟨(R u113 Z2556 113),(R (R Z6618 u40 40) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,Z3829,(R Z7850 u64 64),Z244⟩,⟨Z1193,Z4864,Z1193,Z1193⟩,⟨Z1967,Z5772,Z1967,Z1967⟩,⟨Z2781,(R Z6841 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z441 65),(R Z4194 u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1359,Z5012,Z1359,Z1359⟩,⟨(R u107 Z2231 107),(R (R Z6138 u40 40) u104 104),(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨Z2991,(R (R Z7207 u40 40) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4442,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1489 93),(R Z5266 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z6424,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,(R Z7567 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R (R Z7769 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),(R Z4773 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z5606,Z1762,Z1762⟩,⟨(R u113 Z2605 113),(R Z6698 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z292,Z3879,Z292,Z292⟩,⟨(R Z1222 u20 20),(R Z4924 u79 79),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z2107 u43 43),(R Z5966 u68 68),(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨Z2820,(R Z6863 u68 68),Z2820,Z2820⟩⟩,⟨⟨Z499,(R Z4216 u79 79),Z499,Z499⟩,⟨Z1389,Z5038,Z1389,Z1389⟩,⟨(R u60 Z2258 60),(R (R Z6202 u40 40) u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3060 60),(R (R Z7265 u40 40) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z783 16),Z4508,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1505 29),(R Z5293 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2467,(R Z6486 u88 88),Z2467,Z2467⟩,⟨Z3357,(R Z7641 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3684,(R (R Z7801 u40 40) u104 104),(R Z87 u68 68)⟩,⟨Z1119,Z4808,Z1119,Z1119⟩,⟨Z1828,(R Z5664 u103 103),Z1828,Z1828⟩,⟨(R u84 Z2673 84),(R Z6761 u68 68),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z323,Z4021,Z323,Z323⟩,⟨Z1304,Z4961,Z1304,Z1304⟩,⟨Z2158,Z6038,Z2158,Z2158⟩,⟨Z2867,(R (R Z7011 u40 40) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z535 u43 43),Z4318,(R Z535 u43 43),(R Z535 u43 43)⟩,⟨Z1413,(R Z5222 u79 79),Z1413,Z1413⟩,⟨(R u45 Z2298 45),(R (R Z6262 u40 40) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7324 u40 40) u104 104),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4575,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5445,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2507 113),(R Z6532 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,(R Z7668 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,Z7821,(R u65 Z129 65)⟩,⟨Z1149,Z4836,Z1149,Z1149⟩,⟨(R u45 Z1873 45),Z5718,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2753,(R (R Z6818 u68 68) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u16 Z364 16),Z4084,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1335,Z4986,Z1335,Z1335⟩,⟨Z2184,Z6084,Z2184,Z2184⟩,⟨(R u113 Z2939 113),(R (R Z7129 u40 40) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z571 16),Z4370,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u84 Z1450 84),(R Z5243 u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2324 109),Z6382,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7505 u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z934,Z4655,Z934,Z934⟩,⟨(R (R Z1653 u80 80) u88 88),Z5489,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),(R (R Z6572 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,(R (R Z7708 u40 40) u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R (R Z7743 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z4740,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1749,(R Z5561 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2576 49),(R (R (R Z6626 u40 40) u64 64) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3859,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1198 u88 88),Z4872,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1971 u104 104),Z5797,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2785,(R (R (R Z6848 u40 40) u68 68) u104 104),Z2785,Z2785⟩⟩,⟨⟨Z459,(R Z4202 u79 79),Z459,Z459⟩,⟨Z1368,Z5017,Z1368,Z1368⟩,⟨(R u107 Z2235 107),Z6156,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2995 u124 124),(R (R (R Z7230 u40 40) u88 88) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4452,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1493 93),(R Z5272 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z6442,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3327,(R (R Z7597 u40 40) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R (R Z7773 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),(R Z4777 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1788,Z5620,Z1788,Z1788⟩,⟨(R u113 Z2615 113),(R Z6710 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3883,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1227 u20 20),(R Z4928 u79 79),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 (R u107 Z2122 107) 109),(R Z5988 u68 68),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6878 u68 68),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4226 u79 79),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1395,Z5052,Z1395,Z1395⟩,⟨(R u107 Z2269 107),Z6210,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u60 Z3067 60),(R (R Z7269 u40 40) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4527,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u29 Z1509 29),(R Z5305 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2484 u80 80),Z6498,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3382,(R Z7646 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R (R Z7805 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z1128,Z4815,Z1128,Z1128⟩,⟨Z1838,(R Z5682 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2708 113),(R Z6768 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4036,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1311,Z4969,Z1311,Z1311⟩,⟨Z2162,(R Z6054 u88 88),Z2162,Z2162⟩,⟨(R Z2887 u104 104),Z7017,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u107 Z542 107),Z4324,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 Z1420 60),(R (R Z5227 u79 79) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6284,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R Z3183 u61 61),Z7343,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z905 u20 20),Z4595,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1567 29),Z5459,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R (R Z6540 u40 40) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,(R Z7683 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3774,Z7830,(R Z162 u20 20)⟩,⟨Z1157,Z4844,Z1157,Z1157⟩,⟨(R Z1920 u103 103),(R Z5727 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2763,(R (R Z6822 u68 68) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4094,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1344,Z4992,Z1344,Z1344⟩,⟨Z2188,Z6092,Z2188,Z2188⟩,⟨(R u60 Z2949 60),(R (R Z7148 u40 40) u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4384,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1462 u124 124),(R Z5249 u79 79),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2329,Z6390,Z2329,Z2329⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7523 u40 40) u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z957 u20 20),Z4667,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5516,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6592,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3543,Z7714,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,Z7727,(R u1 Z4 1)⟩,⟨(R u84 Z969 84),Z4702,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5532,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6602 u40 40) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3803,(R Z7839 u64 64),(R Z167 u20 20)⟩,⟨Z1170,(R Z4851 u103 103),Z1170,Z1170⟩,⟨(R Z1947 u40 40),Z5743,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2773,(R (R (R Z6828 u64 64) u68 68) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),Z4103,(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1352,Z5002,Z1352,Z1352⟩,⟨(R u107 Z2221 107),Z6114,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u60 Z2962 60),Z7167,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z582 16),Z4406,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1477 29),(R Z5256 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),(R Z6402 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7541 u40 40) u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3614,Z7748,(R u65 Z26 65)⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z4746,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1754,Z5587,Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z6664,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨Z1209,Z4885,Z1209,Z1209⟩,⟨(R Z1976 u104 104),(R Z5830 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2796 63),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z475,(R Z4208 u79 79),Z475,Z475⟩,⟨Z1380,Z5025,Z1380,Z1380⟩,⟨(R u107 Z2240 107),Z6178,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7241,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4480,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1498 93),(R Z5280 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),(R Z6456 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3337,Z7628,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R Z7786 u64 64),(R u1 Z45 1)⟩,⟨Z1107,Z4800,Z1107,Z1107⟩,⟨(R Z1814 u103 103),Z5643,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u60 Z2645 60),(R Z6743 u68 68),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z309,(R Z3984 u79 79),Z309,Z309⟩,⟨(R u29 Z1267 29),(R Z4935 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2145,(R Z6014 u68 68),Z2145,Z2145⟩,⟨Z2844,Z6896,Z2844,Z2844⟩⟩,⟨⟨(R Z511 u78 78),(R Z4236 u79 79),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1406,(R Z5212 u79 79),Z1406,Z1406⟩,⟨(R u107 Z2277 107),(R Z6230 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7282 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z794 16),Z4539,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1531 93),Z5426,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),Z6512,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3424,(R (R (R Z7661 u40 40) u88 88) u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,(R (R Z7810 u40 40) u104 104),(R u1 Z102 1)⟩,⟨(R Z1142 u88 88),Z4822,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1865 u104 104),Z5708,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2731,(R Z6776 u68 68),Z2731,Z2731⟩⟩,⟨⟨Z353,Z4062,Z353,Z353⟩,⟨Z1323,Z4977,Z1323,Z1323⟩,⟨Z2176,Z6064,Z2176,Z2176⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7087 u40 40) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u107 Z558 107),Z4342,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1434 u20 20),(R Z5235 u79 79),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2317 109),Z6358,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3199,(R (R Z7372 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u84 Z921 84),Z4615,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1590 93),Z5468,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),Z6558,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,Z7688,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3569,(R (R Z7733 u40 40) u104 104),(R u1 Z8 1)⟩,⟨Z979,Z4715,Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5537,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z6612 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R Z7845 u64 64),(R u65 Z227 65)⟩,⟨Z1174,Z4857,Z1174,Z1174⟩,⟨Z1956,(R Z5766 u103 103),Z1956,Z1956⟩,⟨Z2777,(R Z6832 u68 68),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z421 1),Z4114,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1356,Z5007,Z1356,Z1356⟩,⟨(R u107 Z2225 107),Z6128,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z2982,(R (R Z7180 u40 40) u104 104),Z2982,Z2982⟩⟩,⟨⟨Z594,Z4426,Z594,Z594⟩,⟨(R u93 Z1486 93),(R Z5261 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6418 u40 40) u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R (R Z7545 u40 40) u64 64) u104 104),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R Z7765 u64 64),(R u65 Z30 65)⟩,⟨(R u29 Z1051 29),(R Z4770 u79 79),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1759,Z5601,Z1759,Z1759⟩,⟨(R u113 Z2602 113),Z6692,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,⟨Z1216,Z4899,Z1216,Z1216⟩,⟨(R Z2001 u40 40),Z5864,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2805 63),(R (R (R Z6860 u40 40) u68 68) u104 104),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z488,(R Z4213 u79 79),Z488,Z488⟩,⟨Z1384,(R Z5032 u103 103),Z1384,Z1384⟩,⟨(R u60 Z2254 60),Z6194,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3054 60),(R (R Z7249 u40 40) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4496,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u29 Z1502 29),(R (R Z5287 u79 79) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6478 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3352,(R Z7638 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R (R Z7798 u40 40) u104 104),(R u65 Z69 65)⟩,⟨Z1116,Z4804,Z1116,Z1116⟩,⟨Z1822,(R Z5655 u103 103),Z1822,Z1822⟩,⟨(R u84 Z2664 84),(R (R (R Z6756 u40 40) u68 68) u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z319,Z4004,Z319,Z319⟩,⟨(R u93 Z1287 93),Z4957,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,(R (R Z6028 u64 64) u68 68),Z2152,Z2152⟩,⟨(R Z2862 u64 64),(R Z6975 u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z524,(R Z4247 u79 79),Z524,Z524⟩,⟨Z1410,(R Z5217 u79 79),Z1410,Z1410⟩,⟨Z2286,Z6254,Z2286,Z2286⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7312 u40 40) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4558 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5436,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2498 49),Z6524,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3454,(R (R (R Z7665 u40 40) u88 88) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R (R (R Z7817 u40 40) u64 64) u104 104),(R u65 Z126 65)⟩,⟨Z1146,Z4829,Z1146,Z1146⟩,⟨(R (R Z1869 u68 68) u104 104),Z5713,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2748,(R Z6809 u68 68),Z2748,Z2748⟩⟩,⟨⟨(R u16 Z358 16),Z4078,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1330,Z4982,Z1330,Z1330⟩,⟨Z2181,Z6074,Z2181,Z2181⟩,⟨(R u113 Z2928 113),(R Z7111 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z567,Z4356,Z567,Z567⟩,⟨(R u84 Z1444 84),(R (R Z5239 u79 79) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2321 109),(R (R Z6370 u40 40) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,Z7379,Z3207,Z3207⟩⟩,⟨⟨(R u84 Z925 84),(R Z4632 u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1628 u64 64),Z5476,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2521 113),(R Z6566 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3505,(R (R Z7705 u40 40) u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R Z7740 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z1019 84),Z4737,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1735,Z5547,Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R (R Z6620 u40 40) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3830,(R Z7851 u64 64),Z247⟩,⟨(R Z1195 u88 88),Z4866,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1968,Z5779,Z1968,Z1968⟩,⟨Z2782,(R Z6842 u68 68),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z446 65),(R Z4198 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,(R Z5013 u103 103),Z1360,Z1360⟩,⟨(R u107 Z2232 107),(R (R Z6140 u40 40) u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2992,Z7212,Z2992,Z2992⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4444,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u93 Z1490 93),(R Z5268 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z6434,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3319,(R (R (R Z7570 u40 40) u88 88) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R (R Z7770 u40 40) u104 104),Z35⟩,⟨(R u93 Z1076 93),(R Z4774 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,Z5608,Z1763,Z1763⟩,⟨(R u113 Z2612 113),Z6704,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3880,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1224 u20 20),(R Z4925 u79 79),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 (R u107 Z2110 107) 109),(R Z5974 u68 68),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6865 u68 68),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z500,(R Z4218 u79 79),Z500,Z500⟩,⟨Z1391,Z5040,Z1391,Z1391⟩,⟨(R u60 Z2259 60),(R (R Z6204 u40 40) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3061 60),(R (R Z7266 u40 40) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z784 16),Z4519,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5294 u79 79),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2473,(R Z6488 u88 88),Z2473,Z2473⟩,⟨Z3359,(R Z7643 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3688,(R (R (R Z7802 u40 40) u64 64) u104 104),Z88⟩,⟨Z1120,Z4809,Z1120,Z1120⟩,⟨Z1832,Z5667,Z1832,Z1832⟩,⟨(R Z2675 u124 124),(R Z6765 u68 68),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z329,Z4024,Z329,Z329⟩,⟨Z1307,Z4962,Z1307,Z1307⟩,⟨Z2159,Z6046,Z2159,Z2159⟩,⟨Z2868,(R (R Z7012 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z536 u43 43),Z4319,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨Z1414,(R Z5223 u79 79),Z1414,Z1414⟩,⟨(R u45 Z2299 45),(R (R Z6264 u40 40) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7332 u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z883,Z4576,Z883,Z883⟩,⟨(R u29 Z1564 29),Z5449,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6534,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,(R (R Z7672 u64 64) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R Z7822 u64 64),(R u65 Z130 65)⟩,⟨Z1152,Z4838,Z1152,Z1152⟩,⟨(R u45 Z1879 45),Z5720,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2754,(R (R Z6819 u68 68) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z365,Z4087,Z365,Z365⟩,⟨Z1336,Z4987,Z1336,Z1336⟩,⟨Z2185,Z6086,Z2185,Z2185⟩,⟨Z2942,(R (R Z7145 u40 40) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z572 16),Z4374,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1451,(R Z5245 u79 79),Z1451,Z1451⟩,⟨(R u109 Z2325 109),Z6384,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7508 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z936,Z4656,Z936,Z936⟩,⟨(R Z1654 u88 88),Z5492,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2525 49),Z6574,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3531,(R (R Z7710 u40 40) u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R (R Z7744 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4741,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1750,(R Z5564 u103 103),Z1750,Z1750⟩,⟨(R u49 Z2577 49),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z263,Z3860,Z263,Z263⟩,⟨(R Z1199 u88 88),Z4874,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1972 u104 104),Z5807,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2786,(R Z6849 u68 68),Z2786,Z2786⟩⟩,⟨⟨(R u14 Z460 14),(R Z4203 u79 79),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1369,Z5019,Z1369,Z1369⟩,⟨(R u107 Z2236 107),Z6158,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2996 u124 124),(R Z7234 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4454,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u93 Z1494 93),(R Z5273 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2381 u78 78),Z6444,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3328,(R (R Z7605 u40 40) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R (R Z7774 u40 40) u104 104),(R u1 Z39 1)⟩,⟨Z1091,(R Z4779 u79 79),Z1091,Z1091⟩,⟨(R Z1789 u43 43),(R Z5627 u103 103),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u113 Z2616 113),(R Z6712 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3884,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1254,(R (R Z4929 u79 79) u103 103),Z1254,Z1254⟩,⟨Z2136,(R Z5990 u68 68),Z2136,Z2136⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z6880 u64 64) u68 68),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4227 u79 79),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1396,(R Z5208 u79 79),Z1396,Z1396⟩,⟨(R u107 Z2270 107),Z6218,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u60 Z3068 60),(R (R Z7270 u40 40) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4528,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5418,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6500,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3385,(R (R (R Z7652 u40 40) u88 88) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R (R Z7806 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1131,Z4816,Z1131,Z1131⟩,⟨Z1846,Z5688,Z1846,Z1846⟩,⟨(R u113 Z2713 113),(R Z6770 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4044,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1315,(R Z4971 u103 103),Z1315,Z1315⟩,⟨Z2164,(R Z6056 u88 88),Z2164,Z2164⟩,⟨(R Z2888 u88 88),Z7028,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z546,Z4330,Z546,Z546⟩,⟨(R u60 Z1423 60),(R Z5228 u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2313 109),(R Z6290 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,Z7349,Z3195,Z3195⟩⟩,⟨⟨(R Z906 u20 20),Z4603,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5460,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2512 113),Z6544,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3491,(R (R Z7684 u64 64) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z163,Z3793,(R Z7831 u64 64),Z163⟩,⟨Z1158,Z4845,Z1158,Z1158⟩,⟨Z1924,(R Z5728 u103 103),Z1924,Z1924⟩,⟨Z2764,(R (R Z6823 u68 68) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z4095,(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1345,Z4993,Z1345,Z1345⟩,⟨(R u107 Z2217 107),Z6094,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u60 Z2950 60),(R (R Z7149 u40 40) u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4394,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1469 29),(R (R Z5250 u79 79) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z6392,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3304,(R (R Z7531 u40 40) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R Z959 u20 20),Z4668,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5521,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z6594,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3545,Z7715,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,Z7728,(R u1 Z5 1)⟩,⟨(R u84 Z970 84),Z4703,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5533,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z6606 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3811,Z7840,(R u1 Z195 1)⟩,⟨Z1171,Z4852,Z1171,Z1171⟩,⟨(R Z1948 u40 40),Z5745,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2774,(R Z6829 u68 68),Z2774,Z2774⟩⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,⟨Z1353,Z5003,Z1353,Z1353⟩,⟨(R u107 Z2222 107),Z6118,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z2965,Z7168,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z583 16),Z4408,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5258 u79 79),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2335 45),Z6408,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7542 u40 40) u104 104),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,Z7750,(R u65 Z27 65)⟩,⟨Z1042,Z4747,Z1042,Z1042⟩,⟨Z1755,Z5593,Z1755,Z1755⟩,⟨(R u49 Z2589 49),Z6676,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z276,Z3873,Z276,Z276⟩,⟨Z1210,Z4887,Z1210,Z1210⟩,⟨Z1996,Z5843,Z1996,Z1996⟩,⟨Z2797,(R (R (R Z6857 u40 40) u68 68) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u14 Z476 14),(R Z4210 u79 79),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1381,Z5027,Z1381,Z1381⟩,⟨(R u107 Z2241 107),Z6182,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3041 107),Z7244,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z729 16),Z4486,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1499 93),(R Z5281 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R (R Z6462 u40 40) u88 88) u104 104),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3339,Z7630,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R Z7793 u64 64),(R u65 Z66 65)⟩,⟨Z1108,Z4801,Z1108,Z1108⟩,⟨Z1818,Z5645,Z1818,Z1818⟩,⟨(R Z2651 u20 20),(R Z6745 u68 68),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z310,Z3991,Z310,Z310⟩,⟨Z1278,Z4954,Z1278,Z1278⟩,⟨Z2146,(R Z6018 u68 68),Z2146,Z2146⟩,⟨Z2847,(R (R Z6951 u40 40) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z512,(R Z4238 u79 79),Z512,Z512⟩,⟨Z1407,(R Z5213 u79 79),Z1407,Z1407⟩,⟨Z2279,(R Z6232 u64 64),Z2279,Z2279⟩,⟨(R (R u60 Z3077 60) u64 64),Z7284,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4546,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),Z5427,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2493 49),Z6518,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3427,(R (R (R Z7662 u40 40) u88 88) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R (R (R Z7811 u40 40) u64 64) u104 104),(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),Z4824,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5709 u103 103),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2734,(R (R (R Z6798 u40 40) u68 68) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z354,Z4066,Z354,Z354⟩,⟨Z1327,Z4979,Z1327,Z1327⟩,⟨Z2177,Z6066,Z2177,Z2177⟩,⟨Z2893,(R (R Z7099 u40 40) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z559 u79 79),Z4350,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1440,(R Z5236 u79 79),Z1440,Z1440⟩,⟨(R u109 Z2318 109),Z6362,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3202,(R (R Z7373 u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u84 Z922 84),Z4616,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5469,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u113 Z2517 113),Z6560,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,(R (R Z7689 u40 40) u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3570,Z7734,(R u1 Z9 1)⟩,⟨Z980,Z4716,Z980,Z980⟩,⟨Z1712,Z5538,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R (R Z6614 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R Z7847 u64 64),(R u65 Z233 65)⟩,⟨Z1186,(R Z4860 u103 103),Z1186,Z1186⟩,⟨Z1957,Z5769,Z1957,Z1957⟩,⟨Z2778,(R Z6839 u68 68),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),Z4115,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,Z5008,Z1357,Z1357⟩,⟨(R u107 Z2229 107),Z6130,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2989,Z7181,Z2989,Z2989⟩⟩,⟨⟨Z601,Z4436,Z601,Z601⟩,⟨(R u93 Z1487 93),(R Z5263 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6420 u40 40) u104 104),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3316 u124 124),Z7547,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R Z7767 u64 64),(R u65 Z31 65)⟩,⟨(R u29 Z1056 29),(R Z4771 u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1760,Z5603,Z1760,Z1760⟩,⟨(R u113 Z2603 113),Z6694,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z286,Z3877,Z286,Z286⟩,⟨Z1217,(R Z4922 u79 79),Z1217,Z1217⟩,⟨Z2003,(R Z5954 u68 68),Z2003,Z2003⟩,⟨(R u63 Z2807 63),(R (R (R Z6861 u40 40) u68 68) u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z489,(R Z4214 u79 79),Z489,Z489⟩,⟨Z1385,(R Z5034 u103 103),Z1385,Z1385⟩,⟨(R u60 Z2256 60),Z6196,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3055 60),Z7254,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4498,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5288 u79 79) u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2435,(R Z6480 u88 88),Z2435,Z2435⟩,⟨Z3353,(R Z7639 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R (R Z7799 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z1117,(R Z4805 u103 103),Z1117,Z1117⟩,⟨Z1826,Z5658,Z1826,Z1826⟩,⟨(R u84 Z2667 84),(R Z6757 u68 68),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z320,Z4006,Z320,Z320⟩,⟨(R u93 Z1292 93),(R Z4958 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z6030,Z2156,Z2156⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7001 u40 40) u104 104),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z529,(R Z4248 u79 79),Z529,Z529⟩,⟨Z1411,(R Z5218 u79 79),Z1411,Z1411⟩,⟨(R Z2294 u124 124),Z6256,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7320 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4563,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5438,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z6528,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,Z7819,(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),Z4831,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5715,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2749,(R (R (R Z6810 u40 40) u68 68) u104 104),Z2749,Z2749⟩⟩,⟨⟨Z359,Z4079,Z359,Z359⟩,⟨Z1332,(R Z4983 u103 103),Z1332,Z1332⟩,⟨Z2182,Z6078,Z2182,Z2182⟩,⟨(R u113 Z2933 113),(R Z7115 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z569,Z4362,Z569,Z569⟩,⟨Z1445,(R Z5240 u79 79),Z1445,Z1445⟩,⟨(R u109 Z2322 109),(R (R Z6372 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,(R (R Z7493 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z926,(R Z4635 u103 103),Z926,Z926⟩,⟨Z1639,Z5479,Z1639,Z1639⟩,⟨Z2522,(R Z6568 u64 64),Z2522,Z2522⟩,⟨Z3506,(R (R Z7706 u40 40) u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3586,(R (R Z7741 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u84 Z1024 84),Z4738,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1736,Z5549,Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R (R Z6622 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3854,(R Z7852 u64 64),(R u14 Z256 14)⟩,⟨(R Z1196 u88 88),Z4869,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1969,Z5781,Z1969,Z1969⟩,⟨Z2783,(R Z6844 u68 68),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z452 65),(R Z4199 u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1362,Z5014,Z1362,Z1362⟩,⟨(R u107 Z2233 107),Z6142,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2993 u124 124),(R Z7214 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4450,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5269 u79 79) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),Z6438,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3320,(R Z7576 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R (R Z7771 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),(R Z4775 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5612,Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R Z6706 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3881,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1225,(R Z4926 u79 79),Z1225,Z1225⟩,⟨(R u109 Z2116 109),(R (R Z5982 u68 68) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2835 u127 127),(R (R Z6873 u64 64) u68 68),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z501,(R (R Z4223 u79 79) u103 103),Z501,Z501⟩,⟨Z1392,Z5047,Z1392,Z1392⟩,⟨(R u60 Z2261 60),Z6206,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3062 60),(R (R Z7267 u40 40) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4523 u103 103),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1507 29),(R Z5296 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2482 u104 104),Z6494,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3373,(R (R (R Z7644 u40 40) u88 88) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3697,(R (R Z7803 u40 40) u104 104),(R u1 Z89 1)⟩,⟨Z1121,Z4811,Z1121,Z1121⟩,⟨Z1833,Z5668,Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R Z6766 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z332,Z4030,Z332,Z332⟩,⟨Z1309,Z4964,Z1309,Z1309⟩,⟨Z2160,Z6048,Z2160,Z2160⟩,⟨Z2871,(R (R Z7013 u40 40) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z537 u43 43),Z4320,(R Z537 u43 43),(R Z537 u43 43)⟩,⟨Z1416,(R Z5224 u79 79),Z1416,Z1416⟩,⟨(R u45 Z2302 45),Z6278,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z7335 u40 40) u88 88) u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z900,Z4584,Z900,Z900⟩,⟨(R u29 Z1565 29),Z5454,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z6536,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,(R Z7679 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z150,Z3767,Z7827,Z150⟩,⟨Z1154,Z4840,Z1154,Z1154⟩,⟨(R u109 Z1905 109),Z5723,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,(R (R Z6820 u68 68) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u16 Z367 16),(R Z4090 u103 103),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1342,Z4989,Z1342,Z1342⟩,⟨Z2186,Z6088,Z2186,Z2186⟩,⟨Z2946,(R (R Z7146 u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z573,Z4375,Z573,Z573⟩,⟨(R u84 Z1453 84),(R Z5247 u79 79),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2326 109),Z6386,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7514 u40 40) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z953,Z4659,Z953,Z953⟩,⟨(R Z1655 u80 80),Z5499,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),Z6586,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3536,(R (R (R Z7711 u40 40) u64 64) u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R (R Z7745 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z4742,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1751,Z5567,Z1751,Z1751⟩,⟨(R u49 Z2578 49),Z6638,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3861,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1203,(R Z4879 u103 103),Z1203,Z1203⟩,⟨(R Z1973 u104 104),Z5809,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2787,(R Z6850 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z465 14),(R Z4204 u79 79),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1370,(R Z5021 u103 103),Z1370,Z1370⟩,⟨(R u107 Z2237 107),Z6162,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2998 u124 124),(R Z7236 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4462,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5275 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R Z6446 u64 64),Z2382,Z2382⟩,⟨Z3331,(R (R Z7607 u40 40) u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R (R (R Z7775 u40 40) u64 64) u104 104),(R u1 Z41 1)⟩,⟨Z1095,(R Z4780 u79 79),Z1095,Z1095⟩,⟨(R Z1791 u43 43),Z5633,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u113 Z2617 113),(R (R (R Z6723 u40 40) u68 68) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3885,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 Z1255 29),(R Z4930 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2139,(R (R (R Z5998 u40 40) u68 68) u104 104),Z2139,Z2139⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6882 u64 64) u68 68),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4228 u79 79),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1400,(R Z5209 u79 79),Z1400,Z1400⟩,⟨(R u107 Z2272 107),Z6222,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u60 Z3072 60),(R (R (R Z7271 u40 40) u64 64) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4534,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u93 Z1527 93),Z5420,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6502 u40 40) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3413,(R Z7653 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3715,(R (R (R Z7807 u40 40) u64 64) u104 104),(R u1 Z99 1)⟩,⟨Z1139,(R Z4818 u103 103),Z1139,Z1139⟩,⟨Z1847,Z5689,Z1847,Z1847⟩,⟨(R u113 Z2714 113),(R (R (R Z6771 u40 40) u68 68) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4054 u79 79),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1316,Z4972,Z1316,Z1316⟩,⟨Z2166,Z6058,Z2166,Z2166⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7030 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u107 Z547 107),Z4332,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 Z1426 60),(R Z5230 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),Z6350,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3196,(R (R Z7354 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z907 u20 20),Z4604,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5462,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2513 113),Z6552,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3493,(R Z7685 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3794,(R Z7832 u64 64),(R Z164 u20 20)⟩,⟨Z1160,Z4847,Z1160,Z1160⟩,⟨Z1943,Z5733,Z1943,Z1943⟩,⟨Z2768,(R (R Z6825 u68 68) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4096,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1347,(R Z4994 u103 103),Z1347,Z1347⟩,⟨(R u107 Z2218 107),(R Z6098 u64 64),(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨(R u60 Z2958 60),(R (R (R Z7151 u40 40) u64 64) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z578 16),Z4402,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1470 29),(R Z5251 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z6394,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3305,Z7533,Z3305,Z3305⟩⟩,⟨⟨(R Z960 u20 20),Z4694,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5522,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6596,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3546,Z7716,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R Z7729 u64 64),(R u1 Z6 1)⟩,⟨(R u84 Z971 84),Z4704,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5534 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z6608 u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R Z7841 u64 64),(R u65 Z221 65)⟩,⟨Z1172,Z4854,Z1172,Z1172⟩,⟨Z1949,(R Z5763 u103 103),Z1949,Z1949⟩,⟨Z2775,(R Z6830 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z408 1),Z4106,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,(R Z5004 u103 103),Z1354,Z1354⟩,⟨(R u107 Z2223 107),(R Z6122 u88 88),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z2978,(R Z7171 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z584 16),Z4414,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1484 93),(R Z5259 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6410,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7543 u40 40) u104 104),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,Z7755,(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),Z4749,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,Z5594,Z1756,Z1756⟩,⟨(R u49 Z2590 49),Z6680,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z277,Z3874,Z277,Z277⟩,⟨Z1211,Z4894,Z1211,Z1211⟩,⟨(R Z1998 u40 40),Z5845,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2802 63),(R (R (R Z6858 u40 40) u68 68) u104 104),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4211 u79 79),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1382,(R Z5029 u103 103),Z1382,Z1382⟩,⟨Z2242,(R Z6186 u88 88),Z2242,Z2242⟩,⟨(R u107 Z3045 107),Z7245,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z750 u13 13),Z4494,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1500,(R Z5283 u79 79),Z1500,Z1500⟩,⟨(R u45 Z2397 45),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3341,(R Z7631 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R Z7796 u64 64),(R u65 Z67 65)⟩,⟨Z1111,Z4802,Z1111,Z1111⟩,⟨Z1820,Z5648,Z1820,Z1820⟩,⟨Z2660,(R Z6748 u68 68),Z2660,Z2660⟩⟩,⟨⟨Z315,Z3992,Z315,Z315⟩,⟨(R u93 Z1281 93),Z4955,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,(R Z6022 u68 68),Z2150,Z2150⟩,⟨Z2853,Z6952,Z2853,Z2853⟩⟩,⟨⟨Z513,(R Z4239 u79 79),Z513,Z513⟩,⟨Z1408,(R (R Z5214 u79 79) u103 103),Z1408,Z1408⟩,⟨Z2281,Z6238,Z2281,Z2281⟩,⟨(R (R u60 Z3078 60) u64 64),Z7287,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4547,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),Z5433,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2494 49),Z6520,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3451,(R (R (R Z7663 u40 40) u88 88) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R (R (R Z7814 u40 40) u64 64) u104 104),(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),Z4827,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5710,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2738,(R Z6802 u68 68),Z2738,Z2738⟩⟩,⟨⟨(R u16 Z355 16),Z4070,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1328,Z4980,Z1328,Z1328⟩,⟨Z2178,(R (R Z6070 u40 40) u104 104),Z2178,Z2178⟩,⟨(R u49 Z2895 49),(R Z7107 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z565,Z4352,Z565,Z565⟩,⟨(R u84 Z1441 84),(R Z5237 u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2319 109),Z6366,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3205,(R (R Z7374 u40 40) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u84 Z923 84),(R Z4623 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1606,Z5471,Z1606,Z1606⟩,⟨(R u113 Z2518 113),Z6562,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3501,Z7695,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,Z7735,(R u1 Z11 1)⟩,⟨Z988,(R Z4734 u79 79),Z988,Z988⟩,⟨Z1723,(R Z5543 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R (R Z6616 u40 40) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,Z7849,(R u65 Z239 65)⟩,⟨Z1191,Z4863,Z1191,Z1191⟩,⟨Z1960,Z5770,Z1960,Z1960⟩,⟨Z2780,(R (R (R Z6840 u40 40) u68 68) u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),Z4116,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,Z5010,Z1358,Z1358⟩,⟨(R u107 Z2230 107),Z6134,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2990,Z7185,Z2990,Z2990⟩⟩,⟨⟨Z607,(R Z4438 u103 103),Z607,Z607⟩,⟨(R u93 Z1488 93),(R Z5264 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z6422,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3317,(R Z7565 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7768 u64 64),(R u65 Z32 65)⟩,⟨(R u29 Z1057 29),(R Z4772 u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1761,Z5604,Z1761,Z1761⟩,⟨(R u113 Z2604 113),Z6696,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z289,Z3878,Z289,Z289⟩,⟨Z1221,(R Z4923 u79 79),Z1221,Z1221⟩,⟨Z2083,(R Z5962 u68 68),Z2083,Z2083⟩,⟨Z2817,(R (R (R (R Z6862 u40 40) u64 64) u68 68) u104 104),Z2817,Z2817⟩⟩,⟨⟨Z495,(R Z4215 u79 79),Z495,Z495⟩,⟨Z1388,Z5037,Z1388,Z1388⟩,⟨Z2257,Z6198,Z2257,Z2257⟩,⟨(R u60 Z3056 60),(R (R Z7257 u40 40) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4506,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u29 Z1504 29),(R (R Z5290 u79 79) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6484 u88 88),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3355,(R Z7640 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,(R (R Z7800 u40 40) u104 104),(R u65 Z71 65)⟩,⟨Z1118,Z4806,Z1118,Z1118⟩,⟨Z1827,Z5661,Z1827,Z1827⟩,⟨(R u84 Z2670 84),(R Z6760 u68 68),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z321,Z4016,Z321,Z321⟩,⟨(R u93 Z1293 93),Z4959,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2157,Z6034,Z2157,Z2157⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7009 u40 40) u104 104),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z534 u43 43),Z4314,(R Z534 u43 43),(R Z534 u43 43)⟩,⟨Z1412,(R Z5220 u79 79),Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z6258,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3158,Z7323,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4572,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),Z5444,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),(R Z6530 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,(R Z7667 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,Z7820,(R u65 Z128 65)⟩,⟨Z1148,Z4833,Z1148,Z1148⟩,⟨Z1871,(R Z5717 u103 103),Z1871,Z1871⟩,⟨Z2750,(R Z6814 u68 68),Z2750,Z2750⟩⟩,⟨⟨(R u16 Z361 16),Z4080,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1333,Z4984,Z1333,Z1333⟩,⟨Z2183,Z6082,Z2183,Z2183⟩,⟨(R u113 Z2934 113),Z7124,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z570 16),Z4364,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u84 Z1447 84),(R Z5242 u79 79),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2323 109),Z6378,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,(R (R (R Z7504 u40 40) u88 88) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z928,(R Z4643 u103 103),Z928,Z928⟩,⟨Z1645,(R Z5483 u103 103),Z1645,Z1645⟩,⟨(R u49 Z2523 49),(R (R Z6570 u40 40) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3527,(R (R Z7707 u40 40) u104 104),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R Z7742 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u84 Z1030 84),Z4739,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1737,Z5554,Z1737,Z1737⟩,⟨Z2575,(R (R Z6624 u40 40) u104 104),Z2575,Z2575⟩⟩,⟨⟨(R u14 Z261 14),Z3858,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1197 u88 88),Z4871,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1970,Z5784,Z1970,Z1970⟩,⟨Z2784,(R (R Z6847 u64 64) u68 68),Z2784,Z2784⟩⟩,⟨⟨Z455,(R Z4200 u79 79),Z455,Z455⟩,⟨Z1363,Z5016,Z1363,Z1363⟩,⟨(R u107 Z2234 107),Z6154,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2994 u124 124),(R (R Z7219 u40 40) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z615 u68 68),Z4451,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u93 Z1492 93),(R Z5270 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2361 109),Z6440,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3325,(R (R Z7589 u40 40) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R (R Z7772 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),(R (R Z4776 u79 79) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1787 u43 43),Z5613,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u113 Z2614 113),(R Z6708 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z296,Z3882,Z296,Z296⟩,⟨(R Z1226 u20 20),(R Z4927 u79 79),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u109 (R u107 Z2121 107) 109),(R Z5986 u68 68),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R Z2836 u103 103),(R (R Z6877 u64 64) u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z505,(R (R Z4224 u79 79) u103 103),Z505,Z505⟩,⟨Z1394,Z5049,Z1394,Z1394⟩,⟨(R u60 Z2262 60),Z6208,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3066 60),(R (R Z7268 u40 40) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4526,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5303 u79 79),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6496,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3375,(R Z7645 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R (R Z7804 u40 40) u104 104),(R u1 Z90 1)⟩,⟨Z1127,Z4814,Z1127,Z1127⟩,⟨Z1834,Z5675,Z1834,Z1834⟩,⟨(R Z2705 u61 61),(R (R Z6767 u68 68) u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R Z347 u79 79),Z4032,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1310,Z4968,Z1310,Z1310⟩,⟨Z2161,Z6050,Z2161,Z2161⟩,⟨Z2877,(R (R (R Z7015 u40 40) u64 64) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z541,Z4322,Z541,Z541⟩,⟨(R u60 Z1417 60),(R Z5225 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2303 45),Z6282,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7341 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4591 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5455,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2510 113),(R (R Z6538 u40 40) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,(R Z7682 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,Z3773,Z7828,Z159⟩,⟨Z1155,(R Z4841 u103 103),Z1155,Z1155⟩,⟨(R u109 Z1906 109),(R Z5725 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2758,(R (R (R (R Z6821 u40 40) u68 68) u88 88) u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u16 Z370 16),(R Z4091 u103 103),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1343,Z4991,Z1343,Z1343⟩,⟨Z2187,Z6090,Z2187,Z2187⟩,⟨(R u60 Z2947 60),(R (R Z7147 u40 40) u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z574,Z4382,Z574,Z574⟩,⟨(R u84 Z1456 84),(R Z5248 u79 79),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2328 109),Z6388,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7520,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z954,Z4666,Z954,Z954⟩,⟨(R (R Z1656 u80 80) u88 88),Z5501,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z6590,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3540,Z7712,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R (R Z7746 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R Z4743 u103 103),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1752,Z5577,Z1752,Z1752⟩,⟨(R u49 Z2579 49),Z6644,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3864,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1204,(R Z4881 u103 103),Z1204,Z1204⟩,⟨(R Z1974 u104 104),(R Z5818 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2789 63),(R Z6852 u68 68),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4206 u79 79),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1374,Z5022,Z1374,Z1374⟩,⟨(R u107 Z2238 107),Z6170,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2999,(R (R Z7237 u64 64) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4470,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5277 u79 79) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2384 45),(R Z6448 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3333,(R (R Z7608 u40 40) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,Z7776,(R u1 Z43 1)⟩,⟨Z1096,(R Z4782 u79 79),Z1096,Z1096⟩,⟨(R u107 Z1799 107),Z5634,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2628,(R Z6726 u68 68),Z2628,Z2628⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨(R u29 Z1260 29),(R Z4932 u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2140,(R (R (R Z6000 u40 40) u68 68) u104 104),Z2140,Z2140⟩,⟨Z2840,(R (R Z6883 u64 64) u68 68),Z2840,Z2840⟩⟩,⟨⟨Z509,(R Z4234 u79 79),Z509,Z509⟩,⟨Z1401,(R Z5210 u79 79),Z1401,Z1401⟩,⟨(R u107 Z2273 107),Z6224,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7277 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4535,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u93 Z1528 93),Z5421,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6504 u40 40) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3417,(R Z7654 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R (R Z7808 u40 40) u104 104),(R u1 Z100 1)⟩,⟨Z1140,Z4819,Z1140,Z1140⟩,⟨Z1852,Z5698,Z1852,Z1852⟩,⟨(R u113 Z2719 113),(R Z6772 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4055 u79 79),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1321,Z4974,Z1321,Z1321⟩,⟨Z2170,Z6060,Z2170,Z2170⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7035 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u107 Z548 107),Z4334,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u60 Z1429 60),(R Z5231 u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2315 109),(R Z6354 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3197,(R (R Z7362 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z908,Z4607,Z908,Z908⟩,⟨(R u93 Z1580 93),(R Z5465 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6554,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3495,(R (R Z7686 u64 64) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3799,Z7837,(R Z165 u20 20)⟩,⟨Z1161,Z4849,Z1161,Z1161⟩,⟨(R Z1945 u40 40),Z5734,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2769,(R (R Z6826 u68 68) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4101,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1348,Z4997,Z1348,Z1348⟩,⟨(R u107 Z2219 107),Z6102,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u60 Z2959 60),Z7154,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z579,Z4403,Z579,Z579⟩,⟨(R u29 Z1473 29),(R Z5253 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),(R Z6398 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3306,(R (R Z7539 u40 40) u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u84 Z967 84),Z4695,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5527,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6598 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3547,Z7720,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32087 ok32087)
