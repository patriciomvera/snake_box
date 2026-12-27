import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s37322 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 8560036925811680657422) (lf 57349)) (node (lf 99517413531813) (lf 105558753960000) (lf 972886383511781432) (lf 99517413531813)) (node (lf 1466539) (lf 1008898683024703528) (lf 1466539) (lf 1466539)) (node (lf 17248821465) (lf 138003206012948) (lf 17248821465) (lf 17248821465))) (node (node (lf 9740205143286557491204) (lf 3514795) (lf 8707745990788493377558) (lf 9740205143286557491204)) (node (lf 1044928033423917192) (lf 7084306412609045069848) (lf 9003074085033454960744) (lf 1044928033423917192)) (node (lf 97926681115941660810297348) (lf 7084369475098456277038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584161865) (lf 1130533261190987832) (lf 7584161865) (lf 7584161865))) (node (node (lf 1155209) (lf 83568118751256) (lf 140753058463776) (lf 1155209)) (node (lf 35737416605737) (lf 83570400542744) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758980237) (lf 1008905279020630068) (lf 13758980237) (lf 13758980237)) (node (lf 16309182643) (lf 8781316786604770230280) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759301641) (lf 918841537910636588) (lf 1153022670817132582) (lf 31337759301641)) (node (lf 135802102669463) (lf 8265042151815214858270) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441666201) (lf 963882476215369804) (lf 119311441666201) (lf 119311441666201)) (node (lf 3547567) (lf 8781713103371979554824) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3506497) (lf 1071975468100337678) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1008916278633300040) (lf 1153056756886061112) (lf 88859811120685952352403462)) (node (lf 1548461) (lf 7896017206044386557996) (lf 1548461) (lf 1548461)) (node (lf 1990891) (lf 137999715434528) (lf 1990891) (lf 1990891))) (node (node (lf 110512261243017) (lf 3285391) (lf 747687700647411744) (lf 110512261243017)) (node (lf 24741897609229) (lf 8264916047727113371672) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 900815588220796974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 118760543928347) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147925139) (lf 864780749256523806) (lf 1153012775078117412) (lf 12147925139)) (node (lf 16308953267) (lf 756691606333358110) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644899552838074382) (lf 918834384776822838) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974951) (lf 6125057697579801018376) (lf 974951) (lf 974951))) (node (node (lf 119309428007049) (lf 864786790463569966) (lf 1153049059096592422) (lf 119309428007049)) (node (lf 35737953558553) (lf 6715389554328785485864) (lf 35737953558553) (lf 35737953558553)) (node (lf 12765570287955020955674) (lf 1130481580922486792) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3162383) (lf 1044912086343483404) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 8707745989688981749780) (lf 11074084997)) (node (lf 31338833174565) (lf 123151745400899) (lf 9076861041537218084932) (lf 31338833174565)) (node (lf 12819292319) (lf 8265006130714777223212) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 1130511269615927332) (lf 15906709733) (lf 15906709733))) (node (node (lf 1207006484530044932) (lf 3375485) (lf 1107976775717404704) (lf 1207006484530044932)) (node (lf 1062944631225090188) (lf 810731501447970840) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13490512009) (lf 95665028497454) (lf 13490512009) (lf 13490512009)) (node (lf 130307833233580) (lf 1130537662458789992) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 84022336846697872777953286) (lf 1008893184392585246) (lf 1153029267752779812) (lf 84022336846697872777953286)) (node (lf 103916265447589) (lf 7527055295275178770462) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544200348022960848916) (lf 7896107289032050409536) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7852597305) (lf 8707610875103090622472) (lf 7852597305) (lf 7852597305))) (node (node (lf 18144022421519) (lf 900827139937992756) (lf 118760409694256) (lf 18144022421519)) (node (lf 106115288719541) (lf 810740297540993064) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820749) (lf 1130534357481406472) (lf 6241820749) (lf 6241820749)) (node (lf 3178785) (lf 8707745985290935238668) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 7231862349700968775702) (lf 2617434119)) (node (lf 57728186064937) (lf 6346391613663047041048) (lf 9076870049835984470086) (lf 57728186064937)) (node (lf 140750441922748) (lf 94565516820524) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927719) (lf 1130538757541249062) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750411) (lf 878288798956634136) (lf 118760409694240) (lf 25840603750411)) (node (lf 91277957943850287122169870) (lf 7896071238244798824472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7181279307) (lf 8265006135112823734324) (lf 7181279307) (lf 7181279307)) (node (lf 16040935598) (lf 8707493781512778776584) (lf 16040935598) (lf 16040935598))) (node (node (lf 100615985488007) (lf 963862690173468712) (lf 9003074047650059616292) (lf 100615985488007)) (node (lf 31339772698647) (lf 7527091324072197799966) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1008911877164236864) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720439936224313406) (lf 972885280778911752) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1297089473536073752) (lf 100061195821110) (lf 1071984262045827120) (lf 1297089473536073752)) (node (lf 516157) (lf 900812289685913640) (lf 516157) (lf 516157)) (node (lf 778271) (lf 1130538755796418572) (lf 778271) (lf 778271)) (node (lf 3375401) (lf 8707538820807587446798) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 118756785651726) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 963877535526600768) (lf 1062968271664152632) (lf 125906229502117)) (node (lf 1548349) (lf 7379481350381815316524) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 1130494776001740822) (lf 827459) (lf 827459))) (node (node (lf 9740205152083657170948) (lf 3309923) (lf 1044953870872936470) (lf 9740205152083657170948)) (node (lf 1400875) (lf 7895963151853741735960) (lf 1153052362060709992) (lf 1400875)) (node (lf 8412634141899923931268) (lf 819750795330633774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807456308923179341512744) (lf 140754334187576) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10134659219) (lf 1008895936929988632) (lf 140753326932000) (lf 10134659219)) (node (lf 11215908654132681343016) (lf 8265105198911463276568) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 13758931085) (lf 1008905280094470196) (lf 13758931085) (lf 13758931085)) (node (lf 958517) (lf 972859992011096072) (lf 958517) (lf 958517))) (node (node (lf 31338296188937) (lf 107213927120940) (lf 1153029267886997542) (lf 31338296188937)) (node (lf 7010591510958326464662) (lf 7896125284738862252062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687640) (lf 963882477960216652) (lf 123159866687640) (lf 123159866687640)) (node (lf 3227913) (lf 9003083039456151584776) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3195205) (lf 9076861011850404134926) (lf 1089541)) (node (lf 127005875314855) (lf 112155823800387) (lf 1153030369411907652) (lf 127005875314855)) (node (lf 4362592287) (lf 7379517379178834346028) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 138001863180320) (lf 1990819) (lf 1990819))) (node (node (lf 2885804043) (lf 3441009) (lf 118758261948448) (lf 2885804043)) (node (lf 59926672416805) (lf 7084333434206809341976) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 900815590502498350) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 1130534361642156102) (lf 1941613) (lf 1941613))) (node (node (lf 12147925125) (lf 900806791725080606) (lf 118758262046756) (lf 12147925125)) (node (lf 64324987412517) (lf 7084324430306089467934) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843401) (lf 100061195911222) (lf 1843401) (lf 1843401)) (node (lf 7986667575) (lf 7305649318299359805448) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684850667656) (lf 107214061289518) (lf 1153051258119880742) (lf 972878684850667656)) (node (lf 3825655833) (lf 774711500521963560) (lf 3825655833) (lf 3825655833)) (node (lf 2056413) (lf 1130493675550572552) (lf 2056413) (lf 2056413)) (node (lf 3326223) (lf 7305649320498383061004) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 1044953870738718740) (lf 13221601413)) (node (lf 26940786663433) (lf 117660831105108) (lf 1153055658179723332) (lf 26940786663433)) (node (lf 35738356162593) (lf 900814489111822380) (lf 35738356162593) (lf 35738356162593)) (node (lf 16443613413) (lf 1130533259848810532) (lf 16443613413) (lf 16443613413))) (node (node (lf 11610988683) (lf 3473789) (lf 14495907872) (lf 11610988683)) (node (lf 1433647) (lf 7084369463003828371480) (lf 1433647) (lf 1433647)) (node (lf 14564270277) (lf 7084369478396991160372) (lf 14564270277) (lf 14564270277)) (node (lf 130307430383788) (lf 1130534364192292972) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 87421443301523) (lf 878296496611885096) (lf 9002902910864219226148) (lf 87421443301523)) (node (lf 134702591025301) (lf 783713204097630238) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509764628) (lf 918839882737614912) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206715971502136) (lf 882780298319101960) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 104464276177038) (lf 107214463942708) (lf 140750642249776) (lf 104464276177038)) (node (lf 106115288719513) (lf 7379517376979811090472) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843421) (lf 140754333794312) (lf 1843421) (lf 1843421)) (node (lf 3178789) (lf 9002902897670079692812) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 7305658333195195957270) (lf 11208302727)) (node (lf 101716168335525) (lf 7084261376612771282968) (lf 1071984269159415912) (lf 101716168335525)) (node (lf 581699) (lf 8265105209906579554348) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 138001997414448) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961593105864873598986) (lf 774702703288090648) (lf 140750642249760) (lf 9961593105864873598986)) (node (lf 855780147877691534) (lf 900803493592891416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15772246155) (lf 900818887158333492) (lf 15772246155) (lf 15772246155)) (node (lf 62129856946225) (lf 7231763262812585050120) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6715326495144419672198) (lf 107213658914856) (lf 1153055656032239652) (lf 6715326495144419672198)) (node (lf 65424633258023) (lf 8264961087021922041886) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 109956800561224) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248813248) (lf 972886380290555912) (lf 17248813248) (lf 17248813248))) (node (node (lf 1368227) (lf 1008906378532118582) (lf 1071986461069115440) (lf 1368227)) (node (lf 516147) (lf 900812291967615016) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 1130494775464869902) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 78068547059726) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 972885281181564942) (lf 1335429)) (node (lf 8412526037914533249156) (lf 105564055928896) (lf 8707908139066776682552) (lf 8412526037914533249156)) (node (lf 4094074925) (lf 8264925065921484406828) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 1130512368188047382) (lf 1925349) (lf 1925349))) (node (node (lf 92919001325703) (lf 3228009) (lf 1108004265656238102) (lf 92919001325703)) (node (lf 11611234443) (lf 6641602569237720039448) (lf 9076897092324469669996) (lf 11611234443)) (node (lf 47834058006599) (lf 7379562416274619760686) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108541542568) (lf 138003206406212) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 945853788350218387) (lf 756694358199435294) (lf 140753998102560) (lf 945853788350218387)) (node (lf 1466419) (lf 6420223629252828135454) (lf 1466419) (lf 1466419)) (node (lf 61028197556295) (lf 7896071254737473241142) (lf 61028197556295) (lf 61028197556295)) (node (lf 134706416615604) (lf 747672307484590088) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 101715094462613) (lf 1008900880973979692) (lf 1153030367398641702) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 1008893184392675358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 7516880974) (lf 778333) (lf 778333)) (node (lf 3457291) (lf 1153055654153191432) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 972859992816402452) (lf 4630585349)) (node (lf 127005875298439) (lf 1008918477656555596) (lf 1098997069488488516) (lf 127005875298439)) (node (lf 516151) (lf 7896026213243641315372) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 16846094368) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3375481) (lf 140748494503968) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 7895990173451506008088) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1477220814650114056) (lf 8265060175009817395246) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584194637) (lf 138004280311912) (lf 7584194637) (lf 7584194637))) (node (node (lf 17044108140551) (lf 918821190502998046) (lf 1107975676205858852) (lf 17044108140551)) (node (lf 64324987297813) (lf 774706002963824670) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1008906378532257846) (lf 16309215443) (lf 16309215443)) (node (lf 135805928259766) (lf 9002749773083725561864) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12684796045) (lf 1008913530592428078) (lf 118759604289584) (lf 12684796045)) (node (lf 31339638497305) (lf 7379481348182792060968) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728715) (lf 882780298318929928) (lf 1728715) (lf 1728715)) (node (lf 3277079) (lf 828739301008605196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3440975) (lf 8707908119275567382548) (lf 1105927)) (node (lf 57727112241161) (lf 13087146068) (lf 1098997069622706246) (lf 57727112241161)) (node (lf 11806208975238779502624) (lf 918828887218683948) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16443547813) (lf 137999849750566) (lf 16443547813) (lf 16443547813))) (node (node (lf 13758472325) (lf 3383707) (lf 134148203610144) (lf 13758472325)) (node (lf 61026184060943) (lf 819738700702728216) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502109321) (lf 819754093865517108) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584210991) (lf 140754334613612) (lf 7584210991) (lf 7584210991))) (node (node (lf 100615985504407) (lf 819747502097350696) (lf 1071975469576732708) (lf 100615985504407)) (node (lf 9002857885867424759972) (lf 7527082316872943042590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 105558754050112) (lf 52232641372183) (lf 52232641372183)) (node (lf 208914994790460) (lf 1062924286098276360) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 999903581552427150) (lf 963877534721294388) (lf 140750776483888) (lf 999903581552427150)) (node (lf 101716973658265) (lf 7379562412976084877352) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510338127) (lf 1130494775330652172) (lf 6510338127) (lf 6510338127)) (node (lf 3309861) (lf 1153049057351761932) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3473755) (lf 1153012774138593302) (lf 13355835527)) (node (lf 128105521160359) (lf 711652309645639704) (lf 1071986468182671468) (lf 128105521160359)) (node (lf 1630403) (lf 7084360467899201519662) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 138005084799024) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480967) (lf 810737553325326360) (lf 140750776483872) (lf 10671480967)) (node (lf 1071961176664227982) (lf 918817892102406168) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551661581) (lf 918833285667848244) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577312605488510992432) (lf 8707502788712033533960) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7896026205551489900678) (lf 810742495423397932) (lf 1062940778772693030) (lf 7896026205551489900678)) (node (lf 93696104730989123407855654) (lf 864777995108745246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 1008916274136907848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3187075) (lf 1044953869933412360) (lf 3187075) (lf 3187075))) (node (node (lf 29140078370853) (lf 900825483422752832) (lf 1099009158747635760) (lf 29140078370853)) (node (lf 11584834534455200006170) (lf 918826690477129768) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 193520556818464) (lf 138003205963790) (lf 193520556818464) (lf 193520556818464)) (node (lf 3457327) (lf 1071934784021987342) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 8707754993589701623822) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 918844288233209928) (lf 1153051259327840312) (lf 88858040197222780681601030)) (node (lf 12953559213) (lf 7379508371979579588652) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 1130534358420930582) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370117) (lf 3457387) (lf 9076861016248450646038) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 7527046284777389129752) (lf 1153055660998295662) (lf 8633859947400709554314)) (node (lf 127008023044231) (lf 7896071250339426730030) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108407095464) (lf 1130537660042870852) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10182836929063844724740) (lf 810737553727979550) (lf 8560036937906308562980) (lf 10182836929063844724740)) (node (lf 12282405043) (lf 7527028273677414498334) (lf 12282405043) (lf 12282405043)) (node (lf 61028197523471) (lf 900819986267308086) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443539636) (lf 891787497707929608) (lf 16443539636) (lf 16443539636))) (node (node (lf 119309428007063) (lf 810743594935025710) (lf 1098997067475222566) (lf 119309428007063)) (node (lf 31339772813353) (lf 8265105202209998159902) (lf 31339772813353) (lf 31339772813353)) (node (lf 778323) (lf 117655261069396) (lf 778323) (lf 778323)) (node (lf 3195149) (lf 738667307118886924) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 8707601874500905631764) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 112157702848579) (lf 9003056050843736145988) (lf 8486322021408760414342)) (node (lf 12953575607) (lf 7527136367765052981292) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 138005219033120) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3473785) (lf 118758396182560) (lf 1155085)) (node (lf 130304812884133) (lf 7084360455804573614104) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 1008901980485697582) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016382146554406048989228) (lf 138005219836022) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 47830836371475) (lf 107212987596830) (lf 1153022670682914852) (lf 47830836371475)) (node (lf 93091568025196665124454420) (lf 6641611579735509680158) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 46734814781461) (lf 1008906379606097974) (lf 46734814781461) (lf 46734814781461)) (node (lf 1112522164304265398) (lf 7231871349203642138632) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14765490324) (lf 864790095440904244) (lf 1098979471933243440) (lf 14765490324)) (node (lf 4362543145) (lf 783718701655769128) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 118756382826504) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 140746883989516) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 118757322391574) (lf 4764803079)) (node (lf 31338833158153) (lf 123152819290147) (lf 8781713137456840015942) (lf 31338833158153)) (node (lf 141300197728441) (lf 918828889500385324) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986815079) (lf 138003206160422) (lf 7986815079) (lf 7986815079))) (node (node (lf 11610988677) (lf 3506559) (lf 1071957873766367264) (lf 11610988677)) (node (lf 61026049777679) (lf 7379562404179991855128) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012041) (lf 7379562419573154644020) (lf 15638012041) (lf 15638012041)) (node (lf 110620845065368920025317422) (lf 1130538762775740532) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118209782161559) (lf 900827139132686376) (lf 8707908128071660404772) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 8264952079822667284510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248672278) (lf 1008911876090396736) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 210014640652382) (lf 972878683709046792) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 53330676293657) (lf 864791188510081078) (lf 134154915053616) (lf 53330676293657)) (node (lf 864792845495992472) (lf 7896071247040891846696) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778327) (lf 138003205947404) (lf 778327) (lf 778327)) (node (lf 3227943) (lf 1153052355886694412) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 140747555078166) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 6346436649659320827928) (lf 140753462034542) (lf 128104447385737)) (node (lf 42336097181701) (lf 810743596075876398) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577781927) (lf 1130511270958104632) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206178758790) (lf 878307490654584856) (lf 135254426697760) (lf 783713206178758790)) (node (lf 62125695688749) (lf 918817894384107544) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249124504285601153036) (lf 963869282075787316) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986913395) (lf 6124985639985762959368) (lf 7986913395) (lf 7986913395))) (node (node (lf 13745439023113) (lf 878307491996762156) (lf 972878685722312742) (lf 13745439023113)) (node (lf 101717107957927) (lf 864777997390446622) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 1008916275210747976) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 1108004264716713992) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414894044227608610) (lf 918841539252813888) (lf 140753998102576) (lf 88255274414894044227608610)) (node (lf 2056381) (lf 1008898681950863400) (lf 2056381) (lf 2056381)) (node (lf 17248821471) (lf 140754333843470) (lf 17248821471) (lf 17248821471)) (node (lf 3195187) (lf 8560027918612425900046) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90119) (lf 3522869) (lf 8707610878401625505806) (lf 90119)) (node (lf 95119098552453) (lf 107215269298240) (lf 8707755016679445807160) (lf 95119098552453)) (node (lf 2056371) (lf 6641611587432091074604) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 1130531059751780372) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9740205152082650513412) (lf 3539297) (lf 9076680872263355498518) (lf 9740205152082650513412)) (node (lf 8560118005452542083208) (lf 7379454317788934766616) (lf 9076861061328427384936) (lf 8560118005452542083208)) (node (lf 97926681115943859833552900) (lf 7379517380278345973806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584161833) (lf 1130534360702631992) (lf 7584161833) (lf 7584161833))) (node (node (lf 9530605704) (lf 107212584894488) (lf 1071986461069115424) (lf 9530605704)) (node (lf 62125695672361) (lf 963853888913047576) (lf 62125695672361) (lf 62125695672361)) (node (lf 130305886871693) (lf 98963563380788) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007157) (lf 6051207670890045292552) (lf 2007157) (lf 2007157))) (node (node (lf 18143619751945) (lf 94568939372588) (lf 972885282792177702) (lf 18143619751945)) (node (lf 100617327796375) (lf 900806794409476126) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622395033) (lf 1008918473160163404) (lf 123709622395033) (lf 123709622395033)) (node (lf 3383707) (lf 9003074032256896827400) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3522881) (lf 8707908115977032499214) (lf 1335443)) (node (lf 100617059377319) (lf 1008916280780783688) (lf 972886384317087812) (lf 100617059377319)) (node (lf 1564735) (lf 8264952087519248678956) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 137999849668640) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793297612932) (lf 3342703) (lf 90163174998048) (lf 7379454317793297612932)) (node (lf 59926403964965) (lf 774702706307989528) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575395639430) (lf 900815588623450158) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 138003206422598) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268876933) (lf 864777994370547742) (lf 828752495148138532) (lf 10268876933)) (node (lf 8929043885775664726162) (lf 6420241643651337650206) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101173961) (lf 7896125297933001785398) (lf 15101173961) (lf 15101173961)) (node (lf 974935) (lf 738665108900970504) (lf 974935) (lf 974935))) (node (node (lf 828746454143238280) (lf 900815587818102830) (lf 8781713119864653971494) (lf 828746454143238280)) (node (lf 4362543159) (lf 7084324435803647606824) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 1130484879457419272) (lf 1827037) (lf 1827037)) (node (lf 3211535) (lf 1062926485121400844) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3375437) (lf 1153029266679037972) (lf 13221568645)) (node (lf 22542605918217) (lf 123158389325902) (lf 1153051260133146692) (lf 22542605918217)) (node (lf 12819226783) (lf 864785693971841068) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 1130512369127571492) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155211) (lf 3391869) (lf 140748628738080) (lf 1155211)) (node (lf 1062952877763674252) (lf 7896017195049270280216) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906183) (lf 8265105211006091182126) (lf 128107668906183) (lf 128107668906183)) (node (lf 1067481769849749676) (lf 1130538761970434152) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84023517438318590189256710) (lf 1008913529518686238) (lf 972886382169604132) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 783713201815928862) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879316) (lf 8265042170506912530496) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693418338862825528) (lf 9002758780282980319240) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 86441664369572614550798358) (lf 918833290969448500) (lf 1062957271447273520) (lf 86441664369572614550798358)) (node (lf 101717107974313) (lf 7896017203845363302440) (lf 101717107974313) (lf 101717107974313)) (node (lf 761941) (lf 1098953083653939208) (lf 761941) (lf 761941)) (node (lf 3211553) (lf 1153029266142167052) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 972867689532129302) (lf 4764917767)) (node (lf 57727649128457) (lf 6420178589958019465240) (lf 1153052359779008582) (lf 57727649128457)) (node (lf 140750441922744) (lf 963864884029325356) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798663) (lf 140754334040102) (lf 7986798663) (lf 7986798663))) (node (node (lf 43433863667727) (lf 756694357796782104) (lf 1044942872669356064) (lf 43433863667727)) (node (lf 91277957943850287122137102) (lf 8265006119719660945432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5167996939) (lf 864790092018352180) (lf 5167996939) (lf 5167996939)) (node (lf 16040902830) (lf 5460875831733246869512) (lf 16040902830) (lf 16040902830))) (node (node (lf 118208171532423) (lf 1008898686447255592) (lf 9076861023945032040484) (lf 118208171532423)) (node (lf 65424767508519) (lf 819741998834958366) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 918844280784126024) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105568) (lf 8707745983091911983112) (lf 2105568) (lf 2105568))) (node (node (lf 303139) (lf 963870386754863158) (lf 1099005860212703280) (lf 303139)) (node (lf 499763) (lf 900812290088566824) (lf 499763) (lf 499763)) (node (lf 15101321431) (lf 140754333827084) (lf 15101321431) (lf 15101321431)) (node (lf 3457321) (lf 8781325797102559870990) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 1107963581577953294) (lf 1106053)) (node (lf 6641602578041397330052) (lf 1008911880586788928) (lf 1071975470918910008) (lf 6641602578041397330052)) (node (lf 4362575925) (lf 7527055302971760164908) (lf 4362575925) (lf 4362575925)) (node (lf 843843) (lf 137998776008726) (lf 843843) (lf 843843))) (node (node (lf 10268778631) (lf 3342691) (lf 1062968269382451222) (lf 10268778631)) (node (lf 3154485291) (lf 8264898033328603856920) (lf 1153055660595642472) (lf 3154485291)) (node (lf 1026930679425286276) (lf 7896026214343152943150) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608430249) (lf 891820483057057819) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12013707411) (lf 1008889885857701912) (lf 1108016358136594464) (lf 12013707411)) (node (lf 11216124826914795126824) (lf 963853890657894424) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15906480269) (lf 7379562420672666271798) (lf 15906480269) (lf 15906480269)) (node (lf 7852433461) (lf 8707538817509052563464) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330428900450345598996) (lf 963864889196724268) (lf 972886382303821862) (lf 10330428900450345598996)) (node (lf 9076653869361651925158) (lf 8265060166213724373022) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311374549144) (lf 1008918474234003532) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260681) (lf 9076870015751124008968) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3227973) (lf 1153051256509267982) (lf 872488965)) (node (lf 127004935774343) (lf 112163272949836) (lf 1044953873959944260) (lf 127004935774343)) (node (lf 532543) (lf 7527091331768779194412) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 108856349032475) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 80396297311661228071944203) (lf 3457393) (lf 1044925280483049504) (lf 80396297311661228071944203)) (node (lf 59926672416781) (lf 7527055291976643887128) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 918829986730311726) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194667) (lf 1130537660177088582) (lf 7584194667) (lf 7584194667))) (node (node (lf 810731505810817156) (lf 900827138461597726) (lf 1044925280483147812) (lf 810731505810817156)) (node (lf 31339638464533) (lf 7379472335485979164702) (lf 31339638464533) (lf 31339638464533)) (node (lf 15034056904) (lf 963870381587415094) (lf 15034056904) (lf 15034056904)) (node (lf 7986896983) (lf 972867688592605192) (lf 7986896983) (lf 7986896983))) (node (node (lf 972878684850651272) (lf 95663149309998) (lf 1153052357631524902) (lf 972878684850651272)) (node (lf 35737953542185) (lf 8264916056523206393896) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827027) (lf 1130494775062216712) (lf 1827027) (lf 1827027)) (node (lf 3195157) (lf 972867688861040652) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 1062968269248233492) (lf 11074183301)) (node (lf 57727649128487) (lf 123151745450051) (lf 1044953874094161990) (lf 57727649128487)) (node (lf 35737953509409) (lf 7896107278036934131756) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906676933) (lf 1130534359360454692) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758472331) (lf 3506557) (lf 127550328537120) (lf 13758472331)) (node (lf 26941189349415) (lf 7379517368183718068248) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638012101) (lf 7379517383576880857140) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 1130537662727225452) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834835) (lf 783718705078321192) (lf 1153030367264423972) (lf 100615582834835)) (node (lf 103915996881045) (lf 6715425577628246376478) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 7896125303430559924288) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 891787497708060680) (lf 2056435) (lf 2056435))) (node (node (lf 122056462221454) (lf 98966985932852) (lf 118760543928368) (lf 122056462221454)) (node (lf 101717107875993) (lf 7896026211044618059816) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810637) (lf 1130484879725854732) (lf 1810637) (lf 1810637)) (node (lf 3195173) (lf 1044953870201847820) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 972868789043773462) (lf 13355786375)) (node (lf 92919941079177) (lf 7379409281792660979736) (lf 1099005866923688040) (lf 92919941079177)) (node (lf 614467) (lf 963864885774172204) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 16846094384) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593105864873598982) (lf 783709901133471768) (lf 118760543928352) (lf 9961593105864873598982)) (node (lf 1071961176664260774) (lf 900803493995544600) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1053954476615417994) (lf 8265042163909842763828) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856913457) (lf 7305550239107557474312) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7895918115861830975622) (lf 783720904101576748) (lf 828753594659766310) (lf 7895918115861830975622)) (node (lf 65424633258007) (lf 819742001116659742) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 963880277192065096) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248813248) (lf 8707754990291166740488) (lf 17248813248) (lf 17248813248))) (node (node (lf 1400995) (lf 1008913531129298998) (lf 1099008059235991600) (lf 1400995)) (node (lf 516139) (lf 918826688598081576) (lf 516139) (lf 516139)) (node (lf 193520556818524) (lf 1130504671069667342) (lf 193520556818524) (lf 193520556818524)) (node (lf 3506477) (lf 882783596853854222) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 8707745986390446866446) (lf 1597573)) (node (lf 8412526040113556504708) (lf 105560633008192) (lf 8781713129760258621496) (lf 8412526040113556504708)) (node (lf 499765) (lf 783720900679024684) (lf 499765) (lf 499765)) (node (lf 1990885) (lf 138003206029334) (lf 1990885) (lf 1990885))) (node (node (lf 10268778629) (lf 3309929) (lf 8707908120375079010326) (lf 10268778629)) (node (lf 15772000427) (lf 6715389545532692463640) (lf 1153055660864077932) (lf 15772000427)) (node (lf 98531217785703672605851654) (lf 7527136368864564609070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1049465172316979368) (lf 1130531062973005892) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1220629) (lf 774708756708950046) (lf 747687701318516772) (lf 1220629)) (node (lf 3691421747) (lf 6715371534432717832222) (lf 3691421747) (lf 3691421747)) (node (lf 43435743043599) (lf 8265006136212335362102) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443654324) (lf 74770012176392) (lf 16443654324) (lf 16443654324))) (node (node (lf 119307280507029) (lf 1008913530458210348) (lf 1044953871946678310) (lf 119307280507029)) (node (lf 9076653868811560468630) (lf 86868935426078) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 1008923970718318670) (lf 761939) (lf 761939)) (node (lf 3490059) (lf 972855594232954892) (lf 3490059) (lf 3490059)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 8707538824106122330132) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 1008918473160097859) (lf 1108004268743245892) (lf 6715398561535624495238)) (node (lf 4228243487) (lf 8264961094718503436332) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 138004279394336) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3408249) (lf 91262686642208) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 8264925054926368129048) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1477237857281687560) (lf 918829989012013102) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7584194605) (lf 138004548747372) (lf 7584194605) (lf 7584194605))) (node (node (lf 30238650343447) (lf 86866653634590) (lf 140748494602276) (lf 30238650343447)) (node (lf 93089501971846011145191444) (lf 7895981169550786134046) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 100063075008566) (lf 14430134419) (lf 14430134419)) (node (lf 135805928128694) (lf 1153011673687425032) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 14832279693) (lf 95668451278894) (lf 1044936275599491120) (lf 14832279693)) (node (lf 3825639465) (lf 783718699374067752) (lf 3825639465) (lf 3825639465)) (node (lf 2056403) (lf 1130511267736879112) (lf 2056403) (lf 2056403)) (node (lf 3408153) (lf 891789696731316236) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 9003074038853966594068) (lf 1006706695)) (node (lf 31339370061861) (lf 1008923970718318659) (lf 140751985492038) (lf 31339370061861)) (node (lf 11806208975238511067168) (lf 918828887621337132) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15369543845) (lf 1130504672680280102) (lf 15369543845) (lf 15369543845))) (node (node (lf 1417357) (lf 3408255) (lf 17180262432) (lf 1417357)) (node (lf 25841409253391) (lf 7896026202248525037592) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 7896026217641687826484) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856700463) (lf 1130537662861443182) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118208171548823) (lf 864783498371137576) (lf 1098997067341004836) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 810734799580200990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 963875879145553984) (lf 65426780905495) (lf 65426780905495)) (node (lf 208914994659388) (lf 1071931485487235080) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 35736342749209) (lf 1008905279020490804) (lf 127557845188656) (lf 35736342749209)) (node (lf 106115288604825) (lf 7527136365566029725736) (lf 106115288604825) (lf 106115288604825)) (node (lf 794719) (lf 137998104920076) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 8781713105571002810380) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 118757322522646) (lf 11208417415)) (node (lf 128104447402121) (lf 7895918115857467949080) (lf 1099008065946943596) (lf 128104447402121)) (node (lf 1663171) (lf 7379508373079091216430) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 135247849455643) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222791) (lf 819744752580083736) (lf 127557845188640) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 918817892505059352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124504285601153092) (lf 7896125296833490157620) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1657386792662171696) (lf 9002650693891923230728) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7896026205551422750854) (lf 819749701120606252) (lf 1098969576328527910) (lf 7896026205551422750854)) (node (lf 93696104730989123407855638) (lf 864777995511398430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 109958679658568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 1062968268442927112) (lf 3195139) (lf 3195139))) (node (node (lf 29140078338053) (lf 900827140743299136) (lf 140753461166128) (lf 29140078338053)) (node (lf 1564861) (lf 963862685006020648) (lf 1564861) (lf 1564861)) (node (lf 193520556802080) (lf 1130531059349127182) (lf 193520556802080) (lf 193520556802080)) (node (lf 3178801) (lf 6125057700878335901710) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1153030365788028942) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 109956397858883) (lf 1153052358839484472) (lf 88859811120685952419553314)) (node (lf 1581245) (lf 7527082324569524437036) (lf 1581245) (lf 1581245)) (node (lf 1990887) (lf 1130537656955863062) (lf 1990887) (lf 1990887))) (node (node (lf 11342651529) (lf 3244397) (lf 1153052356557783062) (lf 11342651529)) (node (lf 1417261) (lf 774702704026288152) (lf 1153056760509939822) (lf 1417261)) (node (lf 1035945575462789314) (lf 8265006131814288850990) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449976939) (lf 1130538759554515012) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840614172431630340) (lf 810734798842003486) (lf 8707610890496253411364) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 756691604454309918) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879339946054) (lf 7896107283534492270646) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2023543) (lf 118756382867464) (lf 2023543) (lf 2023543))) (node (node (lf 101715094446217) (lf 819750800632234030) (lf 1108004266729979942) (lf 101715094446217)) (node (lf 31339772813337) (lf 963857189192777758) (lf 31339772813337) (lf 31339772813337)) (node (lf 778315) (lf 123152819290196) (lf 778315) (lf 778315)) (node (lf 3244301) (lf 76969035431948) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3375433) (lf 8707610881700160389140) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 112163273179212) (lf 1153049061109858372) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 864785691690139692) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 17181925408) (lf 7852564549) (lf 7852564549))) (node (node (lf 1206988890263601156) (lf 3539321) (lf 1044926379994693664) (lf 1206988890263601156)) (node (lf 130303739076749) (lf 7379508360984463310872) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 95665028448302) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900154029) (lf 17181925592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832446984211) (lf 963857187447791646) (lf 7305793448880598712356) (lf 47832446984211)) (node (lf 93091568025198314593222676) (lf 6715398556030482104350) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51132995510293) (lf 7527172407557188288576) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986913385) (lf 7305658325498614562824) (lf 7986913385) (lf 7986913385))) (node (node (lf 14765490316) (lf 864790088998453300) (lf 1107986671322202160) (lf 14765490316)) (node (lf 4362543129) (lf 6715425583125804515368) (lf 4362543129) (lf 4362543129)) (node (lf 6510321749) (lf 138003205914632) (lf 6510321749) (lf 6510321749)) (node (lf 3440927) (lf 8707691942095406694412) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3424597) (lf 1044917583901622294) (lf 1543626759)) (node (lf 57728185999397) (lf 123156241973344) (lf 9003074066341757288518) (lf 57728185999397)) (node (lf 106115624304824) (lf 94563637772332) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274567) (lf 1130531060959739942) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758472325) (lf 3539327) (lf 1098979471933243424) (lf 13758472325)) (node (lf 91276186993368266130636814) (lf 7527136356769936703512) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906121) (lf 7527136372163099492404) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040935654) (lf 140754334679156) (lf 16040935654) (lf 16040935654))) (node (node (lf 100615985488019) (lf 918826693899681832) (lf 8781695104366632828964) (lf 100615985488019)) (node (lf 1499191) (lf 810734801861902366) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 105560633147456) (lf 119311441748167) (lf 119311441748167)) (node (lf 210014640652350) (lf 8560117987306438590472) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1297071879269629976) (lf 900827140072210486) (lf 135254426697776) (lf 1297071879269629976)) (node (lf 833265998702641304) (lf 8265006128515753967656) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6376054815) (lf 1130531059214909452) (lf 6376054815) (lf 6376054815)) (node (lf 3260711) (lf 6124994650483552600078) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3440993) (lf 972878684648570902) (lf 1122313)) (node (lf 128105521160329) (lf 6420223625954293252120) (lf 1108019663248212084) (lf 128105521160329)) (node (lf 55531042086981) (lf 7896017207143898185774) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 1130512370469748792) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722761) (lf 900827138058944536) (lf 17181638688) (lf 9597722761)) (node (lf 35737416622121) (lf 83568521494552) (lf 35737416622121) (lf 35737416622121)) (node (lf 100344827939107644646129676) (lf 1008905279020580916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577896691) (lf 7305577260705321746440) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301653) (lf 900814494413422636) (lf 8560118003799113007142) (lf 31337759301653)) (node (lf 105015777091751) (lf 7527172388865490616350) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 963882476215320652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 140751984984072) (lf 3350935) (lf 3350935))) (node (node (lf 88255274378863047984037892) (lf 105558351306816) (lf 972885284000137272) (lf 88255274378863047984037892)) (node (lf 1564851) (lf 92366493614120) (lf 1564851) (lf 1564851)) (node (lf 15101305049) (lf 1130494775867523092) (lf 15101305049) (lf 15101305049)) (node (lf 3375413) (lf 8781388847497343172622) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155659) (lf 3359031) (lf 1153012773601722382) (lf 155659)) (node (lf 99517145063557) (lf 963875884313002048) (lf 1153030368606601272) (lf 99517145063557)) (node (lf 2056363) (lf 6715398563727063498796) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 1130534358286712852) (lf 843877) (lf 843877))) (node (node (lf 79791760605869319544422404) (lf 3162467) (lf 8707754997987748134934) (lf 79791760605869319544422404)) (node (lf 1044936279962468488) (lf 7527028270378879615000) (lf 1153051262549065832) (lf 1044936279962468488)) (node (lf 1026932878649893058) (lf 7527091332868290822190) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 62129453998121) (lf 1130537659237564472) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1204243) (lf 83568521404440) (lf 1099008059235991584) (lf 1204243)) (node (lf 62126769446957) (lf 1008889885857841176) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832738501) (lf 8265105214304626065460) (lf 14832738501) (lf 14832738501)) (node (lf 7852679253) (lf 6124994647185017716744) (lf 7852679253) (lf 7852679253))) (node (node (lf 31338296188949) (lf 94563235029036) (lf 8707745999584586399782) (lf 31338296188949)) (node (lf 105015642742935) (lf 918821190637289502) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866687688) (lf 112157702914124) (lf 123159866687688) (lf 123159866687688)) (node (lf 3178761) (lf 9076861008551869251592) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1153049057485979662) (lf 1597587)) (node (lf 96218610196615) (lf 109964249923656) (lf 8707755023276515573828) (lf 96218610196615)) (node (lf 4362592311) (lf 810742498443296812) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 16844718112) (lf 1925283) (lf 1925283))) (node (node (lf 1138699) (lf 3375473) (lf 828752495148040224) (lf 1138699)) (node (lf 33538393350181) (lf 6641611576436974796824) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646665) (lf 7896107279136445759534) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 1130531063107223622) (lf 16040943819) (lf 16040943819))) (node (node (lf 12147957909) (lf 878307491057238046) (lf 882795691481890852) (lf 12147957909)) (node (lf 1482805) (lf 6641602572536254922782) (lf 1482805) (lf 1482805)) (node (lf 1679561) (lf 8265060179407863906358) (lf 1679561) (lf 1679561)) (node (lf 974903) (lf 6789140484234552836104) (lf 974903) (lf 974903))) (node (node (lf 972861642219094152) (lf 900827139535339566) (lf 9003074048749571244070) (lf 972861642219094152)) (node (lf 31339772715033) (lf 7379472340983537303592) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810643) (lf 1130485978969063432) (lf 1810643) (lf 1810643)) (node (lf 3244303) (lf 1098955282677235724) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 8707754996888236507156) (lf 10000375941)) (node (lf 57727112241189) (lf 13087146062) (lf 9076870048736472842308) (lf 57727112241189)) (node (lf 1581121) (lf 7527172396562072010796) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 138003206144036) (lf 15638241477) (lf 15638241477))) (node (node (lf 11610988683) (lf 3416479) (lf 101158828245024) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 8264952076524132401176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125705) (lf 963865985285799982) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307833036972) (lf 140754334580840) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 84023517546404981246148614) (lf 86868935335966) (lf 8707755005684329529380) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 783713202218582046) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 900825486107148352) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716105818168) (lf 1153012773199069192) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 86441664369572614550798350) (lf 918833285130903604) (lf 1071964470836232240) (lf 86441664369572614550798350)) (node (lf 101717107974297) (lf 8264952085320225423400) (lf 101717107974297) (lf 101717107974297)) (node (lf 761933) (lf 1130537656016338952) (lf 761933) (lf 761933)) (node (lf 3244321) (lf 972886380558991372) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 9076536757075279380502) (lf 4765048839)) (node (lf 57728185999369) (lf 6641539518842936737816) (lf 1153055658313941062) (lf 57728185999369)) (node (lf 140750441906360) (lf 1008900880974118956) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986798631) (lf 138001057775664) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448981879698046982) (lf 878294296514854936) (lf 1062957271447273504) (lf 9961448981879698046982)) (node (lf 131404458746023) (lf 864774698855563288) (lf 131404458746023) (lf 131404458746023)) (node (lf 5302214667) (lf 7527172400960118521908) (lf 5302214667) (lf 5302214667)) (node (lf 131407344877742) (lf 6051171642093026263048) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782210711) (lf 1008913530189774888) (lf 1153051257985663012) (lf 118209782210711)) (node (lf 65424767508503) (lf 819741999237611550) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 8265060189303468556360) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105536) (lf 8781532959386884407304) (lf 2105536) (lf 2105536))) (node (node (lf 319523) (lf 963877534855512118) (lf 1108013059601662000) (lf 319523)) (node (lf 499755) (lf 7896107275837910876200) (lf 499755) (lf 499755)) (node (lf 15101321375) (lf 1130485979371716622) (lf 15101321375) (lf 15101321375)) (node (lf 3375405) (lf 738668406630514702) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 140747018207246) (lf 1138821)) (node (lf 8412526040113757855906) (lf 1008911876090257472) (lf 1098997068683182136) (lf 8412526040113757855906)) (node (lf 4362575917) (lf 783720898799976492) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 1130504671606538262) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11342520455) (lf 3178857) (lf 1071975468637208598) (lf 11342520455)) (node (lf 3154468875) (lf 756688307798474776) (lf 9076870070726705397868) (lf 3154468875)) (node (lf 1026932878448541828) (lf 8264961095818015064110) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474212521) (lf 1130512371275055172) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14161191059) (lf 1008913529116033048) (lf 140753461166112) (lf 14161191059)) (node (lf 11216124835161333678120) (lf 1008889886931681304) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 130305886822541) (lf 7527136373262611120182) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852433461) (lf 1153003977105915912) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330428900450345582600) (lf 963864884029186092) (lf 8707755006783841157158) (lf 10330428900450345582600)) (node (lf 9076653869361651925142) (lf 918821192918990878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905540248) (lf 117653516222542) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293449) (lf 1153052355618258952) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 9076870019049658892302) (lf 1409359877)) (node (lf 100617059360903) (lf 963882476215304259) (lf 1062968272469459012) (lf 100617059360903)) (node (lf 4228309039) (lf 819749695416352812) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 138001997414432) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3482023) (lf 1062939679260966944) (lf 9597722763)) (node (lf 59926403915789) (lf 783709903281045528) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 918829987132964910) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722712141) (lf 1130538759688732742) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1237015) (lf 918821190502735902) (lf 1062939679261065252) (lf 1237015)) (node (lf 64325255864357) (lf 7527046288075924013086) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 1008906378532208694) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 8707601867903835865096) (lf 7986667575) (lf 7986667575))) (node (node (lf 253979) (lf 963877534318641198) (lf 9076897053841562697766) (lf 253979)) (node (lf 35737953542169) (lf 774711502401011752) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 137997836484616) (lf 1827019) (lf 1827019)) (node (lf 3277077) (lf 9002749775282748817420) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 1071975468502990868) (lf 13221666949)) (node (lf 31338833174537) (lf 123158389325908) (lf 1062968272603676742) (lf 31338833174537)) (node (lf 11806208975238779568176) (lf 8265042159511796252716) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676901) (lf 1130538757407031332) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155205) (lf 3539325) (lf 129749620228128) (lf 1155205)) (node (lf 26941189316623) (lf 7527091320773662916632) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490495625) (lf 7527091336166825705524) (lf 13490495625) (lf 13490495625)) (node (lf 7584211047) (lf 1108015258624950299) (lf 7584211047) (lf 7584211047))) (node (node (lf 118207768879251) (lf 878297596123529256) (lf 1044953871812460580) (lf 118207768879251)) (node (lf 134702322458773) (lf 7084360459103108497438) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 8265060184905422045248) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056427) (lf 118756382998536) (lf 2056427) (lf 2056427))) (node (node (lf 122058542669974) (lf 107214463991860) (lf 1062958370958917680) (lf 122058542669974)) (node (lf 106115288703145) (lf 8264961092519480180776) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826911) (lf 1130485979237498892) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 1062968268711362572) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 8707610882799672016918) (lf 10134610055)) (node (lf 128104447402149) (lf 7526983234382605828120) (lf 1108013066178445416) (lf 128104447402149)) (node (lf 680003) (lf 1008900882047959084) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 138004279394352) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671480971) (lf 783715955561054232) (lf 1044943972181000224) (lf 10671480971)) (node (lf 1071952929991475342) (lf 8265042148516679974936) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679437) (lf 900818889037381684) (lf 1679437) (lf 1679437)) (node (lf 62129722695729) (lf 972855593964519432) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7896026205551489900690) (lf 783720897659125804) (lf 118758396264486) (lf 7896026205551489900690)) (node (lf 34638307581975) (lf 7379562407478526738462) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 1008916274136858696) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248813248) (lf 9002902895471056437256) (lf 17248813248) (lf 17248813248))) (node (node (lf 1466531) (lf 100066497790006) (lf 1108015258624950320) (lf 1466531)) (node (lf 516123) (lf 7896125290236420390952) (lf 516123) (lf 516123)) (node (lf 1585320401457348640) (lf 1130511268139532302) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3359023) (lf 118756785520654) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 8781532962685419290638) (lf 1138823)) (node (lf 1368103) (lf 107215269527616) (lf 9003074058645175894072) (lf 1368103)) (node (lf 499757) (lf 6715425585324827770924) (lf 499757) (lf 499757)) (node (lf 1876163) (lf 1130531059885998102) (lf 1876163) (lf 1876163))) (node (node (lf 11342520453) (lf 3342697) (lf 1153049058022850582) (lf 11342520453)) (node (lf 11745452171) (lf 7084324427007554584600) (lf 1153056760375722092) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 864786791201767470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 1130533261996294212) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46732801122323) (lf 774706001822973982) (lf 6789149506826970382372) (lf 46732801122323)) (node (lf 7717953587) (lf 7084306415907579953182) (lf 7717953587) (lf 7717953587)) (node (lf 61029271330887) (lf 864791191529979958) (lf 61029271330887) (lf 61029271330887)) (node (lf 134706416615604) (lf 828737101985218568) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 101715094462601) (lf 94568939651116) (lf 1062968270456193062) (lf 101715094462601)) (node (lf 1515577) (lf 1008893184392724510) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 117655261069390) (lf 761931) (lf 761931)) (node (lf 3522827) (lf 9002650696090946486284) (lf 3522827) (lf 3522827)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 118757188173844) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 1008918479804039244) (lf 140751985475652) (lf 8486322024707362447522)) (node (lf 516143) (lf 819749697698054188) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 130849265942555) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3424633) (lf 828753594659684384) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 783709905562746904) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490512069) (lf 95663149400110) (lf 13490512069) (lf 13490512069)) (node (lf 62129722466349) (lf 138004682965102) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47830836387863) (lf 89620801552414) (lf 8560118002699601379364) (lf 47830836387863)) (node (lf 93091568025198314593337380) (lf 8264916051025648255006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1089988771729391762) (lf 8265105215404137693238) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1112522164304265398) (lf 747672308155727880) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12617678988) (lf 107214061568046) (lf 1062950674377408560) (lf 12617678988)) (node (lf 3825639449) (lf 7895990182247599030312) (lf 3825639449) (lf 3825639449)) (node (lf 2056395) (lf 891787497707888648) (lf 2056395) (lf 2056395)) (node (lf 3424537) (lf 118756651433996) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3539279) (lf 9076861015148939018260) (lf 1543577607)) (node (lf 26940786647049) (lf 1008923977362178134) (lf 8707908146763358076998) (lf 26940786647049)) (node (lf 11806208974138999439392) (lf 7896125292435443646508) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1892455) (lf 1130511269750145062) (lf 1892455) (lf 1892455))) (node (node (lf 1679501) (lf 3441023) (lf 118759604289568) (lf 1679501)) (node (lf 61026049810471) (lf 8264961083723387158552) (lf 61026049810471) (lf 61026049810471)) (node (lf 15638143177) (lf 8264961099116549947444) (lf 15638143177) (lf 15638143177)) (node (lf 7449960527) (lf 1130538762373087342) (lf 7449960527) (lf 7449960527))) (node (node (lf 100615582834823) (lf 878307491728326696) (lf 1108004266595762212) (lf 100615582834823)) (node (lf 9002839869819446395028) (lf 810734799982854174) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672326) (lf 1008911876090347584) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 208914457788476) (lf 1098953083654111240) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 53328528793625) (lf 1008913530995081268) (lf 129756868476976) (lf 53328528793625)) (node (lf 7084382990303170461848) (lf 864783492666884136) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510338079) (lf 1130504670935449612) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 9076861010750892507148) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 1044917583901753366) (lf 13355901063)) (node (lf 101716168319113) (lf 8264852997332330070040) (lf 1108015265201700972) (lf 101716168319113)) (node (lf 1728707) (lf 7527082325669036064814) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 138005219033136) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745353871) (lf 864780748853870616) (lf 129756868476960) (lf 11745353871)) (node (lf 26941189365801) (lf 7896125281440327368728) (lf 26941189365801) (lf 26941189365801)) (node (lf 12249052438445024641036) (lf 8265060178308352278580) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657386792662138928) (lf 1152999579059339272) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1253401) (lf 864785697394393132) (lf 1107976775717486630) (lf 1253401)) (node (lf 93696104703966975552176150) (lf 7896071241543333707806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571222) (lf 8265105225299742343240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3219847) (lf 1071975467697684488) (lf 3219847) (lf 3219847))) (node (node (lf 55528894341157) (lf 918839888039215168) (lf 1108019656671526960) (lf 55528894341157)) (node (lf 1548467) (lf 1008898681950814248) (lf 1548467) (lf 1548467)) (node (lf 15101321433) (lf 1130534357884059662) (lf 15101321433) (lf 15101321433)) (node (lf 3211569) (lf 7231862345302922264590) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 1044953870336065550) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 109964249645128) (lf 9076897063737167347768) (lf 88859811084653856798556166)) (node (lf 12685058221) (lf 810742496161595436) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 1130538756467507222) (lf 1892547) (lf 1892547))) (node (node (lf 13490135177) (lf 3309933) (lf 1153055655092715542) (lf 13490135177)) (node (lf 26941055131685) (lf 774702704428941336) (lf 1153056760912593012) (lf 26941055131685)) (node (lf 963880284776317062) (lf 864786793483468846) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13355938164705535279146) (lf 140750642249755) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10268876947) (lf 878300893987373086) (lf 8781397866791225835556) (lf 10268876947)) (node (lf 16308936883) (lf 7895963155152276619294) (lf 16308936883) (lf 16308936883)) (node (lf 12322848423038629232654) (lf 8265042165009354391606) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986896983) (lf 1044909887320227848) (lf 7986896983) (lf 7986896983))) (node (node (lf 119307280490633) (lf 878301994572759086) (lf 140751985229862) (lf 119307280490633)) (node (lf 3825655861) (lf 1008893185466564638) (lf 3825655861) (lf 3825655861)) (node (lf 778267) (lf 1008923971792142422) (lf 778267) (lf 778267)) (node (lf 3260685) (lf 882782497342226444) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630814725) (lf 3408201) (lf 118757188304916) (lf 4630814725)) (node (lf 1384489) (lf 5637783619) (lf 8781713136357328388164) (lf 1384489)) (node (lf 12953575583) (lf 864785692092792876) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 1130494776941264932) (lf 7852564517) (lf 7852564517))) (node (node (lf 1207006482449645572) (lf 3187075) (lf 1062940778772611104) (lf 1207006482449645572)) (node (lf 846771849111306380) (lf 7527082313574408159256) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14564270279) (lf 963865983540953134) (lf 14564270279) (lf 14564270279)) (node (lf 130307497500845) (lf 1130533264412213352) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836371463) (lf 963877533244899358) (lf 972885282657959972) (lf 47830836371463)) (node (lf 101716973740197) (lf 7084333437505344225310) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 900825483825446976) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913337) (lf 972868788104249352) (lf 7986913337) (lf 7986913337))) (node (node (lf 120958896734348) (lf 878307492533633076) (lf 140749836845104) (lf 120958896734348)) (node (lf 3825541145) (lf 7084360464600666636328) (lf 3825541145) (lf 3825541145)) (node (lf 6510321741) (lf 1130531058946473992) (lf 6510321741) (lf 6510321741)) (node (lf 3473695) (lf 1153022669072302092) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3473749) (lf 1062931982679539734) (lf 2617368583)) (node (lf 57727112224777) (lf 123158389456992) (lf 9076861042636729712710) (lf 57727112224777)) (node (lf 1153027620231151800) (lf 963864884029276204) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 1130534359494672422) (lf 7047274535) (lf 7047274535))) (node (node (lf 13758734477) (lf 734173610880778264) (lf 140749836845088) (lf 13758734477)) (node (lf 91277957943850287122169894) (lf 864774696573861912) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560262138234951729288) (lf 864790089736650804) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131407344877742) (lf 140754334695542) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532435) (lf 92369916117032) (lf 1153049058962374692) (lf 118208171532435)) (node (lf 31339772796967) (lf 7084369466302363254814) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 8265105220901695832128) (lf 119311441748119) (lf 119311441748119)) (node (lf 210014640521278) (lf 1153022668803866632) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1297089471455674392) (lf 918834384642531382) (lf 17181638704) (lf 1297089471455674392)) (node (lf 864792845495894168) (lf 864783494948585512) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778319) (lf 1130534357749841932) (lf 778319) (lf 778319)) (node (lf 3309863) (lf 7231799294908138962958) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 9076626829067826954262) (lf 40134926082057)) (node (lf 828755251310133384) (lf 6641584554839210524696) (lf 140753864687732) (lf 828755251310133384)) (node (lf 46734412128261) (lf 8264952088618760306734) (lf 46734412128261) (lf 46734412128261)) (node (lf 9076870068535266164902) (lf 138003206307896) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171597) (lf 918823944382414872) (lf 1062977062656868384) (lf 1171597)) (node (lf 62125695688745) (lf 963853888912998424) (lf 62125695688745) (lf 62125695688745)) (node (lf 12249124504285601103884) (lf 98963563331636) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577880275) (lf 972858892499451912) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143619768329) (lf 918828892922937388) (lf 8707691956389057855526) (lf 18143619768329)) (node (lf 101717107859607) (lf 900806792127774750) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 1008918473160114252) (lf 123709622509769) (lf 123709622509769)) (node (lf 3449251) (lf 8707908112678497615880) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414891845003001860) (lf 107215269249088) (lf 8707746009480191049784) (lf 88255274414891845003001860)) (node (lf 1564843) (lf 8265105207707556298792) (lf 1564843) (lf 1564843)) (node (lf 141302345474265) (lf 1130511268542185492) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391797) (lf 7231871352502177021966) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286731) (lf 3424567) (lf 828740400520232974) (lf 286731)) (node (lf 125906229469349) (lf 963875879145463872) (lf 1044953873154637880) (lf 125906229469349)) (node (lf 1126004373065187498) (lf 7084333445201925619756) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 942181) (lf 140754333892628) (lf 942181) (lf 942181))) (node (node (lf 9740205152083657170950) (lf 3195235) (lf 1153030366324899862) (lf 9740205152083657170950)) (node (lf 1044936279962452104) (lf 756688305516773400) (lf 9076870068527682142312) (lf 1044936279962452104)) (node (lf 918844288368394372) (lf 819750794927980590) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047028777) (lf 1130538758749208632) (lf 7047028777) (lf 7047028777))) (node (node (lf 1543675923) (lf 963853888912908312) (lf 1108015258624950304) (lf 1543675923)) (node (lf 62126769446953) (lf 83570400591896) (lf 62126769446953) (lf 62126769446953)) (node (lf 15906480325) (lf 963869283820683316) (lf 15906480325) (lf 15906480325)) (node (lf 958549) (lf 7305586267904576503816) (lf 958549) (lf 958549))) (node (node (lf 31337759285257) (lf 94563637682220) (lf 8781532975879558823974) (lf 31337759285257)) (node (lf 135801968320663) (lf 918821191039942686) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905540248) (lf 8265105227498765598796) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211529) (lf 1153051256106614792) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 8781713106670514438158) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 112155421147203) (lf 8781541999571487998020) (lf 100616656707719)) (node (lf 4362592303) (lf 7084369473998944649260) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 107756703186971) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 3408241) (lf 882795691481792544) (lf 1006739467)) (node (lf 26941055082509) (lf 6715398552731947221016) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 8265042160611307880494) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 1130533262130511942) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190661) (lf 900809546275553310) (lf 891802890870849572) (lf 99516071190661)) (node (lf 31339638579237) (lf 6715389548831227346974) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843405) (lf 918834387058524214) (lf 1843405) (lf 1843405)) (node (lf 7986798679) (lf 7231862342004387381256) (lf 7986798679) (lf 7986798679))) (node (node (lf 972878684850667668) (lf 918829986596020270) (lf 9076861025044543668262) (lf 972878684850667668)) (node (lf 3825655849) (lf 7527046293573482151976) (lf 3825655849) (lf 3825655849)) (node (lf 1810635) (lf 137997836353544) (lf 1810635) (lf 1810635)) (node (lf 3260687) (lf 6789140486433576091660) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074117765) (lf 3440973) (lf 1153030366190682132) (lf 11074117765)) (node (lf 31339370061863) (lf 117653516222531) (lf 1153052359644790852) (lf 31339370061863)) (node (lf 35738356228145) (lf 900814488709169196) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638241445) (lf 1130531060825522212) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758472331) (lf 3441021) (lf 107756703318048) (lf 13758472331)) (node (lf 1062952877763625100) (lf 810731503327019032) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147913) (lf 1008901981559586862) (lf 128106595147913) (lf 128106595147913)) (node (lf 1067481769849749676) (lf 1071986461069115419) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84023517546408279848181766) (lf 774711505823563816) (lf 8781541981979301953572) (lf 84023517546408279848181766)) (node (lf 134702591025317) (lf 8264925058224903012382) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726246480931749908) (lf 918839882334961728) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716105719864) (lf 828737101985349640) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 86441664369572064459407374) (lf 98961281540148) (lf 1098986069003108400) (lf 86441664369572064459407374)) (node (lf 106115288719529) (lf 7084369471799921393704) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101305037) (lf 1130538755527983112) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 8707754992490189996044) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10134560903) (lf 3473751) (lf 7231871356900223533078) (lf 10134560903)) (node (lf 89464347826477860678582280) (lf 6715326495137909162008) (lf 1062977069904658536) (lf 89464347826477860678582280)) (node (lf 565315) (lf 94565516869676) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 138001863180336) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961593105863866925062) (lf 774708756306296856) (lf 1071964470836232224) (lf 9961593105863866925062)) (node (lf 131403384938639) (lf 7527172385566955733016) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 900818886755680308) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946281) (lf 6124958618387998687240) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782145159) (lf 92369916395560) (lf 1153052357497307172) (lf 118209782145159)) (node (lf 30239992635415) (lf 7896026205547059920926) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 918844282663174216) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248813248) (lf 1153029265873731592) (lf 17248813248) (lf 17248813248))) (node (node (lf 1351843) (lf 1008906383028650038) (lf 140753058463792) (lf 1351843)) (node (lf 499739) (lf 8265042157312772997160) (lf 499739) (lf 499739)) (node (lf 14967038111) (lf 137998239006734) (lf 14967038111) (lf 14967038111)) (node (lf 3391789) (lf 747675606019473422) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1153022669206519822) (lf 1204357)) (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 1108004267937939512) (lf 8412490009117514285188)) (node (lf 532541) (lf 7895990184446622285868) (lf 532541) (lf 532541)) (node (lf 1892581) (lf 1130511268676403222) (lf 1892581) (lf 1892581))) (node (node (lf 13490004103) (lf 3211625) (lf 1098997066401480726) (lf 13490004103)) (node (lf 11745468587) (lf 6420241640352802766872) (lf 1153052362329145452) (lf 11745468587)) (node (lf 1630279) (lf 819750797209681966) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 118760409694235) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161207443) (lf 107212585173016) (lf 140753863868448) (lf 14161207443)) (node (lf 11216124835161333661736) (lf 6346436652957855711262) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8707854107422429315212) (lf 864791189248278582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443654372) (lf 738665108095631368) (lf 16443654372) (lf 16443654372))) (node (node (lf 84122774184073) (lf 1008900885470511148) (lf 8781541983078813581350) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 86867056377886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866572952) (lf 123151745450062) (lf 123159866572952) (lf 123159866572952)) (node (lf 3326217) (lf 9076897037348888281096) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 1153052356020912142) (lf 2483101701)) (node (lf 127005875364007) (lf 963882483530252364) (lf 1071975471724216388) (lf 127005875364007)) (node (lf 4228309023) (lf 819749695819005996) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 14495776795) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3252619) (lf 1098968476816801824) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 783709903683698712) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1477237857281687620) (lf 7896125293534955274286) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7315742765) (lf 140754334302278) (lf 7315742765) (lf 7315742765))) (node (node (lf 17044108140563) (lf 918823944785068062) (lf 1098968476816900132) (lf 17044108140563)) (node (lf 64325255864341) (lf 774706002561171486) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 100063074959414) (lf 5839167571) (lf 5839167571)) (node (lf 135805928259798) (lf 8781388844198808289288) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 221195) (lf 1008901980485607470) (lf 1153055656166457382) (lf 221195)) (node (lf 4362543157) (lf 6715398561528040243240) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 1130504670667014152) (lf 2056415) (lf 2056415)) (node (lf 3162391) (lf 9002758782482003574796) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 1108004265522020372) (lf 13221798021)) (node (lf 57728185999399) (lf 7516880963) (lf 1071975471858434118) (lf 57728185999399)) (node (lf 11806208975238779568160) (lf 900814490990870572) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 140754334023716) (lf 16443547845) (lf 16443547845))) (node (node (lf 11610988677) (lf 3359103) (lf 130849266073632) (lf 11610988677)) (node (lf 61026184060967) (lf 819738700300075032) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906181) (lf 819754093462863924) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584211023) (lf 1130538762238869612) (lf 7584211023) (lf 7584211023))) (node (node (lf 87421443301511) (lf 810740302842593320) (lf 1062968270321975332) (lf 87421443301511)) (node (lf 6936804533563976614036) (lf 7379508364282998194206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 47834326425623) (lf 918839884616663104) (lf 47834326425623) (lf 47834326425623)) (node (lf 208914994790492) (lf 1044909887320358920) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 122058542669966) (lf 963869282075697204) (lf 1071965570347876400) (lf 122058542669966)) (node (lf 106115288703129) (lf 819747498674798632) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338135) (lf 137998104789004) (lf 6510338135) (lf 6510338135)) (node (lf 3260709) (lf 8707908114877520871436) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 9076545764274534137878) (lf 11208351879)) (node (lf 101716168335497) (lf 711652309242986520) (lf 140753059381352) (lf 101716168335497)) (node (lf 1614019) (lf 6715425586424339398702) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 138004547862576) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222795) (lf 783709902542848024) (lf 1062958370958917664) (lf 11745222795)) (node (lf 1071961176664260750) (lf 900803495874592792) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551710789) (lf 918833285265195060) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657386792662171752) (lf 8559928836122088685576) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7896026202252887867526) (lf 810742501865848876) (lf 1044926379994775590) (lf 7896026202252887867526)) (node (lf 65424633159703) (lf 7527136360068471586846) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 109958679609416) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 1153030365385375752) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 900825483422728227) (lf 140753326932016) (lf 1351717)) (node (lf 417835) (lf 8265060171711282511912) (lf 417835) (lf 417835)) (node (lf 1585320401457348640) (lf 1130512367651176462) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3408175) (lf 1062927584633028622) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 972886380693209102) (lf 1204359)) (node (lf 30239724216359) (lf 918844280247222339) (lf 9076861034940148318264) (lf 30239724216359)) (node (lf 12953559221) (lf 7084360466799689891884) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 1130533258909286422) (lf 1876131) (lf 1876131))) (node (node (lf 92919001325701) (lf 3391851) (lf 9003074039953478221846) (lf 92919001325701)) (node (lf 15772016811) (lf 7379472332187444281368) (lf 9076897093423981297774) (lf 15772016811)) (node (lf 98531217821735768159698950) (lf 864786791604420654) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108541313192) (lf 1130534361507938372) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 46732801155093) (lf 783715955963707422) (lf 972868789983297572) (lf 46732801155093)) (node (lf 92487031301390908245950482) (lf 7379454321087469649950) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 52232104501263) (lf 7527172402059630149686) (lf 52232104501263) (lf 52232104501263)) (node (lf 134706416615604) (lf 882780298318970888) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119307280507017) (lf 107213927350316) (lf 1071975469710950438) (lf 119307280507017)) (node (lf 35737953558581) (lf 86868935475230) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 123152819290190) (lf 761883) (lf 761883)) (node (lf 3178765) (lf 972859992279531532) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 972867689397911572) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 112161125695564) (lf 8707908145663846449220) (lf 8486285992611741450374)) (node (lf 516127) (lf 7379562415175108132908) (lf 516127) (lf 516127)) (node (lf 7315693637) (lf 138004682096672) (lf 7315693637) (lf 7315693637))) (node (node (lf 909820592747806859) (lf 3449251) (lf 882796790993436704) (lf 909820592747806859)) (node (lf 130303739125925) (lf 6715425574329711493144) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125765) (lf 963865983540903982) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315497005) (lf 138005085618292) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832447000599) (lf 86867056287774) (lf 8707691955289546227748) (lf 47832447000599)) (node (lf 93091568025198314593337364) (lf 774706004842872862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158341) (lf 963870383332311094) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805122822326) (lf 6789149491433807593480) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14765162636) (lf 819754099167117364) (lf 1071957873766367280) (lf 14765162636)) (node (lf 35737953443865) (lf 8264925063722461151272) (lf 35737953443865) (lf 35737953443865)) (node (lf 1126021967398977738) (lf 1130512367248523272) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3490073) (lf 1098955282677366796) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 1153055654958497812) (lf 2617319431)) (node (lf 57727649128485) (lf 117660831318102) (lf 1153049061244076102) (lf 57727649128485)) (node (lf 141300197744825) (lf 8265060173910305767468) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449944167) (lf 1130512369261789222) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758734477) (lf 3473791) (lf 1044936275599491104) (lf 13758734477)) (node (lf 34637770711055) (lf 819738702581776408) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564270217) (lf 819754095744565300) (lf 14564270217) (lf 14564270217)) (node (lf 7449731119) (lf 140754334629998) (lf 7449731119) (lf 7449731119))) (node (node (lf 118207768879239) (lf 900812295390167080) (lf 140751985213476) (lf 118207768879239)) (node (lf 9002857884217955877012) (lf 7896017198347805163550) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12617996332616565440534) (lf 105560633098304) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1711431637323710524) (lf 140746615554056) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 53330676293663) (lf 864791194952532022) (lf 130856380121136) (lf 53330676293663)) (node (lf 864792845495992488) (lf 864783493069537320) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6376054863) (lf 1130512367516958732) (lf 6376054863) (lf 6376054863)) (node (lf 3211559) (lf 1153051256375050252) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 1107967979624464406) (lf 13356032135)) (node (lf 128105521160357) (lf 711652311524687896) (lf 140753327816812) (lf 128105521160357)) (node (lf 46734412161093) (lf 810743595673223214) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 17181925424) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911367) (lf 864774695835664408) (lf 130856380121120) (lf 96217938911367)) (node (lf 35737416622125) (lf 8265060162915189489688) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124496039062568972) (lf 918833287546896436) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657386792527921200) (lf 6051198663690790535176) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 18143619768341) (lf 864785690951942188) (lf 140748628820006) (lf 18143619768341)) (node (lf 93696104730989123407757334) (lf 8265006123018195828766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076770979996205891734) (lf 963880278936961096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227907) (lf 1098997065461956616) (lf 3227907) (lf 3227907))) (node (node (lf 88253503491431971867082756) (lf 918839882200670272) (lf 140753863868464) (lf 88253503491431971867082756)) (node (lf 1548459) (lf 92366493564968) (lf 1548459) (lf 1548459)) (node (lf 141302345490649) (lf 1130538755930636302) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244337) (lf 972867688995258382) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335435) (lf 3473729) (lf 1062968268845580302) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 963880284506996808) (lf 1153055657374416952) (lf 88859811120682653817520134)) (node (lf 1548469) (lf 810742496564248620) (lf 1548469) (lf 1548469)) (node (lf 1892515) (lf 140754333909014) (lf 1892515) (lf 1892515))) (node (node (lf 13490266249) (lf 3162479) (lf 1153056754604359702) (lf 13490266249)) (node (lf 59926672416811) (lf 7895981166252251250712) (lf 59926672416811) (lf 59926672416811)) (node (lf 1035937878814244998) (lf 7527172397661583638574) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960235) (lf 140754334285892) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190675) (lf 819744752982736926) (lf 9002758795676143108132) (lf 99516071190675)) (node (lf 12282388627) (lf 8264898036627138740254) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879339945998) (lf 900819988549009462) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896951) (lf 140746615422984) (lf 7986896951) (lf 7986896951))) (node (node (lf 119309428007061) (lf 864786796906020910) (lf 8707908129171172032550) (lf 119309428007061)) (node (lf 35737953558569) (lf 6420241649148895789096) (lf 35737953558569) (lf 35737953558569)) (node (lf 680011) (lf 1130480481410842632) (lf 680011) (lf 680011)) (node (lf 3293453) (lf 891789696731185164) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3424585) (lf 1062930883168043028) (lf 10000343173)) (node (lf 26940786663461) (lf 117660831105102) (lf 9003074065242245660740) (lf 26940786663461)) (node (lf 12819292335) (lf 7896071249239915102252) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 137999715532836) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797121270128132100) (lf 3219847) (lf 1071947978161569824) (lf 9887797121270128132100)) (node (lf 1062952877763674276) (lf 810731501045317656) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638012103) (lf 1008901980485746734) (lf 15638012103) (lf 15638012103)) (node (lf 130307833233612) (lf 1130534363923857512) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 47832447049751) (lf 1008895937332641822) (lf 8707745998485074772004) (lf 47832447049751)) (node (lf 99517816152213) (lf 7379481342685233922078) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509879364) (lf 900825484228100160) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986815033) (lf 8560036922513145774088) (lf 7986815033) (lf 7986815033))) (node (node (lf 1302559) (lf 900818886352986164) (lf 891820483057057840) (lf 1302559)) (node (lf 94298575369917379513745432) (lf 7379508369780556333096) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 794717) (lf 1130533257969762312) (lf 794717) (lf 794717)) (node (lf 3490079) (lf 972885281047347212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3490133) (lf 738672805482364950) (lf 4764852231)) (node (lf 31339370061833) (lf 6198817661073102192664) (lf 1153051260267364422) (lf 31339370061833)) (node (lf 1153027620231151800) (lf 1008900880974069804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 1130537658029604902) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 711652308504789016) (lf 891820483057057824) (lf 1171471)) (node (lf 91277957880799342247591950) (lf 864774696976515096) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5302231115) (lf 864790090139303988) (lf 5302231115) (lf 5302231115)) (node (lf 131407344877742) (lf 972854494452875272) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782145171) (lf 92369916166184) (lf 8781713118765142343716) (lf 118209782145171)) (node (lf 31339772796951) (lf 7379517371482252951582) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610110881991) (lf 963875880890449984) (lf 122610110881991) (lf 122610110881991)) (node (lf 210014103650366) (lf 7305793433487435923464) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10625756967207516225560) (lf 100066497560630) (lf 1062977062656868400) (lf 10625756967207516225560)) (node (lf 864792845361676440) (lf 7527172394363048755240) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6375989279) (lf 1130537656284774412) (lf 6375989279) (lf 6375989279)) (node (lf 3326247) (lf 972859992413749262) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740061028098481635332) (lf 3490145) (lf 972885281718435862) (lf 9740061028098481635332)) (node (lf 1044936279962468516) (lf 6715371531134182948888) (lf 140753998905462) (lf 1044936279962468516)) (node (lf 97926681079912863791333380) (lf 810743597954924590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1130531062167699512) (lf 1908841) (lf 1908841))) (node (node (lf 1171593) (lf 918817891968114712) (lf 1071984262045827104) (lf 1171593)) (node (lf 62126769446959) (lf 1008889885857792024) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758980293) (lf 963869282075836468) (lf 13758980293) (lf 13758980293)) (node (lf 16577880243) (lf 8707529810309797806088) (lf 16577880243) (lf 16577880243))) (node (node (lf 31338296188951) (lf 918828887084392492) (lf 9076626837863919976486) (lf 31338296188951)) (node (lf 135802102669479) (lf 900806792530427934) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509721) (lf 112157702864972) (lf 123709622509721) (lf 123709622509721)) (node (lf 3482023) (lf 1153049057083326472) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414894044026257412) (lf 105564055699520) (lf 1153029269094957112) (lf 88255274414894044026257412)) (node (lf 2056383) (lf 963862686750916648) (lf 2056383) (lf 2056383)) (node (lf 17248821469) (lf 1130512368053829652) (lf 17248821469) (lf 17248821469)) (node (lf 3424565) (lf 972868788506902542) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p37322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x394a18c7d90f4b22bc3d2542f8aca1282a16c00f001605a2a15c1e5049a08749ea80848fb71974030821e893711c424d47b183ca041c0bd8361043e05160a287db11421ec21acc071093d0d561ac83f506a94ce603b9338a853054c2f38574a1af158c24d417189961914347416d82e2005c0b650aba85250ac855825921ad50ae12e8265214950a678e8f1504b63c3aa13c1e7008e082aa12c4290baa165238cc3b107320eac5644713877a0ee455c46c98e32184c38946c58d92184436254238562508646487e9915a1fa2a0fc653042550760888026a8371a7c36e54198c9e1c42a0bc3f3282b17940e7423b8882110c11d5413887e0e22a08c10902d5503630786110db9213e42288c5109d225640b88948fcf50343f341fb83c600d415681faa81f04240954737821202b401347338e66186c39b540d918a234aa05c1e90cf208eaa04c6d32711501e1fe82bea80b108415f540391b620561f88825102950061b988d5100f22dc40353ff88de193c24653fd8c1e1b729fdc46f0ca612329fcc7310e5e0e1c2b953f7870215ca9fac1eb0522009a9e3c059278d4fce33486daa7e30d8c10f53ef8876116a9f6c2c90dbd4fae00c862aa7d3199c9f3c46909254f962378489001a13aa907d27b0e82483a9f1c6730db54f86234806509294f7e02b80651ed94f7639e9206a7b707a433a862aa7b307940be836f00fe4f5e10f93d58dc61e129e9c10f0aba14d29e8c26f0cea01a411b53cf81061f2e3e593cd917e1e1a3fbc8af0fed4f2e344821d0dc622329e4c8bd0fe54f1e234849301064f1641888bd0f09233e46788d110ad4f0e39d8e74a7830a3c17453bf8e0e2f029dec53f2777231c42dc8b710b54ee623784d1276f010c24546fd8c561d2c37e85b6a76b133c34753b38cd21a429d8c3a90776342a0ffc1e3265607fa9d7c42708994eb646388b58e8a1df63be88b4a757103c3a853a98b7e1d3a9d3c46708fd4e963e490cb917a20c285dd0cb274a42ec11f90aaa74b095c12590a0a197428c865824521654e8e1b18bc8a74335145c181d315dd4e7e0f181faa73b0ba436f539b88261d429ccc6690d1d4e5e3cd87cca72b137c2de84f4a5a311049685393835a10bc09981c2a72306b421980e303894dbe213936ea71f1c8c3ac538d882a1adc3aa45958bde114427ec87f1102208227bc4f70b2a13f29c5c5bb0bd54e262e286b125694e1e2ac9385a6621eea232c1e7008219441a382750421118e23283f308c51dd602684868ee700243ba87728d4b1a9427544a380ea128a9c1c5ef0ebe4e0695688768f6b22dc3da44a388e215bc33b84a2a6ff1914242537d8c8e09b4349537b83d20df41388238a6f318d40fd535f88e24d7a9bbc56309414dd63218690a6e70c84203519b8e7e466a9b8c31907154dbe2078450a6db0134095536b821205ba405c8a110151276238849c8f5722fc3d5489f917a227a6facdf50b6d4da6329804f091120b643a882ca6cf22fc3e55365872e29f224ec565097a12729b1c4bf26c319b49aa535f8aca12f4250410b8216101a9aec04b069a04aa3e9c5630e691dee3bd87d2a6b711c424e535588e2127a9a5c47126a91ee69a587b8a6b31b2c17752c38a3a1ef63bf87bc90a74b0c42953578d3e1b6a9aac67b093d4d4e33c8238a6a307a411d534f821205a29a6c5c9253d4d2e4688876a69318843885347851e0bba9a2c47109454d0e99a85eea68311c433d84a2a67f07a433d823aa67b106c230479b915e1e6a426c8d110991eb645087ac913722bc44d48038df61c3a3c0c78110054cee45f8828a67319ec11c486191a221823bfc77f10a54cde46287e6a66b230c43c533390c223444604869910221a2998c77d10c94cbe2e5932d883606ea995c82d10ea1f4206ec5cb01b94ca641488bf111d4c9e38484130ea54c9620d845aa6471acc8ea53218d3e1b0298fd30f0de54c763ff88b7118d4c6e14782eaa63319ac34746998c1e1cc234bc6970c1e1a6298bc61b0c421b6a98ac60f0c221b6a989c5dd25714c463388730a61f233c46888a491571dfc455530d8eba4c2e95688c0a61317743678758a60f106422d530587a6116a981c3cf25514c061c9840105e54bfe0f581ed080d4bf61d785dd08561b3c97cd2f9089d4bee14782c2a5f34a843af52a58d9e4a9297bc6830de91e0e3c1880506e54bd696f844ea5e74b7c22652f18402107415e47fd918a1ff2977c47308ea16da976c313066d4bae2978542a5d314bc2ac52e7881e10a418286b325c14b9635982b0a5c70c64147841d080d4b861d78709089a1d4496fc8c310354b765358b4f25b7107c96cc12503714b5e0dd81b7083e04aa96ac31306e54b4e1e581a8a5a305440e652cf8c861a3a966c64f09154b2e3e486e3917a1f52370c6e10c321b8a964c8db258f1134411c78110454b1636887250eb5221636785dd0e4a1d623b8c771110a1832961c8ad11ad4b063af92bf85c2235c3f8c8ad0fe14af636892bb8bc21d7a95cc6cf0ebd1fb646887eca56f042401352b58de61d5445388c3918a230a959c819256323443dc52af91b21efe44087bea55b234446752ab879a4aa620b845aa54f107415f52a5885617743af92a388a24a8646788d11031037606e929f884206ea22ac5d10bdd114e22a83e108a517ce17f86d30de917c62f985910be1) (ReplayFast.packedGroup 6 0x196c9f3546980ba0b3432e821ca8cf18cc344544fa892514a88cd11927d151363258488a87b10fc1c5543388764c92a18c26122991e8e07380bd0f321e8aa15c0c3004d509698a9398a7f74c5c41441e18cd24d5a019c0a7006602f40f087c70f394fe65748d3d03b20eb46b68ce727bb172420f81baa7b317240db53d781ce50c410e511990721f7c10e424f849e44ac1239118849f093c1309112a76b19d411b538f8cf61282070c0e10ee54e0e33c93f8a6f301549ec52e58492522a8cdc05d2865234602b942a918b09349eb48bf83ae509229dc65d0a7522f63179382916f197ca2648af809e4fea456d19b22f1228620a92e4913311bca60489780a6529a445c6e928d1222602b944e91030194a33487f88d250f243ac065290121ce39d93dc90e3078c9bc486f8bb24e3a412c645276907160d681c483f3078c0fc41f783c607da0fec1e303f9120e2338482838f06b40e341c3835a070a110c1e5044108660f28218892b11a424a421d83ca087210dc1e50435125e234849681572094055480f9102203a3c8c8810f21217e440887e9097220442f48179102212a3dbc8810f6d1ea640b87a88f1f205c3c7477990ea1de241bc875106d1e7e43a879e8d3b22b434e4777915a1dda424c8ad1091210645688408fc722b43f1483f916e20fa3ffc8b70ffd21b6462886c8ff323143fc4793918a1e4a422c8c5108920464688810900b234440247c791421f1a3e2c8af0f890c5e45f83168f3322fc3cc476f917a1dba34ec8990d3921b644b869c8c1b222c306486b911218322d0c86f0b41204e43885a0902321ac2d0480f90e616823fcc86d0b410fc640883f08f2b204c1f84793901e0fc218bc7f9062d02ae3ca80aa8f231e4c05547778f2202aa004c77700111dbe3b780088ef31de400454c58ce6126aa44c05f2911514e032945286b311c41ac541f83ce507a9e8c1e927a107ee31c81faa7a711d49e953e980ca4fa2352c4730d494e462ef93908eeb11bc3ba54c388764c1a24ec07509394dfe237937ea6bf01d49af537d8cde4df214cc1eb053108de0f48236846b07a411a44eb88e613aa109c1e7042508460f38210841b079c106420f83ce083a119c1e90465121e2378486891b11bc24644a188e21282191c1ed064514d623a85348417079c105448988de1222242c46f09094d4e0399352a92b19dca4a537b80e64dea99fc077267d4da62379368a983142424454bf88020ff41c554bd85ce1b82a5dc149004d0b1e076802685830b041fb82c68a77092c29d54b9898a52de03594b58ce64d52a59c06b26950e4626284710ac60e42a58c69f0d7d51963259464a5c710fc971549d853602eaa35c3250255517e034826f28bd4f2e0e08a5e8fbf205c3ef538384c25272432c24f28d520a6338872e8a77079416786eb2795124e02184d1287112062e9938288ff00ec23487d70fbe22fc40b8829107211fc2408495092614ec29c85d709be16844328558a6a707a41c39352847707a411d81c8a95f0d942a98d1aa95b07a41bf86790469517e0f4945ea1af19dc86b54ab90f221664628858a68301d49a054a988ce120210fc1e5043d51ae0f2865d28d551360f2948905b2513299cc1e926714ede0f293b690cb219445b886ea6730df499c54a78cba513aa52c6330cae1bac344545f8cf2517aa51c6790e5d5286449878d90ea1e3404148958f1e2254344549f833e162aa4ec6ed0d11523e0cd948ea9374f5403f54638ada518aa4cc7df0c1a205c4455497894a4d52a17c075285d525623880750ade12823d8c0610f61127e238806b093d1e8645e87a0a8d30aac31b84f128d1051602c8179020e05123eac7d50615524e00e80f8828b0dbc2a9814528a54f260f293c8a9230674a47c03f014551463229450a91b00140a0480d91a220341f8548b83ca0b3400093d50431513e0f28249289d522632f851927cd521e21e81c8a90b14f45e054838382112c0ed548186c2514aa3fc6fb0e6151f6238866d098e127aa3dc1e9267151e620c82bca8ef190c9d954758bce10f40e7448b88de122aa39c441282920d607387a5106951c620d81b4a793087418687d5a7921f52a37c43b08b651b61fb82e8a8c319bc13984d328c11ebe45e87aea8d70d8410f546588de0124a32408983ca0222a34c69b0d7150be3368471098650baa33c46906de50f4a299449a89220daa32c50d0911518e2b485b6a6ef11c433584c326ed221e45f88870c1908e60f48238a8c3191434a53f183ca015c044c66527e1021e34f86c28003021c0008088a8bf0dfc11c545d88ce00c4240545b83224daaa2cc6690dbd514623794508b5716ac35f53cda79a20a2a2bc1e50cca0dbc10f54558df61cbaa28c04d28a1514e0f28667043d4dee337937aa8a3133c24553d783ca06041b093d7010d513e166821ca89b20dca24821ca59b002c00d92cc906320c40c088bd0f0a0212a25d33b1065512643a87dca88b19c4a229310a88f19c439c94458c421b922b0c5610aba16da9dbc2cf043916ae310870e8af311c425d93b68aef15dc2d58578a88701dc9a553b98c9e4ee2a20c46f259950fe1b787daa87b198c2a98494a87721d43c65439832e019c05143918cee01ac250438f871e0fec1c8414380b607040a154378c861a52a1ac70f063a1b223edc1e50fb550ce0f282cd043a)) (q (ReplayFast.packedGroup 6 0x4a349eb925d0cbe124c7c2805923da522c7668031278e020c28885150f0e1e1499d93670dc6432c18b8495234e542c8b1863f2a5a54bea5493a70b8214bc27c95279092204aa85c66f0c8e09b434854e784e250da9ebd539000d4ede136950a862f19849db4007a3da4a342498f8520520b44003921727ae1b8c3d08317234e4dec84c94e70a32497403b9362a7af001c90b87ad09263e148f6805329164a343c28797010601fca978fd5014e549c82a953502f2497484c865f0a324dec9eb91a6aa4f54bc7ea84a509263e14a9992410952549c92e55338f5a191402686cd0912458c27682a7017d54bea87925d09263e14a93d275285e549a3d6c4931f0a00a4017802d22c64154366c2770c8e181e1a28210800f124c7c28007097f00c40169241088f41541afd45124e9001e3d68fd509263e1494680532916554c3c290cb06be001c92e435faa1e522218bc661111102a6196954c800f47b49468ecd29160b442498f850f5a014caa987870f0a1e243fb84bf0f4203a40738007000a02a418b95330dc61b34a6e952f234d0c5e9b3830b061a103422584470bc21d7446988d9266e1e4c3df82b3064e070c0fe835f0c0e0c5a25fc4bf2aa11eb62498f8523da4a341688053291600ac05395530f0a1e8407385190f5a5542aa9c4931f0a020c03f8181030e49d484c9055285e514492e84a9248155462498f8523da014ca45928d0a32554492e909926c2060403b807f234e1e1433086e31111554628c925d2a9f01d49b055398cda54e2aa6c63d03f9552e18c838caa93129434b47ad897e497208dc7ad0235543e2498f852a1e12a40249240aa8f062488355458c8a133c34a554386c22f22aa0c645248154fe9ea821caa7b060c883553b89aa1a5aa9cc4bf06b154de33684c30d2954d62498f8502f254c484c5533898649d2a98d42f24e954be03b9360aa4f52e484c55178cf608daa45c4931f0a522c8b1825523d9543e2498f85094a12a4a87551389263e14a5cc17d220d522e2498f852916469c12491eca91708f42498f8523da098c941864728c319bc34853c5a78a02029a5c06901451f1e284848689270404a30823d0f8e485c13791a723da124c84c806104f64a0c32e827522c63f5401a82a710e21f2437194dd2695518624990991faa49d48f684d701fe40a488380a703825184035806924ba469c333919b0496521634b9282a8c349d43e392170342135c88380ff2052124c84c8fd523da523c0519055008205dc02d9162892749d426b8fd524ea51842499241006e47b4a1c804122c6544c153863f2a5a1f343cd9516a8c31f1c90b91ed047a09d413d826f22c64a0c8d386352a5a1f243719469269703fc81447c7a90a4a348f69461234e091c93a934b09b61f1c34b810101fe02347ea902926c6029c02e925d0a324f5aa42d1ed28c2469c12392752696136c3e386690d2e1a3c13c810101fe18b48b18fd5205254b402e92cb29b9518693a934b09b651829a5d27525061d0494893b924824d2c92e84a729154d2ea4291a700d249d426b934aa91703fc8149283252a49d430084d70e824a449dc92412a4e04047ea8037014e14ac276948b274d4ca69d393290d115216941929524ea180426b874125224ee4920952723da098408080ff1faa40a4883803728d2112c3eb951126761a049d384ed0a551f1e93a87c72506195c32d928d297249723e3c65524ea47b426d87c7047a094c34a864722c5518613986968f8f49d426d87c7234e199c330925d296e4a323e3d27509b619541ca8ecf00d2518413987c724825244a1b916320aa0d54948832b2909539ea739106aa5b00d4153939eaa5701841b0821eaa531594a655527a4ea18cc318924127724a42a92c6510421548e18c843f071954862d18574aa3f183c9aa551d829a0442a8dc067032a028a3e3c279008201a4a85479f8c8e083a3cec43b255518269b3888f0d11016e0e080a7054e00d402d81e3020e02ec3cb879d0f3e1e843b787c70fa2039430481db05f64e7aa46c05b0f421ebca4680e4aa331f343cd80baaa2f03fc05d80a7205154560328667276d544e12b823f04a64a0c8d3937b242d544602e82cd0cba4f22a87d2410c8a2262a86c3f30369542e33786472a1308e411b821125c6083aa83c41908b654161fe82c2aa07500c3ad55018ca6083aa3ec04104151f3e035947c8f5b1eb43e754ff8e824a42a7ec125083e172c0dc546b807a51ac0fe54fb8cba094410e54f985ce19d49a842c782120b1ca0853b585ce4ed2a7bc441071905ee083817b028153d61e4845a815f1a8c05754f388721172a78c5ed0ff221e241ac05f29120b4441a40eb852e18aa074c0eb000603a2a77c72315f953b6891873f22611e9e3e387a68d4f186435f42998d4e02be0578298a9cf016ca7354eb887a1182a74d3152765539e0e080eaa9cb19043485317a62e1ce2a71c3f7037553860308864827304e43b954df8c7652a2a24c21f28921252a6ec2cd0439536e021864509114f5e16693d6a9b319ac34a54d7839211042218232a9ab106c0dc54d38636044289ac66b28a9093e1279135222a092c89154d18b9606daa25d44b0929533e18292a4a99b17940e554cb80d64d6aa64c6450915139e27380b6a98f390c2db5301887e4c02a60c7790fb9529e2d181b6a91720ac3cd80bca903) (q (ReplayFast.packedGroup 6 0x4a0c8f68081234e124c7c28251005a40a4029800728d21f74a1d807f010605e4255909924ea4974339935e8657124c7c2802d0102469c8148053000e19a419591630486111ca9a925d0cce47b4a6e87dd2876020c0b8c4a902e24902223c081234e124c7c2832b22c6090c016902900a601fc04091a709263e141959163048600b481480530f0a1b8c8f694dd088e199c948925d0c8649d400384c327310cae8f682770c8e001c33484931f0a00b404091a72052014c124832b2a6a497433388890d2a1f74252878c865740a404091a709263e1412482770c8e00b4029807f0f0a1b8ca6e866724ba54dc93a408189263e148148053000e47b428992830656485c3d6937b04e255ec84c9291010241540bc84472ae2458a223c2550c7a0cc403f87cb03f9020628992830656485c8f684931f0a0b948b1825501010b9602586cc8103144c941832b242e09c43d684931f0a40a402980810fa250ecaa480828103001c28992830656485cabd92910c7a4dec84c87ad09263e149cf94b90a264a0c195921704e202048f68007151a0be453d82e50a264a0c195921726f6426413880812052441c0e493ca8657144c94184931f0a40a48f6805304be111c8b1802f2aa61e243e2832b21320604a41432b89263e14aa380730a264a0c2498f8523da097c2239163005e40a402995530f0e4d9c05492910c860204003867503d255cc195905502121a3c2468fd52a5a18fc2659240891b12340229241099f18fca3544478a26542c94140818a264a0c81491ed02ea0204920956b242e111c8b1937d099e49d2223d5730656111aab5c6452af2001a040c1750a264a0c2498f85205247b4029800700620204948863b2ade485cabb916304aa01fc3c3936703fa0cc4ab5557784e255c632393b2aadf124c7c28031000e097caa9878726ce02a4ab7408189263e14018902900a647b40ba80070cea144c9419577010255c4abd92170f121f1484c9483a906441aabdc6432af309c49d955778c8655d6252868e891b0114237802701961232ab9c4931f0a097c017805300fe1e1c9b381fd03ee18fc15392410a2a3f52ab8c4931f0a47b4289928326f6485c12f81752052001c33a95712ae655be8b186472add55ce2498f8500a600bc03f878726ce07f4316863f2482132c34755718a264a0c9bd9217000e55b482a832f06564a448b186432adf09b49d9556d832649d2a46c1c1291955ae82a9569833e49d2ab3c07306fa08e2ab2c04b069610841055563809619441a682108a27001c33a851324ba01dc9aa9561897a49d2aafc8630aa9557602484868a2f12dc2454513a4ea144c28b9240a9cf3f5428488ae8a2f124c26492950c0214ac28481028a27196c2498f85095647b4131902900a63b340188083278e1e1c3c285130a2e4cec865849529ce02e4081555b809e194c264848aaaa318d4a96554d81621a92aa0d3452683159493a528d8cb612ac017863511293b3e2498f85094a12a4aa086928f8f00c40424007a51a522c00392830f8e3f54767934122c647b4304c6350cae1bac304952ca7af00ac0298082a6834a34003928327ae49d49a0943b1126554299cc26926714d06aa6909909263e14aad805700b2469c9a0925caab73b3c2498f850f8e3f54015948b0105553676784931f0a1f1c7ea802b29160154aac92752876224caa69163000e4a0c94693d72aa33b3c94680072506195ca45868928ce18b492084c92aa15566a5c8084912b2254041554d800e4a0c31a84931f0a015476787c71faa00aca4580830f0e4d9ca9691ec9d9f001c941954d213255648b186351d9d55662498f85094a001c94184ad2482555e3299551809e122aaa6c0072506124c7c284ab24ba127493a4ecf8f8e3f542498f850056522c02a8ecf27cb52e403f4ecf89263e140039283095a490493a84ab24ba12943e38fd50056522c76787870f0a4d9c37181fd2a9a5544aab93b709fe4d54307861927c9555e28284850eea193c82a8331252155360039283251a124c7c2807700e25532aa8c4931f0a001c94184ab24ba12949ad554da34e554481453b78abe156c2db47c7800e4a0c2498f85276e1294256924100921f1a08dc11b03f94d0693a8565268154cea45849301063e129dbd54d2916124c7c280fd2052014c04193b724ba4a3400392830cae522ca1d889323da1baca338689248218b4a995555892654f47c2555185b253eaaa6d3b724ba124c7c28031248200bc8b186532a6712d444c552f869a543e24680d704254ede94680072506195ca4584931f0a543c9e38029276d543e28c80fd2051539e319952ea7af1bac8f653b789263e14017803122c6490432985090919145632284cb1131001e00391ed29164a342498f851d9e4f5c92e80590a2a1294a8784a91faa49d4920802b28a24154a9987870f0a4d9c3718317234e19bc03793b722c60a9ca9681f70c7a0cac94894e7242d54cea28905509263e147ea802b2a7a01fa28ad28d27ae497432f84931f0a01648f6948b0a2a49043229533234e0b3c10e87dd099650ec44c808300563f52a99c51524824f5c92e84931f0a0164003948b1d9e01bca9993b7809e4edaa99c645099622647ea91ed09263e148b1802f01061e1c9b382c1054e54b40fb8ba50c7a09c4948921706564154a20c04d2881226602488988a2b) (ReplayFast.packedGroup 6 0x3e400680ad0166084c161860108321db2055d2830cb6124c7c284ab2a661e14865849502321b8c16b93e70bae50ec44987890f8a1e1c3cc84692916001406f80070d963b340f29453027e04ec3b7828d23da030427280ab10aa147a08cd107000a4a0c32d84931f0a12aca998785219612542a5909929161b8c19591a728a60d6ca7d82c902e606fc03687870f321eac3c487c52876224c16b84b9242e47b4060811902de066493a411989263e1437194fb0596426432d84ab219612542a5948b28a60d6c002806d242e516c82a842d03ca4f9c23480df1d9a04143b784e50f2220241b98313023105ce036949302e503062498f85250612ac32d814322c6522c0ed82ff05ee519c060924109da22ba25cc493017a0e54142432b800a01b40a1916309263e1494184ab2a661e14371865b2196125416b878b10161e243e287870f3202f400394f905ce09a48f692170286458ca4592830e824a44328835b000a01b4883844b077e0c9419580fd1fa90cae22581db037e03e400680a5293a084a16bc54b0286458c05e84931f0a12e4302909905ae09a419542d7892602f4a4591a7050a514c1ad945b05ad181605e948b09263e140c08137242e514c13491a68973522c002806f00da469c84c813728a5050e941814324ba182c7ea84931f0a522c02c84ab23da0dee01793cf2aa1050e0f780bd000a001c249867300e24d140a18fd5015a0a1c14094f905ce12e41bd80f90bce073225cd4f905ce059407c4143a506001c339800500e2525c2498f85005e07bc05e948b23da554414382810fa253e4a1d837d0106015484c40bda3da050c2498f85000e001404091a700ae522c05e9163005e020c3c393670c0a15443058fd52a5a554431f928309724902305c0fd0009181693a925d0c16181400380050102469c333814309263e1405e9163005e015ca4580df0d963b3404187870f0a4d9c371939f03fa514c10e8411062610b414587930fde0b8417c928d09aa4a0a305c0bd22c618d494180070c5a4eca302d485017a458c31a814309263e1405e9163005e001c0028081234e015ca45808301fa1e1c8f68fd526ce54b20a1c005000e124c7c284a50aa2497425581432505154603894b48287001c3348ece817b001c2498f85017a050c25294b524ba12ac94186690c8e1a4a0a1c0bd0286497400395612969050e00381432ae24a0a2a7c53d29bd0d7e2a5835b2891050e2498f85000e001404091a700ae522c0a1835f0a9e41540259563068a4a4410886310ca6490401880850f0e4cec93a94a9033e1c2c53e454f8286001c0028081234e199c2498f8500ae522c01680850f0a1b8c223821c86bf001c0028081234e199c90b84931f0a050c1af9055005a2344223c2c90dc10d7eab194fe8287124c7c281430657551c90b414389263e140a183452a7a41520a1d5132132050c16bd55520a9050e05e81e7000a012c08495650422082c30a802727ea02b416140bd89263e14002806d213252e42498f85000a01c492e80bd250612ac0038081234e199c234806d2132015ca4580df0d963b340a187dd28a600043c3878521964fa424a92750aa2153c09d813f05ae490426480f1162d0b5e99d805703ca00c4319877329524e9c27285c10a3e1dfc4094143a916124c7c2943b010a00c4015927524823f54070c6530992226205ec6472766001a040c06f276900162498f850102469c070800504860cac0259162800b050c0709569000a124c7c2902900a602f4920803101061e143718081234e111c0a1800509263e148148053017a490401880830f0e4d9c0708081234e1814333865d24ba4a0c172916323da54b47ea8045099e005c9b14147808a06c497f942a8287485c00284931f0a40a40298081234e441c0c4814321320d840a34143800a124c7c2902900a602f4920803101061e143718081234e050c92e8667088d050e0a182d701c2042403a934102dd0b5e2498f85242e441c0c480052052014c04091a706b6051e97291ec8287485c00284931f0a40a402980bd248200c404187850f5e1b8c04091a70286426443a8361118a219492e86552506441c0ba81c10352051c261854b0935050eab680e0800b001c2498f85017a490425692830cd212a492e84a50936152c93a942f213202048d3902900a60b5c3c287a10f5e441c0be81c10286001407282cd23d90b5e05e924109263e14254925d24ea12b4941942f213200c4814805327c902f60708081234e124c7c2902900a63b3402680bd1faa0cac93a945125060d7c8b1802f05ae020c25285138a121dd216bc635005e197402987870f0a4d9c371887103fa225ca7d821f0626104416982d7091b20343f282b086bf02f4a73432b81c202048d384931f0a090c126825122c6485c3669282817b0cac94180e1009a123404091a70cba124c7c29029014e121c27680bd0fae0d7a05ec4931f0a00ac05e448d8102469c2498f8506564a0c32e902904a212949eb87850dc60d7e44491ec86570d7c07040bd8f3202f2070c081234e124c7c2902900a64154016832b242e09340c3807f01c2426424686670cba4974a989282891b40a42498f8500a602048d39055005a0cac90b824d030e1232070c7850f5e1b8c3c381e52a560d84083860b043203840bd448d80fe1e143718447a9ba47b2195d0550656)))) (q (q (ReplayFast.packedGroup 6 0xd229f3c5c90d994f96383874e869305d406981b51ae24f943b1858f0e0e49f41a486c8a7cb35e42f0843708b6530c21c8ca71a3a1b44099875f11b21efc0e380e31ad94f5e9da85c91a854f2e06982a4a63f4c7c3af53178ce24c5a9dac4210d994d062f292d0a61b508415752e5886a10dc59f48d18886234295bc4370eba4aa695781c4a52b19dc24d529190a6146a946c5dd09be1eb28f6c5c923d94a0e0f782bca4eb1b5c3af47918f22146a92ec6190d1d4906469921791864c9a8f6c32b234f1064366510797ee1b5c5dc47ad8ebe214c28f434d88020afa195c34d0a4e14a43d6832b0c0217fc36291071a4e35fc62c8431082a1c942ee875d11a6230c6c291638b861c1c3a95107882e06ec0dc80b90eea04948838c35189e319c55184770e0e0ea4918834923f5441e2e286b7271a48b4464884909f2137c6b784771b211e4642987608657172419544e582ae009a195c7ad082e225c1a685270a520cac2728d271ace35fc6598d851b1210b42eb86d71e761cb43f7876089cb0cac29385290f5a105c36281bb0372040409284630b160f341a4834509ca1a5c3c8432b8a4e0d343d68417112e178c301857f0656349c6bf8c591966361421887250bba105436b85c30e0e1d8482ad30b0ea50cae82a86b7186a31845518c6708621c942ee832b07521c1c3b090998e8a41a63be88d4a0ab1b14370928f0b8a41546978c611b222c04392938d0e0e0ea49d650558b8a177436b832b191e4e34814d30b15193f5640b88d89f0b203c46c4f0590b614fa44bc43b08c11eb61a68527112e1eb46938d7f19ee177478248eb91d61fea79dc5dd09221cb429785549e0f1724a6a4f0588621044189839d0e122a3446987fd11860cd43a987510b2e0a8c3c94ecf8e5a1d72475d2ad15191eb644b88eb0d6e171426f85c908361eb40dd4ecd8bba2a362188a7b8e4a1d72475c8970a5235bc67e84110b8a1adc6c884770e1a1d5c464884909ee02e415248d181ea5052462c3d308c5225e1a6852718b230d46308c250b8a17742188725261a4c9a432c66f046921563be88c6869b10e41a686012679204e02080a2869b10e41a693249017026c08147ef90d223623d7c677093d1eb605c877327191eae40b88ca8f2b1944106434d8f1a11642ff86cd0699124e46383678efa1d221a6c5290a4e124c3c68459078e17fc26786c5037602e408094270f220d341b385c50d6e4e348ea8f731192098c4248be9095a13da3c8d1d324ce3dc48a682a904aa2eb2272c34d09ca1adc38392728f1b10e499e478ba03a43cc0e090888eef13ac2db47739192212427c46cd81a606ea305c2bd0c0b0a4c35f44e59ae61a1c5fd44cf88720f0495444bf97d20ecc67644b98096082a249c4390a520db4992447f825a1c6c1c643bf84460ba21b6c3c70d2d0d9e6b3868717e10d365d68687189d0cae36b8c1285af191c10642a58b924cb2146c20d0416183c00582368367038c5dc41878b9206ea0bdc07526b505c621c83c908bd05060a0817100ca018c782417182823cec0308f068283015402b805920d104ee31f952c8273063ca0841198c8e02f6020820e8157190c322923e814b014c03f4007836616da002c007000a02f405281190aa249740558667234e09c40bd40ab865605c416b828d000e001408c855124ba02ac05280bd2916037c2498f851d9a050484c91ed027205ec13891a72ab2078c23487870f0a4d9c37190cb273e514c9f38495054a0a741b6836702761e543b984e50eed05ee002849305ae07bc05e8007297a09f20a0d1ed000e001408c855124ba05043c286e302f61e1c9b3818720aa0424036832b02e20b5c0f7828d0156029405e948b09263e1409c8fd5015a011407c834d2482133c0c88151016609f21a6c045299105060b8828d02810cae08c8007014a19a4316868e830f001c00281190aa2497405e80a5030e485c13891a70cce05c4055866909263e14766832b02f249d434788250c5a184492086df08fe05ea195c007000a04642a8925d014a05c414680ab0cd2522c2498f85010a1e14371817b0dbe1844347418782e20b5c1468007023202ac05286692916124c7c28187010a1e1c9b380a9259e4a420b8c007000a04642a8925d014a19a424981711f090b5e8b18007023202943239398851b029424984bf1f09076e03692b682f702aca458005000e0b2417391a702e7199c10e41439022215c2a34141815654ca09cd3cf2a59046693a84d5014902ae05284931f0a015402c90992a624972052c00709263e14052805100aa015c02c9099234e497433a9540814b0014052925d000e55842a840a589263e140528029006200b4015924120aa3f540a191630ca602ac1a2950e8157050c8b186532506485c3a0952f252102962498f85250612ac32d84690286458c05e948b000a001ca9987870f0a1e2437190cb0f5e1fdc24a82d7023204b405594fb234e01bc1738269016647b490b835b0e824a4432880a50346441c025834d0896084c060c29b0611029600280a5037e05ec0a09055020a4d72052c8eb01f2298c0528138816701bca7c40ab8592050c8b184931f0a4a0c25595330f0a432c32d92750dc6125416b878b10161e243e280bd2916001400391070156469c03794f904d20d6c8f692170e82112c94883bf0ca20c9494a81db037e) (ReplayFast.packedGroup 6 0xc445c14b3fa616458a595c439264929ae98e833486230ce4595841506222db43598b3f072a29ac5a783c1079a2d7c58b872525da1df4814870716fd4bb646a88c7151a16443aa4a6b872a1acc20a87090ea2231c46487ff0fd256cc58b83d3078e29ac5af92ed022e2dfaad9c30303e20abc1f78334a5cb106c5bdc11303692cfe19c8b2b0d6610541888b6d25ca116c21d843916be2cfc46988c316f61d5259fc725167d4b96188841b16d92cfe59f92e50da21d6aad8c22305d51d0e18984310e120e7439283350e860dc40f7867f042a09faad7c313073a0cd25bdc5b90b8a06ec06a8b7aa87b1c249cd532f879e118a96ec0d5265d370e370928896fb16f42e985ea94f7174c53d492785160be415848bb8d6e17143ab44498b8a4e32188cb7d16fe22ec0ba833916561034495892722c61c1c46388c9119a1df43f4882306222d3c96e8125083e172c0da8b7b0172030c06686b708920bdc2258301167e1d2458b867f01360f440d18285035608942c2814d004d112620682b5056207bc1f5844d072a0e8c1a7831916bd0c4619c8b2b081a2dfc8b188cd1046231c3ff870711760c941d786c906221134ad78425162e2d7c1e591b886232dfc3838339165610348b188c70efa0ebc3a2871b0e92196419286c90ffe230445d830505ee1124180829d167e2c5c04d8dc3066a0c441898b5f04460f2ca1e4dc3962e19fc0ba81ef03ea0a1c34483cb11262d7ca1d83130002370c406429d87de0a7419a55af881a0eac0f8870d089a0fa419a55ad889a0fa419b55ab84460a12ad4c4df09f12df619c8b7d1655569e383874496fb2df42938b7b1706569618286b52b3710ac36785dd263d22ee2228a6b03b22e0419c8b2b274210ac20683050d6622ec3aa959b118122ee21585c516f603540c3841f25c22d3a3c0c7811175568e42d8542ab374ab4acd51a7845a504a1a4c6c924f90ce619c8349234d5686215953d8bb254f2acfc7230d9b10ac3ae4349881e10849f386cd01a62dfc5c085b9036a1c1c08983490ea556761d593aeab374c4c5be54f5887253d2accc7092ac5469e19c8b6d234e16e42e48b8116fe2db42e9959b2b3a2d3ca459598ab3b133c5468b5eab37174ca42d48511b15666209870d0ea5565e3f78558ab2b0f1c22d559384020c6c1a7559190ee4ab4ac6c5d3151922d639287448693231c465885b10be150c2cc85ea86730d2445a833915b2037469d93e71a8653e42ea958cab1f108406981b5023a048c045809b27ea54c2ac6ccd91a7e1c3420985c129161d4a467c52f0e46150c467875cab17176c9569581886e54f2067c0cf2b01562695692b98bbe10dc95c558787560c1c22655858cde1a3aac1c6d10ebd56060628026aaff080413e55478c96122a8e3c80f11950ce68e388b506924f9c19c5283a5e61d4a19cc42103ae10a40d6953701a62bb40dd81b50b5216e40898125024604746b8840f19d61c343a988c1118e4ac495687ed0ffe551c22583ab072e2f9c68e809b0206037cabf880d06720a24941557f88420fbc188957f080e10fc65382db0bc21d7410a81c70e3604b41c7557f87fa4fd40aa9565844e0e22aa3c40f0ea6233441188c70ffe2884a97833b089a0c4418981ef1a3a0af4aa383fd27ea329c0aa82fb0712089c5f351c786920e548e3956503ae4f9c0698aed084206ec0da8d710b72044c0928ceb2afb0c4c386952eaaf7230495695798bc22a3242ac5c30e8a21543a952d98b924b62abbc6b12ae71134ab8d2df0ea91eae3d584f2aadf137c2795565916a0d2456c9565292e53e620e94f881931724064556d8afe350469f956b8bb604fcab4c72925d103269a681b9008a032408e8026a9cf1084a735565916a0d2456c91c7072a108406e8d3b1a7e170406981b50226049466c9563862654baab0c21506e154be209952eaab310bc2ed813f0e52071c1b988070f755556392875d20d21d0aaa9c36710394f9e21093e6a38f10841a488b527ce471aaa4c24322dd551e147843f057a0314013822d01e60ba2aa0c101058554f6391875ca38f10848e38ad903ae2bb28e3d1c72a82075ca9e8d0aaa833474a9ec3cb078a54c28e3c28f2a7a34746a180d3194e0f2c1e2842901ba06d45f38ceb1ae23594364877505f6102c3838fb7238e13c4970553daa6e075c68583cb078a034c5e88cd9036a1c243648123023a067c0cd91d91eee4fd4081824900de4662a9bc9f303ae288aa98c0d32a6154d60d685bf082620344609326aa6306d416182bd024654c2a99c2bd2a631934108552f866e1ffc4638752aa2704941a9550f81360a129e5c20106a12bae20c8896916b4f2c57584192a1e05c4230846307fa0f3c1ca88b51a3a332c2df80d308261c2499381b5057a231c08981ef0ffe0cea45ac3950bc21c9454688d5292e22d2a87d3cb0ec553fe3858744a9f30494a73c0d30369537e0699506a9930c4c392821706e2201c46a8a8ca97b178c2bf86028a3f137c28f50298d061d0a639cc731946320c8149448a9731b4498f549d8da21b3c65054978e0e1c246744aeb86922bbc20c93cb15da175436680dd0b722b9c57586b10e0e522c3a75493a64e522e465948590be17aaa41c72521322a329ebca8d0e0e234c46193a88693074c0ea842106924f5aa35c7072131204e13a8812a893170c9934349a796)) (q (ReplayFast.packedGroup 6 0x26c226877d05ee1d24652867f2b5533b63ae906919d935a629383391ae6358c62495a51ad1359e2e4829d03562f7e08081b6974b31cc2938bdf174933b61d794fe99cb1c8c974429d853a31ce2e492da97c723543ae4bdf983233b435a8ce4974b30646768ce707e30c14acd42b3ab12210a14ec395053a0f2c1f88235067230dc66c8bd1082a172415991631a7d0ace0f88709082a231c46487ff0fd2570419a811307de06dc05c82b30d6e035469d43f1853a0f2c1ca840f07e229ee19c8c4f062210a43a1844d06022fa23a1c81b1186458c6b943f186720c44214829d07960e541f8840f089a20743be8743174a306434187090e911d0e20787fa853b08d41888339053a1d0c2e4839514f6149c3628bdf185230646228c4706261c2435885c509be4e6ca9788c9022621240db80b909f12f7e182932294f7103c2e483950afe067c0cc86c9036e035436284290ff630a460c8c4918963114385813f0d62425a3fdc3050d66113440d88c3292e1d423a1c339062208d414e840f08520e540d68c4f19da347c189832b0a4e359a25fc0d5036d0fc6182830717490a7661b8cd91a160c4c2178d450d6610542e48395035a1c249cd88c1118e2324430880d0ffe22acab6828905160a7419b8c91022606e437983f30d960bbc06f95591a82178c3b2860286571c2435b88bb25c22304463880d0ffe0a7211ac41b06720c441958743046a4b642e481b90226049425f8395079206b46278be91ae633b468f84370bc2104438595c10e4a0c4c3fd87ff07e24ab4402828905161d841b88ca90d960854475c43b05d512fe2e481b9024a116ca7a8be9097e33b4211843b1a3e1784a648c72846b106c53d92d929ea08d42318461072a0f3c211843b11d634745f38ca719d61784a6448eba63a574211ad4f511d610ec22b82350baa0fec5f193d7074e2f7a9ebcbc919064b7420a85bf07660a2c17a8d172ba24e3435b812511920d3c3f481ef055d2f8ea7a88eb0876115c11a83fb263a57440929513036a0d3c0668651041d2f7e5f192dd27ae1adc5ef42359a3a2f9c6538725074e0bd410b91bb22d619e411a48eba9ea116c98183952ba2104498e8d1d17ce1c242f0831303e223ac19a531d88221c24a9a8bc925ba16fc0f88d170ea61adc46388c90ffe1fa498e55358e121754208842f0626571c19a81f117c654d415193d6ab8f571c3fd546b8b7e4c9a53dd2d9174a313420d8c4929ea30a421b83a714f61c94a3552d9a5b2313aaaad48515194b66aaa92d908360f4ca7a845b07f6573cae8cceb1996175420a85bf151a525c82a55cf824a544c0da834f03ce0814103870f0c4e139604d80c30356068c2c2814d09c9572e3b188c4a5b34b646765555835a10dc2f08411064a106caaa94f518e6572c68f55cd8a660442ae5c28b2805555621d9304a93b1b1494953598b92180a604c6030b4a15d23c0c5e1086e1cb49ac474386560c4419c8781293a555460486d12576234c46a88d70ffa201c3be88ab0e862e9434182fd0de21ac496e8c448e870f4cae48c290e86306496cc41725b11d0e2098742aaab178421b955507a650caaaaca8318321c245d286830766555461495c9883653d2ae2c06f046556fe3419288a93b106ca4e88d71156234c46186b3082a458c3aa87510b8a1c0c38486f717c60f4c22d83fb25ba544c67846f78d060c0c37b549da93a0f242f092b9151a3462a4ec41b27de527495d55b5a126070481155a3ab46231a95dc43725751e0620d8780aa1f1d8c23147818f02313496e8c49188a1704adf887710f64ab43be950f27de302421994f514f630a2a87c395079e0f4c60c8ba50e161a0c3a447818d6657143c095b50baa4fbc96e8c9f08660be414586d10ebe235c3f888ab05ba1bc410a867f0d06543c5ef4781ab8a0f241e983cf072a4b746b18ce517be345c38584110d0607c418983350f021d22ae3d2ad14f55716ae295c7017210542e2938d1192232c3f4885f124e56fc6538a8319d5571e0da81bb024a16e46748ceb082a458c2ea948aab8b13b436283250d921c24ae1c76325254af621992bcab8310440f883b3067556fe2ea85eaab7704940da55b98c9a083a541c43b26050cae19c832b15064b74adbc6b30d623112541c41b06720c441958a8303aa56dc96e95b90c0256eaadec5c50ea956ee96e833906560c4454181d52b6e106c2e482a5037256e436280c32b763acc21d92ff23aa116cade92710dd6499c34b827101fa0bc2adeceb3008a4c54aa693990912499c91686830bf203f408092ef0b6e407c7b9810d0382014c01880272116020c0398785232a1b8ca3455bba93a1b8493855b9912e527437086c5251d56de62692dd1aca1ad43b186c50b1e49da246c28b0919500e392831328061d72adad2dd1ac956cea458754a9730be4a5c4a83952e4b7457385c50bc22a0a9acc13f15771d8495781c686570ce4188832b1576313420d92dd1aca178420a86b70b8a1d5446088c711924ab43ff87e9151a347421c84cf08b633ac1ca83c70e124d645f34abb8baa075454b92dd15ce16f4541c6b7082a106c3aa88c1118e232495687ff0fd22a345658439099e116c55d8395078e1c24541935983e24c7619d833502260fbc0da80b9056540a606f935896f702e45bd4b6d80e608ca5a7c64d04190b6e10b82da8623) (q (ReplayFast.packedGroup 6 0xa541df52a7851e4a9a40bc3b708a51fae40b87eaa9ef0c64a7b5639883e06e2b1bc28f057d52e621a94b8ab1f53e4ac7549b8492526aaf5c65d2bd558d62dd854286f7095c1bd551184965442ac1c4352b0558262e792e88c7b18f4b0441f5882607d295bc5e1256d4f2e20e93ca8c13095c30454dd80ba5372b16c5e12c593b3e2188ece82e701940b952e78ca24b9a055c6410155153e01d854e8273019c09c48bb882a22ea28bc04d0a2d51a61259468a1af11c486b487f80c621fab09c43d28294b8620792e0a41f1464374865f05a21a6c36c520da41e1cec39f920caa031934b0954db809e540208cc2790231134e26994daa71f01dc9c7541f809e507ab18c43725624ab4b185633887a1a72b18c5e12c5a070c38d812d0ae958be2de85eeac5b10dc3ae54138446504a767c5d91d9d58ae2f092b1255a070c1b2875cac53174c2f640c988420322b13c8770bd9589620e80d325c616a40de56239bb216da9c3d38703850da6956875f0eb616741b4880cac43176c09a81c2ac3f0bfc9d7561d8bda4e043ae43bf887e0efab0dc1cf03e5586620083f504020afa1a6c41d069a0d42b0bc40f22c558562e581baac27011c15d821286ef19249ed437586ee0fa41ba47458bae14bc3a28556a9f7015ca7d56118c9a0ae4107560f80ce04240c7816eac1b158c39945ab8c9216aab05c6010ec5582619881fcac0f14f41988bc0ac0b0f4c13e511980ca446245bc065116d56ae33380650dc656aaaa3c03d0c7e4e7a9f5c01b27d5132e2659546a233199c88c56038cea1b6ab00c4ed2bff18cc9d355f9896a57e2afec6730dbd57ee9a18754abf3141c9b455f7808e193415d820e823718f4198811aa6f319949bc55d38c9e574aafad2cb273d4f3e31f803d279e4e7aaf9c26503020002af8c243010557be2c1857f093557b62f081c481f3002c07c55eb8c5e094434455e980de03e2af3d2b3089d545e03b9516abcb1784abc92af2725578eaa8830ba7420c2a3eac2cf0faa0c5aaf0c389048e0d845d755df85561bb418555d98c821a4aa9ac03d0c7e576409d44cd8c96010c2669534abbb188c30a85250d85576e26c8696abb34cac9d355d7813a1a520fac11703e9575634f9458a937015ca4d8316aba7132424255cf8cde573aae8c2772a75562622a958910ed573e1388690a4bb190492e86c2a72f4e5c05f55c7a5960c5aae0c2c90fee0c22043c64b010d56ee032853a906b029c28c8834aaa3095caa855b38ce64d5a043c507010d56ae9f6821cab03016424a53db8d3e4f6aab6c46f08e21372aacc37f0e614f169e2887eaa6f192c26495358a0e1222a89c64109aa1a3aa7fc7cb00fd016e0bb805aa99312f4a5a54b3814e02fa9ebc6010a55227644e882d274d4e869b387f4a7370df4a16538d8baa0c426fac2cf1be94c8e9ea8082a63b10a422752e7868e08328e3c22307960a1281fc1eb03d20ba2665c3f903752b9e0ae8163004d288614a82ee93df174cac693810bd9059622085e702ca0732470c61b10cf183c38a47b9888205440e447718bce054c0e547458a3a1dfc433469d8bce054c0e64659886a1b5c9604339888205840e443158b6216b42ba4311838a0ad63dc85ec853b075c4704235a5c20a9c19d41f3862207cc0e9829d06722a5c11a8a21056a2ba42938ae72b4a4e820f9c235053a0c4451082b5067230dc66581f283eb170c386875727764baa0f9cd3b01aa061c20f8cd927b2044c2048ad913de27c438483b51a7e170c8b1952f118e23241f783150ffe216c3be833b0a92150c3a2874903e607d49d3859f0cb2471c4138d3d0ee21b5434e4ccb862208d414e8339186e4e8421b85c5271a230495693131a791dce2e28773117528860ea81d715b10ad66a181d315d90a7611a831106720a74a9b931d03ae4b9c62682b50d91139640d844c856b1c0c2068a210852107c0929069037202e406a8d710b72359435b88bb1182232446687e91092208c6b68ccb09ca2f9c18082b489cb41a4066812507a2139215ac40d056a40fc22681ef0c920e54a1a834ea5cf4c740eb8c4d08524e6c99192e71af14e6e6268d7901aa359435a80b9060a10342e286c50eaa232446687e910460ad422681ef072a4d24675832d23d54d2609283549acf103417b8d66a64741a4675531d986e350c2df84150baa351435995b2a5b319249a486c0a38f1acc6a242f1844a09f2176c2f107fa0bb2834c41f2b7535a62de948b2719359e14582b0999706b42ef84df102214e427d4ca58bb6560214ec235062206b419c8c73053a30dc66c8411194a34fc3868ccb1a82176c29785271a7634f445d84df238d332e66c8d3f0e1a30dc2bf85271a8a1b1435986c924e532962e18d3e974b0ebc1d18cca967f13c48ff4a7b887e088c3fdd4bf05d50fc635983f0853b0c442f0842906722e946b4829d0e4633b214ec339062210a42f08ba51ad2102c14e8b3f0eb91d0e4619162853b1d0c19c8311053a10a45d2840b075e31cc38d872514f61fec68d8d6b20d2113417b8301194a2f9404d82231ace09f414281230c8e084a834c819255a4c4c6bb47fb8a4e1fec68b8d192b4a347a53dcc2918961fee0ac8577035252cc1c747439ad20ce418884290bc22e942bf8ced0e461c9468d8c4b062215fc385840b075e10a4639829d0ff6458c53d8743118e) (ReplayFast.packedGroup 6 0x7c45ed575381be1ee2ba8c73323f1036e2e5812301b55c760a5971cae9f4b24767574d881e0e5ca2496f3a5be4ebab2fc5e72cbd340621896f285c710fc1714815980207c463643278e0e3402150c41105420cb41938814ae971accba5572785b245da19bc40b066d5a3e35992e081b7036c0db547f82a2069a3adcc7d072e323216ad2ad0eb60b52910c40f0ea9219e95697270b3a2a3237dd221243e51fc37d88668dfb19dc37e47bbad1e1eec403974ca56f104c95b574d8e4a5a42ba5c7090ea15a46189839b2d2159ee2098756a827003400e812a8f2710fc11184370bc2504cb3d838a86534cdc3c98329055d5956990869f27f953ae20d94ea852b0a543589654852b0a546365749857a5d1e34f97458c9a1afaba1c1ef0d520b02380c7010a660c8ab83c4372e0d5d06111843f06995cfe1898334ae7b088c21f931aa5f310ac97c573b8c3e189436d5739a5624ab481457378e1a170c08b952eae6b17642ee8d9295d71d8c575573388165c92acac4392b295bce2ec96f2ae4f0c4cb935731882656f213fc1e703d209fab97c6e123e5540ea818cc72e5b1b3c65c55038da2540a982c43d26095cae09b9400ae53106423057278e4a0b52b92c42b2e3d558640c94c1a55a54f295bc725256d500e23494c0a56f10c41ce8313035a1784b1692b72806235406f8289100e558417457238cda18aa980c2232601530603294c102e55c861df840128255c7e1d7844eae3b0c7ca09540188621cb4a008ece902b2054466875085c74ac4956847f080240a216fc2e307d60b7ab8dd30b2a795c6632186910c361c42b8bc64705815c56212844ea05310dc814563d885e58f2b89d2412af15c46321871087330e6466a83ab1a250e661cc839f19c1549602395249a6b1c9469a570f88564c4ab86c63503f90ac620682b0ae170d4c0258350ae13178421b81c2abdb10dcaf65669acd25c22b80d6f700820d3ab4ac6832e02458ab34d6692d295c26b348d12ae0f113c959968eae0b105c9f757038d8a4422b80c70709250a5635b8d8a81970a5406584e685470a8c3a843558c8e190c1aa56ff8a161b12b7ec6cb01be0bb2b7dc8ab0de15be6a1087509f6346d489182ad1f614aa695d84370bc24aa2b7bc34f2db2083ab7ac64d0d815bce3968760ade31a44b77c6190d810dae956836b0d964aea1b5c42f035a4ac495695ed06d6037c406828905dd05860b0815b004d0dae21885e12c5a0dac0e1431d8e960c72b76c2ef05d25bae33a8238add31bec34c870eadcf1fbc2aa56e58a6616dab41c41f02525a0ab71c40d08a11ed63dd87b503155b865188a35004d565e2ec872d1d9e14bc09b9596adbf4bbc2e58a34ad031c0cb40447f8bc210dc23f56dd9182458ab6dc72510a911fe95892ad08fd5b661a7865106a505be03a816eadaf105415894210ead55962209564ac830c64b2056d5882a458ab5ed6bd06a15b4e3269320ad975b2c3aa4369886a1fb41b456d188561142b67c8d325890b5621692ad100a0b5440645598b3e1562b66c6d1086a4afcac142e1886a1b4417056cb8b221d7ab64c6770e615b0e33c8730a2df096c8b756bf877624322a1c59910b2150a9c3c7290a5e176c9c35549ad7e44acaa48f4ead7f5b0c128825d22251eb62ee87acad135a24b5f8bdaa34f05548d35663acc62f6c1de8ae2ad8f501c22e52c5885a4b12b62cf5722ee090c89956c39e46091479a56c18c3a188c36d56bf874e0ef456a56bd87f6117ab3dc71b025a59eab5dc25f04c609248bd56b98d9e4432b5bcf7f04ae3ccab5ac5a92c7134d63918d34869b10dc1a656b386320e22b58c1cd00da073ab57c41d025203640da56ad91825aae9568ecea16742cc7f482d9219d5aa6b538daf04c236f2b53cdad1cca0994736435d8e1e0d42169c35d05a55a9620082bcad471c3c1ab56a18b1249fab4fc66b0e6159e62ed84371d9e04fcb3c50a1ad3e096412690a0ad3f3c441208f0ead3b10d4a9e55038dae365a19fc33f080d0b4e216836305a6540ab4dc06702dd5a561d48ae2869b0a3c174931b01be1b2cb4a95ec841308241a647b390b21ecab4cc06904715a5e8eb91d30dce4752b4ad2af257555960b09564ad271764ac1569182660dcab47c5e127255a3621283a1089d5a2e0b181caad135a241db83a117995a2656a839f15155a1e20787528eb716743ae42d585aa1d6ab42c20105815a0e102834ead0307bc1a852758bba49d2b3fc76721a559f6b2188daacf758b4b3cd2af038511feb16847f038559de0f69652ace710acb395029a57640a4af656758b724b6a1b4c36905b959ce46088cd2c5758acb2154bb829e52eab27c40f2c9e11421f7c6b305160aba16ac3ef05aa0dc2b38c581035121563838854acdf01cc11b566d8e1e0d4ab35c1210252009ab34c3bb07462b52b33c3b907462f32448c8910d11599695981c4acc70ee41dd8a8aacc3109c2148b46acbf2b9c0e6565d8172359ab2dc11f004d59664c789930c551ede3db8820acaf296c52e862aacab1acc62b56538636009a07bc22501ee0bb2075d2ff01d6101ab28c0470f3d593e40d964d9186585a18ec31d080d592e309860f0e695926af39392846701a4119433d867a101ab23c6b3219959161a282c0ac87208c22756418882101ab1fc7e91acd58f609f85db038556f635895bcac77))))) (q (q (q (ReplayFast.packedGroup 6 0x2b22c0dc27904d608f413a888d0c62396cc078ea50cce0194761981b043a1f7441b889d0a966094c11c6713045609672d8ebf116e03fc6f958238e961cbac10c60f0e5d606e13c8ec304d6396c3a682c9059e607475f58178e9a1d2c0f3846f0ca618aac07c279301e3b0c1c88eb0b01f09e4135827508e239fc3a6874b07fe100c0f3871b0716320c31586510e7a3b02641ce5b06c610141ff867305d63afc1678c83098a3ac2318c74d0b6a16bc2d481e70c6211c474086530dfa603a740c74d1d0239e4a5293e31d053a06238874d0b6a1d2c2d785a903ce3a0437e862b0ce6605c39f8e9ab02f529439f8ed4a8cf3b24a528e949d0319343288e810cba1d0472f4e81917a1d0476546318e9a18c4c0b86e105923a04a3398130ce21b6aa33d4672eeb3a8cb058eaea8cf5dd43ee8837113a152c39f93fb30353a06c0f874d1cf2519c37693151d123a043b185270d7d607e32d865d1cad607633886dcb0373ae4c0cd60b1db9605e3a6874b03ce11bc329862b0ce2603ac0ace5330271cfc730580fb01e39f474393b90e763a12c07c741301e604639f8eb8b01f4ee439f8ed88c6310141ff82eb0c6239ec75494a50e823a3475593b91d4518c6318980b9d6a582c76b46318cb61baca5286890c5e18c4c058e912c163a7ac05c6eb30160b3cc0684d1195160362668eb2b017397c9dc8e58a2330b3c88c5489a1961b8ca348e5d2912395ac04cea51d2612a46de58078c6618c474c4523aaae148c45758058cce08fca6e92cb2a8d600e154939eb0033f142538fbe9f570aa47d557ff8bf64edabfec6b12d695fee0318553092d58a621585bf2c515fe63688480afef105435996b4afeb07340f957f387465c52a92c5e5087a07320ffc63f03fd4a561a395248adb15b494a57f186b6514a9f0c02b27c157c601795f0afdf015c9f0c2490105227633393e0911713c401b889d11155fb619682a903f14cae01e932aa14b429485a82431e29205640a8d08afd717542f793812c595fa60f883b122455f9e63386b71b0907fe0ff8482afcb01a411b56c788325b1abf1c0d705814cae9958482ad7b105cb5e565f887a597abf0c133085e0ad2b95c3132e555b8e18296e2afbf0f3ca875629881e58a4b0e88791106230c41196870e7a113abeed3ad2d0d0f9e38385c50a5e173c9c5887710f22164461853f0ea61d3c1f384ef10215f6e20c94f4afb3103c18286b32ae25b8abebc30508995f5627e85f0afa70e5c22657d18cda126ab8fc40b2e3d568ea24870d2b45071e21b81c6af9f10d4b0e562183a65882bb4c42f2ed15c761e5971cae6b174cb9a5275886a49d231ec0390c79573e32195ce8657105419548cf8bb2233aa98c4212a610b1e03682c6ad6b16fcafd4ced885633b219ec3452d6a0cf2bcdc43119015aeebcd96ba8413190c10457cd8aca1282be5c1d512495e168cb8fff20420b3c8045197a32e5e148b657c9882a1d4abe3c1d911b95df60eb977caf8b59cc22457c393de309a18dc11f063558862149620894301d425057c18cf618aabd7d7ad1ec25ebc7b857bf8c1e1282bdec3fb07e60d42bddc42b0b295ece0f397b2ad5310ac24056a7ad525a9abd4d79b2f515aa6b54825f04c639fabdcc4750c4e18743988570af6f59ac0dc4661859e1982bdac4750c4e1874398857aaf5b5eb491584a924955ece0f582beaf635eb47b097af894e3da2bd6c4ab095a488abd5c5bd0b7632b2bd4d1b11e9a096489456d1881e5b42bd3c64d0d8d0c6e299831aa793190c32383508cc319849e457a5af3e121abd1c3cd0ecd5e8639490909043212c4104a2b8b7a16ec515561d8ba65872bcfc41f025201240da56bba25245b41218f4c9eb75aec7ad824b04c23cda7add6bb1e7e091c7ad579d883e59dc1a9835103ce59aabcdd79b1e7a08fc795579b84aa092488b579583ce5e52bcccb330d6e2e22068c0d1004d5e5e30b86250d8d547632680bc86370c6ca8e565b808a596abcac1e904f95e4e17d9548aef7192c2425773807e596c0514c45aee60ee41d18b1296232c44bbd434189e2311215ac5d5056a070a19ec34106795e462e785ecaf1f29fc1d18a80af1b5e34bc7824504ba3cf2bc7cf2b04a2445abc6d14d1ee2090c8c9464f8c9e1c3abc5c61b0a695e2618d811f02215e1e0a985810ae5594e20f92ff2ca6101a85fc2d1059a42fa8cbc2d1059a465abc2c2d923ad5e0e30d97818c1e1c3abbfc1e7286b07b41ae5349a86a4d22b0ac0d52c290d76314861706b95df60ea88f4aef72c5459e82f516514bd6b0b840f25e95de64618448aeef3ed41569128aeeb092c0b95773962a0e9c5ae56d987462c9a8bcd1b122f20b3c9054b11adb22c4417b8b0eadb30bec1808b22862317542148310acdb5b64b36576f8b7e5dbabb8c40f10a95dbe20796170eaa2a7435b8af2aedb173c2aa576b882a301a3b9c6b7082a1dca814d2ad25620a3c21f9028aed3176c09f81c6aecf10ac964953c8e2b189c30a87148fcf249c3f39582ae0f074cb83576585ea5d92b7dd6fb11ad5d9614582dcaec7560c98595bcaec34c2c3aa575f8d920c9c8fb575da84e12e40da4379880e0de4174575b8c824c82bacc6510e210c9e384832687330e645e68bc5072e2f6a06cc0d9024606d2babc1950399081696883de812f0f44102809704f91bfe37f8322aeab) (ReplayFast.packedGroup 6 0x1cc24cecdad1b561d341ff84030e360e2c4ce8de4ad3f1d343a584712e4554a63a685b50b5e16a474d8e8d08e21bf2a70c7411d6d52be3a5870ea9131d046e254478ce23702742c73b2f063a129f6cdeb1d114466b0597f09d0f0b3c88c8e538d9e32a270ec2cf22321b3c4da499d880a0ffc36582cf05d61c944ce4e13814219fc1424e118e7a1c3c7604e0b8e9a4f8a702cea31d223ad433998169bcb1b6c6e047c7895a1f1a50fc4ab095a3a323d8ceb1095636ea0a0c40307fe0e24050823d0b5e16cc14284a3143e195434586690cda15ec0a08deb1db905060a0840507fe0bac20183891bca38143d88df71c1652bc7044e0b86c6220468f8dff0da23862702c40507fe0bac7348e571d520d8c1678dfe8f6310141ff82eb0f62382472e83650aa637fc3688d368f6302241b187dd106e1ec470c8dff059e382a6ffc72319151ec61b185532ff634dc3d886cf1c0a514475a4de5880a0ffc1758403071239947298e0d1cf63a0c1b785531bc937de6f58eaf19073a7c2548dc8943f079c20183ff07120284142864709461d343a598170c5616bc2d984710af6100c1ff83891906287c6fb8dff1b8e3ab42548e9a9bff27941b1836f1c1937de6d58e5709523952641c47108060ffc1c4823d094a320c6f58e630b5e16cc238857b1dba0d8c4f2c72313c937ae1fc83ff08b61d92641ce531c1a39ec4408e86943f16bc2d984710af6100c1ff838913b6287c3968e871cc20d8470e48039b763a8c2548e9089471d2cb4f40a184d609d405084a50946200c64187af1bd6100c1ff83890b5e16cc2b987329bd712941c8955708060ffc1c48deb094e39e43a587410e625e0474c4deb88060ffc1c4874b1cf61d0439897811d5537961678c8a990709d425183f907fe116c3b2887f9d121cfc76e480381421294401887f0aca05ea43fc27501421294401949510fe128a401c4a3014209d413584a51006555c03383f907fe100c45681970ace320c1c5845b269e37ac2538e7b1cd2395c7568dff1bca38b26f5c3f907fe116c201838b1d36395473c8e671bfa38a46f2c3633049200e1ff840310060e2c43f819702da320e2d783ff01fe073a43fd8111cf9200e40188ad302e21fc73548ad9d46129c748487f8c1e19c4751840507fe0bac25283f9094e396473e8eb51d220b3c2668899301a116c71882c31bb2112c1558c06900712940cb858a8c63112ca8844a384ea09e4251456f8ca21c3a10dce6d1cb610141ff82eb1d7e0b3c10d44a387f20ffc22d87651d89086e7368e7f07f20ffc22d8e3308963202050c27504d609e411e83ff0806200c37180a11cfe396c736821b1c2a15bc75284a307221314761838b19065f322b7c0a104f208f440186e304ea39fc1358e5b1cda086c70a90cb00ca199c0b99453113a0c5ca6e82c906b637ac2a594471d7d128e13c80a11d61086e3a680612a560d8418b865504324fb475f40a19006432c371827504d608f43a683ff0806538405083890946197410d856f1c25086ea34865d0c6238346f2887f1c3a0d8ca29821b1c220b3c26285511c3121fe1c88e1100ca05cc44e83170592152ca238e188c6319743a6856f80c254aca1f821d062e3a0c74382c93039128e135840307fe09d40508389047a200ca7090cb0e963824251981f1cae018c43f84951cc2152c39c86712911128e050826b1cb216bc1ff84c52fea388a050c23d04d609d440194e10c62223c99d80a10caa1974456981e814308f4135827510065384371874b0142128ca34821f06b637ac6fb86770ade1ce26fbd0cb047a1b8c18b821f06b6087416487330e9a152c24a95289bd70d6c11e88030dc60c5c86582751bee3a1c6f58e83305239ec72fc72d113937de11e88030dc60c5c86583f90b5202246fb8ed530523ab444e854b2c1e06e2251c0a1047a09ac13a880329c2432c2518e57092a152ca4498231cbd5226a4480ff1bd1397e13582753029128e13582751ca6128cc0948ad84d611c4020874d0e96079cc0b862b1caa19441038e5f0a9e37ec0c7940e89470e4472c40a1915a128c456823d04d609d440194e10dc61d34c158065305e02841679529b03a3aa2050c0652a5208f41fc83ff04360d6c22d980f089602840c28ea31bfe159cb07582f880a1d2c1ff82c905d6086c338835b0e7260b62b38ea2b05709ac13a823d1006538402081e73056395c02f8de92a520fe41ff845b301e112c04f81f313e603b40b0582b9cae017c6f4952907f20ffc22d980f089660b404d809f15b1028664880a1155122b61358275115a54a4c159812b05b019c0ba81851bf6583c9a7809f13e603b4573582b80ca609e39f8eacb01f38b40328e22aa5339ec0328e52915b09ac13a980f2a52609c456582989821542c13d529304e5fc47435827aa520d8c75c581bac36388ac07c26b047a200c371981b0436603ac0dc23d04d609d440194e10e9a0b24c0d8e61059e57f476a581b84ea54a4bf8580faa523962bf8c73f1cf9538637194e11ca154a62629528a9c33994a708e0b0e7e39d473583910ace39a4bf88732900709d413c980f1cda39943a08e710ca21cfc4018e74b01f223413a826b04f208f41ff84030c6239fc72d980f1d4a0194c0d871b11020d8c044838b1d6238543ee8197106e22742a5960f1c0639fc1fc83ff08b638ccc12c44b030a)) (q (ReplayFast.packedGroup 6 0x5bd435f82bb09da367c01b95fe868f0d1c050808704da36f41348daf0e9622243a0870f1b892226043826d01420d1c6de82691b5e1cde3289488868f123c043826d01420d1c39b886d894a555cc04483187f20ffc300845b0ecd1f6e3a696028e6f021c13683470e9a1d2c39b86550cc6197c7618ebf0e62088c3724737810e09b413483471cfe016411e87370ca2194c7608e930e7a00c47618eb1088e152c2b395811062385239bc08704da09a41a38e7f00b2123c11e874b0b5e16cc39b8e93006252bc760873d1d86111c2a5958110721e3c04293830ace060470a4737810e09b41348e7f0e96605c33c8e111d8519f601894a0868f0d1c0438269096a19f2382c567088d19f66f58eda896b1d2c2b74347810e09a41a344478e96528a1a3c74127d9021e0438e592c16398a103c74b059505063a596c881c3129c2a7408781c2223437180a10282021c6d68737047a4c8c6e2873b1b8e36ec103835b07021f6c6d242078e9658349888db72a2a3702070c0a10282021c0708db31b76372430097a30e0903860508141010e36b439b80e11b8a36ec3a5873b1b8e372410384a71b6e0b2e33b85630e5d081e11e874b294a37043b283c7262103869918140810f05049918737040e1b8c44680e10956021c2868e1d0fba50ec02b93e10e9a601c165873b1bbe0d1c76542cb8e6e081c371888d047a038425580570282021c286853b1c3a1f74a1d93e1106e22742a582cb088e1ccc33883c328ce54046ee44478e9a00146f0834785765bd2165c74d0db60d7c76a40878a1a1cdc10387dd28761b8c44680e1095620dc44e854b00ae4f8470e85b50b5e16a42d980870e0a3acca809622810f605c2478737028209dc1e18201068e1ccc39d867d010e0012070c2070dc6223439b823d01c20b2c7358e91095a529470e8eb51d4656cc75942cb888e555c16584b51cd1111eafc8ea28597555c25284b51c3a3a9a070c14107f216a4165870501c20d140de42cb82824c8c10387dd2876015c39b823d059600c4256808285973a3474c873b1d3e3a6c300960d078e1d9a103c0570e6e050411e82cb094a12b42558447264622241038acb1cce3a3418b886c959711bc32e8057043e0d6c3a581e715960c5c6f68e13262237f6755873b1d5937b63a685b50b5e16a47698ea90dfa1cec76a4acb8e9a16d42d785a91cd239c437e93c2911322243828e6691130c5c3828e8d10db384c74b4705a83e013e027840507f22b2a223ce6b062e3812165c1410e96222439b84470a1a0b2c449943b2762015c11e81410e6e111c286889328762234865831728d2197410f835b29f60b2474b8ded0e0a50fc707806d10da3a3444e854b28b6020c0168dfc90db1d34afe47059d2e1d34c0e8e9a8597601c11e8057062e197410f835b29f60b2470e868910da1cec9b5803108ce53ec165823d00ae0c5c32e821f03ca5fbc3c3943b267657fc382945ca6d71d2c74d93111d2d21b63708ed28e0b1c1443584e110da5b3a991c74b1111111e223850d9cd6582c73b43478ca61d341a382011d96377c28686c69cbf01b49b54889868e5d62223c23d0e6e015c18b8889112650ec9f08e5f088e53ea72fcddd01c23ad2444c23d00ae0c5cc0b804f0e6e050413b8e1d111219c476495371d69222670e8057062e605c72f86731111397ec0b867d2bf23b2270ec6ed2bd52226c0b94fb05921b8433e4737828209dc050823d03ce39b46de8e5b1c3a4e749f8846f009e605c32a86730ce23a9476188811c2a4c8c3ee88891be61cdc72f532380ae4c8a9f8c14104ee02846de8e9300624e7470e8e5b1cda08f472f87dd28765fba72fc0570e9a4fc47618665043a087c16486e50ce63a9472f957590721e3cbf753f18e9a1d2c33893110dca0d6c1648218a73b38740a08277014236f472d80571cda08f475f83170fba50ec9ce8e93276300c4bf7539d9cb6015c7368ebf062e1f74991d43b27c2376c0708eb08e6f01b4015802d1bb61cdc7014e1d828209dc0508e5b1cda10141ff84a5174a60247588e1305d63afc1678e5b07fe100c24e90d71c2a0e4c761836f190e1b3c6474e138e9a10141ff867319b315449ce4ba5894a555a565c0e12a6e0b0a24bc29b302e015c73686731d7e125c6ed82bb1d7a1a2e37487d4892f10141fc80b92bf20b0a22ec085031238ca1afc74b0e5e1cc42a5835b133905060a080a1050905069f6814101420fe42d783ff080616cc0f386472d3e0d7c335868b0716125c66c85711bd611745d28acb0e960fe420181932cd933666f58cd91a3637de3918edc99b31c9476e4acba7622b2c1d18ad8974b2e94685839d19b1125e0f386472d3e555c6fb435f83ce191cb4f835f27da05043a6874b302e18ac24b8e8d006255d411e874b1c2660b43974e139cae015c756932327e1125e24b84a91c26387411e97231bd6398ab91c363289f1c8c4ce4e1d847a10141ff8e751cc25b041758e1d1da9384e24b84a9047a1d2c39787310a96159c1ad8e59133b513c44e44979bd63a7a1afce1327da050405081e71b7a191cb4f8db7092e605c1af44979b56199c0328dad047a10141ff84030cd619a41c58dc705d637040448363059e1f746478dff106e152c367849686bf5a7c6db8dab0e9a1d2c315899d1b8e0d7c4018de58ace1cba1afc66700ca08f43a5872f06be) (q (ReplayFast.packedGroup 6 0x3842b7845c8a231444408456f81c220c222ec7411d110cbe70d8ccb1d863ac474980e1009e1d2c2d783ff08060cbc307872f0e62152c2b38e15071211746de84d71c0911760318e7f009e00c40c08e79010a1e1486584950cbe1f6c75f432f9c36332c76180e11cfe3ac474984b5009e021c3a6874b03ce0cbc025845d0cf21c14223862b27d638547078dbd030239e44ac858111c9117673f804f010e0ffc2018e5b08ba36f426b8e711c2a0e2473c954288bb0194018824d06be19c475f88b71be615bc3c2845c8adf1b8c865887528a6227470a835b0a96064c72f432f9cfe3a4c38180870e9a1d2c1fc840303ce0d4c7018211065e14f40098041178218ac6de8679049a396a25ac4b50e9615bc5654dfbafea38ea070ce0126460384565d60b1db503867008e1b01c26062110c74b0cf25562070ce011996013c3a6874b2c163a5c742865b01c21cbc398854b0ace0d6c1bf8dfb00ca088444e86dd10720b245654dfb9caa37ec704854f00c6512a070ce012c1619e473186710cf23804991804f1996582c74b8e8504420d6c399854b01c22272110ce012646582c7338065009e0884a4080e181c220ca733c0e10fad08860328e012646601c32d960b009e088474c8e67111e038699d80e09d331b4c76b4e679cce135c6d28ed69d0b3a4c701854f104e1b8c8658e990caa19e43388e5b1d7e019444e93e90a963a143994e998e961cbc398854b06fe227472d4e979996013c0438607068a067c25c860f0c9a0f6c1bf886d1d2e36f472d835f049239b274bcdc91cc609441af4e679cce1a22700ce1b1996123c02780870e9616bc2d98eb11d223ae432d93231d6e3a5c70086070c1e1cbc9fb87309d2f123c3a585b30b5e4e0c72c80650a9e209c37190cb27d222742a593fb0e663ad4742c35b0dae088225ac4b51d6d3a0e4458dda9cf3013c04385af07fe5a9c26b8e711c0939962a585889c37386c7328e791c3b1cecb058e1c9cf3384470d4e718082135ca1c4e65999639947624e679b9209447314e658e363834991887e81c33b6c74f80e11c0d181e02586069c3b4c8c75b4e1b99963ac4b058ec49c231c6c88c887e9c1f135c0ce80a29c1b3b1439d8eda9997332c26a85291bcf1d8c75d4ccb87f216a466580fd0375369636b86d11add332e2d780870c8e332c1ff804f2c3610141778e371bce389416885191941368608c886d880a0fe4aa048038e9a1afa027c4a52aae021c43686d5009e54ec4014ccb8cd21a4a5d7c0570dd209243ea486d975e1b54027886c975f1b5402784a52aae287e50f8db7094e36ca36ac1010b52332a329ce151cb60ffc20195e11cfd125e10794f904210b2e0808e0c84370794a01404f894a013c36a8087008201ac0518471080a16d40f3810101fe02dc013821b0636532a10dc087080a0fe410582110c9a0b0a027c21b0cfa013c749867d03ce194c6d78e5b010e536c7368249092d013e10d80870596536cc0b8baf0e7e1cec7429323009e3ada5d7c5af08e2079c2d4874d0b6a194c37e808729b6013c75c42cb8e963a445d282cb1d352e9639f873b1cf24c8c74c472b8e763b4a35cc69b0dce1ae236ac21b174a36ca1a3c73b1b89086e238874d080a16d43a585af07fe16a420181e708ce086c31984ad175e36bc37e862b0caa19cc1a3805100ea01c403584991b4a0e4c1798da11b56371c6e0836f05b207946458c8704421b543959498868f086c25681e7175e36bc2528e0f1b561d2c3a684710c5619cc2d785a90b6a1bf46e38dbb010e0ffc201849d1b4a0e4c1b78dc11b5610141ff82eb1b5a092c1a34e0f83ce1d2c3a684710c5619cc6d78087080a16d420185b30082083c14d8df1287252440888027019e383607f80b69be33ad407f8df11cd639646f0c6eb049601743ea4baf843612b425286518ca21934307863308ce0d64a8f805100ea01dc0358da51b5636ec6df8dc51b4219747098dc10d360b645d782071b8d2ebe0f286f906de1834565c7df044109a62388087080a16d41fc81e70202028c05b82c3004e0c6c105421b8cfa12941348dbd00d6547c043867d04d236f4252806b0082028c238874d0b6a1d2c2d783ff0b52100c0f38daf0dfa18ac76186731d6250e40d08e15071a39fc1b2821a8e6f10142da84030b6603fc08080b7004e5dcc08894391d6119f60f386472d3d09a62528087080a0ffc75882071d86127470a826928f6396c1b78e131d7e39b41758249068f0b3c5d74269840e0ffc20180a1a8860e4a043c08704d21294a218269068e021c13680a11b6e3a942568ea32ab63a32134cacb010e09b41a3867d1d4a39a41348e7b0e6e08f43ed8ea91bc252926f6c05503021f1a33ec1e7010e36bc328826904da19f47368e650e8239c233ec1e7010e36bc328867b15961cdc134826d047a37b433e808704da09a40f38daf0ca219ec6f685af07fe3ac425e8e05afea38ca33ec0771c0a383402a867d294a3a0ca648e7c9c0b1d0470d95f32876224ca528ed329923ada6f6d35f1d62538473e4acb9bda0d1c043826904da079c7468e791d2636bc3288aca9bdb0d1c043826904da079c32998171b5e19e473d98271d493786449943b000206247164daf8e9a1d2c23897c095971d0474c4737868e021c134826d01421d343a581e71b7a36bc6db84710cf61cdc31548898e9a) (ReplayFast.packedGroup 6 0x1e64bd641ff807a07fa444c6230c3a185431396570d6228d243ac46f08e2129430e86152f621a3c7b8486d8a7a0cc44e648358e0e4412415c443039d1b6629486d90c461874512882b1062287436d96b8905714a436c8a25143a188c30e86db0d9e38da36cc82b0db211c471684a70f3238ca36cc6d9106311cc23a85f90bfe16da36cc6d921f520ae2378e2921d217dc8704803854e60123ead2cb01511e66252861d0c2a1a3a39fd2ad24e917f617e92f68bef17f42fb92ee8e6f105c23047058ba2287236cc6010bea17ec71d92ee8d3f14f4241454f8dd61f5209cc60f0c321b0a060c069291d021602a8084811f196c0208139011e129408080ff1f7e470487090110182460c2a791fb08961a7ca8e820b041e48b430782ab2d32133c5d1454f80d24044870848f2a36517c83f94d7246615dc0e0854e8d3f010403480a3202243848e0839508961a7c83f94d703822c5420c94c329ea08ca34fd3530e7e48ca060c0a700820b34a34919b0fb207043fb907f2bbe546c91691fb2b72112c0604139a38209d48fd826b2306023c07f90e12022112c3409510811f196c08080ff1f7e47048709011014e023c135809f230607cc0df919a811f47040808fbf01fe404441a922f014e017c870865b00821a7c04786d90e0a460c166946923361f643ee81c10fee20dc83f95df092a48b42a59611027206d2382ce910cea542411b862d0c9a0b2491695df0dda1fdc44846d9a0223a440df919b262a460c33a95088d3f404487081f3037e466c8c1867500d25a64051815104751a2631a8688810b00bc0c0825901091a6e19287108cfb01549e24653a152432412a8f1a8ca3106c44b4637882a1acc2df87548adf43cc864826121a9153e2a98b1c8a4701a480e823d0a9e028c01f950d0a45153e7e590f3047a474c83480930a9e54c4105914d04a6481ca4781952092016c844454f847a0fdc14781b52eba066c8a68253240d148e0348fcb203a43cc11e91d3008200fc8a69049036a094c02d83f7240e42241be96ec88cb1a7c9fe86be84d309a4600868117cd09a634186871af1038601e94a88053038401485231bcd0386aad8028810f21fc762404f83b258a2014c0e1009e00a43548269010e15bc7528e931b7a18dc23281011d06153a2b7c67d1b4236da043c08701c25dd2043c67d04d2382c043856f0ca219ec03b869b26a919467368ebf080a0ffc72d82eb059e194c24e8eb08adf09a4328867d1cda382c75f804f010e10141ff856f1cb60bac1678bb10d3712f475846518cfa39b403d96a7049215bc72d454f809e16bc1ff84c1296e143607f961b1c6d09a6070977504d2382cc05426984d21432232c04f0b5e0ffc43a426980521aa404384650a9e010403584c101fe21b413497bf041d153e232865700521b9c317804f0a9e36cc1318689111a1b8c3288e550cf601dc9aa84bd1d21194616794fa8adf021c2d785b30cf651ec03b933906fe4d549a284bd0ae9153e23280290c5e013c043888b0d3615bc6cf92951b8a153c99d888f294a20c439d82211b8d153e02780870a9e368c3038dbb097a19422b7c04f0c5e222c36586a9010e00c413194a5111e224c99d943b0ade013c043840507f20b0c9738ddf0a9e372c1a284b88d3700a4027862f1116119433f96a7294a224ca1d869b1b3e37546f68dcd093a376234dc04f0cfe5a9ca52888d113e119432b80290dce1a6c043840507fe1cdc3cc86d90e0a12f46dd479985920b3ca8b8daa8e6f021c02794a500621b2c2328893287615ba382c6cb0dae510c1758bb08adf10141ff80fd2fde020c17780532a2e37a2232c0290c5e03840278e8d1116375c23294a5112650ec0808db7006203f404180531bdd119607082610496098c73d8e5708ca36da014c0e10ade3a340148ea688cb517c2328dfc8cab1cec7554029810e00a46db951d053657dc6eb80370caa3a94027870509da57fc415879b296603fc6f74029810e57dc6eb80370caa3a94734804f0e9a098c01494a51d521c14b0184ed1cae57fc9e697ee8053021cafb8dd7006e013c447889326761e64a1d802901060a6c00180ba8cab39a4326804f100619546db87371cae14949be47378e9a092402b97ef0f0a1b8c18b93f31d51195604395da8adf013c043874d0e96079c238867d0ade3a4c75e95f70c9a376c6d7862b1cda00dc72d86550ce63afc16788891b7a010403584c10e6e0842444c24900ae54fcbf7456f8e9a4f8c2b746fda886384a2b7c1e70dfa22246d7864d288613042b74889809e16bc1ff88311ca209446d68875898203fcb0d8e249063013c2d783ff0496098c6d584c10e5703fcc0d46fd8dfa1caa014c04f010e56e441880292c011cae07081e71d2a19345d295288dfb11c4027874d0b6a16bc2d481e710ea2224a3394a50c9a36bc37e8e811daa4c8c395488988e21d342da85af0b52079c737864d0dfa39d47088e1d1ced21d60278087111e4cec43a8e6f2bee374c01b95ff09da1c1243ac88d0dc611c43a685b50b5e16a40f388751d9219346d786fd1cba3b54a1f8e19093a3ad243ac88f267618cc02780870dd62fa425e84c11d661934382888909da00c49d348318e9a5e9a382c74d2e8915be6df82631cdd12d608081ba88bb01a41be80ff065f5bb411940e181c212d4197845d0e8239f222ec32f096a)))) (q (q (ReplayFast.packedGroup 6 0x12fc36396e110da414a4e0ca4d0e1a170c19284450a720ebca978313138227aa6d7c58f011d36b61d78709081e4c9ca9788cd07d2590a6d1c025002610840698da1825606d2665d6452a0d2e963838a4c88e7188c30a847308de172c06a850f276a1b02522d30b257528eea7a957913d528d6394917e932710f44b2c76308c114e629c890d12ca264c4ea496582262594b1c85a90b465b7c52687070b96189c30a870f083e06d429c890d0306188c069886d0d8e28d47c149658a72243408986150c4e25942d185a90b965b7c526811713aa107c38787071475290e96f931c9477188c30a81b501a621b43639104946b044c29c890d149a045c4ea841f020206d24b2c1130a722434526811712c91cd6215873494470f04a794993822e29324b2d63913a914e60898539141e12fc51a85c5144627ac21283a312ca275438487252fb9259651a85c50c46185431394f9132621b43638a4d0e1e1c1c50e921506020f444b24a23897e28d42e2862713820f1418c841f2cd9270650786230c3a185431389d50e220ebc3849327118e1df43a489c107962594341965693831db490f44bf8b9612fa407c70714391cd620595612e4914e608985392b92187431389eb0e6a27043988725101d1cd69818417079e189c39a49c18c3a185400d80130c4e06841e783c907a6275438889eb12ca08e4108870911121cc439291f504aa3e3a444d12f223e0924798480f8c2a189c4ea87110e120e7490e473587f659b229cc1130a72106c0dc85a329ea293430a84710c4e1c3cbdc87348a73023c5118a4d1382250c0d686230c3a18543138a0f0b86103cb2b8525146a222452195bd0bbe137c46488cb101e212429c84f2943b103c9414a1988264bcca2449c1822618543138a1d1432283c1e787111382293250ec47108ea023c51189db02261854313947f149a1c3c39a4a19872a044c526847108ea023c51189db14aa185431387072c2e1c3c463877d0e6a569c0a892510aa6423a4edc5e72f0d27061e496330e6b27ac30e862708de295439a872924f6413c29e9232934b58649e544b58e0e12d24cbc40f2d1921b635b89928f3311c48788799094e44020c9c19325dd12d638489cc8327100c1fc80291d7612d44cb81930052393c2378e9f10da381a0c9c0291c9e11c475783ff08de06740c9819f19063a2471d832d2fea16044d2499786ae067c1a844b58e0e11bc74f863b00520fe42018997139a0d444e084b50a9611bc74f80291c9e00f42388eaf0c3a11d40708827105e432c3bd81fd047a227473182212ace15ea4e0c61d0c4e29244dac72f1bed269630e86270e5e37dc4e844b588e23abc23783f9096a320a4cbc0291c9e00940098325066204ac703498188e611d476d85b692b34284852445b88b6187430a892b8a521a3a329c0dd0d81116e22d8529011e27cc51286d903e623444d282ff081e1b4429393891431116e329845b08c520c64188a3b0d6e265a418c6b10d66260222dc6531256116c1ff883092570fe441846538a52194a3ddc5e30ae5194e047861d0c2a006c009865307a60f3c1e48959042208e485d81f30bca10f4bab978c8ca7023c4da88fb23da0a9407e9613125607cc32983cd078e27044ed842f0f75194e04781f30c2a004c4ac8a1d0422194a50ec1f3125623ec012801b099e276c0b481330d06416a4dac1010549228e8e69127055a3eca361c50b0d8521d61538ccb02751ea621d93c081cf029c45187a901cd1e8e2f29358892f18e4c01408f8f32023a13ac2a92a8d02ee1549804811f11bc13a80bb092e08f443a87a3094e48b40808a1d011e1bb45d282c1132d1e8e3d1846f04ea02ec80e92672d8249a428c8a450dd228724d4c4430d391e8e07f887484eb21d40808275136a188c30e87990db649a213ac9b504ea13b405d8497047a21d423786cb01fe1e8c13c827305da26a480890091f263fdc7ff813b00ca571a4d4c6cb0a32465c4d447a3817611bc7e5922b203a287401b805f014e146416887a2936b02ec23784a7238202ec25388750c46187423789b50db648ba4dac46f0dd603fc808888d8a32291213ac6230c2a1afa05dc49710ea11c4237922304ea462c13582732396450c925803d111a1f343cd80ff0202405c7e280a7054e02ea446c471136909d643a80ff08e209d48a1849710ea405c446920104f6472c92594690fae4d9c4dad55102023f12446c471239611c480b888d04ea450c43a82cd136a0e54238810121d63f1422582a7142a530c4cb4ccba7420c22446c4710d021e649254631a596554213ac471092e21d4311861d04ea09e4900924b239618c437586db249d18c607f90eb0c62405a291c78b031e412224bc0130a46006c30a8875094a125c0514523894a187430a84710a46223434a924a911b11c4291914308de488c01e8875020203fc7e291cb1996405a291c46f0a46223450ed1d3094e4702291c4a50c3a185434a887508e211bc08080ff0a4628742539801227a404401a8ccb814e0a9ca8c9550943b11bc915914d1f96407401e80a7054e546409d452390ea006c252846f01fe040430e8a1d229a08fc8c98523046d2e96238846f174a129cc0082ab24592e968a682a924cd2b2e1538fcc943b129c12b913c91230aa43748996911b129430e86150d29222e8e084a9239521d6237847110ea) (q (ReplayFast.packedGroup 6 0x6e1e295228027023c010801b002658a2237c39505c5116e2059586811f1b64009c0130c3a189c047845b0afe172463987150e5e11bc9a085e513ca4bbc25a8ed888df006c047801318e6116c2bf846f1492273452893e708160ebc4c483052ecd11be04787990c3a185434781f3002631cc38a845b0afe11bc23a89d114ae11cc3858681145e11dc91c447588ea178400d8429011e1e640f9801318e614bc391953d19da235499885550922272223ac08f08b6004c639857f003624e449e8981123911c63918cec811f0084047801b03ae24e44a68265ac9a21e2047c0131382174c2398a2b0036023c51f85eb10ee4ab43669275135a03d43dc89e4811f023c2e9959f0035023e46c885f0ba611cc51585ea8037006c23884750026023c13289db141227f43cc8021111a280a132c01b124a17dc43b92ad04ca4aea2fbc01b124a178404785f70f33233c00945f78042006c9c58a02811f006c4f9808f004223ec3b38798811f006c4f9808f002615fc2fb48fb8036004c23989f913e6023c2f48585138225e449248f981ea1ee2472c85b108d233e2c1845a911b1c8c288c5d90a5e16ec2f58877255a21843ae87590aaa0fb428845f780362824009861d0c4e31cc39789bd0e2a280c391870b1db217dc94e48318e0e170c467471790324c72382c0f508864d1a311c40b075a113a14ec6d70901064e20788be805b5214ac1402b8bce20aa009c0130c2a00ac0108e0b08b6189c2c5870f0bc617240c9402b8bd21c5c00d801313e61c1447d81d9144a006c4f985e90c3a185434796c10eda4434880840f0dce5ad2009c52900361dac0108013013e00ac26b90fa8057187430a869100365b0401581d9142a0994adf895480575b04487890311ca1b3cadf4013ad82004c29480210056382c292802d243609940ec890f0d9e240a132c01b142a1b3c4fe402d8ba6006cb608a2b0bd621dc956802d03b2062450a89fd0d9e3e32016c01b11f2243cb8789028057382c238846f005a00ac26e402d89aa43ea015c01b0a52004c25296c108e211bc26a876b2202443487490f11e3e437413280311c21004e00d801307ba187430a847108de1a4426e8529005605942c4402b802611c4237861d0c2a1a4426e85291c12006c010829d1c1e3c7c880826321a5004e00d87651c06129423885290a4a1354009802b01a65774418925e8057188c30a84710d7e00b492f4013847a384c311861500263dfc01586bf1f0e00b641896851b4500ae07e8f571dea1bac44640138c2a004c2378e11006200ac016802f1f86410c8a080d3068a084a708c0590cbe3842709d6c108e211bc9448f8d24c6491c32d80590062384604187852196399424a4e0f894a006cb60847108de0a7488690e921e23c7c0188059010650ec44984d5220252948694e0b80361d92701c23d094a55b4138827708b60084b60847108de38247018e0b03b2243c48186cf23563e348b39263248e47cc0328305279d382e00d96c1142a27f436792789c13006c3b54e038036116c3b590fa8037380c00d86230c2a034c96e86bf1c11376606f8dd89c13006c30a80132a0e0b041e983cf0421380e00d84190c46185406992dd0d7e54147014e058d7e0b02701c01b0c46185406992dd264a368ca3886bf2c8938062dc93b4912310e44484dfd87824dc26f9c5d32b0537be21a97f89bdb4034b9391f29bd34a5c8d682cf23e9376685f90b288c31064462932f08c20ff4a98494981a60af2448c3c12a95006e6ec80210c461854360841b0c3a006c00992dd10621d8c44b88911446118c8f79351079a46a41078949047e4592448c6150c4e1c3c31186c12d82004c10984b5253247dc8b48891252537363b194ea849f093c6e6825304ae08fc8bd4dcd9b9a09048b74969a7024e2a4a6c9390ba64e2a4a4c9691292253435985d32971379ea45863696570f1c5954dd988b618046ec4a0f880a283a6ecc5c91bb1194e32986be9bb3116c6ec85f525dd377e98584489bb7170c29781172b45260639185d919d9064e0c989809bb30ffc1fc84609bab095411f82571e7d374e88a912304923c926e6d16b048a46ca511c4171445372e899915d049644826ded4072e5136be319803d04ae4ca2415c0f510552e9607a81ce94bb105452ad7612575293607a96ec947710a4b7149e58e4a2792507c029057d14de29b87f893d7103cade49d5875a286214ec9d5053a23e24eac1d92f951e66237879921d125e62de85d503ae17ac6b48a0310f225e446194f9289226f24a1c4910a3524362c490fa8e2f12946d744fd89fa113a29cd21710f1117e384921e804b0f0422f40218e2e283c4868539149a004c01280210036106cb0a96e10b822754463885b0e0e4bac52a9633128623049568a3a93ab29343838717141e24345268013004a008400d841b2c2a5b84311861d0c2a189c45d965929f251244ea490d8ec624324d8c725000924364868717141e106c30e80250036189ca758461128610e439889eb02d21c94099909e8e2f10ac5d2871713aa111429c86150c4e1d9c2078a4d0e1e585c82b88cd024a208cb5f89b10899270623885e702a60594bda49b18e2e275420f96150c46187430a862714ba1afc18282ff2cb226c4436c0d325f51c5e19285390c461854012801b0026189c0108a4d0e2e1c344e0812b1b46) (ReplayFast.packedGroup 6 0x59e2d785b303a1018e44e84951cc6018c9bd8e1e810f004c09c80851d8a01bc757806d0052393c3a6874b0b5e16cc334808712ae50dc3158edb0c5a191474f81671066227473181d1a6f608842bd4167807a4cec9b380e102831c340fe40878052021c7274139810a3b140378eaf00da00a47278be5010f09c413d8e631b9239dc44e802f2ae9021675d806f1d5e00a4727863500da1d2c04280870442398c09c8dc90282129c74f93b9099a3b6c73b8ed10dda0aa40b3931106b6514c3eb93670e1207e20b3c0291c9e39dc76882a9080a0fe415f8e6307fe3b5c17582cf1825050603680870442398c04280291c9e18d40378eaf06be19c476b95bb1ced04e603680870442398c042806f1d5e196c0148e4f0b5e0ffc01784ab06be183c3388ed7027256042a58733070237ea09cc0291c9e1d34419883726ce224c438868905361b9c3608ed0810f021c6e48edd010a04e4731806f1d5e12ac0148e4f005e196c31a944f0e520504ac093a5273d050614d867f1c1a12ac0148e4f005e196c31a846903c61ca438f958110664d9c44381fd0d5e0c9496c8ed082771c94614413980de3abc73b80130956196c0148e4f0cfe1d2c09c86891c1a1bac3768ed706ee3b4209cc4ab0052393c02c802f2941028625580898e4a2f22043cedd010a01b420283ff0342021c033808904de0df4a1c8233149a50b2044c06f1d5e398c03280850052393c31a874d080a0fe473b80890a763b5c0508e9f0202378c15e82c52a6a04ec27687c9027256aa050c67f028102260378eaf0cfe129c0a08e9e810f3b740378eaf0052393c20283f90b5e0ffc20185b31c3e15ec2a980871cc60e4c440836f094e3a7c2668e77057e3b441548c30810f01bc757806d04de01a45f280a3094e010c74f40858052393c12b8e7680df00a47278087010a3b14122806e810b021c1a08e07047a021476e80291c9e0fe41ff84030cda50dc76d83570662022474f853d1d7650bc39280a119a10226aa28eba810f004c3a6874b010e0224762866d0c8a18ac008848a82834ee470640899d76021c0148e4f0c6a050470380890f9a226c0428edd0dfa3b5c0e8850902ce378a0e8c67f2ba638320b3c0291c9e18d427685071da20ab435c41418052393c0438ebb0a2e183c32587751da213b40a08de3006a0ab40fd83590f9a37e43cd94b28283144c04340898052393c01c874b03fa18f419294191db5021e75d80870112127470f40898b5e0ffc0968dfa810f3a7c0148e4f010e3b142568dc9296e3b5c0808de3093e19ec7318e770dd60b3c06840878052393c74f803d1d7619b4a178e1f010e3724a9c95131bf23b4473b82750fa250ec052817d1c75021e3368e9f1d7601b40148e4f07f2100c035827b292250dc70383572c0e3b6a042c2071d7501bea218e6280db01b4744806f09463b7439e87151db501be7448ec50e8221fcb748eda80db01bc0428eaf271e01b4762887f0ac63aea036c06f010a3abc33d806d07fe100c75d93772f9a0e32042c01300de07a40438e890052393c3a684050e960fe420180851d8a19bc31586430c8a19049e48edb19063b4473b82bf065a0aa460c40859d1200a472780871b92096401784ab0c6a022470f80850f0e4d9c31381fc811301bc1c3887e80df0d6c74480291c9e021c6e48259005e0ffc2018e6307160e24a4a8eaf28a61f5c9b380a91db63aec313856703fa44d431a8ec480db3a240148e4f010e372412c802f07fe100c036835b011201bc731838902ce01d475794530fae4d9c0548edb226a189cb868ec480df01b474480291c9e021c6e48259005e1d343a585af07fe01bc113807700e608c411681d11d5e4fac0a08ec50956196cb0d8bb1162e00849e341419d1200a472780871b9209641fc84030c8619149e48edb19060cb45df408987fe100c1c58073071901b674480291c9e021c6e482590e9a1d2c2d785b300da01dc0398eaf1c3e022476e857b06ca154c5e58d1b0456320c25593eb0c8a3b12044c74b2d8501b60448edd00da0504757406d9cc6199c0448edd1d1200a472780871b920964017874b1d765ba476d80a90f921b8c0b9952b1c3e01b42b38df90e720b643388ed68113398c0288e890052393c0438dc904b200bc3a680890fae4d9c0548edb0f3201b403a8df91d5e1b6445b861d1dae4fcc14147999d1200a472780871b9209640178e6300a202243ee943b1c3e060403f46d9a59a320a043ce891d76021c3cc86d90052393c73b825307f2100c38a8edb06a222f413993be917b1d2c1ff840307160e243358de48e2b1d2c38a47998052393c3a58325065a5c4476d46d9810e1d2c36c87158c861c3a36cc4a31dba3a2439e8eda810f3a2404386278052393c192832d0d923b6a043cec51d76021c1c88eaf0cb600a472786351d1239dc129862727723a7c01e84a703fa1f449b3882d111e4e9c45e84ed0b563b42313cec51d121d0476d461d87fe100c38d838b27450d060148e4f06823a241298e76868339dc11e80291c9e095411f8dc90182398a162ce9f1da200a472784050b6a0fe42d48de3058a143c15683408c2b0a3c21f84068bef10041fb834e81a3095c15395e2818f004c06380d0896b004c066942a88eb11d454083af14f911d61da83bb177911ce180830718b1023e009864d27b5008693a92af2721))) (q (ReplayFast.packedGroup 6 0x19f209dc5bf0ba657ea070c52f0167170cad140438086121a036c06d18361ac4612406d8d6e1acc67b406380c601b46f5408987425c1a042c03f281d01be33782732d3101b6031808500da582c758406d810a018c0148365011201b403d828100de02ccb0585af07fe1b845d281f31c6102ce050840507fe0bac5d880b303a23972059c02900ae08741678e4b06f603f46ee406fac1612ac050840507fe396475186fd05d601bc75a406d80da02141b280890dfa1b5420283ff05d602840148dab05023704037c6eb059e2ee2036c06306ca02cc1038089014200a4070806f050601b46e38e611c9a3b5411080650a9d01b603180e101660d9404480a1040e01bc1418085057e1ccc03685670f6204ec6f8406d8b5e16cc03642bf80c60384059836501120284103806f05060214b05840507fe0bac0508e310f62396409d8eb5059e0afc5cf42838e9616bc2d9960b1d724c449fb882880df1d2c2d785b31b6e3ab4141931100de20a2141c2831c5a395c20285af07fe16cc1758ea9059e2e7c15f873305962a3c0ca81a10ae50b2e71685af07fe3a8c3008567182207340ea8b22857f16bc1ff8381078e0f2c0e68c07151e074c59140e181c202ca141c0291c860aa41538ea72dfe375a09dc0291c8a0aa409d4207840e582c45642218552582c09dd80d11590386031873b2c160fe42d488ad1d6e51040dc40b386ca022405085af07fe038409d80b304421caa059c5af07fe02cc71642218e4a0d9404480a1289d04ee6d58db70e461c944ce40e1814200a40708dab1b52371c6db863506be56eca2340e1814200a40708221027618d4319862f1c821334724422180521d2c2d783ff1c7a388cbfa838102024c446e886091cb904ee01485b50b5e16a42d9813b298e0d7cadd86711c9504ee3a585af07fe04ec71697f5070204049888dd70c123aa209dc5af07fe0d7cadd86710a1903862d783ff1c7202ce07f961a814300a412b824b1c7902261b2808500c6088414194430112371c19782211b8e00a46d485af07fe369cbfa961b06fa02cc6e086eb0c12367c05080e128ca36ca050c029080a0fe415f821502750226031836528860214141822105e6022403183f9014207cc16593050ec90b2e031822101420ffc2d797f506fa0b2c1a386010b1d0d1e2d785b30ae2346c3928eb8859702841fc85a907fe16bcbfa837d00e6152ca2d81b88143018cb058e3081130d94031808505060b2c11085af0b66510c0448da705e638e4050837d0e4615ec5f24089a88608842d783ff01120df4bfa82f32c1636ea044c2210b5e0ffca3d808905e6586c0f980f52b890bce2558a1f1d5a0bcc32a4089a8f60b2c1108dc701120cbe50f82f3068d0b2e014825704c636a2050c0291c4238e46d38e2d04ae0282141c013080609bc06085b306ee0444034810106da08840f4874d080a16d42d783ff01fe0b2c0138093065e0e1ca8b93d10af60a0c45686010b190a0e2d783ff2c360a0a1c3c2ef045e1b6a197c069080a0ffc197437780d209bc20283ff06ed0d961b2806286ef0df40ca951b27362934119436d802609bc060806903d210142da83ff080616cc021845d059650721b2d60b1cd50d060148e3e85e71d2c32742c5aef2206a141c0291c4238dc71986091b9d08c612b823f1cb508ae488891705ea244a10ec5b50b5e16a42d982cd1be908560148da9055236fa103c029080a0fe415e9465141d03866e080291b52095c01e86330e9a195ca528daf111e13b499d936701c2551c0fe829b0d8e19243858dc4810b02140b3c2710d2d021603180290e9a10141fc83ff010a19b4103960b2a721a5c34782f3047a09ec32082bf1cd6085475a8e451cb23acc02b8166842b00a46d58da91b8236fc16786e90552304a103c66d19b107ee02b953f2be107e60be949a82cf0aa4345408785522eba042c0632c161d349f98063010a021c34b85af080a3ad41ff82eb0b6615c41ca8765028a07dc1b683cd07a6059a0fbc1f70dae1b3c66241f7996e1b446ca41679cd612440b382cf1cb1059e5568c872e5631da0a2cda51ca63282043c0851cae3ab433286970052390c3a6840507f208f413d8db71cd200bc02b80871d4e18e4154939f0f921b8c10e83170592516475440878c821b0435f850b057902162d785b30946021c037c38100db582c2b940639d76018c0148e4f00da372412a8e7680db0214762806d00c601bc0148e4f034239dc11f8e6302ce162a09cc23f1ced018e03180851d8a01bc757806d0052393c2d785b3027219ac11084a3010e398c1ad83810cce514c2b987d7028a4d9ca6c95450c82320c76881fb0202378a09cc0851d8a01bc757806d0b5e16cc76e86630272059c2b88e632a7605160378eaf00ca018c0428ec500da00a4727827b1b92320c73b802f0c8a514444c8e071bc60a9c0a287c90dc6087418b82c90dc23b5a0a2c0291c9e1d2c31e81f70d363b6a09ccedd010a3b140378eaf00da04e470f8ebb03f209c413d8e631b920514a4f8e0683f3021434b8ec482733aec03681990b15021e3a5866b0e5d018e031854b010e398c2238df6810f02147628063010e3b5c334854b0e9626d2043c6cb042a01bc757840507fe39dc1758e8680c70214762806f1d5e01b409c80871dae197c03188390fbe059c7318065062e39da0e8c6d717c1) (q (ReplayFast.packedGroup 6 0xd441ab8457079e5b148fc90d3291e1c8c44991dd0afa278a126c61f047a185c0f481e7222644cc22b824f22461a541268f2309b644a2120c4390c52187c398843b13360bd411e843d03d2006401181e70db6090c12282410dba5b148de91f923ce0f3c391943702d2278c26384db0aed1b7611e84390876266c30f861703d2079c22b824f1e8e51dc34a84db22f11b6e30f823d0c2e07a40f3917708ae093c8b5869504b23cd426d916c86e308c421d84390c2e18a40f386db06e21c4436e8973136e266c4a882f503e244ba1b8c231087210ec36e899b12e60dc436d861f0c2e18a4388871508ae09fcbca809f0d1d1c5620a81e903ce47dc8d78881059e29143a846dd8db608c421d84390c4a187c30b86290dba1cc438886250c2e1b0438a896b13661acc4d8471583d21c946f4459d8b7e5f221b8c6db046210ec21c843d0846244c48c891f122e0dc448f861f0c2e18a439887110e4a47d21b8c313051610543ef88dd0736167439283708b3b230445d92dd125d0dc69568805101a0dc42ce87148fbf026c3ef489b8dae038c3c0489393ce075447948898d9637b416882cf20091b6e11886db11124b74bcb488988724b74314861f0e62222435b80050e121c944db48898e12270a118c68907f2259444982310c2e1a2431286c11136149c444489b8c2e18a4388869b1d95224e11886170c521a2438886250db6224c36089951d961ac4293897c912708c430b86290d121c4436d87631db504e60f481e71cc604e47274231a556223c44982310d11224e1e6827e8463028426783f92efe0e5444940a183d2079c0508e6d1c7e091472840a183d2079c05082311c8d226644489950d6225f2449c95f128e254420a96da911f187c30b869091131adc3598a36910f221c15682ab225d221e7d682a91f6d22068fb82a922d11a6e384869a8f6b22243da917304863d5243fc0f505d121c60f481e71b9520e689b91b5054e3eea419cdd310533d1c121916a8fbf07a40f396048f6f1acc4c747b584aa08fc7a147b18f6205f40c190308f633bf40bb8f0887d706240be907a8563232446687e910460ac41f5844c8f3749d495093ae8f3304b4a00474d8c4a185c06e84210d7e5eca395c09b2f291c7e215944925be188a2a7c5db026a153a38ac2cf0ec11bf61548f9a8db71c244b746d98e1223c236ac709129d1ae635790ad054e4332357c2ad0556428a34dc70713951a2620d92fe864310fc14782ef0842101c18f8321019e023a33ec13f073a1ca421792d48cab579c0e1462f802a002c32a45138b861fe207bc513002734e407b801315ae41a466b8d332892232c42f862e84cb17442f540139a66004c68a85131a72076469785d104ca0e02313c135056903de3138b6b002634542898d3901ee030c0ec8ad713da03341658595191e035469385bd0a2634e42e98d2f0ce3521493a4595888603d40e440f78a2634e40098d151a5e174407b80d3186a103406a8d270b7a5eea07bc62716d6165464784430a2634e40098d1513da034c06a80f5105630d469381c90b460c042de8bcf2d521b2c17780f707ee12d408481b88b2b004c68a859505ee034c61a45958a2634e406a8d270b7a004c68a842701a630d420685d30b29197e35b84508c4f144c69c80131a2a075c32f85cb1a4e034c61a86b70c4e34ba32fd3b501aa349c61a865f2ef221e232fc5131a7216f42ea80131a2a075c2f74657a5664e422dac2f7275d144e28985b515ae4f9c0098d150a4e18046978d27186a112435b86c51182442495681d324ea195c5b54513802617242da87650a25195e4688c8e8a272b5c30185e50bc62dac0b68d37026a144a2dac5b51a6519562f282cb01e2072a2dacc7319ae4f9c61a9449119221242da40138cae17a4009464fa8924cd49c540138ec6004c5b586550c9e2b5c0ea8657a3da34e2327c64f08c634cc1e78cd70e161b247c881a124f9193e2318d33079e335c38583d3179e0e5420d8657037251c42e59449118e1df43a480d304ba5d74327465788c634cc1e78cd70e16067c1a4465580262dac20d88971a5e0084647464f9a4e30d436286b722c9004e96e8d2713da100c69c8d33087a106c3178879118627b4a24844919ae30d49da80d32d5e168c0da81cf039a03b40094403883617240c38403037118be699862f271518e600e801706c918be2e88d2e88075494201961288a3103cab884508c57174c2dd93432891189e2dc85c91a72174420795fa811f0a3c17492fb011e0af20c6c18d0f6e113a30ec6d72519182693a8d2e8b6b170c29385291a5e349c68f84df0d6e11dc27945718bca505400981cc8a9f074c214853b8f6a070a289c54b0e661c8c848450da5624e42251c42b2c39117638483af2fb9087e017824300ae57d410f42b7856e0ae4203444780a6062403f440584920c5a201c0ad008a004a1c5c1cf07130fcc0dd438780e24d6a1c0c5bb0bd90df6207916325be265a1bdc52f0b9e155a0edc6a1016213aa009c01303b50dde009965e86db004cbdb436580265e721afc0132ced0d1e0099652865f004cb2d42f3802659aa0b0c01302c10b2e00994ba81d7004c07540c980260322163c01315cd051e0098146819f004c06742bf8026563a141c013058d088600993f4843b004c31540278026009a103d3550c3213aa0e8c0310952) (ReplayFast.packedGroup 6 0x1b562f4857d2cfd16be21a92c086bb0d740b4822b8afa07ac0f3827f049a08aa1aec35d0afa1d343b286170c4a1b048f7852711310d762be86250c2e1d3436087b703f71db48f741698afa1d94102857d06ba07a40f381690502026c1be810103f50df6484899a83f7185c312874d0d82149c0c3889907e622b48f74169840a187c30b868f013e129430b86250e9a1b040b491ef0a4a22620b4c6170c4a1d34360857d0c3e07a431481e7046205a411588ad07e610fcb0a8731113200148b291a91f0e19940fd435d840a15f430f86290b5e0b5447883c30e6225241ae892111ba0df448f435d91e20f0c1ca84370e4a0d7447a45af8c2e18a4388869b0b5d1b0e38489b88b5f189430b81e721a242bc11882a705520a6c7d286c32209081610286250c2e259c2be89530e9a251c48786c12c8d08160f581e70b5e15f44a982051222074c21488e318e609fc4a789471206259a102c5af0afa254c39c894b0bca185c314893f083e253c38886d5075e08148dc494b928e254c17b824d129524fe2d7857d12a6061c05c8739128e103412696151296256c14589948e734f9c2d7c5af135a15f62be80228b5f07ac0f385af01be1ce44a9824d04fe252c4a3895d11fb0bdc145842711f91ce62d780fd131d16be39c8953087a1a242d781ce8e7324fc4b1861f03d218a40ec842b11c6034c126840f0f721dc44a3894b12a21ce44b082f70e5a3b3c8058e7322ea236c16992c6927f263c4a9893f0205263e0f581e728f2008a49fc96303b2238c1c489c3031e529a47ed2750dae4afa473c98f03b2239c35b88fc92132674484893e9387073c0e583f3031e06d2102c20507ad27064ba86b713e9263e4e0898e9213266cbbe81d31211270635b8a30937b107cb0a46578cae4dba4dbc6b30b7e4ad24dac1d3272526ce14582e09363029c48b49ad92a624440eb8962933b5df4be3499b92425df450547b78f6e296a4cac6b7284611224c5c41508921adc98649898e4a25224c1c3b9101d25f6391894892f7585c4bcc8c1255a56824b9d055194925be46388cd0ffe208cad642d5883e0b524b5c3af1439257e2df845091e3107cbbf482983d2079c6e988f11051255e0c08f1a92ab434c78f824921850e162159313060e4b221c1c3850706101a4a6d4430509252687c960b222124f618f95cc927309eca9d430b892e0aa4185411b820e046a49ac0b10a021a92497c5bf0e124eb49934389839607242d183888fb701049a5458d8c0213542c64321887e40fc14782e9045a0c8421f828f05d21f6c9a347438e8621e2495c3af09f92496a7c9530856f00a415b46dd885e1b7248ec5d32b3d1a7e01d869e8c730e6cb9543ef85f20fba202c0570809003e00786388a0710e46fe40c184de03020e3c5e1038d076e28181da89831304a5b432988220ca2150c2ad054124661ce909885a70b641694379887e0de21b6c41f06d90c460eb831092271044ba54903860a5a3a1f7c41507dd08263208208912710bcb484889ab1621da27ec4fd0bd9143628688768e57222481782cd235515f620c81eb03ce2522118c74d04610b561e8977e84ff10844a44231804625d41188947060e2652120c893263908c6011822b0462008c4ba81e903ce093448981d703a6263c473809b0502187c30b892a8463246430b81e903d6090413f90b50e5608c4252939921b20b3c4b5824d05d610fc2be42419232008c4ba81eb05aa25cc1e1824112060efc12680df1226260c214931d0bbe5992481c2d512e60f0c4b7802312ea090448c896b084e113c40c92b1255a1cd44c5816512261b96af682d125750b5616a802306b60f64481896b06b6189430f81e90c521cc439290c1059e1b94885490386b6187c00881eb003218a400f857d0e621c942218e39068d0b56011897507960f444b9824112de008c4ba97f310324ab49588313084a2464481896b0e4a0b52481c1e9049a240a48cc39512321cac47349198776008c4ba4917806a4e5c9cf48ed9bb223b247ac3c307a2275caf288f4921f259c182894692071b6c48948fb813e163a479c6d323e521c60f4887111e645dc12291e691e708fc12b91a091e307a40f38dd3047e095479b4337872e0c4c19b48ed9fce3fc41678fe8919f07a40f6871b0e4a1c8c4eb8a0502b210fc1c948bdadf64aea45bd7b329ca0282456c1e903d608acb9d82ea913b17940e6489390324ac495686da910355ecb0b487f8b7e20160eb86fd881e0ebc52193268d734cd4bc846af8d723e8c35786fd1f311f7e18997368e2b16fcb4346dd827e4e1a36dd5ed2dfa4aea2bec8e712e65794489437d86fa24d2263c5d506e316fc2f6435da5ea277a126c1e903d6110c43f4241881610344b74231af2a027c4bd422b845625ac4cf8305136508ae0b4897505fe26520b4c2f705f22842011c629046210e430f873104820dc421d843d084607a400c8023049a0f341e7816906ba08ac2f084c71296238c392813320de0b341678aba898f07a40f38725098e23b40999065047e41ba263c1e905ea085c473813320dd0d761ae872503d245d483b8217122e04cc476435d9222238c392813320ed09360f3823107e650d41b8424186e208c421c83f303da079c4b9824112a20f341ae4241887210ec4cd82f5047a10f448f83f30c3e07a400c862903da079c398824d0482)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfe42bc8e8f1d16161c26284bb1b6115e61fc854b038a11a43d585871d4215e46dc84bb897619da3d5c3f90b76176423484b7097617b4233846d08d221dc43c886110b2155c268c1790a8112ee2dd846708da11a40be81830d860dea25bc4b71d4213446da44b7896e12ec6dc43f98b760fe22bcc06b2f7e15e23c8c1c50b1119de0e2846708d238bc71586771c4d1cc621e857d29a91a6e2dd846708da51c40898541295617aa33bc4b70b0d189627983808c3f071430f8a0c89e721e442c850a838b1eac0f684f3038a189449d44f389e6170c2c9c3f907da1cc22b9c46d08d61764408440388da11a420144f3838a291c27985a1126d13ce0f68677140112c646a962c87f311b4234846b0bb20fe20e2c57309e618049f384b1054a02e420d81ed0a52225c8f6933d0846164c423883f0d3607cc0e2459388ce11ac27a84f70b821ad44c34573896214a423384690ae621744208593142e12bc34091ec8b274b742584573896215cc96e8a288ae712c42e494d502261476233846d0b861502285c46708da164a258c67713f613cc33b85e30a16248c25885dd02ca27642b98725039a159c4a444b18cee142c49184f30afe23dc500816513b2177433b846908d615cca0a80df0a3a214429485c90b8612c22b9c46908d6108c22189a10e4a1b5c3c8450b8cee14a44f88a130bbe11a4235869b10762134367851a89e71eac0f682a50172142c2b984f31265142e28585271471142e0f687b50a1624c23dac5c929aa044c0d685e10a4e18bc51447ab8a4e19dc4fb93e712ee284c35a846708d617143d584488a1707b406e867708ce248c48a82a50a12142c359922c8e2311b423487108cef187c33b474d9042151233bc7b50cee28f234dc46708d21d3234ac0630b6d19de2ee846908d61a6a0e2c1c5125115ce2e2846708da11ac0d685e10d290d662b9867706b11f6e233846d28921c349de44038806557a3dbc84d10ad12c6233846d08d220fc42d85410226045c0c19639096226fa3dac61f149d07164d181c514351d3634084ae838b038c0e2473f85fe103ca04473988561cc623684690e4654f42ec96e68e23100c43185568dcb112435b86d99192212427d46d58e7e215a361c86310b21502279c46708d211ac4a285c50d621b3c2ee84f3109e146a0e2c46908d6177c96181c48d375c3c36792908d2b549c27a41358bb606b4236846b0a2604d2344c40f263904d643181348c5f119c236846b0b86050e38381428c532044b6e4625835a291c2f085708c3f119c23687070b864ef4b0b4617881e5a1c39e931c87f31fe41fc45718b8615c22d0c5db08da11a439185552662235465245938e0e170c29f457188ce11b423587070a933c142d0413588da11a409a855687f3218c1fc45458a8a164c2a4421f86de087a283c31907865a0cab2802285d710fc11182eb048210041ca8792896b4ac495686e4880711ac23687f887f31c8c2aa437d8dae1eb21bbc42110d90db61d183a9073a2ae21aec1eb29c602da1a7c11d03d50cbe2f2811b82360732179c5072ef50b2e20697d6858f16fc920958c85070c9438486c921b509ae07a82ec849f229445392ad11865b2a118c6cf1a310866166805d043108ae13587da80230044317421d802215c20f6c011080507ae00884b4818f004406341e980220dda0f3c01106d905a6008832e82c30044179411b80220582067c0110595032600882c68147004406740a180220322030c0110505009e008821c80470044013401f83aa5f8200cc06128ad00460088169047a223a008c169004608f400f80190022079c11581e92a9214a4051401f82d208f40f381e9004602840f6811b07be42ec11881ed0236008c00881eb0032007c1be8441068d08c60f6811b004605a411e83dc845708c40f6811b02d208ac34d41ed82d208f40f481e7111e093a011c16900460ee40f4816903ce0d74127823d0c3e185caeb88288047189430b83f903da008c4c797b301ae1afa0f6c6d507f2079c1ae81ed024a0d3a1fcc1e902d2079c1ae824f047a187c30b862907e60fe43448695013a1c3c36187b48dab26e40f4816903ce0d74127823d0c3e185c34a809d076620a2361c70713fd0d761ae86170c5207b40f3841f024a5a8a1aec16902360d7411582310d370c0c508411b82d208f430f8023083222dc08d435d8c2e18a4388835d02d208f430f81eb03ce26e434d94e50d8644bc0f8940512e91a6e1ae86170c521c44361816903d2079c8979173048a478a08dc11b08ae1a221aec1690c2e07a431481e706ba1c4434d87b48d8f06d40db83f30afb168c0e6435d8336111408d8767049b17245ef422b82d20c04118420584aa3d1209cc2491e65046e09c8023053608c408d413982d207a40f3811b027208141238253224108160b481e903ce44e411f91808273046c0b4823102720c0417a899f082a09344908205119e58b446988c322c627fa102c169047a00440f58019003e0f741ef843f068d046e0b481e903ce5b14438823d0c3e185c34a84db23b900e601c811a82d305a4115820485ab16fc2e89492840b0d742f4857d0ece185c314820506ba1b1c16a87110d3647da363c5e90afa07ac0f3827f0c4a185c36a87310db2107cb0a86c723de239c4e046d98c2e18a438886d923ed1cc62f4857d0ecd1b6636c81d90d85) (ReplayFast.packedGroup 6 0x16fc26281e98b7e119c23592dd06ae51c405c80d3019a07a21abd2dd0b7e119c23583570172011406981e9818607a43984357a65a174c1ab869b126d0d5e2d1811308d6059421e947500565ac406f80ed02c20fe44f08a3d06ae26aa1fcc4d10a3a271c36a899886fb16fc262837b06fa13441fc81d9124626ec2f3841f080258544fb84b7037606d42d381290a8112de2df80b901a61b944bb43f986fa16fc2e983f886fb013c500437b86fa0dea234c5390bd90df62e9837d145a11a452385bf08ce11ac25b85eb10f2211442c84f50aae147225bc5bf140e0764483906929f202e4372898c88d3174c3128a4687f313cc2f6437d8b7e0df448392dd2c2a281c20f81d9096e273a1bed4fd06f7273c2688a4686af10c41be418b897a163a0a1c1530d3a1dc41fd83f302861b1c0aac1b9019a169408885928287048c08e8592809304d40e28a530092050c485818b141a07142b98a3306f60d5c0aa87b5149505560e280b901a616840aa4357838a04942a4418b838a04d45298049038a050c485963307f1050e0e2818b141a0d5c4c881431282179ca3a843d01be07340ae81c5149610f4b58846908d620ac0f58a41135e51c42ee86d7022614843db851c82870714233846d08d606b42f092dd14660dec35b8811108613ec05c814286af07140c58a0d01ba0d5c4a081ad0bc2034c0a1d2e502850d5e0e285e728ea10f40e68a4b02ba03741bd81c50b265abc1ab418b838a074c0c589410bce20ac4d785131322108406993b5149606d42d384d113a60484b5785418b260e240e780c907fa02da289c40f0856071417b844d10324ab493a8a408963224c40384b082870714233846d08d6292c1bd8142831707141d081d313d205944a04049838a294c024818b0a260fe64a081ad0bc20fe2289c1c52c66059448583a913d1062e0e2861f149501260e280491282062c5068a4b0bc206b4236846b0d12144c40d43f9838a15c4525418b838a01244a085e1035a119c236846b03164b74a388a3306f602e406988111322210c1fc418b838a01244a081131496119c23686b90316150235cc5e1035a11b423588571022062e96e837a809307142f3804902261ae45069633087a242c0e68a4b025a14743d9818a8d7310ac0248113038a103c227881b10b214745254049838a01245068a4b02ca27a420785c30fb65c544e9881b083e58e446181b50b961d540698a330b431adc4c840498bce119c2349475087a51c405681cd03d20124870856521bd161e205870b0e9a113a2abc0b925c9142e2e88d68898b11b423581ad0baa0754a78440388920bdcb7944018a66057409094d2868f17542df840082ab119c23586d92441052e0a5815503d504d609a84c50b420d1a1bdc1c50d86292c2e08a32868f0d1c2dc85910b2e16fc96d8402868f142c08e81230226119c236846b068e150442b885d10c221241bd80b901a6155c49883f91229155e06980c3017207142c980cf290e1e4435c87ab14650dee09281c506f613444e9437b824a0474091811308d20dec09685870713164c1c44347838a292c49b867713c21cb41a3450b838a11b4234850b149624dc51485cf0e2206d43638421025a261c2ab933308911c4606680c30e221e42285c1c50a1628cc4a087b5019a030c3d5871114191ed60e2846708da41a40da89d308421c344c8853f277622ea3d5c1c508ce11ac05c80cd0186034c06789910b2a1adc4d784fb0fd6359a285c50b0b9e11b4234879120d206d421087ab10c6155c09686c709a2246a3d5c46708da2164461853f0e1a271422489708f23173c05c80cd0186034c39c80cf0b2a1e444fb897f134e289c1a3828b0dae0bdc39685af2ea627723c8c4670dca25b44c293951faa49d2372c46708d61b9239cc46708d61cc648a86e51261142e233846b28e202e406680c301a61c4448a89310d6e13ec423885b0a151c4606787308d8716ec2de8a288d73119c235897707f227da2bcd5c913c1100e0e28a4b0806274a262c135038a172c96e80d525b612fc06d811d02ee15e44a084c51496274c0d684028af3044c2bc858682ef06ec1f9859303920e2c0a78177019d164e07885928cef1ee419c859381da008a2c3c46d126e02cc48d45798b9e06b42df84011402100c4dd4573838a53f42a4c9d3149613462e187da898b07142eb8a408807119c236846b0b861c342a44135826a071448585bf0b250ce60788338880311b423581ad03ae53c21a3c5cf08da11a4bb6840326620fb45f14135868e04d42008739140112ee2df86b9264d12de20583ad08da11ac27e83ed29e1100696e8a290b7a164a1fcc6b709f50d1e09a81c5149505de2d6835c826b071409a83f9128205dc0e284bb1466170c26285a30b520d1c1abc7db13a50d1e457846708da107cbcf97a527fe12dc42b854102260d5c0da83fb0802030cb588346896f17642a5846d08d221842b985570cee05f425b44c58b860714233846d08d64ed44c886b703ea274c20f96390376044c05c854111ca13ea25dc1c52c2a107c6ed89d282ef152c25d84c509a2170c2ec846708da15cc38888570a8205dc87044d18a961e42262c1c508ce11a47478e8b1b6213142c344bb8b8617642a584bb0cee119c236846902fa060c361855689771764233846d0ae61c4442b84d087f3152c0e2846708d2)) (q (ReplayFast.packedGroup 6 0x11f448ac4390c1317a43c941c388fa17542de85ef10ee4ac421981c3025a4e4443c88c3255a06fc6f7962d0e362454af293270c12224467e46bf9186059426786be92a349d45c9494f88922a8a4a2d40d273118263048946922b16f44a08945122a21dc2e8962e92971b3c5a14931926249d44a3cb49003e323a4a2d2ad128249d448a494194c62ab4ac48ab49177088445d434b886a187219fc34b067d24fe20e9592927b0be44d9493b8ba25fda197c441065d1a7e20694ce8cab05fc4ab44c783aa131a31dc63b0d3d0cf6a61828f0876106419e432b875e0caa158c40d0561063e2148654810b063c042462783aa189a2d7c0df0b5d24de2138429168124ce2138429169122962df88a492632e4c00f8d2e88db103423649298742349a452c40f08d9216607b8cfd0fb6364223ec8592c5211f240bc6b124411ce6183881688fb11f442c85d3192616f42f7887911861ce229bd56f0a6e4ea239ccc970e0e4ea43588c9c88fb11f442c962888fb229442c847d0b7a2dbc0108d4688fb174c42c85ef10ee24a425a85e92cfd11ee23e847b0e7124a642c88a50ba617bc43b92ad24ea2dc2491c02115e12466213891892431124613491f8742100a48dc2f71545246617b86b712bd24566f78b0092231034bf948a590b217a43b380c911491bce36986b50de5242e1d1958d254216d23cdc40f0f3516d620685b490b321640eb81d91216243e5318a6f0ba21f7c538490b90b207642f4816501920db41ec876712131b2490f87090e0e2b02410caad10be2082201c40f08052416b0b93351041100605192f08193179c2008905019a030c2c980c9039524162f3840110c60e24064859310b9216642c8165120a07545b88b3d16de1744483c5bd0ce1241656d8aa915ba20ec5344863883e04a40da46f385f21bca42cc8591a1a16fc3c848598ba616f4a4285d310c62162480c5bd0f2123fe3928ac891ef563454948f58da2355a42ec1cf07fa21741c548f1a41a49aa477c25d2265098e131825522b923a63958dec91cf40541678ffc91cb10646de48e38e0e2d5219ec33d0579237e3678aac91bb1904b8b46dfa8361b7a34cc6130d31233e4f78c86911f0a4405b46df911e1b7a35fd46b16710b0e161864d0d7d229ea2187af071d057e0af893c8e030a14453827c8dff1c946664407880e1c0437f8574915b22b48ec46a78c1e1a9a305c60b0581232e99f940b0aed1936161864d05791c062d98701080d22ee01180a3016d22ce535967a8a1b22cc88044558a1a115245bc42b09f922ce25390f0915b40f429e91c086b3054c2f383592851229e323868e914b0594450c3d906da437244cc2790581223e14982c290e310a4b8f421f8cca18fc10f436d911e0db44384893a64e2d32447c36d07760ebc55b487195920ed4664486d8e121c1c66f486b87522f1a35ec42b10ee58ac44146bb8b4a54821c9c3190725009e35e86bb004d0cfe014833e90b31d7c42c86d72b1a3202431c4352f3521762d380b68aa3510c2a8931a8eef0074299877690b3563468742f182b2006a048c3d104020244178459b82ae166a42bcd492892336a428c70d170d213ea2291b68b37053401145998b7a1c1c35893a9118e2324465885b1092217c2f5859b0b3213e45bd963490870ea4a41483b8866038c30e48298ba600b2410c5d127151fae2e8864e8fbf25a493a4605857a0b0432086048167166405947dd9be649d458047db87361f7a306c77b0c19081610291208f7b005c005812a8f6f1c2c3a4469b8d361f722c3c3ad022e161a3dac7251a211ece21f95b08f571c9469b47938ec64cf23c8c5d32aa91de61d192c91d991dbe2e185c51b011d36384870719fd036621080d88e97508445047398d361a72398c41508d51c463928dfe8dcb10542e9846a8db31ac43598c548dab1d2c9b946c78222008a361d2751b19012693a8d948013012400446b980921dba34ec04910d51836024860c8d3701243bc462f81be04b4a6646258d021d1a30fd55d0eea4f622d0d0e90b2318048704579883e13d22a1c3a90e0e569ca41854311650ca646192212756165c19445738ba22bf22b8c415136d155e20997fc8a932fcc0f88cf88a830e84b2445398836148621d89648a3b2ac40108afc8a271c945b34385873e0e1227dc70912d5117648c8a8d0b22117227ac5c9030e06e402284f388820cbc056941489a3458c985958c898b177c36980e327221ef428f44b788560bfc951958288db0eec27e437b8b7e0dea235d163266a0e02233c6e92d510fe636796a886fb17bc44188232e650dee9a1844886af0c641e18792868f5f54b6841c58842034c0de4177897e03542e580db023a05da0aac125063641a40f581570116069209ac28b0b5d012609a804906f60d5c0e28155068e539c4744347838a12fc0aa88ff03d3174c6b4415582aa07a42df846b08da174c0d6881110ee17aa0f4c4bf0b7e07a40da80b901a61ce20f4c41f1236134449b415582a61a743b886c707f60fcc0aa41c58ba6044c0f481c5009a0d1c268851d0c5e215c1f681ad255a1d7c1fc8125023a0df448d43f991be00ac47786d7120107160898347038a119c31787671d390d1e5008905068e048c08e893706fb164c3b841e9822616fc2e9846d08d607a40d687f90c5e234cb1689050e4a15e21abc37b06fa) (q (ReplayFast.packedGroup 6 0x10dc6c485e92c521d8c6a584810ca21b446574365aa7a0f842634025882e0092007c41f2e16003c1b281eb0b2606ec2d1885c8c4f04dcab445f78842034c1108863036a4ed409085a30b2624c22accb3706022c82290cb49060a2c8a0f3c0f510560ce42ca85a30b5a056c1ae81e68443034c21096af253e06d419c85a902420884b20422781a60f0c10092f10bee0a440b0808d044e55fa00fc01f005a076422283ed8bd2189a0afd2e30b123aea00fc5bd005a174c0af8521003e156437b85eb10ee21e4956884d07da3b3c68746f79a2220a464c882b1aa6168c44293b511a65de461f455981ee357c767872d026e235499892e91ab5007e2e985bd003e06f42f58b5d2d5621da00fcb75003e3442290c15f0ba616f401685210ab21bdc2f5887710f24ab442688c31be60fb464a80f50642233a37bc5d3121a250464c45598ba6355c4838c9d01ea0c846b48c428a43174c2de85210ab206f42f5887710f24ab442683ed16e115662e985bd16ea075421b97eb2c5e37bc9c684810e3621dc43e8c9901be1b2c95888ab20525c2461f812d0d6a4c0437b8bd88a432de40de8d5e82bf174c2de802d128e075448a87f9107625440af85eb10ee21e4956884d10c221146f983ed1d9e321c616882b0b2a1ad42d1812d265a02e427c87230ab1057e0168915083617a4290815e92a310f406993b528e2168c99296b128b607323fcc5d30b7a00b42f489510ff217ac43b92ad1be63b3c29c8b3a8ff300b42de87f892a303dc5cd8ecf0e5a04dc46a93312c122e5a4a3c02d0bd216243b190fa928303d40e747f98f222d9a3c9c4390f251536111826a87db137c36793092626146c2a683ed0ff124c60e588f7ac1e040a0e7c441039e07242d188f6921b241c6a948ff8e5a14420afc5bd0ba65214ac6815e91ef0ce40ad81eb25ae040c01f81b6919f112461d46278ece24322cec73312f906f621b862682bf322c93a8d2a805b057c0de859d15b600b4b14429f853e2032016c1bd0b3a057c56d802d03ae00ac53648938b7613f2441c40d0816306a0afc04f0b3a06f4016815f03aa00ac5b7415f805a00ac2ce81bd16de16740de815f2bca34320afc02d0baa16740de85e902be21dc1c08d4890b34cd431b4811882a134229bc52d102106f60de85e7105600b20dec1bd0a6e167453485d30b7a29dca4588168bdf1e4456b45378bde075c0de859d15ca2b7c29b8adc8e27230495686bba5722b720f4c1e91529185e1ca82e3152517be2f781bd0c2e21dc956962d1106208c2ce802d0bd2057c47b88ff081a28ec35e80f68bdf06f430b88770b3a16f401690290bdd185e2ea962e8bdf10dc2ea85ef1106208c43c88c32c3a185c47f464d8d6e2cda0dec6bb037a076442c45f181ee0c14593446d88420a3c069864c856f0a3c13f41bd8d760adc0de802d0ba610ac2de871303b211b42f8471390f2230c21080d325f61aa491046bb8b3a06f415b8b7d2b222d72085c10b02550ade5be804f037a167401685d310f2230c2de82b70e2515ee07780f300450ade21f828f06ee09fc15b8319112506f62de85d503aa17b40de81d50baa21dc958939301ee21e446185bd102e06f42ce81d50baa21dc958939301ee16f4ac48d0e837b16740ea85d52c5e00b42f481d503790cfe2248c5a837b057c43b418bac4a0cfc13f415fa55a58b438d92bb0d964ac4b84812d2bda037c36d843f05c608b4111973914420f7c1fb816102be07ac0de85a50b461aec0c5857a90b3174cb1747139ad22ca223ac47507621c4a41dc5bd0f2203da304c30321991676016843b0c110cf6069833c8ae316f4b1345438da60be42b8447d950a4aac55e41c3885a1672016c1c3005a11f455581d5168203240b28c75190a1f6c656447d8a8611f441bc5e91b99167610b97648a87150c016847d0b7e167454c8af3082a20dc8b1459d81a651c4579859d106f2304956927515e11676a248abd19961aa49f2454388fa00b40e181d5170a07542df927511a6230c2a18b2d0b3a1c1c5c3454381a651c45c3811328922d442678b610e4a150a016c02d038611f441d883728ea037c2e980c910b2174c2de86cf0a3e1dfc43e85ea90b332d43278c7690874ae45564837906e00b40e18a6310762abc55685378d6206b42e985bd09be4ae44698845118614da41bc1c303aa00b441b847c90772ad40ea8b4902ca03246478cc10fb631fa016c47d005a20eca3a80df0ba60d2c0648b0110862afa41dc83b105316f4414483b805a29dc41d8b00805b11f4467947501be0d2c2e981650b7a03240168858919f174c2de802d038607542de85d30bd621dc95689509087104cbb148378ba62d1438388431676133c59c87eb16851d6614582f503e2262a35fc5d3290a1d6234ec0950501131e2e9846b170d0a7641b869c8387070c23e829d195617442df85ed13de21dc43c8c8525624ab446186bf2e1258b4a35812d0e36224463a429d8386131c0b284350b7e0a744f78d20898f11f40e184350b7e131c14e8b84898f10d42df802115e2579426397cf056a348443c871b025a230c448946b19dd17c63c88b26838711f40e185f10836233c2f48992919f2d242cc8b448be311f42f48dcd08fa106c4a981c30be229dc2cc8a708be316f42f88877255a37bc49841c38386254c0df85bd1282233cac4894692a7) (ReplayFast.packedGroup 6 0xfbc54e43658d621b141b286e108b6180493844f98e460b8222dc6b106ca4a3a1dfd2b911a6230c20a83be88a310542e28a5487df1b3c52e43bfa2c62bca1b9c52f0c510dae3658a5486d3377ca9e436385160bdc32c4321abd20a02127c6b7049e1122170c72515a50a8693a94ef0d990a26b568448849f58fc464423587464b1446d882311ae1fc446a88070e4a587c1f283e305c218bc1b9403582be4f9c01a422589be1b3c3d6403582be0894468803515ca2ad436988d1156a109c57c8aa30d6e17143fc403582be0894468803515b62a541908aa8806b057c11288d102ce06fc207823515322aac18286b3084e0a2c3688289049e2b3437883690fca20644608d6707de16d43a8803504b6077405493670f8508d60af822511a21b143588235060a103cade88c911561fa435888d10b921b841b5842708061b4476382a085132344555816508822bd4a0a85d90b5d08d654786d308a108960af822515f22b6c54c8a6d0d660c1421485c925c22af420f86bb030e2bcc05c85c32c2e1c1cb6b82b105120a2c1dc83a315562a1456680f3077d08960af8225154629dc2e48ae508521adc20785c50892231c46487ff10922c0426f84f9017206ec9ec841f02262b1c38483af046908961128a69152a1c4c22442258b8a205c46092ad02be1bcc362970f14de171440b88c1255a5c3c3588a9b0b8a205c46092ad2c5a1c6c2078a550d965c3c21585c9119a208c18282cb072a2ab422d8acf073e0d8c1cb8a87157e1aec112917088b720a455f845b14f62a1a414c43f0d7608b49b846f38da60b242e286f315ca2a8c49986b70ff313ec9108ac71192107c3f4965d030d1bce3798a950643112446488ab06411bce2e28427081e205c46488cd0fd222ac41193af0e7e1ac42e48a6f035a2a6c150c92707de1bcc05c82a10376107c55f47e78e0e4baa369c6d312362b92369c2ff05f22a522fec6d109be17f2228caa3152a566c54d432b8bae137c4a141bd885206b4189832a82bf057c29c815f037a2bdc0b38aff09be11422fec0e30f5911465868ab315fe106437085dd086a1b4c222875f0f5a235c06f80e30efe22ac53a81df0a3651d43e28b090f121c8c24885fd15da2a2c000809f2b2a1ccc7c541bd837a14e40af41bd95422c3455982f915ee1b4420a938882bf06f43f38ae3161a2bdc9da815f0b46230441592ad14ea10a422841bd95c62c3455982ff0ed606f23f3cae3161a2bdc55086b5060a566c57f46f78e462ac229bc5e1035a14dcb1846db8db60e7c9b246db94fe0eac55b43f987f2126a35dc41f2c7204840f581ba8cbf219c40c45f7881a5f12263c0c90bed12eeb3e86cc88fb109c17b85c50cbd11469898afe87f30e1c1f0c67328860bb21b5caa92b362ab20dec6e10da247ca0b3c1bd02ce1d8a0dec16715ee2c3435881bd0ca22acc36883e082cf06f49f386c507f22a6457c86b3082a0a940f680b914da17843f38aab0876059c86688c10606244c23e4167a55a4ac457c843b11a229b40b3836b05c62b321fcc1bd27ce1b141fc8aa3129e1adc46092b1255a07b453b97092af258b40968ad70e36224458386c910690fe69f386c50d620a940f680b907f2114420a84491182232495687e9124e210c53144518d6217145308a8f257a234c461874f0e0e2a721fccf07022607b420d86b10b8a10ec9f790cd072a0fe4224830311824ac4956816714be2cac9558a672b3229920b3d0cd0db64aec37590fd0a52059a1fcc1ed14c20fe453c868321fa14a434b43f988762cac9558a93256e2a421f0d10908ca44321b2c6d111bd06f61f081bd15c62b6c9f38a950892230446492ad11564f9c54a86bb14d2234455483218de62b720dec3e1037a2bdc9f38a990d3e2bc20dec40f0856171435895bd2fb2114446088cd05fe4ab4411970f089e0e541fc8321037a00ac1b241bd88561714bec840f2b7a2304358845105fe4ab4b8788cd1046113c1ca832109764f9c54981bd14c112ee53a81bd15a90c861fc832105c629d49f38a6087f32acc9f38a8e87c32be45728b0d07c203dc207842b0b8a4f9c551894f0d6e59cc2288a7705ee234455a43e1881e10ac2e293e71546253c35b88c1119a114441182f7089e2ad41ca88d105c629da190caad11a203d41908aa086cb0f84767836515a90f8658488d115610d964688aa6837b17142079673102d057e58689eb15c504de2e9801f005a057c0ec81d5037a352c2df8b6f06ca343476781370e5a235499892e91a910d966a785d31a92376c2f58cdb10ee079c9568df3192506f600f85d3005a06f448a83e107f216fc2e9895106ca3b3c6f38c2a87f3348c4a884311af63154989930b0c6d0f866c48d271d9e04dc39688d526624ba46c243658b7e52120dec15f03aa007c2e9802d171224545b08ecf026e1cb446a933125d22e1a0afc5bf037a007c01685e907c25e4443b8879255a230c76783f90ed2057c07b83651a19057e00f979110ee4ab443c88c3098e37cc01685e90c6e0d9461c8c9302be007c25d8cda898f58a46a743f9805a007c0de83e12f2221dc9568ecf10f2230c2f4891501ee37cc31b8c8515d630aa1f0cd8907c2352c1fc8d7a87c336242f48d7b127631543c98950837b16fc0de83e086cb10ac1a392210dd212020dec1bd003e5e4443b92ad06c90f86016801f1712)))) (q (q (ReplayFast.packedGroup 6 0x16d6a7c90690b6a2cca4a1c5bd003e29cc0eb845515f923364de8367101e21eca7c8c3f0a16354a43dc01f15c1203e1b389bd009e2e246a585d503ae103c2358d808e6304dc57a45b58172093a25ac4b510ed0d9e2da836703d226f4016812503ae10cc2ea831b081e16fc83481eb09fa022c0ab839503450d9e2da85d5137a013c398802d083e04940da880f01a6107c0168125036a16fc18d815503d61604045815703e6068c1ca83d11ad217ac5d18c3d10f61a1c3838366901f107c0168125036a16fc18d8d490e0e0554a7c81eb0b0230e404581571a765f240d188c7072a0f443be87490d0e2f4a398c9bd03d216d42df802d29f210cc2ea938d01c61cc22dac943137a07a402785bf005a107c09281b50b6a034c20f8125036a109c18d81eb0116055c0d1839507a2100c588880f166116d620f8125036a0c6c5c3961729f207ac4668b2d0116055c41181a3072a16d24a1c04f03d2174c5b987df16e10b6e14582f505b51cc66a88731187524ee0aa85810a5524ce09b8ae08def1bdc17f82f7166d1bde5bc82f9165107a6288804f167224cc0eb8c7125ba1bdcbd595c903d124ce28885bf009e2ce449d89330dee1064a7a8c6f085e034c15f8103127f037c9c6493b8a2258a463849338a22300c0278b390baa1cc463c49278632107c092906910c7052c43145118dee229428849078b7e379a452c5e92fbd222644497908a231bdc0278511114a075c5a289051685229620f961529f2324c603850b19291446b14804f0dee53e42884893881a224a37bc6f7154a04dc96e86f7154a013c59c81d518e2175421488a482771ba409d46f7809e241c4858a630bd24b74267802d154e2ac437b858902da1ccc09f9090924352146524907809e241a288cb3d0baa1442483c9bd005a241c09b8ab114c62aac0eb8429114316f449341938b7e064a288cc972ed611aa0f4c79118dd013e02781e911420444638963318f61c8c63b851118f1241e554801f192522860f488a1120e2a94485d2dd026d241e26789bd026e16fc3c88aa6914307a40278c7111422aa23eec73324fd07a6490893b03d224cc40b96330fba1b5c48385431215241e2e9890719ed1f7621a8cfd183a1f74677493b83d2174c4998137157a241c55f4933a5ba24860f4804f124207a40278ce31be6234c4618ab9026e18dc06e8c169243174c0bb8cdb120e337248ec5bf124d24669ea945283d304440f448f58dae23d23dac7230f691f7617c89188ae70e9c10b8a34898f248468641e9809e07a496e8137019215cc2df94850fb907a645089bd15b6131c0f448a1937a04da410c3a911690a8654a863715c9013e1508821114231d42de804f0ba6050c63d8909a90a2472450c177009f2084150804f15491ca61d1872890430a8441088a102ee050c36b8909102e242e6108c1b0e4616f435f4909884e0bdc145890b0b5e33341b48cd2914305dc6778143084e33e41b488171839208615088a1026e208455e48a1884e11142f48767097e044c450962903b22b0c4188ac0914311140b2836d07b222840ec8908902f539c9da80d9023a169c40b49198ba61b4435a931e9043174c2079763158d0a861508111137a00b409b8ab1155e247441088d88f57317448c8d7a8543044415044f98e461eaa150c933054204dc01684450bd21d9c11087330b1213e493f493381ba0a864de8137005a15cc15088d311865dba2b9c5cf0ae5044696d9069019a030c088416982d2049c0b4815301260692394c7292ee1249ebc894c110ed24963968ecf0fde582248dc6c5225919de0d1811d024619da151c3130822206c15187fd2e7d203620d975c8547206440d880d11860a8a363c09303361b1a48ac2511fe511fe21f847e819703bc065411b8882046a486c5c306e5237eb7c82ae919f013424440f9801a03e245dc60f09352246193921e8c4f189c3f78d0090fb21f4314c629198e0bec600487d9936358417e8bda90cf069c0d1809d0b0917f621b85fc82d31dc418d85928223033c2d285a3039a072c1fd80f10b2605a408846278bb2189a431c1a301365c021f0c3e126a9218606f83628cbf104432f85b490bb0c0417b8bb690a7326c5bb80211aa9213ea13947d020509aea74937b04d519ae42791ba8a070f0418c93c90d2251843358502909b026c969448d85f21232422c5dd02691e0e368972c87c70f8c3c14541884a074c2a0435388020d4a178c71b05e1116e1d7845a8a9f0eec2a7484387421fa241dd56b270a5da241ac09d2ce10cae680885306550d661ac877089cb07c45e64329881e0e5c19484e48b5f4b443dc85cd0b5d20a6225921a902f034c2c98389029e22ea405c28f10162492048c3d10121202e21080d901a606d4405811d0af5047e09181b68123024408f893e8ff314bc7c28d008fd310acba747e581be08923e1c6d105fe47ca3d6c3ab14311d460da81132ac51bce88486f1a3de112c90c46d38116008a048c28f0121196641183af059518be1d7961e8803047c0938022812302442004629860e0bfc5db445b87722f121f7c41314a90efe367878086cb10dc41841678d9e29520afc709082625ca01ac03502be47b401a815f03da057c0b38a6d15e20efc9f38a9882cf057c01a816727ce0d94362852903e614a435886510c02171430f83ef08ee48b21f7ca7115f6) (ReplayFast.packedGroup 6 0x1d2433f91c707d30b1c5b043358e1a103418081f107560cd41f48a1886f7075c1bd4453926e16fc5a8812716810ad621481d705690f0621297d286cf047c2e98193003616fc2f5887911860cfe224871510a22d420c9c367067e174c0c981498c9e052464b4367897e047406d80d507810cfeb0a83f7097e047406d80d506ce0cfc21485bf127e114a19fc367097e044c08f801b0b7e0cfc6d68b24867f047c19f43c1819615ec1e0436783ae047c00d836708132c9459787eb16610d9e08f81d7067f16fcb0a83f7081212fc08e811301b6035400d84530af6079c19f836708de1c341d7896e88df2d6c5a9854303d1114e27383c18046022c0814367972e2e3c2a18b44867f006c31b8753119a1c345ad431b8136471a010cd6f004232a2170c42b2626196446d42b58baa24aa0f3c6f70a41064e00d8ce3120e305a0a7c313072e50020a4cc3d1aa2150c6ad411f828605dc2e9811f009e053c0c982e108364c140f382b50292318a15ac5bf056a5a74469867111860cfa15acbeb0e460ad20f3ccbd196a32b4bd581e685c316fc64b86711aa1064e0a7811f009e050c2e9817700360b8418d81930fbe1c2c62e8d5308220a2c20d93050d6e2fcc2a482f511bd064e2dd81928637053c170811f009e10d4b8d944885c3047c027814305c21fac65b42e1823e013c4468c9508364c143918bb3056b0ecc497414f823e013c0a185d302ee053c15a85bf05c219c462d42e1884e049a15ac5d3197a5eac484414f82860ad40a7811f009e174c23887df18b90ad60a784270b76047c093804e84d71b5c2d7414f823e013c0a185d308e2241465b41498d86377c6c0411f9056165407a85a30b5a053c0a481eb06ba047c01141e78b9e19c46b48c0c832732bc3388d7a824f0bdc27d401b803616ec2de8127137a04dc5794127acea006e09389bd005a04dc00d819314c229cc53685cf1ad1064e09389bd064a007c0f385e903261dac093802d026e1ccc38282e10b39083e31b8d5e824f0444093813b29fa006c20a820f16c213445c3420f803606ae28587aa824f04ec0c9801b1652103c2cd4099824e02640d54193864a17a420b8193003e1e74107802b27de165426792dd0b1204dc1358733056a1c8c2f791db24da1bac35f42b5953e2c2c56982b515120c0c39291e4841f064c00d84cf25ba00b41b381370969064e20b8325079e0f0400d812528e2033405c8a83027653f4192831b0a9614441e784170bd2114c0c995cb0b6a2db410780f71642592c2b94453966e2cc42cc8b2c87834fbc0274025882a1d0c2f5401b803600944de81d703aa0f0454a8adb15be00b420a887b0e0e25ca1e0c025027617a400d89bd03ae1b1449d87b50e660f040028d5b0d6630f21e0c6c5086e17543da87330eba001446988c3098e114c36c8d5e804b006c0ea81bf064a17a4452801f004a10dc96e802d0b120d9c0b687330e46424409f8a9306d22b32012c43b078219e40124453827e249215acb0b0d062a2200dc32500360c6c2e785bf0bda21dc956969d0a21064e1e78866812f0f4418c82232e3a469c04b802301de58ea00dc3ed0276049425f8193088a006c48585e90eda1b1488497d508de5e6423f8c45056a114c183855888ff04ec1e890dd21a65b6448885f088df05540d18581072a0f4434b845322021bb42ac41938036242c1f68a830dc904ee1e289268037006c0c985d507da16fc36e85ed111204ec23f88768327006c0c942f1885210342ea85ed09fa0bc42378876803717541f685bf0bda21dc43c92b1255a230c21b961d2e121c6c096801b0c6e2a3407b42f1881a17542f688bf0d7a0c1407b419387da1b7444985bf09460bc409dc429090223bc0c9840f0275224e1f685bf086e5f0c178961c9113222461f447f86320f1423f46dd95060fb215ac5cf11260ad45e386dd17ad0ad62e785bf08520ad427e813f1239224e58a8b1b161e2c4c2128892923b10345d04679ae0a1d9a11cd47b0cf208e2107d6f7041e4d22485c11107d909468b98f5504a2478a0c5c43f051e062a25ac4b52d5a299a1c9c43f045a0e4a372cb290dca2dca25aca6d089229821f6c9bd005a0fb426789bd026e00b425a873313122b4a33cc6790aed23be4f78c3490bf1ac4ad4474b8dda2eb2131c74b04c65ada3a5d1e711de3d5a382c54b0e661c8c2cec5e92d4112d62a5859c87cf0f0cb904371ad2e0c7618e86e90dd6499a18ed2710dda49a2047c0f508860a3c20e870501ae0c74047401f863607a4027801f06e105860b081b4803f007c25a874b0a9617a42c492dd099e05b4399885f15a20f9c566485f827e5e823a5c4352a7a236442f85cf271629c225ac9bd096a075c56d83e715bd12d6534897b14e1007e09b92dd03b207544de801f16dd0dc63a584cf12160c6c0f4804f123a152c2f4858906e212d4864491d94ce10b448e43718b9e0dc2485c90b0e9523365cb863716611d2e18d854b07d90d9e96e8137153e2b4c4088b0286370d9c18d85e92fbe105c3a584ed003e2c2c407c59916051d2e96e87308b372c9c2688b3086370d9c3a583cf03470c6c0929069018603340f5859b0116068a3d5cb2f16c620445c746d381261b4a3a5c36725ba00b22dac28b05f21d2c31b44558dae1b445c9436786ce26f40f4804f101e23344a185b503ae16f422a94f90f55)) (q (ReplayFast.packedGroup 6 0x8c1c781ba86fb006c6118a1918c90dee00d86c911210d1e00d8c412eaa338219bc01b08b633841d98bda85e31c1c3848bc085ab04740a681a4858f006cbaf42a38036214a150c8311a05099642b94492e62356a11ac70b24fa067c90f420f8bb606b448641d980362f341448bee83af104c2268a1d0b2e0a8a0eac2ff046905269dd84a2826f5ab43a9411f881e1fa2047d7e70d661ac4629402580360092027c01b1a6900b635986b1187100962728c32803f355400dc01f005a00941bd801b03b2075c4de804f058e0df4532404f86f600b406e801f004a006c0ec81d7009e0fb4047802b153e0fc4273408f86f6006c0eb81d9004a29c41bd801b03b2009402781d7003e1fac1f6404f811e047c09b802d0b960dec06e80d50ba6007c012801b03b22abc5818a9d0bce013a09bc02506f6006c0ec94490e1a230446392ad0ffe49d419b411f805a023c1bd80dd003e009400d81d9155a2bf454d82f702ca2becba68ace811f0dec01680dd004a006c0ec81d7088a0b545318a6f0a8629da027c8610715007e016802506f6006c0ec81d7088a023c53b89bd01ba10ac532890305a9006e1a38149026e037400f804f004a00ac07a801b187e083c6a98d5f11824ab444281cf1a21006e0a4813701ba006c2df811f19c6305c1328cdc823f052409b80dd1bb6356c08f8c3c8293009400f804f0056023c570404f86f60094016804f03aa26f45a685d30c9e11ba027c025005a037453482a10e262b9200fc347005a007c2e980dd0292013a00fc025003e0dec25c82f1157112e601284b908de00941bd944911824ab493a8add03aa2dc225cc37b1552075459e446f86f62b7c0ea8b7288d323d425c438187e607321bec02b15850deeb14834708d20df41bd85d319be0e0443c88c308de305c31b8ce289cf29dc0158b0a87db29bc0158afc86fb00941a383ed06fa58a455c437d868e00942e985bf06fa18ac56f44b9993a1b3c64a44698b7e174c234446f81ba04da22ac7bf11b254f2204c2ff0cad099642c8264871f0fdc273434b821a04aa19bc08f005a2ac425f816502260cdc5534347a5ba00b219fc66f071d0cd6a1384b9036d0c8ea65935b062301c4081414f8b3e146a047c02d004a053c027808f158e4b7406e8ab915220fc455f408f805a023c00d42f1805a07540ec92dd137a2d320a7c02d25ba152c01285e90ece053a16aca6103ae2a520a7c3250bd21b242c482d4805b0bc4012802d026e053c2378b0b0836203a0a7c025026e1024191814e85e30cfc012834b07da00b409b82f1066a2af2178c02506960fb40a7813705e20d1c56342f1804a04dc20484550696053c2ea840b062214742858347129e0bc4460451dacf20d1c56b450b829e17548148570866b1cd457a42f1acf20cd4178861688ab053c012834b005a04dc28e80250696053c09b845512462aaa22ac14f086e22841a5c14f03ae0cfe0a78025026e2b6c2de83230a150c4601681371616155c237414f804a04dc0a7883714e20d2c01288370621053e0128137029e29c419f834b804a04dc0168a730696299400d818b14de23fc533434b804a04dc3f58a6e867f0094188c137121d053e0128311105603d42ca85a30b9a04b40e793b50036053c016813715822b0c4928ab68623009400f8137058e00b42f485890ece1b2416ac70924f9053e0128137005a0b5457a8adb029e2b3216ac025026e00b46b48a9f152a053c54942c7803e013c53242b588aa0ad45a441e982a60692059c7e50ee1009618885d50166009421093b50b72585440594f9058e07a43388cdd19de2404bed8cce858f0c442ea80b3004a193c16a8d51058e5f6c6944311804a0afc069810301be1084b0a880b29f2205c2e9834b0c9e0cfa059c025057e034c08180df276a16e41888421036a044ca7c881701650d2e5a88b53069607a2059c5490ba202cc5a945498bd621e4461961728d62d52233c40b05f656721a3c40f0b7e17541a384672d6914863b68348816702cc5c74511881e55da285c02d1265140e3d8903489fb0ed43db44d1887e1fea263c4170a0512d61d7865e8947170c3f344818b8655f223fd3e70f250d7600a835c8783102c1e0446f805a1cc216dc42d05b511ae2ec8ce488a7102c317413ba9f204ea204c5bf00690fa60f48c7c86f705d41f6401f864a007a09bc175026d0d7600e835c83274c642bb411f8b9e241a012c193023e006c60f80252b920b1c617411f823e175432780250326006cae485bb0f22305208fc193023e009400d8b25082657242cd43238baa248215ac455129502ce059864e835706acbbb82ab1f5506ae8a78acb23a903ae19180ea832716fc0c985d52926064c01292dd003657240d588c1255a58b4ac686ff0a16333a0d5c4150892458c6784193804a572496e811f0036064c0d583e883272d544088b4a804b0ad400d8025182e30f43f58c3a804b0ad40c9801b0bd20dec2df82b50326047c5b785d5004a35221bdc6c50eda1adc364886d25250d9e256825d11290ad61b382b50326006c1bd84090b7a2012204c01b081e075c2ea846b183d0dee43f8c1a86cf047c15a801b08110ad615a83670baa0dea19fc2d5171d0cd62e988b6856b006c08f8193066a075c2ea840d0b7e0ad42358cf0866b2d445c3833f0e1a231c3ff877d066a2c6404d8453075e) (q (ReplayFast.packedGroup 6 0x12060a781ed0d02120404d88d1028a1a0c0ba86e1037e433c7a980010f121f140ee448185fe0be461b446b8dda47ca0a7c1ed016702cc468814f09022abc64b8cbd085611ac6448441282a24ac65a446b88560e8476788db10460b2c23544b98a52162a240c14f11a2325c059814f09022344557448191a2059464488d1074210ac65a838f08d74f9c606414f8166053c218c5270069053e0a7843108d6059446893e7019212041d083ad18dd12062158481190e0e3c60244818fb631dc1c78c0288d702cc4688ab108564f9c607846b071e32da235c3a1075a322c2bc8c7a886325ec0a743e3ac2a32120a7c14f0bca11040e6816511a2326464a812d035f1c8c23587ef2611053e4688c81035e053a195c3a907c506be46880b315520324acb8c98829f02cc4688aa918e2045c640839b090102ce0bb80b311a206fc285814f028632ba0a7c6cf11a24d04642814f1a0223549988f3b0a52327a059c011268223440598c8703da3204ad280a1180902ce46886e1016606bc0a18cb6835f234437080b303da325421893410e5a139c46a877d0a5212e465040b3886206bc05987e52c2506be26f85dd0d9e10c40a785c102ea06fcb8795a5044a235c06f877f0ee2146c02f832b0ff206bc71a81dd0f4e0392195c01111a2028460740b38d9e10c4468832b01663262195c32b0a5232420a7c8d1196a23444589341191210c40a78cbd0ee224ae29380df044a32b2458c52911a2328a410c6c50ed20a5488443e38e4a10c4383882110aa0f8c458414f8e46053a22ac42908aa5882493c11309012496367915a8c9307b435e43518c920d42485c6b30e69241e30796ee91f723ec60986b7196523ee35986b118151d3e35886b3165919363268b8c8927124c3a741eda9d607b43b1486391c6038c4804319863241a409294f9083e218a437c7670d920c9c887454d801e00d440883af137a1f7a114c767058d003e0ba890b120e23ec0b2854d07760e540ba890b11f6241c0b283b50f220c64ab28441025a53dcb59822928aa003a2a6c3bb10c25cd400f8723124a4cc446a886f24ea1b2c2a685ea91f70eec41b83b50f2205d4483890b11f60d5c15148fb8ece0eec1da879102ea241c4858189137a089c14a86c524ee23ec7c34925a5d221fa491c6710d7e0c1432b4921914256bc2dd491d874e226a488c5eb042e226a487c5ef0d62185a423c2111c091dae1fa96a48d8f0654363401b803616f620795728b3f1acc389459d8116026c11b4545a3da355c6ad8d4f1a8a170423b956f108e216c2a281130a390db606f88fc82e30db4683876b02e22d6c0f685bc86db340c0b88b5b02ca16742cf876b03da1b241b683d90e0e487a2cfcd030b3e338c3b5817116b64d0466b81430e52341a00dc01b2cc1243600d95028f07006c3c14629803618a243ec01b10f9217600d885c806b006c01a4269803609a240ac01b10290e6600d8398864f006c193429580360a523adc01b0eb5242e00d96689213006cb4449078036598a482c01b2ccd00ce00d80329203006c53a48ff80362a82478c01b182123be00d8b4691c7006c55948df80362962466c01b1af922fe00d8c8c916f006c66a48a580363492450c01b1a39226e00d8d12912b006c6b848938036360a448c01b1729223600d8b049113006c698487f8036356243dc01b197d21e600d8c6890ef006c6c94873803635d2436c01b1731219e00d8d8690c3006c6ae4859803636720eec01b03b9077e00d81de90af006c5c0485380362e2a428c01b16d120e600d8b58906f006c5bb483180362e72408c01b15c5203e00d8d4c900b006c6a147fb803635823f5c01b18451f9e00d8cf48fbf006c56247ab803634123c8c01b19c11dae00d8d088ec3006c56a475d80362c323a9c01b15d91d0e00d8c328e6b006c59a47318036317a38ac01b18ad1c4e00d8c408e0b006c63647038036319237fc01b15151b9600d8bfc8dbb006c5e246c380362eda35fc01b17551af600d8b1e8cf3006c5e6467180362f6a32fc01b17f1196600d8bee8caf006c600464f80362f9a31bc01b1b2d18be00d8d8e8c57006c696462580362fd230bc01b196117c600d8cc28bdf006c66345ed803632e22f5c01b193517a600d8d8a8baf006c6cd45d580362bfa2e9c01b1721174600d8cfa8b9f006c6bc45cd803635b22dfc01b1ac916ee00d8cea8b6b006c65342a1803631320b8c01b1a1216d421b82a1158e05c4681836987764bd2150c4370b76341c00d8d090b924ed4612836919ee12fc08982a08b77006c68485c90b7d05c600d8d090b9216ec56381711a0e16fe2f1857f0b3a180a0b8c59d02e216f6671897b1a0505c62dd8ac719fa106c328817118fe226c66b45bb803634240e985b5a3da338a2cfc01b23da34222cec01b1a1247b43b2459b8d324c622ccd783259d053e3678491029d160600580171b4115ce069973d084215522b8c7651e0e1d8a2acc1d304811556147974925f5053e2eb876111aa235c998877f029e15522abc7010d2d15261f995048a8720e415482ab1f4d14762e4963888cf49d495084668a1732ac4688b8489a319a426844e7ad264c4c7678c8689cb027434b44b987461892251c42b1a56075465b446f8036308ca248c6488b71c2447143ed91e21c0c439920d24d90e3e98988db10460b2a063c5cb018e) (ReplayFast.packedGroup 6 0x72411080c92d5e04844988061071107260f6802b102e1da42a6837b07b205942c4890d03a903a63b4972e805703a401581c90b0a1cc4b8788d3118627ac292871481eb1f7c1d586fe81d300ac0f685850e2500ae0f680f5005607240748861048a204412e8941113509760f682890c72203c4de8790848b1ee444d82890a4a203a074c02b0d6610540f680e9048a21dc4bc87550b8618ba122c42b0a4103a6182824503da1da407a82c9037e05d40ee87c10f420fc4074900c848b0a6c0f688210a4a072206bc0d70c2d06ce0d98bf684870914777900104863fe2122c25d1dce0914772425d84ba24520d9c1b3164111ee2f585ed11de22fc20785df0a8111ce09a85ce87eb1b843b4910c871b0ad40e984688707482c0bf908c86e70eec43543698db61c6455c43658bc25d8a1b1c69704d24402161c7b10a063c6c0bc9058853f170c4c14291822a366211ac1151aed083e4868dc2837b164ca6640c587062db205bc291018a02dc27482c2835b074c0d681bd0ff6288c2eb80f703af04cc19541bd83a606348f6852927ce356c62186b70e0e15120d6c1d3031a06b43fd841f030e356c05c81d30ff64f9c62186b708922324424852909ee11dc6a241ada3da1d8a0c6c14b1a9e47b42f4414b829600d42f48d7f0bba06345c688d119664f9c62c9275081a0bdc1b188db01be208ca0b93af09ea24a20c6cd85029600d40e9842b06d1052e2f4814b02d331cc0b8414b829606345c681ad0bd215fc222852902d106b60d6814a831b052c0c681ad822a36220c6c14b031a349c1cb8313064a17a49f386c50afe316421481ad08161c240eb8d850d92585c460829f24e506362f4814b0afe4f9c2148159109a36145f885c308e613ea0a5cd4f029658cc5c68d850b865c4cae48d26829717a46a7814b1a4e4d045c68d891e0e044c1b28d8482973624189818d171a0e740a5418d8cfa2024434956b1b09052e2f487992a4904560c6811508aa4f9c09e81710862052c5cb8c672682234407b84b51981052e22a813d130205c208ac45501c3045409e823527ce103c0b883af0a4e1b1438485c908521b240de852f143203842e196170e52083cbb88113118e03dc38d93d90372216c3be814b07ea0fcc29f8749071a0f2ca13837318b22eb4277825722c10dce1808bf109be2fda0dec709075e10a46c28c67011e06f4970921501ee0c041e58bfa846b04f40b88035097e044c0708b06827b31cc4de8034822b176c0d6875d081e045496d94fd0b7217a42eb837309be18da08ac40f088a1db446f8171075e1c242eb837b0d9214bc07097710b86585c08a820f046a49f438e8727118e12fc0cc885b0bd2427429f84e309c204f423d445586ce11544bd8b9686cf11143b2818d02ea152c25c87a2831b25ec2eb4131885612ea08bc1170e160eb40e9842908161784b998ced0a76206c40e8587031a1c8409887fd0efa00c419d84fd0c7e0d9a251c923060e0c0c389435986b21c4c17f88f088871fac47f88790c721d0a0e4c1ed0ed207243c186e107ca037429541c981ea110c050802b039e072429584bf01aa23da21ec43d09031d8c39b43e5a3e60d6447887c30e250d6617c83050bd50ca6442889a82c71da40b141d58dc249e20bbc2fd05f21afa050c0a102ee14aa0b1c87d23e502860ea857f2682058c0a782ff11a20284368832909465a4c46b88ab0de90ca6b87930f0be507560b1814f05fe1b4446886e123ad07364458f4c835f3d348e584ab23a5058e0f6815d0a4e00449a081ed029e234409a88f50dc202849ad87330f6a4a1c930869726fe026c92284a91f1505762bf816882a7311c4898ce6826b054c09a8329029e109c293848103a904d61948153039a23440ad814506521104a0a80df067205949a0814f05fe07b40ae8d6b0bb25a4cb66813511b60f946238823096e4ebc05193f882bb0ca4220941501be053c2ee836302ca4d049f385791892312c54b8ddb1831054e0a983290882505406f81ed1a7a053c21a931311ae1fc449e84e682a70ca40a781ed0da20734685815315b2058c0ae8d410c4e34fa0b1c32903da34f40a784350b8e12020aec16302ba0ca40f68d3d029e15dc69d835903d606ba1acd2c51a1506be2ee8329029e1b442f288d70efe147c06f838a82a707b40e681531a8204b469e81af1a7d07361ac851b065217940e580df039a1104211814f03aa0894b8785dd11b65b3441183e5089a15dc1d18d168aef149c19441d583aa34621acc3290bca072c06f81cd084607b41ac451b865217940e580df039a108c0f6814f05fe0d6669e82250a4e34ea0b4c16511a200443b8815302d20d6407688cb0a66008c36981e90352012c1eb869d2a72166c2bb4329865216d428d82a10b0b20ac2d193b48a4315341c7451b8d6607b440283052b361732194c51b114210b40f6880505fe1484150828b0d660ca42dd8111137a1d4c48f85be8a4307b4402840f05fe146c450842d276a037440b85b90b7e1d4c35883a12ae5146e28d85bb0e1205940f685850a41146e164822103da26f4362876d052a1b840a2928e8a171a5c9034481829e07b42ee84811a761ac4a5c84e7a7ce30da240c14f0902075468b44818e7e053a1a7c0110bca17241a781230b260e2a050d34103da053c340868301422f445e4842703a9028624080110141))))) (q (q (q (ReplayFast.packedGroup 6 0xa8645182451f520aa47e34245854e0aac8a24235846a0ef41dc83a7159108d61b9978e80fb01f401040f585be03d440842318ec20e5c3ef41f391a205a6015801282a75ebc010413588ee008609a92dd004204d42938804826b00840a981351a89054e09a91ed026a004a0a5c3bd2d2904d609a85bf004220140f6885703e6054c09a85bf004220140f681f302961ac419e879d05421b14304864e82a716d426285cc829704d42dd8021100a07b40f985bf0d6250f446088c70ffe0dec209814b052e24840f782b70d8a08c20a5c021100a4ab40f68857257a16d209ac15303da07cc09a814b27ce1b140b442318d92525c8824153826a052c9f386c502a605a630090f482a700841bc81f282974f9cadb4145a1a61bb48804135826a07cc9f386c52b6e4422010c02108560ec40a596e310324ab434f81452a7a0ed42228ae905c635aa0a5c3b5028a04f49f380210762306420592fd188d05161da93e7081e05d4010813508560ec41dd844f1032206c95688c326260fd40a9402187620ed4293814b1ade137c11a85e3028a2e0c01080350afe35cc2e08537103221c40b44021828a2e0c1da8d6f0bba149c0a583b1081e09142a08021189e08c4ba0902917d220641db8688828b08d41da83b1088a23440b281450dc208c42048aef0742436406483d888130ed4222815c876b17342398857085207cc00983b5081216d440582a12dc65f64359881b0b72230c96d837b27550ed61da81f3085611142a692f511290ed61d88445076a032443743f5876210ac1fa92f5112a0ec421583f525ea4f9c4de8c4916fe09146b143f5888a15341dd813c876307cc1d8823102ca11141da93410b161d943d143b590e625ec44a43b187621c94384845c87631c941d181f3026a0ec406482348763103c42a8ce8874b49f4937873b24fd0b8e2e48765297909162158245072a10a42e2844908fa17dcbec88c104620b8c6544379826a35121b3c2c300690d861d28cc8863316b430142df85be0edc1d8879085bf19c41d686dc846308c40f981351a3d08c611882df1a1508c696e8d171142347c09a8b5f0b8a1ac49f38c29082a08c452a42df9a3e228468c869f27ce30a2144c42b0489057e33881d30d7904de3848413064a0a242f5815f075e0c6445f82df02860ac409b85f0863305942f8973508e221ea16fc767117e0f6439286fa851307b447781bf02be106c96e86170b8a5c4c45f843912c9057e47785e1082617ac1d7815f11c6074c48692f882bf17ac1d787670bc21c2419282b1264e5c4c0af8289118222fc2f888f1255a05649da80d308421b2436685a50b4606d490f871b033e15d2158c5c310f50a2619285eb075e10dc3849713143a22fc42e806187960182141c6d30a660de20d6c76308c104fea998548824f1c240b8404f819216243b3804f0fb903c620784150e25009601288b681d3179c078968a8027049c141801301d21d743ed85d6824f05c4074875d024e04fc3fd81d31062032442c85d70506565c009413f824e05c4074875d035a0a22093c171024e04fc144c43d106104fe074875d0506579400941278ff60a0c00980e90eba265c40c92ad1d9a18da074c0e9072a049c0b883d1079e53e44de90690cae1fec38285d7052a02e4b0b83010561049e2eb80e9072a049c14482de824f04fc2f780e9072a0a243fd8283002610b42e181270e0904fe1418013062604fa16fc70d0b86104c141801306260c94074839507a64b7440a829511650abe14a891a827f03a41ca828300260abc42c94010506004c096813f0b2a20c2157c539135220c414180130ff622042eb42898506004c0698421036a249c2eb41c791864cdc20a87572d020aba074d50f01d21da43fd86e1121a0b7c8f940e981d221643fd85d90506004c39686cd11a6230c4058705038e0a240b889bd029503a6141801301d217bc4d48831034605c4abd81c7a892175a074c0e901be1dc441880e30c6d03a6164890d01d20b2437081c7106258cc3fd876905bf20a41fa41c7a552543c3fd8769105103a618c80e92c6620c4164828300264aec46b88d90fe21efc16f81c70dc20d848db40e986320b24074431985922432141c3672a1e0a0c1b387fb076a20c40e9875d063205c41d78060876b1fec0b2811510b106b696e81ac85071e4c1da817106ce1fec1d78282876b0d9c18c83b50eb90d9e3c984670eba11641b387fa88cf11643c987fb078a0f2c0b8865711f218dc23385ee88b31e4c3fd876908b21d741e283cb0cae0b1c314830110161c1222cc7930ff620c40e983b58f261fec0078367106210a497a85d686cf05941b38858876709ec34b437981161b1a143c2872b0a09f21a5c6133041081610283b507661bfa102c6dd077a1f7a09cc2052d8a08fc09c429789720f2429c85270ca214a403185f90bfe116426782a50ae2030c06680fd06f20a5c275834b0b6d12e621f9324896f150c7d844b5896a1acc3588ba6896b063435b8bac84b712d412d912d04c2456212dc25b04a6477a25ad1b52422095c89b448d9f8a4934278922287cb0e841d688b687571e4443f87db11350e2621584350bd50dee38485ba86931d9c193834884bb0c4c2464205840a45da122c40d058a113a030c76706f500ae0f6802b00c207563b481c9921a1b841f24061902e539c9da80d30b46) (ReplayFast.packedGroup 6 0x152498d43498d2e0b6a1a0d011202e11d480e433ba02211f423b901d26c2405a18cd3030b325ef2180cfcb1f7e11d47e242fbaf060fb216ec8392c7a22da14fc0b1053d0b6e16d8f171e3a11d478c42af855e354216dc2db21c611dc87642db88f611f486f42d397aa2e8c17182a0855f04d46a340078ad215b43369355002a001c14fc50109d50886894822122560a7c26b84bd09923c8c893912500b218cc01882d305b605d42c187c70f0e4cec25484ed037606b415742db844244ac14f84d71e46132489284bd224e016416980310cb6020c3c290cb226612543008e6485a70a7c110912b0a521a0c009429f85b6449414f85090a0a0b4c110912b05ba449c23d8f23033a06da16ec29f05b6449428284ff06824edc16e88bb0a2d0b7616d9125053e141428481b685b70b4c110912b08fa11d4791912703420b7214fc2d3053e3c8c0d0822122560b6c8928475224e0b761c894ec85b70b4c14f8f230342448c110912b27721d04897429f844244ac23d847d224e4494ae9912f044244ac39d829e85a70b4c2c7422185a6088479184db05b6026c34b42db84423c8c26d858e8443088489384d508ee449428a945129a24dfa169c60122650a7e86b9130844319b4a17905f09861a5c4129125047a435ca21849f2262444c791803126f2428a0ddc76d2265018604b8061114a06ec11088930e52219ca7c80c9044f00d40e98852844322941d1842525ea224a0ddc7e70e120e8c0dd41c58fb6224a0ddc421276a034c2dc875080c3025c14f81bb00c2062c113861705f61962030c22110a60a7c0dd84450fce0ebc0e280351016185c17d80610cb1071638483af01a6103c0e986230dfa206c2dc87fd11860714a1e811305a5088640b822102ca00d444987e71bb6219a14fc429084e214c0f9861683770a7c42981bb2c9e224a169d743067506ee21080d303a606ec01a85b929f213ec3f3429f8842034c2228817044206ec2a683270b72287204bc097006a0b6c0c64097812e302c14f818c812f063404b817505a5025e1d183af077230ac60d8097174d0a7e14f82db0e2a236c4118453027a306a16dc2db05ba2064956829e85bb0eec207961e85b711140598b2d03a6302c1dd95e518560a7c46c88db0f7e208caf697090e724c7406f812d174e0f9c44142d38e2a04f414f8c1b11aa1df438a852918a60de43db429fae1e3142141c529014109a636b8844838f071c5aa826916ca2e5c1418b310d66104422d92ed073a1df445a4269972e0a0c59886b304d22dcc0e38297168a1b4417c845b0d9247c4b2a91ea84d3071c5aa83af05062cc414f8b96838f2e5c44882db06022dcc20b92ab079a56543ce83fb08462d945a28725258a234c46b87f104d21b44359841505160be40e3893d05ba19ac2cb82d286032e5c44893e7137a0c0459842db91220b6c5b98b9705062cc496e82a5170e02e422488c91092119c5c74301970e56945c742db972e0a0c5988b1b07720a7e1c78b8e85074f9c4484269a7ce2cc20ecc1d90dc905260a4916284cf0a54b814239920a08e4338424d92b221948554239920a2472119c549268d085e85d8b9e838743cc875847521c1066e1bc8bdc832b169c18c413f80de066c12640ef87fa0fcc09f406f80de0f241e281a1069101be0d084a5013a03bc0d683cf28fa1b24193847324d601bc8a99199047e4762077c2bf038607cc25280ef0856065439a8301053e22420cac09d07ae085c0ca82690465085e07d906881df0f5c0e181f30116024c04e84a5032a068444d8713106e11cc10b823901be03bc1af828310c220ec43f4239913607cc41b842f05da007c36585df0ebe234c46196d510fd08ce34b876d204a0d8c0e09094842f517c037823928f610b443041c3813a12941ca807b0466085c44d87130bd6244417a847304ce1f843f682db0386037c365876711d1085e252809d072a01ec215844f095a085c25544ad853e21ea10bc44f042e10ac207844d103e1f8c239826689570a7c44444a5832a12941eb808b25b641a40f585a52f1112961e786dd0cf2066ca6a86490b725c4a041c4a5010512a625293a6892b129424a4001894a0002010c4b30041129e257802089231a14010447d895a008223cc479004111ee255802088ef12a40104475894e0082239c687004110b6216924a86f70dec87b438f88560e3a238c4210b01119e2e2885e82c3107c0b0446182ea11d21a7c11d069d073e3dc81ce88bb13641d940b3816600aa0a7c14f005511661d683a117750da636d8369150111562e493d9007e4b5a0e6c1f70a9e0ad20d7c021039a4dfc0d743e585f20c1464c423187ca08c209bc13707d1113e42e88f105f61afa21ec47b11c5079e37b81e716790c1e183830505fe2e7a21cc5dd0ba510b6844855324d910267b4818924010ea6367862486eb4b742e493b506b61ccc0f6817502da3c1c36281330e4a0ea4258962d000a41f446a806d100e0f341a2907706ea12d411f906487eb1d3c32643d9aaa65cca04ac44b23cd023604a808d00450ef60c682fd192505ae033969b28e605aa1dac57b05d90ec6bc583b0821b0434087836687630084347849b2f5d0d9e0d28366874f331422a8c9c83b7076c27580b502050dee846817d1ee90de6340802085230a446ad437384f21a5a19ec0210a1a43a2171c4910041)) (q (ReplayFast.packedGroup 6 0xf4c10a424f8c821a34032827b0c8a093a0e6c03b00ae0194018823d039a1e1c10a817500fd0736009806500761a3423b80070c8e1904321823d26ce073492d9145042a18f40cf9044839b09d4374914680cb1a3401d8477000e09c413d86470c8208f40e6918b228609d43e486e3080a5094927403b84f601947b4827b00ca00ec0cf82150c023dba10ac68d0b1d019601d827104f61a3410a80651e7a067c2c782c584f609c43008f44842b1f2401d800704f6191c320868d0c2218b411e82c5007a551c13a81fd2a5a08547b983251dc2067c3de9413008a0a7c2c5858f0b92008c2fa96e4858b09ec7968f2b058a509479742c58dd2004c3008f3280cb08f4003806500761b8c0b983170592059e13d868d281a3dd40cf858f0c023e3201dc00704e209ec32386410c861a3411e82cb00760b140b38f6d1e863e0c24b93df0f921b8c0b98317059250347c442cb9df63be477b8eff00ca00f424b87c90dc605cc18b82c9281a3c02162c2c50a7a001c13d86470c823ca47b58331055203840ff42c58a7a00ec003827104f6191c316823d01c2120c413882f0dc61dec31e8f2100ca05cc18b82c9281a3cba0bcc17302930b24a0641318abe126a01cc53d02f200e2003c1310c8e1a3432286110c8619048ee827b04d2553c83982211e9a00bcbe8953904e245b402b8e6b238208f43b18149219253340e3817d26f222b403f91db0f0e001c9b381ab2a8d0a0e96e876c8263582c34682830522503409882b3921a47ca148d53904e25094176428384f61914346828305131804211428384f619143468763084509a61dc91ca82df07041fa41318d1a018c308860f2fa24d5400a8527026105b69f182ec826313acbff40e181c21a3409a84ed0c821844307816d2a7205bc29593552a9e005400b800b037a13ac0e3826905061804098428380c6178cbff8c0884d3178c86b856926b2063e2ff869482df1ac40b7416d82de13b4358827b0c8a190434682690a5503860b782710c8e191432086430d1a183c309862d047a05b43b2872f05061ad435680e1044247dc8fc917703c6551c37c86650c1903860c787650d1a1ba4144872301c10a2633f942506950a0e13d97d1099109a60e6824f8c0213220e6c4ad1ee5063e276829501a623720b6c4ed0d1a14ac1e9816f03da0f1c0b684ed006a1a3413d97d127ce162c16186b1097505be00991ed0d1a04d40b783cb07ce0f0c1ca829102e219fc0b28d5b172e074c09383d882df1a3409a84ed1a66004c32086990e4a00149f397e682cf452423b8f308293402483981c1219104c6845901f038243d208bc23d0896045c18687f50fe64d9c37181732fda44ea08bc2c9059a25144734097812e30e207bd7bd255501262e493b50092149c070932d03da02e408b80f7027a133c39986c5082a1b643b780050a260dd40b3411798ba315459982b308cd03de02480e103da149c2e493b50d8a052437081f7022e04c407b8b2b0e661b6400291e905f21c420a4c5c9276a012429386c501c2535408981ed28660a5c1ca8733082a1b640b780050e4a05220b7c7330db21dbc3a680052ac6144c0b3c1671a5504c611e880d06d1045e6798b5718f610541b240f7963a2fb45e18bb508220d92070c04901c217249da8c3f0a4e352c35a80f716ea354c367845081ef012429380e11a9617249da8c3f0d6a07cc141814f07ca1b4407b80cd09e6045ca0b94cd0372583c08486e102de14a48f48f53239e513423b91c4822f0384024814f086a149c6a580df044a354a07bc0490b924ed40708c3f03e60f940a785e50716037c1348d5281c3149c02480f7085604f407081172b4a240c67c41178092172407093b5022d03de07080490b924ed407b811798ba5c3c46988c313d503de21583bb058a0b2a070cd7b009217249da8c55071e0b841dd813d19e501262e493b518d603dc5cd81ed1abe07cc66282f70856366402480e113aa05c2070c0f7173607b46af85c9276a31ac024857927ba34dc1d080e081ef36642e493b518d6012408b8d5f25ba0dd40c680f7099e0a5c5958171198a1d645ff41178bc206fc2e4840d022e074c1dd808902e204c497c818f01ee58e4271871b025a044c1c981cc81c302e406a818d049e0a2466281d303e62e6a024cb0b1b32170c09e8171264e230495686c90e1a17249da8d9500923b3466280f703e657245cd8d5f0eca149c070949c89df04d491f44e98bbe26d2273c47724ad138e2e486ba86974a2494d834b2631077e0e0948d0f82077a25dc77502a6497425d40e1831a038435b8c6a8293334c0a48cd089c313141cb806c89b73c7c874847721e113267c3925f08ee490a262c0f70d621acc61544bd9ee648b423e926689771dd425844b98d661ac462844b3831a1adc63044b19ee612be91684ad88ee4932255cd1508d2356c3138d5e822b0454252c6e108d2355c171926088b700b462186b30d6e0632229d04b030a4822217c013052a1b141ac91ee885b1b1414a91ee846308c41b18810884f11d48e64425a5ba034c3024423a392474423b8f5687db07b43c6816c87cf00d4293801282170a3c21f92e302150ee67a683af88ee47021ced1d30737470423a91ca87230fcca364369860607c4110406180c2203a1b1c23111360e6c3c8436186d20d845e3839b17790d8638c836086bf) (q (ReplayFast.packedGroup 6 0x3cac7b9844b055209d43e487cd113e1fdc907830902923dd2029d443007604c42578189006a06a4039833b00a607340b3416d9e9a3dcc3748f7482cf44f40a0c477228501960328f90815300c423b901b240a452c87880a90f96111a098c3af239503868c584771e7902b678d85a108ee43aa052c0070d1a183c380407f816a02b42874065a49211dc932403d807a1f5201dcf5923f611dc900402188ee494a00cd23124a211dc7bb400780fe001c01082cd0031008601d868d2a9e183c9aa8641004201fc032827104f6191c321862d047a3d048ca906d234a446c01880392076067c3de832503fa1f44a1d80a502fa42f200cc23d0d1a190c320864704f600ec03280212a9e0384316813100620064939909721ae00149bc91048033019411e862d0d1a190c320864704f600ec010954f01c2001c03f8131006200642418827105e1b8c3c794dd014a199400290d7211605f487a40198d1a190401d806500425f44aa7860f26aa184429e80191c2e422c819819f0f7a163c1a197ff053e061a00cc0650a7a08f4316868d0c861904323827b00760084aa780e100fe183c9aa8131006200640a0914f2072435c148819f0f7a00141e1834306de0f8a00cc7c90fa21b8ca1d8019014a00140be90d721e90506018862d028104c67968f0b1f063dcc01e90d7000a00643eb933b26ce0504241402180ca001c11e813104ea1f343e287c90dc60aa4010816703f217fc346807f02f2018c01d827104f6184431697d12a9e03844d8816d20d63e5ca6e829f0cca518c848416d847a07040b6843102fa3cf476f8019053e518c7bc416d82ea0772098c02103f2001c03f817900ca00eca9c827104f6191c321868d0c1e184c11e8f2b22a6445c01893552a9e005c0059063299a07049bc817d22aa04c4a4d83cb26224542098c131027a04aa098c2c3206e14f45384021800e01fc0bc8065007654e4138868d047a50bc010803100a608640e68175042a183c09881cb02fa1844300816d20e2087ca06909a843301940108031007650bc00381792a7209c43238611047a07e4300816d299a448410f940d22cd07e601d953904f6040c34680d50a55008601d942f00fe05e413d86470c821a340108f331e06180429581c100265f8c015890a804319fc01d848f0d1a008442088b9107a230ca17800700ca09ec1ca823d04ea1f2437181f90c020b1478680190e8d07e603280070552191c320868d01c2163c1e983d100c25f8c237417980fe019401d800704e209ec323823d02f208647878f1104ea4b2c0fc421982f2191c10c960b2161086603f800700a601940bc823d04ea07343e481750dc601fc01d800704e208f40fc90c30c0208520fcc60f0c26537410c866506b61f4c4a441798076001c13886470c2205e485490b905522ebc9f190f682f309ec78d416782ce09ec7bd41678c8e455c0038271233a00ec30882a9175e4f8c93c407f807654e403f8fed007601fc0fc81672a72001c13886471fca3f9c1548baf02f107e6a9c86411fdd01fe0328167006200eca9c82710c821a3411e807f2006407ca178fe126f2435c002407f80ca059c018803b2a72001c1388647047a07e47f98fff04ea50bc3e88fdb287601540be807e843f015c10f41f982ce015c03280310d1a00eca9c80070c8e08f4be8954f03f2157c14881790396087e16786e9293619840e98b4883f33fdc7ef817d039905e601d868d2a9e059c0329539000e191c86b8291281a3fec7f1902d0552087a0b3c065007654e4003827104f6191c32086430d1a183c11e8ee71dca3bc477982750f921f44371882d26aa0384028863b062e3b8c148816680cb05e401d9539000e09c432386450c821a3411e80651fea404c7fe8feb00ae07340be954f1fb901960bc803b000e09c432386450c82184403290e5214e42dc1548baf27c6439a032c17900ca00ec00382710c8e1914320868d049e44fc8c2802f091e19fc253922d107e1804a1788a9002642040fc86ee849f05e402980650076001c13886470c8a1a34307823d049e00bc0e6849702ea05f43e486e30596525425085652466460c33294dc8597419c83f94dd0b1a19942b19082849f44f4300942f00264184015817d03821db41e98900839b00bca7f849682f300eca9c800704e209ec32386450c82184411e8f271e723d8c77482a900ba1a2c9f18f6480cb09ec3228f6700ca00ec00382710c8e1914346918922820aa45d7924705225032032c6450c82490a01dc1790c8a00ec13d8f5f0d1a1904323800700ca489411e913b005e125c3e486e3080a50949134179810e191401d827b02f207343008f60839b001c320864504f600ec0bc8f630d1a004c37494251ec905e601d86450c8205e4916960b010d05e634680870c82191432380070076019411e81cd0c0244f401782a9175e125c0bc922e839b1d8c043c03b04f619147b392290c82191401d8087248505e63e486e302f1021e01d86470c8a450434686410c8a001c01d8065047a00bc24b87c90dc605cc20282c9281a491a032c271230a462413891830c02004c3749425230d00ee00382710c821a3401d847700ca021c8c681cd284a463a0e6c6e9002618048c8408780ca1a3401d8477000e191c12782cb039a18048a5808724c50b2e3469424849f00ec032868d08ee1904127925f0eda) (ReplayFast.packedGroup 6 0x7c42e883e90dae0a2c3cd85af07310096b0a81f3089e07b419c80e9071203c402081112eba0e6411080250fd20df437281f10f5501060f680f1009e5d741ea8221004a00d4421844303b25fa43d5403d805600ee0f681f3007604440278339039e1aec07685a302c2033408d403b8ce21c4c2f582f50f220d1c11082d70f2a51f414682510e1a21fa015d3e702d100260158696800b001426c80090cd200ae001868e8013576c002c00900ce001404f84d70a5200ac33a805c8057002400284d724ce03fc80f809d0a52135c04f806702024754009802b00b24654166824b0d860a5c9a79470800b002426080ff005a02a401d803d000a408c23a9018800b13040208069032e019c08080051026016c7e792551006456202dc47528d23f1c31891448083109c8ef400581fe065c02d84c100d2019c08082cd00823f3c92a9211006e029c3338247089606148cd821b10ea41440df810522b24d74a0892810ace1cf4002404181fe130423a925f0c0201042954069a33e11d48c6404180821b8202dc0350a4e0f9c2ea802b10c601061c89614807b00b40cb80a900ce040407f91c320263f048c29237059a51a43eb93672aa244fc020881323fa112c92186010a5600f4471946f102100f60c290410212031a01dc009098200b40cb80a9020203fc33a822b007a096c01d805b2386404c7e0913f0c6a0a9c4d884ed27ae490a02dc22b0cea00f412d84c1020211d48e68fc7228a0914901955108961f343fb8379061d00ee01d8601250900f613795668013130408080ff001201a433a823b014a00b405480ad0156408c849805b02ea00f404d813f0b3a1804b4c86f105920d6c0ef405b81fe408c0808fcf23be08ac01d91590862016c0bf905101824842055c475015502b603480ff047604048e190131f8242040e080ad045644fc160805b054e410453080c102fe47f2056d1c302ea026c09f859d2d3202b48fe40aba032473484281c1015605d404d813f0b3a5a6490180ad85920d6c22581de81573f1c8e6822b05824514122825714c22c3c0bf826f240502a687290fd08ea43ba052c67500d2027c26b852900bb5a6411b829700b24752004c10101fe02a4004809f013a135c2948525006a493480f92670cb6017486690bd1f46417412582cd006e029c8cd812f04350176009802b211607048ea919504961af2004c0a9005a017400480ab08ea40648e690ef1f8e463484280a70cba0292055c19d23be43f47e7902324aa56d48cf80a70cce466c123823d047e4844a489159068a11c4427405d80ba11d402f902280bb406402e918c801302a405591df1f9e408c8cf909320a200dc05382cd03ca041c00487a521fa56d407240ab88ea40648e68fc7208a46348429469006e029c0f281070d3502a68e190131f8243949129081230a48dc0538667014b0704125919a8107127c3078101269a02f2037c02f04aa020a02cc05306ee21f2029c4a3002500f608082bf013601bc01e906928f900f67e791df22b20b0412d82a70d7d00ee3b19284805b48b4933847524990066923926308ee3e32003c6e924f1000e00c80030c8e1914320862d047a03fc080803b000e08843b18601035640247da91c109e226c2003c03b0006040400382a50ec5001e01d80030202237407f80190c1e1a3424f8273000e191c32286410c8618b43b685270c0206ac04b8601007a16448fd92312306112c0168116807b04d4047403b8006026c07f80190c1e1a3424f8273000e191c3228463007615348de91ff00a6481201dc003000e118c08088dd01fe0064307868d093e09cc32386450c86149c01e803a80a7460489c80bb201d00f62938707011d00ee4438097249213c47d78f951f923edc05d8fac8033000c00386410c86006401d92730c024a4a01dc68d0c82001c001860f093e006401e8273000e191c322864101fe040401d8462807b19040038003003200f49048601243100f6320800304e61d9401e91a923de0b24167940d251d00f634686410c8a191c00182730c1e127c11e91a92486497c8b2803d02e500ee30081ab23aa48b48a7924d203e60148ca40198136543c3b6854d2431000e00386470c8a190434680a52886000c00c84c90962014c3b6858f06320c9a00cc0030c82191c346852b2fc61914321801900760a0c924403b80261acc38387028033000c323868d0a5613b405294430c8a190c316823d00b20064134803b02823caa01dc7070075016611e868d0c861914323800700060294009960b015100ee995827480071a340529443000e191c3228643047a000c300803b01560164054d4430846019437480ad015211dc93182e7281902b67ae8f331e3e3e3422582a904ea5034ae087cc80b3108c2d091ff22823d9c0c481cd00b248a2055c6010c82510c32284c880a7190432180528077000c30080a50d1a1904a21864500761322029d25b015611dc7c1403b8006180405280070d1a190c32094430c8a01942938127134a1c1cbf340038d1a0294a2180530d1a191405686430032001c32386410c5a08f429380fd11ba00ec0d580031ec23cac7b98edf065a13c460d80f7012d000e0d58131095e06240a4847722863f1424681cd0006245a0a4d223227a01640e640538d1a19140529443015a001c3238641047a149ca21803b00a63d347b48eed1ec2)))) (q (q (ReplayFast.packedGroup 6 0x230cade880b01ee41a4237409181221da400980cb081e0194034816910a218ac95c88db1046035c226839503460b1a048c7690026032c207806500d205a404888510c564ae436788db1046033406b92a523e6113498a839510161d0c99086b30de1035e182880b0e85033600986e10f8622fa048c7690026032c0b48091019a02cc3c182ff0be21e0447740cd80ca024400980cb02d2202c06680d70e620efc39a40d78196019440580cd00260c141d1811e819b004c06688768123004c065806502d2024443b886d01c617c440580cd87e221e2048c0df019a004c065840f0122047c17f83051d9e234c46181032b7a03ec06b81d481f7019407bc80b01aa1c52048c0cb072e03dc009806502d23b3c39688d90f7e03ec17f8305089659e416e8735012223ba07dc7692ea103de3b480130196103c07d80f7023e0e7c1d4872d23e64c5c8fc40f7817603dc03240fb90ee0e1437240f79016014a066c06501160274049852b0202033205dc7690175033606385cb023a06da065c87f00ca007c2e18169106e226c766971311a61e4446194f901e2458a032c065019a2042042c76900a6108406980dd00f6155490d4065881e03dc042816900260bfc182843d0196234c46c88c30f7e03ec1bb86a900c903ee0b488ff0e6a13a43a140f7810a01a400987690166177406586cf11b64c7c41186a90d621acc1bb871501e203dc3894085803e02142ea40f780d211344de8230810b103c0b4808481db1b1414a9218819f17142888012819b05a444d883702660cac43f406982d201a2012c17506c60eb401288388197004cb878328818b1fac3ed870280b3016478440c187d643540c09058817b22bc160864b296102ee43e80b38dc20aca055c0cb0ed2014c216405580aa02acae48766815702cc02a85ff0afe056405580ff114e1eec2d8853306ba1b4a059c1590afe01540d483c90ec9021e37080b306f211cc0d9808681671b843c581e7056a478202ac0550bc615fc9ac405582b20154056c6970796000c056405580260de402a928b02760c9a056c0a5067e1a3a055c3cb027d029634b80032631021e0a994430486441c810405582761b2201ccf6f02ea474401c8055245211f401892570d2e000ca12828724c609b4a4d919080ab149c30f4039a3a2149c7b781750332421c02a803924520bccaab937f24be452c13181cc8073067c8238199210e11f492b95d10d2e452c11e808707a200e434788e124c9022628c90e708ea43fa042c01f0c5602242e9407da3a211d48e4407b81a6108415b846d0c0e06d2039c28f0aa20ba2034c437085620da032ce010ea90176364832700c9016e1d687ea80b319547ac4025888200940e7833901da016435d850702b615f202cc1ed02ca01643648767064e162493e405982a2009404d83cb0ced008691a80211ef500f6383865e80770e0c87b402ba476139c7bf4025804a149c01580250bca17241a793d90372033406180cf070100ae012802b083e07b40c3851d0af2048409484e301924f9c2c981bd02d601cc01d805907ba00f202cc1f30dc201cc02497850c0223a2024c1f3029e2ee201ecf5b2ca254ecbd4403b8056147409481210b2603240de816b0a52138c03a858b035d00ae01d802b006a07b41ef805b218900ee0f9803d01a6012403d80cd007613cca13802b03da0f5412680350d92118417890da807707cc01d4049807a00ac01a80d303e6012401dc44f007501260699427019a07cc0f685c909e602141ea8f15049a11641b0403d82d200ac01a93e70bca17240c393d907160cd41f980ed043a00fc02685290d8a1abc01e8f13218e01f402c403da7ce4f642e485e5071603b40c383f3043a00fc19a802b006a07b401e816500b900f69ec85c90bca0e2c076818707e6087401f8529009a0c8c1a4402b806a07b401580250bca172419a803d00d2061c9ec838b07e6037c076889d043a04b401f85290d8a02940b28049064602ac0b8818d015a137c17187450542319a056c4b303ea3642055c1f301660c1c17e82d2814b00d402ec3d500b901a601285c900d2021607d9417299a02140dc4069804a03340f684f307aa00f401585c9066a00d402ec4610d8a1d9489c92191eba095425a405b83da118202ccba7026a2ea2027cf491e9611d47a74041a36206247a6403d804a172401e81870372010407d80852999010601285c9007a06e40c380c3019a08741ff83fd03da13d41ea81f300560cd407e94cd018a08d40f986e122d6401c8db883305b2053c883403d83e600942e4802b066a07b4a0b804107aa5714293803d06c203fc07e88330d8a12dc5d14041a82e03b41f9889d02ca0cbc0ad80cd08aa4f649b685290a4e0e1c14481ae807b172419a83d52b8a149c01a80ff0d8a00f441984b5236900f6362818909c23d42012c02b007a009420f81f3089e07b41144025ac2a00ac01e8041006a07cc0f6805b004a24241db81cf0d860db431240258082585401a81ed03e6009402c805b0d7616e41c4844f03e607b402785bd039e1adc06f861711fa233202dc1f3089e1afc47883b70f361cc202cc389089e5d7416f822100b20df40f887e708060fa202cc6590d7e100c3614041ac2a07cc22781ed0222050cbae822100821afc3618625051609ac0ec404183e60e2422780410fd61eb4381404183e6) (q (ReplayFast.packedGroup 6 0xa12020c6c5052a003c0fd800f0026014c1ac800f00020c6c032402f8002477c7a8847d2385003e96e8035001e04942b8932e801f4b7401a81ad0d8a0a5436483272b85000e3758a548003000400780648003000c00082712a1d003e00080030446003c017801306b2000c00082730ece01ec217402f8002000c1368040801f2cac000c763000619bca72950b001e2394001866f29ca002400091ef0a4a0a52000c0030cde0004007950b00124dd4a72802f002605dc02884c7082e225c432405187b60a5c09b402fad7a5b1c102852501d9003e00080030cde003c01780f500a21a443b691bd08da014a028c001005e03d4007887d0eda46f2017c00f0002000c337854d0d221db48de820900a5003e017800f064a000cae787670cde542c34894e50c8a0144953805280a3004c8fb822123de472435886b30e0e07fa017c0030cde559cae7876700265f9411b951710fa52b4028809923a247dc83c91f92a161a44a7286630df2154c110862d23de12540f186ab0539003e1ef8001800619bc007800900020a5c111802f078a202c3b68053058d00be001866f001e002400082230d2208b414b802f04120d540558400805f003c001866f0012000414b876d0446542c037833700ba46f489c82551eb9000600795c90006542c009800100820d62000c003013e08f43b6950b00de05d433781bb1eae00bc000878726764d9c05991c9104a4772059c63f0952551c276829b085d027e3b680032a1601bc00781750cde545cb37869129ca21f483c864523de06ec7ab91d12392038c12c81d1237a0dfc8fc4099800619bc43e86930c8a108a007c76300ca000c462865110c9000e00780032bb5010621080d301ba1812001c00f04f2027c13d8003014a0264a5f827e8007003c001804104f602663b1846300c90106aed800e80071d8c00780412bb6003c001827b013e1a3c05284d080df026c27240418f1a0724009403d8ed2004c0b480b305460bfc09b403181e205a438982410e69003e33f8041001e00c40378085083600f413b842525ba0a541e683c7002605a404c85b90b2e1714996871510a61f9c45280b9082a10cc12e4099879a0e5496e8295064e124a01ed2dd072a19fc00986590d62171401e8492810b1b0c1e6813680df00c4009876700de10bc1ac807b81aa12fc08195390a4a108ca2891dc80df003c03d86410842034c03780ca80f7108406982c100df0b940da405785fe033a018c00f008200c403d827700ae5f8cb1b85730832019202bc07b001e015c3b1839500de23fc46283cb00c901be32881690e6a03c42ac871280af003c03d82770006010401880130d661d8c8f79165054e3f5c7c391a90592015c347866901fa0bb202bc05723de01bc3c286e302e6497c261927680f705a402086bd001e00c41ca867f002602643b1807b0cd2035c45e86510109035e00986b101c6196432380f680f705a402086bd086e004c17680df0c4a089406b865880630e5433f801302d21aa432080310d7a026445e807b0ca60214bad86a311d502661d4801280631904018975b0d821a8c47580fa806300c4575806480630784b9e400f8062026413e80292a1e003c08382bb0572080c08180650af60c7c30a4107ada65bd435180fb8f660192007d50f00ca0d6c01895d50ed2026413e804101f60aecabf8203020604dc2659539020e003c48691ab1f1a498c00c89190001041e90d91bd059e460207dc031120e1b142928556813300c407d810701ba0262083cb4f137a1b1207dc0310c82032cb7840f78a4a1a4a065c653052609fa018c041006209f407180cb29be1afc0b486bd0bc2004ca5c94330d85038e00986b10d661964bf186be819700c413e80410ce21db4071854d0472032c32f897b0dc9038e13e816921ba48648de8f5d227246040af8057039901763b686dd066e5c6422f40318062037401889bd00b9033678d90eb08ee438202ec0310c8e507c109800b0a4a4d8ca87876d00b900c6a8780cd0cfe0a543b6826701da46a48f78f870de2003c40787130b8a112446488491156007c009956f0062526c37740cd8082004c14d950f0eda018406686710d621bca066d50f2afe0a6c030876d002605a403285730b8a1ac409b91a923de0bfc167883707de1e42020c23d0d2e0104066852500260bf411e809901c61d8c7c340e381320a541bb890e819b010411e80cd0026097c12a824901c6026407b86e9052a03ec09c911d05821db49d980fd0f52503207dc23d0c8e4ecc3b191aa81ef02648d4917d22361db4172903b030600d40d683cf05ad038e11e80d78a4a1a5a020c041047a1a5c26a96ba81331a9ca724041847a1a5c26a823d0c8e1a4434b85250d4e4ecc0668041006a035c16b879f052a02648f783cf0ed90106009804102d9035e0d6876d23b90106020818305ca40f2066c76312a901a60b48068819701540ac8834812305a4113406990721c7c0e340658196103c0b480130ed201940ea86e101661e0c05d82ff11de0ac452a86a90dda243cbf1820f040209dc3ad921a80cb1da4065840f00ca01a40b4809101ae03343bc85d2819b004c40580cd0d6647bc362890701b6585425f935707e60fdc08e857b05dd0336066873081af032c009830500ca05a406b880b0e69035e0658013060a0194066880b0e61033620792b911a6) (ReplayFast.packedGroup 6 0x14c16a82810d4e07ac06980c1017212f422d8123096a0ed4bc988fa80530264021803300aa510c9aa860f0d4e0054108820d008e012c081854903d201cc07c4023897a0a0405e84b50972015caa48dd512490056011801500c1008e0198043129a0644a4a807507a2510c9aa817b0502183c055814d0ad623840118213008e02e2011c2030146008c08180b501c60e9200ac043006606a41e880150c1e19ec140804b00a6084a00ac04326aa00cc0d483d307a20e540898043002a002c03b828103de00a49b484bd093602ac03d8053042601b422d84c50c22102c18984eb066616dc40087fd0a5a212c40d83c101160c1404780970e1601ba045c18d024e5f9c037c1350b82151a032c60f0909010e01980d3001d00e62258b3f1f7900ce04e809b027e1a5c019849f0f5e0bea019c09b013a04fc0488043007200cc05e869701160e74049831c807348048fd84750a1500ce04e80910086019404d806f073a112c019922b04c2066a019c065013a0244021806f073a112c0808301013603fc1a08175016e0284076803917a600cc5b782610a4500e609a84f117ae00b4ba38038816f02dc6ad40ed813a01bc0488043073a0c74035c0530d8901a6035844b00d204d40c68bd3077a0c0c1768c3926fa0b0205bc1350319024e04986c48117026c07f813f01161b849f782972dd60e42049c1010126026c07f813f01164c1c20c85ab01de0fec05b83528073094ca18400180720002071c18f00010376271800081b7115400040d982d6000206bc1950001035609e800081a7187c00040cf8b220002065d35900010046008800081935ffc00040c7abde0002062c187000103061528000817b47b400040bba99a000205cd3d9000102cea0b80008157178c000409f8bea000204cc57f000102462938000810b180c00040838bfe0002040c5fb000101fe2fc800080f71724000406997ae356c18182fd187a08cc64b406580020194293809b027e0274864810100d21334269936921ea1abc2b790f305821d2a035c6a72bb101a634b81c280cb1f3c0008527013a026c045800101fe04042609443093e0f84353808311da1abc160821680c3069c0d2809b027d017633f804f08f611f48df405ba38211f47a640598d42076a02bc67f06e1014e9f3800080a310c4000404183e61b82017c0010a5200042f2802f07ce4b4468a801103e601046af935b0e5a1ccc2524041800200bc0ae83e6805f01040178d5e8083355c0f984690dc205d42a584ab067200f4171935b0b16493a01ec529000100be0b28d151ab603243ed8170804f0004293818d27ce310c01380ff0202061c35b86c507e60fdc00282ee804f00049f38c431aae149c0c684df004e040c05c87730e0e356a013c00127ce149c3628c43031a1adc29480f309c6356c364812709dd009687e8fa109e2438a009c0010a52018a007c4dd02a5000e06080588003009429c8003026e000496e8024800300940008013004e11fc017841306ca003c0e288a4805f000c01380130fce17f42e8402782d2000c009883910a6104c21c9762804b000c000800f02ea004c01380dd005e0e2401e81d3012204dc0128056807b00bc01e8000805f000400781750842034c0da93b50b52019415b804b0215009e0328003000205a401788370f221084020828f087e0d3481483770daa08bc460802704c90106000802f007b05a441b842100061e4420985e1002617acbb19615101d00be001803d0006003c034840f001e019400180012e8240a416f8716803f19cc00dc03126a9000e01780030176006c000820101a6007a00dc02f00360f0c032401b80820e5401789bd0006000414d801302d221f403086b10b8a47bc00d84650bd61b440b14041805e1d9a018c06b062100be000841d09020ff401782bd2a1e0d14a38402f81a6000200fc9bd00021074160876b06a2182a001c0010006062c0324001800214e400f40018062000401787130026172c4de8791008219c419a83688083003c0b4961507ee26f400f80f1005e20dc01883ab10fe1ecc2e1836a806300bc009829525ba167a001c43b09010006362802f0002004c0b48837101e1da407885c523de000c942401f803e00c4020801306060be4042950e8083007c96e86c5052a010200fc031005e004c1ac85eb0eda1acc8f7965511e6007a020c6e1121a47a2018c0310fd6104c0178713001e004c06287030e86052c59586be806300bc38981690e6a003c267870303ae1d0a017c445001e004c0b48065005e014c1ac830504461cd40e9835700b600c2017c4450ed210b400784450ed2004c078806502d2075401780410d661cd439881d3254900be00091e7001e004c0b491f30d9e174c0e9852505d61244312400f805e00d406e8013005e23fc359800f10220c140b48901085215342de85c3111901063b49315264247ba017c00f000205a402094fd01b6172c06a80dd097e149408e805100ba040c2bd9655281a122c017821300fe0c82017c00100a6082c040954901c600ba028c04129fa003c028405d897e047406d808b01fe031a020c00f0002004c020805d052a1b143b691ef251e1bac942405d8082003ca7c80518002004c3b683270d920b1c94586eb253101060008041101653e421080d30dbe0afc06c940d0a5606d405e86190cea19cc42384dd033e))) (q (ReplayFast.packedGroup 6 0x41c5400f8006000400780ff002a006e048806b00410046000803d003500360488001007a18640088081013e018c01483230132156c3bb800d25ad00a600880910d4e582c01e800100ca000c0c68029001603fc0188035806a067405c4031ac16027c0408001071602f4048818d007a015c0278135248500a60008025007a0b6c05480ff005e11d40148feb218e3e7487382d100be039c907402f9f3e13c486f402988ea02247f54017804a43c423a90e88023004401e944301221a9c3078003002e1214010c03d0122010c02880bd0386013c0164017807a0044a2180030122183c0008485001e03fc00ac0b30189004600a801101fe5e12008c0910002040c06f8003002a005c02886a70c1e02f40c6803d090a011c008804b005e10ac30e8d90802f0244000803d002d00560488003000200f400a801782ea010c191849901aa00a200ac0910d4e183c001803d00a2005407f801703e61214008c0bd007a12f40278010802f03fc04886a70c1e00f400b84bd00a623ea00bc0ff012200f4244936901f20a04bc68048802b0bb404886a70c1e000c0c68001007a12146608135202248ac9169183245e3efc8e082ab1bc1000e04880770d4e19bc05e8001007a000c07f801700660144176837307665e1400a401780ee19bc00180ff05da024435380bd000200f449c960b06e61a5c04d805111d200561608c9d18260eec25b4003812201dc000803d017a000c032960b0d4e19bc336818d09b6006421184c9002e00e400a95d103e60b0425986d711f5005e000809108d20d7c22d4015807a024400080bd00ca582c353866d031a136c21184c9007202e40cf804f00a1003604f8081001a13ac037400380ee0244336860f007a000c2428020800702f43b24001807a000404f8071020202ac00197d100fe0082001c00100fe027c00140119e3643cc23e90e080030004040808300e2040401e8011004219b400440118102020c001c071020200f47bd926f08fa48d2000c101012200f4000829f00b2188430886190006582c008849d21ae031c3878009002a014407e80bb02020244029801702fa427c84e873b2129005e7c38ef502de3c3200ac071020200f488080731e3d004600080032c160a7c30c810100e200f403b800b80b6495c914847d1edd000e14f8619020201c401e80030012003a001c0d7053e186430880912a9a040402c80b100e203f401e82072886126c03a82ed062a03a498c84bd008e00c4001800b0069000e080837b0dd202f41c640018006000403d806f0b6601c408080fd007a002433686690cde0bb4008801500a2005cb05856107da1324211872b00321ba41d3401781fa00f4004866f0cd21a5c11e866d00e2040404882690962004c3748045031a11e402a978508120c2c13b9142802b01bc00880fd000200f4004866f0cd219b430d807b00e204040ba80152c16005c02e80458026488c17690112f0a011202ec071020200f40098091031a09a407e82ed026a11e402a805d2936038202eceeb05a2330202ac2ed08ee5e1477680458a3232ea009d24f002648ba00bc10100e200f41348061249e48bc23b816c802b4f4c042401181fa000401e80090cde19a4176866d0c1e029434b806f00e2040403c8015002202b400b88c50846006403081f709f2045200bc1010122005a00ac001007a002433780fd0cda040403c806f0122005400bd60b021a07aa00ac015007a162c0424015800200f4004866f01fa19b4080807900de16ccb7281ea800700040388101007a002433680cd2c16136a000c06f0b6601c4080803d0006000416d93b700290006001960b0002014403d806f0b6601c4080803d008a03242b080170991013e048806c808b000c000803d0b15005e01e810100e2005c07e80bb012200ac05e806c80571bb40154017809e01740be9074802b126c9ad861b002e14d2001c00100a201ec0378071020203f401e84bd010a011c007800302f653141fc80bb06f61ba405e838d0061000e01e80710202003ca218091021a12f4028856b06ce0114095805300060d9c1a282812d7612d2005c155001600a2000c07b00de01c40808091007a0004042810d010e022c29a803d00e2040400780910ad601540d4801502aa0f5a045c03d00e204040078091021a16cc045856b06ce06a40aa84570016051a045c1010122043429a40878c2614c41d8400180e2040401e960b010e186c0638000810f0264b058071020200f429a801726b60006000805b80b611d423d8f6680f702440354077807a0022039c47d21d101c6048803d2ab901be01e869480db014c01140618202024401e86e90dd65574048803d00c2582c03584b080c3024401e84c90d4e0084000951300b73dfc23b923a803b007406180da80af071c0e98d5a809704d48c182cf245d011e02d91d280633c6c879847d019d008e1fa81d308b5004e23b8f74802302640c9400b80160264055803302ae06a403080430062126400b944300aa06c402980cb0026008c00883b5126a038c2988281262a011c07540238132010c018800b00aa082ca808014802302640558033002e055c0308043006206c400980cb00a6002c24381a900e20044a2180550502011c20380af0045011e22b83d68047510c14080130156101c14c8023010d00a604c80430066510c01494b526aa) (q (ReplayFast.packedGroup 5 0x24242826908ba00cc8d88051006643240bf818520e640f4033803f01ba503a003c00723de001c006803d0122002424280050002108c8f991c91f72474407f84f1201a1464029811918a20ab411040078006003401e80910012121400380050002003c37480191fb2443492380ff12720aac27884632436112c03488991871003e001800d007a02440048485000e001400791090992497c92180ff127240ac23186f10a320aba007c003001a00f40488009090a001c002800124b248f47e9910308ee3e0407f8939204e118c909806904e609e48d1880322bd001e8ee800724ed0036002800b80021f3ca9c8102800b000c005807b000a0044b05800f00190046002807b0006003c1b8400580f600f40488009090a000c002802d0086070c02883710082013c00080c0800b01ec005803d0122002424280032c16005c006800500563df491b847724a9001607f80172c16027c040803d01220024242807b0016000c0008005008205147e8923b24ae409415584f1006e017c008806f0d4a005484a81c100a62cb2008c0012c163f4407f9025014e02fc3cb87a1000602442d88011212a07044968b2d01ca1ae444782fd020a023458c4017ac16002c8f34015832e0072008c1970aba043c06c400b807a0244004848500d600f40088015000a12f4b05800f00150056001803d0dda0054007807c802b00f4b05800f073500460018011002e0052008c0030022005eb05837080234a3c37591ee801b0054942400980064c54004800d002a0244008806b2509004600193150012003400a860f007a005c37591ef05e6004403e401780064c54004800d002a183c01e928f05e60044923847524c5005600a86e708d5005694486e923cd0036307807680134c543078003012200f4b05806b00120dc2001c00d000600f4a128003003e00f40008091031a005400d960b001e00840028023002e00e403e80952365008e001803d000202440c6801f0036582c00780210082001407f81a100a2008c012802f08ea431c7ce8feb004e42dc9e8822b059203448534027a8d20b3412587d90fee577a011c003003e00f400d960b001e008400280bd009d0086a12800a8037000c010802303e6006c01e942480471b840014021801e000a00fc00301221a9c9ab4015817a003400180270dc1003e000803d003d00360018091007a003498a88ce801b000405c400380060004006804d017100360018091007a121a001c00d00060244000803d0022003cb05800b067a00d4001800d0022003cb0580bd012200f400a805300d6008c942925f08ea490a00ac03d00060034008800f2c16002c07f809f0102) (ReplayFast.packedGroup 2 0x7a0014a12807b000a002c003960b000a00f40488009090a000c000800d001e00cc028845d001e004c00890f50dd243da009d20b0dd24822008c18500261ba401d80112099004e0bf84532116004608480da801f12c43748012801b582c002803d0122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37322 : (runProg 6 (evenMask 217) (s37322,get4 s37322 0) p37322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h44 h60 h62 h63 h64 h72 h78 h80 h88 h103 h104 h106 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37322 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,Z7101,(R u1 Z3 1)⟩,⟨Z920,(R Z4527 u106 106),(R Z7698 u44 44),Z920⟩,⟨(R u93 Z1493 93),(R Z5408 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u104 Z2478 104),(R Z6208 u44 44),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R Z163 u8 8),Z3763,Z7357,(R Z163 u8 8)⟩,⟨(R Z1038 u88 88),Z4941,Z7834,(R Z1038 u88 88)⟩,⟨Z1736,Z5521,Z1736,Z1736⟩,⟨(R u60 Z2645 60),Z6516,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z4091 u103 103),(R (R Z7478 u64 64) u80 80),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1212,(R (R Z5032 u103 103) u120 120),Z1212,Z1212⟩,⟨(R u104 Z1954 104),(R Z5633 u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2939 113),Z6760,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z573,Z4336,(R Z7587 u64 64),Z573⟩,⟨Z1396,Z5272,Z1396,Z1396⟩,⟨Z2277,(R Z5796 u106 106),Z2277,Z2277⟩,⟨Z3339,Z6874,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R Z7154 u44 44),(R u65 Z30 65)⟩,⟨Z962,Z4570,(R Z7732 u64 64),Z962⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5437,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2515 113),(R Z6296 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z187,Z3823,(R Z7398 u80 80),Z187⟩,⟨Z1101,Z4961,Z1101,Z1101⟩,⟨Z1815,(R Z5543 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2713 113),(R Z6573 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z491 78),Z4210,(R Z7500 u64 64),(R u78 Z491 78)⟩,⟨(R u93 Z1293 93),(R Z5204 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2003,(R Z5672 u103 103),Z2003,Z2003⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6793,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z611,Z4379,(R Z7622 u64 64),Z611⟩,⟨Z1419,Z5315,Z1419,Z1419⟩,⟨(R (R u45 Z2312 45) u61 61),Z5960,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3382,(R Z6940 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,Z7252,(R u65 Z64 65)⟩,⟨Z991,(R Z4631 u103 103),Z7761,Z991⟩,⟨(R u93 Z1591 93),Z5459,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),Z6364,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3873,(R Z7421 u80 80),(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1144 u88 88),(R Z4984 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1851 104),(R (R Z5568 u106 106) u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6664,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z533,Z4235,(R Z7530 u64 64),Z533⟩,⟨Z1344,Z5226,Z1344,Z1344⟩,⟨(R Z2158 u44 44),Z5711,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z3067 60),Z6813,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z729,Z4432,(R (R Z7645 u44 44) u88 88),Z729⟩,⟨Z1440,(R Z5345 u106 106),Z1440,Z1440⟩,⟨(R u45 Z2334 45),Z6016,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3469,Z6996,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,Z7310,(R u1 Z102 1)⟩,⟨Z1007,Z4922,Z7792,Z1007⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5484 u103 103) u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),Z6444,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z314,Z4056,(R (R Z7446 u44 44) u80 80),Z314⟩,⟨Z1172,Z5006,Z1172,Z1172⟩,⟨(R u45 Z1879 45),Z5603,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6726,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z555,Z4290,Z7558,Z555⟩,⟨Z1368,Z5249,Z1368,Z1368⟩,⟨Z2222,(R Z5743 u120 120),Z2222,Z2222⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6841 u44 44),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z4487 u106 106),(R Z7674 u88 88),(R (R Z803 u8 8) u14 14)⟩,⟨(R u29 Z1468 29),(R Z5374 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6096,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3508,Z7063,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R (R Z7111 u44 44) u88 88),(R u1 Z18 1)⟩,⟨Z927,Z4532,(R Z7713 u44 44),Z927⟩,⟨Z1500,Z5421,Z1500,Z1500⟩,⟨(R u49 Z2493 49),Z6244,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z167 u8 8),Z3773,(R Z7377 u44 44),(R Z167 u8 8)⟩,⟨Z1042,Z4946,(R Z7839 u64 64),Z1042⟩,⟨Z1761,(R Z5525 u106 106),Z1761,Z1761⟩,⟨Z2651,(R Z6532 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z434 65),Z4102,(R (R Z7482 u64 64) u80 80),(R u65 Z434 65)⟩,⟨(R Z1222 u8 8),Z5042,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u104 Z1963 104),(R Z5643 u120 120),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z6772 u44 44),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z582,(R Z4344 u106 106),(R Z7596 u64 64),Z582⟩,⟨Z1407,Z5279,Z1407,Z1407⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5803 u120 120),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3353,Z6878,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7165,Z35⟩,⟨Z971,(R Z4595 u106 106),(R Z7740 u64 64),Z971⟩,⟨(R u29 Z1556 29),Z5444,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),(R Z6312 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3828,(R (R Z7404 u44 44) u80 80),(R u1 Z206 1)⟩,⟨Z1108,Z4968,Z1108,Z1108⟩,⟨Z1822,(R Z5547 u120 120),Z1822,Z1822⟩,⟨Z2734,Z6588,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z502 78),Z4215,(R (R Z7505 u44 44) u88 88),(R u78 Z502 78)⟩,⟨Z1316,Z5211,Z1316,Z1316⟩,⟨(R u104 (R u72 Z2074 72) 104),(R (R Z5680 u103 103) u106 106),(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨(R u60 Z3009 60),Z6797,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4392 u103 103),(R Z7626 u64 64),(R Z616 u80 80)⟩,⟨(R u60 Z1423 60),(R Z5320 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2316 109),Z5976,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3390,Z6950,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R Z7272 u44 44),(R u65 Z68 65)⟩,⟨Z995,(R Z4652 u106 106),(R Z7767 u64 64),Z995⟩,⟨Z1614,(R Z5466 u106 106),Z1614,Z1614⟩,⟨(R u113 Z2553 113),Z6384,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3877,(R (R (R Z7427 u44 44) u80 80) u88 88),(R u78 Z281 78)⟩,⟨Z1148,Z4991,Z1148,Z1148⟩,⟨(R u104 Z1855 104),Z5587,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6676,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z539,Z4256,Z7536,Z539⟩,⟨Z1349,(R Z5231 u120 120),Z1349,Z1349⟩,⟨(R Z2162 u44 44),(R Z5718 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6819 u88 88),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4440 u103 103),(R (R Z7651 u64 64) u88 88),(R (R Z771 u77 77) u80 80)⟩,⟨Z1445,Z5353,Z1445,Z1445⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6028 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3488,Z7006,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,Z7323,(R u65 Z117 65)⟩,⟨Z1017,Z4926,(R Z7819 u44 44),Z1017⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5494,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),(R Z6460 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z324 u8 8),Z4063,(R (R Z7452 u64 64) u80 80),(R Z324 u8 8)⟩,⟨(R Z1195 u88 88),(R Z5013 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5610 u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2844,Z6738,Z2844,Z2844⟩⟩,⟨⟨Z559,(R Z4300 u120 120),(R Z7565 u64 64),Z559⟩,⟨Z1375,Z5253,Z1375,Z1375⟩,⟨Z2229,(R (R Z5761 u103 103) u106 106),Z2229,Z2229⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),(R Z6849 u44 44),(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4495,(R Z7678 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1473 29),(R Z5378 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,Z6120,Z2435,Z2435⟩,⟨Z3531,(R (R Z7070 u80 80) u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7130 u44 44),(R u65 Z22 65)⟩,⟨Z933,(R Z4538 u120 120),Z7718,Z933⟩,⟨(R u29 Z1505 29),Z5426,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z6260,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z175,Z3795,(R Z7381 u44 44),Z175⟩,⟨(R u93 Z1076 93),Z4953,Z7846,(R u93 Z1076 93)⟩,⟨Z1770,Z5532,Z1770,Z1770⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6544 u44 44),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z455 u77 77),Z4190,(R (R Z7488 u64 64) u80 80),(R Z455 u77 77)⟩,⟨Z1254,Z5194,Z1254,Z1254⟩,⟨Z1989,Z5657,Z1989,Z1989⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6780 u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z594,Z4351,(R Z7604 u64 64),Z594⟩,⟨Z1411,(R Z5287 u103 103),Z1411,Z1411⟩,⟨(R u45 Z2297 45),(R (R (R Z5819 u103 103) u106 106) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3366,(R Z6882 u64 64),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R Z7181 u44 44),(R u1 Z39 1)⟩,⟨Z982,Z4602,(R Z7751 u44 44),Z982⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5448,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6324 u44 44) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R (R Z7410 u64 64) u80 80),(R u65 Z227 65)⟩,⟨Z1119,Z4973,Z1119,Z1119⟩,⟨(R (R Z1840 u40 40) u44 44),Z5554,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u62 Z2748 62),(R Z6632 u44 44),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z517,Z4219,(R Z7510 u88 88),Z517⟩,⟨Z1327,(R Z5215 u106 106),Z1327,Z1327⟩,⟨(R u109 Z2121 109),(R Z5688 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6803,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z714 78),Z4404,(R (R Z7636 u44 44) u88 88),(R u78 Z714 78)⟩,⟨Z1427,Z5330,Z1427,Z1427⟩,⟨(R u109 Z2322 109),Z5989,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3427,(R Z6971 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3683,Z7278,Z88⟩,⟨Z999,(R (R Z4660 u106 106) u120 120),(R Z7779 u44 44),Z999⟩,⟨(R Z1630 u64 64),(R Z5473 u103 103),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2557 113),(R Z6404 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3881,(R (R Z7431 u80 80) u88 88),(R u72 Z286 72)⟩,⟨Z1158,(R Z4995 u106 106),Z1158,Z1158⟩,⟨Z1859,(R Z5591 u106 106),Z1859,Z1859⟩,⟨(R u63 Z2796 63),(R Z6688 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z544,Z4266,(R Z7548 u44 44),Z544⟩,⟨Z1355,Z5238,Z1355,Z1355⟩,⟨Z2207,(R (R Z5725 u103 103) u106 106),Z2207,Z2207⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6824 u88 88),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z776 u77 77),Z4448,(R (R Z7659 u64 64) u88 88),(R Z776 u77 77)⟩,⟨Z1453,Z5363,Z1453,Z1453⟩,⟨(R u45 Z2384 45),Z6052,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3495,(R Z7026 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,(R Z7331 u64 64),(R u65 Z127 65)⟩,⟨Z1024,(R Z4930 u106 106),(R Z7823 u44 44),Z1024⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5510,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6484 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4070,(R (R Z7460 u64 64) u80 80),(R u72 Z331 72)⟩,⟨(R Z1199 u88 88),(R Z5021 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1943,(R Z5618 u106 106),Z1943,Z1943⟩,⟨(R Z2862 u64 64),Z6743,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z563,Z4319,(R Z7573 u88 88),Z563⟩,⟨Z1382,(R Z5260 u103 103),Z1382,Z1382⟩,⟨Z2236,(R Z5769 u106 106),Z2236,Z2236⟩,⟨Z3318,(R Z6863 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z894,Z4515,(R Z7682 u88 88),Z894⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5386 u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R Z6144 u44 44),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,⟨Z3540,(R Z7078 u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,Z7140,(R u65 Z26 65)⟩,⟨Z957,Z4556,(R Z7726 u64 64),Z957⟩,⟨(R u93 Z1528 93),Z5433,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z6280,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z182,Z3806,Z7390,Z182⟩,⟨Z1091,Z4957,(R Z7850 u64 64),Z1091⟩,⟨Z1811,Z5536,Z1811,Z1811⟩,⟨(R (R Z2680 u120 120) u124 124),Z6560,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z480 u14 14),Z4202,Z7495,(R Z480 u14 14)⟩,⟨(R u93 Z1281 93),Z5199,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1996,(R Z5664 u103 103),Z1996,Z1996⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6784 u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z601,Z4371,(R Z7615 u44 44),Z601⟩,⟨Z1415,Z5298,Z1415,Z1415⟩,⟨(R u45 Z2302 45),(R (R Z5839 u106 106) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3373,(R Z6932 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,Z7210,(R u1 Z43 1)⟩,⟨Z986,(R Z4607 u120 120),Z7756,Z986⟩,⟨(R u93 Z1580 93),Z5455,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),(R Z6344 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3862,(R (R Z7416 u44 44) u80 80),Z247⟩,⟨Z1139,Z4980,Z1139,Z1139⟩,⟨Z1847,(R Z5561 u103 103),Z1847,Z1847⟩,⟨Z2757,(R Z6648 u44 44),Z2757,Z2757⟩⟩,⟨⟨Z525,(R Z4228 u106 106),(R Z7521 u64 64),Z525⟩,⟨Z1332,Z5222,Z1332,Z1332⟩,⟨Z2145,(R Z5698 u120 120),Z2145,Z2145⟩,⟨(R Z3051 u127 127),Z6808,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4426,(R Z7640 u88 88),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u60 Z1431 60),(R Z5336 u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2329,(R Z6001 u44 44),Z2329,Z2329⟩,⟨Z3460,(R (R Z6981 u64 64) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R (R Z7300 u44 44) u80 80),(R u1 Z92 1)⟩,⟨Z1003,(R Z4693 u120 120),Z7787,Z1003⟩,⟨Z1645,(R Z5477 u120 120),Z1645,Z1645⟩,⟨(R u49 Z2577 49),(R Z6424 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3885,(R Z7440 u80 80),(R u78 Z290 78)⟩,⟨Z1167,Z5002,Z1167,Z1167⟩,⟨(R u104 Z1863 104),Z5598,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2810,Z6704,Z2810,Z2810⟩⟩,⟨⟨Z548,Z4276,Z7552,Z548⟩,⟨Z1359,Z5242,Z1359,Z1359⟩,⟨(R Z2212 u44 44),(R Z5733 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6832 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z796,Z4471,(R (R Z7670 u44 44) u88 88),Z796⟩,⟨(R Z1462 u124 124),Z5367,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6076 u44 44),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3501,(R Z7033 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z139,Z3759,(R (R Z7342 u64 64) u88 88),Z139⟩,⟨Z1031,Z4937,(R (R Z7829 u44 44) u64 64),Z1031⟩,⟨Z1725,(R Z5514 u106 106),Z1725,Z1725⟩,⟨(R u113 Z2616 113),Z6496,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4080,(R (R Z7472 u44 44) u80 80),(R Z352 u103 103)⟩,⟨Z1205,(R Z5025 u120 120),Z1205,Z1205⟩,⟨(R Z1948 u40 40),(R Z5626 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2895 49),Z6751,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z567,Z4328,(R Z7581 u44 44),Z567⟩,⟨Z1388,(R Z5264 u120 120),Z1388,Z1388⟩,⟨Z2240,(R Z5779 u120 120),Z2240,Z2240⟩,⟨Z3325,(R Z6867 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z905,Z4520,(R (R Z7687 u64 64) u88 88),Z905⟩,⟨(R u93 Z1488 93),(R Z5398 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u104 Z2469 104),(R Z6168 u64 64),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3555,Z7089,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3570,Z7102,(R u1 Z8 1)⟩,⟨Z921,(R Z4528 u106 106),Z7700,Z921⟩,⟨(R u93 Z1495 93),Z5418,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2484 u80 80),Z6212,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z164 u8 8),Z3764,Z7360,(R Z164 u8 8)⟩,⟨Z1039,Z4942,Z7835,Z1039⟩,⟨Z1737,Z5522,Z1737,Z1737⟩,⟨(R u60 Z2646 60),Z6520,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4092 u103 103),(R Z7479 u80 80),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1214,(R Z5036 u106 106),Z1214,Z1214⟩,⟨Z1960,(R (R Z5634 u106 106) u120 120),Z1960,Z1960⟩,⟨Z2946,Z6765,Z2946,Z2946⟩⟩,⟨⟨Z576,(R Z4338 u103 103),(R Z7590 u44 44),Z576⟩,⟨Z1400,(R Z5273 u120 120),Z1400,Z1400⟩,⟨Z2286,(R Z5797 u106 106),Z2286,Z2286⟩,⟨Z3341,Z6875,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,Z7158,(R u65 Z31 65)⟩,⟨Z967,Z4572,(R Z7734 u44 44),Z967⟩,⟨Z1553,Z5438,Z1553,Z1553⟩,⟨(R u113 Z2516 113),(R Z6300 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z191,Z3825,(R (R Z7399 u80 80) u88 88),Z191⟩,⟨Z1102,(R Z4962 u120 120),Z1102,Z1102⟩,⟨(R Z1817 u103 103),(R Z5544 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2714 113),(R Z6576 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z496 78),Z4211,(R Z7501 u88 88),(R u78 Z496 78)⟩,⟨Z1304,Z5208,Z1304,Z1304⟩,⟨(R u104 Z2067 104),Z5674,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6794 u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z612 u80 80),Z4383,Z7623,(R Z612 u80 80)⟩,⟨(R u60 Z1420 60),Z5316,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2313 109),Z5964,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3384,(R Z6941 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,(R Z7256 u64 64),(R u65 Z65 65)⟩,⟨Z992,(R Z4632 u103 103),(R Z7762 u64 64),Z992⟩,⟨(R u93 Z1593 93),(R Z5460 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),Z6368,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3874,(R (R Z7422 u64 64) u80 80),(R u78 (R u72 Z275 72) 78)⟩,⟨(R Z1145 u88 88),Z4985,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1852,Z5572,Z1852,Z1852⟩,⟨(R Z2783 u120 120),Z6668,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z534,Z4236,(R Z7532 u44 44),Z534⟩,⟨Z1345,(R Z5227 u103 103),Z1345,Z1345⟩,⟨(R Z2159 u44 44),Z5712,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6815,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z747,Z4434,(R Z7647 u88 88),Z747⟩,⟨Z1441,Z5346,Z1441,Z1441⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6017,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3470,(R Z7000 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R Z7313 u44 44),(R u1 Z103 1)⟩,⟨Z1008,Z4923,(R Z7793 u64 64),Z1008⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5488 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R Z6448 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z320,Z4058,(R Z7447 u80 80),Z320⟩,⟨Z1173,Z5007,Z1173,Z1173⟩,⟨(R u45 Z1880 45),(R Z5604 u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6731,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z556,Z4294,Z7559,Z556⟩,⟨Z1369,(R Z5250 u103 103),Z1369,Z1369⟩,⟨Z2223,(R Z5754 u106 106),Z2223,Z2223⟩,⟨(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),Z6843,(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4490,(R Z7675 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1469 29),(R Z5375 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2409 109),(R Z6100 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3512,Z7064,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R Z7116 u88 88),(R u65 Z19 65)⟩,⟨Z930,Z4534,(R Z7714 u44 44),Z930⟩,⟨(R u29 Z1501 29),Z5422,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2497 49),(R Z6248 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3774,(R Z7378 u44 44),(R u72 Z172 72)⟩,⟨(R u29 Z1044 29),Z4947,(R Z7841 u64 64),(R u29 Z1044 29)⟩,⟨(R Z1762 u106 106),Z5526,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2664,Z6533,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z440 65),Z4103,(R Z7484 u80 80),(R u65 Z440 65)⟩,⟨(R Z1224 u8 8),(R Z5043 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u104 Z1966 104),Z5653,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u60 Z2962 60),Z6774,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z588 u44 44),Z4346,(R Z7598 u44 44),(R Z588 u44 44)⟩,⟨Z1408,Z5280,Z1408,Z1408⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5807 u120 120),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3355,Z6879,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R Z7166 u64 64),(R u1 Z36 1)⟩,⟨Z972,(R Z4596 u106 106),(R Z7748 u44 44),Z972⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5445,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2521 113),(R Z6313 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z218,Z3829,(R Z7405 u80 80),Z218⟩,⟨Z1111,Z4970,Z1111,Z1111⟩,⟨Z1828,(R Z5551 u103 103),Z1828,Z1828⟩,⟨(R u62 Z2736 62),Z6592,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R Z509 u106 106),Z4216,(R Z7506 u88 88),(R Z509 u106 106)⟩,⟨Z1321,Z5212,Z1321,Z1321⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u120 120),(R Z5681 u103 103),(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R u104 (R Z2077 u103 103) 104) u120 120)⟩,⟨(R u63 Z3011 63),(R Z6799 u44 44),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4395 u106 106),(R Z7629 u64 64),(R Z617 u80 80)⟩,⟨Z1424,Z5322,Z1424,Z1424⟩,⟨(R u109 Z2318 109),Z5980,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3413,(R Z6952 u44 44),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R Z7273 u44 44),(R u65 Z69 65)⟩,⟨Z996,(R Z4655 u106 106),(R Z7776 u44 44),Z996⟩,⟨Z1623,Z5467,Z1623,Z1623⟩,⟨(R u113 Z2554 113),Z6388,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3878,(R (R Z7428 u80 80) u88 88),(R u78 Z282 78)⟩,⟨Z1149,Z4992,Z1149,Z1149⟩,⟨(R u104 Z1856 104),Z5588,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2787,Z6680,Z2787,Z2787⟩⟩,⟨⟨Z541,Z4258,(R Z7538 u64 64),Z541⟩,⟨Z1350,Z5235,Z1350,Z1350⟩,⟨Z2189,Z5719,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6820 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4442 u106 106),(R (R Z7653 u44 44) u88 88),(R (R Z772 u77 77) u80 80)⟩,⟨Z1447,Z5357,Z1447,Z1447⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6036,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3489,(R Z7016 u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R Z7325 u44 44),(R u65 Z118 65)⟩,⟨Z1018,Z4927,(R Z7820 u44 44),Z1018⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5495 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z6468 u44 44) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z325 u8 8),Z4065,(R (R Z7454 u44 44) u80 80),(R Z325 u8 8)⟩,⟨(R Z1196 u88 88),(R Z5014 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1920 u103 103),Z5612,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2847,Z6739,Z2847,Z2847⟩⟩,⟨⟨Z560,Z4314,(R Z7567 u88 88),Z560⟩,⟨Z1376,(R Z5254 u120 120),Z1376,Z1376⟩,⟨Z2230,(R Z5762 u103 103),Z2230,Z2230⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6851,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4496,(R Z7679 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1474 29),(R Z5383 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6128,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3533,(R Z7072 u80 80),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,Z7132,(R u65 Z23 65)⟩,⟨Z934,(R Z4539 u120 120),Z7723,Z934⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5427 u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2508 113),(R Z6268 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3799,Z7383,(R u72 Z178 72)⟩,⟨(R u93 Z1077 93),Z4954,(R Z7847 u64 64),(R u93 Z1077 93)⟩,⟨Z1788,Z5533,Z1788,Z1788⟩,⟨(R Z2677 u120 120),Z6548,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z459,Z4194,(R Z7489 u88 88),Z459⟩,⟨(R u29 Z1255 29),Z5196,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1990,Z5658,Z1990,Z1990⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z6781 u80 80) u88 88),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z595,Z4352,(R Z7612 u44 44),Z595⟩,⟨Z1412,(R (R Z5288 u103 103) u120 120),Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R Z5823 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3368,(R Z6894 u44 44),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,Z7183,(R u1 Z40 1)⟩,⟨Z983,Z4603,(R Z7752 u44 44),Z983⟩,⟨(R u29 Z1567 29),Z5449,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R Z6328 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R (R Z7411 u80 80) u88 88),(R u65 Z232 65)⟩,⟨Z1120,Z4974,Z1120,Z1120⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5555 u120 120),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u62 Z2749 62),(R Z6636 u44 44),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z518,(R Z4223 u103 103),(R (R Z7511 u64 64) u88 88),Z518⟩,⟨Z1328,Z5216,Z1328,Z1328⟩,⟨(R u109 Z2122 109),(R (R Z5689 u106 106) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6805 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4406 u120 120),(R Z7637 u88 88),(R u78 Z715 78)⟩,⟨(R u60 Z1428 60),(R Z5332 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2323 109),Z5992,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3433,(R Z6973 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,Z7284,(R u1 Z89 1)⟩,⟨Z1000,Z4675,(R (R Z7781 u44 44) u64 64),Z1000⟩,⟨(R Z1631 u64 64),(R Z5474 u106 106),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2558 113),Z6408,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z3882,(R (R (R Z7433 u64 64) u80 80) u88 88),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1160,Z4996,Z1160,Z1160⟩,⟨Z1860,Z5592,Z1860,Z1860⟩,⟨Z2797,Z6692,Z2797,Z2797⟩⟩,⟨⟨Z545,Z4270,(R Z7549 u44 44),Z545⟩,⟨Z1356,(R Z5239 u103 103),Z1356,Z1356⟩,⟨Z2209,(R Z5726 u103 103),Z2209,Z2209⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6825 u88 88),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z783,Z4451,(R (R Z7667 u44 44) u88 88),Z783⟩,⟨Z1456,Z5364,Z1456,Z1456⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6056 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3496,Z7027,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R (R Z7336 u44 44) u88 88),(R u65 Z128 65)⟩,⟨Z1025,Z4931,(R Z7824 u44 44),Z1025⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5511,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6485 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4074,(R (R Z7468 u44 44) u80 80),(R u72 Z332 72)⟩,⟨Z1200,(R Z5022 u106 106),Z1200,Z1200⟩,⟨(R Z1945 u40 40),Z5619,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6745,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z564,Z4322,(R Z7575 u88 88),Z564⟩,⟨Z1383,(R Z5261 u106 106),Z1383,Z1383⟩,⟨Z2237,(R (R Z5770 u106 106) u120 120),Z2237,Z2237⟩,⟨Z3319,(R Z6864 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z900,Z4516,(R (R Z7684 u64 64) u88 88),Z900⟩,⟨(R u93 Z1484 93),(R Z5391 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),Z6148,(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,⟨Z3545,Z7082,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7144 u64 64),(R u65 Z27 65)⟩,⟨Z958,(R Z4559 u103 103),(R Z7729 u64 64),Z958⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5434,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2512 113),Z6284,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3813,(R Z7394 u64 64),(R u72 Z184 72)⟩,⟨Z1095,(R Z4958 u103 103),(R Z7851 u64 64),Z1095⟩,⟨(R Z1812 u103 103),Z5537,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2682 49),Z6564,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z483,Z4203,Z7496,Z483⟩,⟨(R u93 Z1286 93),(R Z5201 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1998 u40 40),Z5666,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2999,(R (R Z6786 u44 44) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z605,Z4374,(R Z7616 u44 44),Z605⟩,⟨Z1416,(R Z5299 u120 120),Z1416,Z1416⟩,⟨(R u45 Z2303 45),(R (R Z5843 u106 106) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3375,(R (R Z6934 u80 80) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3652,Z7222,(R u1 Z44 1)⟩,⟨Z988,(R Z4608 u120 120),(R Z7758 u64 64),Z988⟩,⟨(R u93 Z1581 93),(R Z5456 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),(R (R Z6348 u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3864,(R Z7417 u80 80),(R (R Z268 u8 8) u14 14)⟩,⟨Z1140,Z4981,Z1140,Z1140⟩,⟨Z1848,(R (R Z5562 u103 103) u120 120),Z1848,Z1848⟩,⟨Z2770,(R (R Z6652 u44 44) u64 64),Z2770,Z2770⟩⟩,⟨⟨Z528,Z4231,Z7522,Z528⟩,⟨Z1333,Z5223,Z1333,Z1333⟩,⟨Z2154,Z5708,Z2154,Z2154⟩,⟨(R u60 Z3054 60),Z6809,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4427,(R Z7641 u88 88),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u60 Z1432 60),Z5340,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2330 45),(R Z6004 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3463,Z6987,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,(R Z7301 u80 80),(R u1 Z99 1)⟩,⟨Z1004,(R Z4694 u120 120),Z7788,Z1004⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5481 u103 103) u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z6428,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3886,(R Z7441 u80 80),(R u78 Z291 78)⟩,⟨Z1169,Z5003,Z1169,Z1169⟩,⟨Z1864,Z5599,Z1864,Z1864⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6708 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z550,Z4278,Z7553,Z550⟩,⟨Z1360,(R Z5243 u120 120),Z1360,Z1360⟩,⟨Z2217,(R (R Z5734 u106 106) u120 120),Z2217,Z2217⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6833,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4476,(R (R Z7671 u44 44) u88 88),(R (R Z798 u8 8) u14 14)⟩,⟨(R Z1463 u124 124),Z5368,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2395 45),Z6080,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3503,Z7055,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R Z7346 u44 44),Z141⟩,⟨Z1035,Z4938,(R Z7830 u44 44),Z1035⟩,⟨Z1729,Z5515,Z1729,Z1729⟩,⟨(R u113 Z2617 113),Z6500,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4084,(R (R (R Z7473 u44 44) u64 64) u80 80),(R u72 Z380 72)⟩,⟨Z1206,(R (R Z5029 u103 103) u106 106),Z1206,Z1206⟩,⟨Z1949,(R Z5627 u103 103),Z1949,Z1949⟩,⟨(R u113 Z2921 113),Z6755,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z568,Z4330,Z7582,Z568⟩,⟨Z1391,Z5268,Z1391,Z1391⟩,⟨Z2241,(R Z5790 u103 103),Z2241,Z2241⟩,⟨Z3328,(R (R Z6868 u44 44) u64 64),Z3328,Z3328⟩⟩,⟨⟨Z906,(R Z4523 u103 103),(R Z7690 u44 44),Z906⟩,⟨(R u93 Z1489 93),(R (R Z5399 u106 106) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u104 Z2472 104),Z6184,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3563,Z7091,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R Z7106 u64 64),(R u1 Z12 1)⟩,⟨Z923,Z4530,(R Z7704 u64 64),Z923⟩,⟨(R u93 Z1497 93),Z5419,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),Z6220,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z165,Z3765,Z7365,Z165⟩,⟨(R Z1040 u88 88),Z4943,(R Z7836 u64 64),(R Z1040 u88 88)⟩,⟨(R Z1759 u106 106),Z5523,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2647,Z6524,Z2647,Z2647⟩⟩,⟨⟨Z406,(R Z4095 u106 106),(R Z7480 u80 80),Z406⟩,⟨Z1216,(R Z5037 u106 106),Z1216,Z1216⟩,⟨(R u104 Z1961 104),Z5638,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u60 Z2949 60),Z6766,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z577,(R Z4339 u103 103),Z7592,Z577⟩,⟨Z1403,(R Z5277 u103 103),Z1403,Z1403⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5798 u106 106) u120 120),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3351,Z6876,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7162 u64 64),(R u65 Z32 65)⟩,⟨Z968,(R Z4576 u120 120),Z7736,Z968⟩,⟨(R u29 Z1554 29),(R Z5439 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),(R (R Z6304 u80 80) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z194,Z3826,(R Z7400 u80 80),Z194⟩,⟨Z1106,Z4966,Z1106,Z1106⟩,⟨Z1818,Z5545,Z1818,Z1818⟩,⟨(R u113 Z2719 113),Z6580,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z497 78),Z4212,(R Z7502 u88 88),(R u78 Z497 78)⟩,⟨Z1307,Z5209,Z1307,Z1307⟩,⟨(R u104 (R u72 Z2069 72) 104),Z5675,(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6795,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z613 u80 80),Z4384,Z7624,(R Z613 u80 80)⟩,⟨Z1421,Z5317,Z1421,Z1421⟩,⟨(R u109 Z2314 109),Z5968,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3385,(R Z6943 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,Z7260,(R u65 Z66 65)⟩,⟨Z993,(R (R Z4636 u103 103) u120 120),Z7764,Z993⟩,⟨Z1606,Z5464,Z1606,Z1606⟩,⟨(R u113 Z2551 113),(R Z6376 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3875,(R (R Z7423 u80 80) u88 88),(R u72 Z276 72)⟩,⟨Z1146,Z4986,Z1146,Z1146⟩,⟨Z1853,(R Z5573 u120 120),Z1853,Z1853⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6672 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z536,(R Z4239 u120 120),Z7534,Z536⟩,⟨Z1347,(R Z5228 u106 106),Z1347,Z1347⟩,⟨(R Z2160 u44 44),(R Z5713 u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6817 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z748,Z4435,(R Z7648 u88 88),Z748⟩,⟨Z1442,Z5347,Z1442,Z1442⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6020,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3471,(R Z7002 u44 44),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7318,(R u1 Z104 1)⟩,⟨Z1009,Z4924,(R Z7795 u64 64),Z1009⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5489 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),(R Z6452 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z321 u8 8),Z4060,(R Z7448 u80 80),(R Z321 u8 8)⟩,⟨Z1192,(R Z5008 u120 120),Z1192,Z1192⟩,⟨(R u45 Z1886 45),Z5608,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6734,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z557,Z4296,(R Z7560 u64 64),Z557⟩,⟨Z1370,(R Z5251 u106 106),Z1370,Z1370⟩,⟨Z2224,Z5756,Z2224,Z2224⟩,⟨(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),Z6844,(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4492,(R Z7676 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1470 29),Z5376,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2412 109),Z6108,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3527,(R Z7068 u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R Z7117 u64 64) u88 88),(R u65 Z20 65)⟩,⟨Z931,Z4535,(R Z7715 u44 44),Z931⟩,⟨(R u29 Z1502 29),(R Z5424 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),Z6252,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3793,(R Z7379 u44 44),(R u72 Z173 72)⟩,⟨(R u29 Z1056 29),(R Z4948 u120 120),Z7844,(R u29 Z1056 29)⟩,⟨(R Z1763 u106 106),Z5527,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2670,Z6536,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z441 65),Z4104,(R (R Z7485 u64 64) u80 80),(R u65 Z441 65)⟩,⟨(R Z1226 u8 8),(R Z5047 u120 120),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1969,Z5654,Z1969,Z1969⟩,⟨(R u62 Z2965 62),(R Z6778 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z591 u44 44),Z4347,Z7600,(R Z591 u44 44)⟩,⟨Z1409,(R Z5281 u120 120),Z1409,Z1409⟩,⟨(R Z2293 u124 124),(R (R Z5817 u103 103) u106 106),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3357,(R Z6880 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7168,(R u1 Z37 1)⟩,⟨Z979,Z4599,(R Z7749 u44 44),Z979⟩,⟨(R u29 Z1564 29),(R Z5446 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,(R Z6316 u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R Z7406 u80 80),(R u65 Z221 65)⟩,⟨Z1114,(R Z4971 u103 103),Z1114,Z1114⟩,⟨Z1834,(R Z5552 u106 106),Z1834,Z1834⟩,⟨Z2737,Z6596,Z2737,Z2737⟩⟩,⟨⟨Z512,Z4217,(R Z7507 u88 88),Z512⟩,⟨Z1322,Z5213,Z1322,Z1322⟩,⟨Z2083,(R Z5682 u103 103),Z2083,Z2083⟩,⟨(R u63 Z3018 63),Z6801,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4400,Z7630,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1425,(R Z5323 u120 120),Z1425,Z1425⟩,⟨(R u109 Z2319 109),(R Z5984 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3417,Z6956,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R Z7274 u44 44),(R u65 Z70 65)⟩,⟨Z997,(R Z4656 u106 106),(R Z7777 u44 44),Z997⟩,⟨(R Z1628 u64 64),Z5468,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2555 113),Z6396,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3879,(R (R Z7429 u80 80) u88 88),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1154,Z4993,Z1154,Z1154⟩,⟨(R u104 Z1857 104),Z5589,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2792 63),Z6681,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z542,Z4260,(R Z7546 u44 44),Z542⟩,⟨Z1353,Z5236,Z1353,Z1353⟩,⟨Z2203,Z5720,Z2203,Z2203⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6822 u44 44) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4444 u106 106),(R Z7655 u88 88),(R (R Z773 u77 77) u80 80)⟩,⟨Z1450,Z5358,Z1450,Z1450⟩,⟨Z2382,Z6040,Z2382,Z2382⟩,⟨Z3491,(R Z7017 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,Z7327,(R u65 Z125 65)⟩,⟨Z1019,Z4928,(R Z7821 u44 44),Z1019⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5499 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6472 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4066,(R Z7455 u80 80),(R u72 Z328 72)⟩,⟨(R Z1197 u88 88),Z5016,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1924,(R Z5613 u120 120),Z1924,Z1924⟩,⟨Z2853,(R Z6741 u44 44),Z2853,Z2853⟩⟩,⟨⟨Z561,Z4315,(R (R Z7571 u44 44) u88 88),Z561⟩,⟨Z1377,Z5258,Z1377,Z1377⟩,⟨Z2232,(R Z5763 u103 103),Z2232,Z2232⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z6853,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4498 u120 120),(R Z7680 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1475 29),Z5384,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6132,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3536,(R (R Z7075 u44 44) u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,Z7133,(R u65 Z24 65)⟩,⟨Z936,(R Z4540 u120 120),Z7724,Z936⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5431,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2509 113),Z6272,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3800,(R Z7387 u64 64),(R u72 Z179 72)⟩,⟨(R u93 Z1082 93),Z4955,(R Z7848 u64 64),(R u93 Z1082 93)⟩,⟨Z1789,(R Z5534 u103 103),Z1789,Z1789⟩,⟨(R Z2678 u124 124),Z6552,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z469,Z4195,Z7490,Z469⟩,⟨(R u29 Z1261 29),Z5197,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1994,(R Z5659 u120 120),Z1994,Z1994⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6782 u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z599,(R Z4354 u120 120),(R Z7613 u44 44),Z599⟩,⟨Z1413,(R Z5293 u106 106),Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R (R Z5824 u103 103) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3370,Z6898,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R (R Z7195 u44 44) u80 80),(R u1 Z41 1)⟩,⟨Z984,Z4604,(R (R Z7753 u44 44) u64 64),Z984⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5450 u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2526 49),(R Z6333 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R Z7412 u80 80),(R u65 Z233 65)⟩,⟨Z1121,(R Z4975 u120 120),Z1121,Z1121⟩,⟨(R u104 Z1845 104),(R (R Z5559 u103 103) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2750,(R Z6640 u44 44),Z2750,Z2750⟩⟩,⟨⟨Z519,(R Z4226 u106 106),Z7516,Z519⟩,⟨Z1329,Z5217,Z1329,Z1329⟩,⟨(R Z2133 u106 106),Z5693,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3049 u124 124),(R Z6806 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4408 u120 120),(R Z7638 u88 88),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u60 Z1429 60),Z5334,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2325 109),Z5993,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3434,(R (R Z6975 u44 44) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3688,Z7285,(R u1 Z90 1)⟩,⟨Z1001,Z4676,Z7782,Z1001⟩,⟨(R Z1632 u64 64),Z5475,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2575,Z6412,Z2575,Z2575⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z3883,(R (R Z7437 u44 44) u80 80),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1161,Z4997,Z1161,Z1161⟩,⟨(R u104 Z1861 104),Z5593,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u63 Z2801 63),Z6696,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z546,Z4272,(R Z7550 u44 44),Z546⟩,⟨Z1357,(R Z5240 u106 106),Z1357,Z1357⟩,⟨(R Z2210 u44 44),(R Z5727 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6826 u88 88),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z784,Z4452,(R (R Z7668 u44 44) u88 88),Z784⟩,⟨Z1460,(R Z5365 u103 103),Z1460,Z1460⟩,⟨(R u45 Z2386 45),Z6060,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3498,Z7029,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R Z7337 u88 88),(R u65 Z129 65)⟩,⟨Z1029,Z4932,(R Z7825 u44 44),Z1029⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5512,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),(R Z6488 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4078,(R (R Z7469 u44 44) u80 80),(R u72 Z334 72)⟩,⟨Z1202,Z5023,Z1202,Z1202⟩,⟨(R Z1946 u40 40),Z5620,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6747 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z565,Z4326,(R Z7576 u88 88),Z565⟩,⟨Z1384,Z5262,Z1384,Z1384⟩,⟨Z2238,Z5774,Z2238,Z2238⟩,⟨Z3320,(R Z6865 u44 44),Z3320,Z3320⟩⟩,⟨⟨Z901,Z4518,(R Z7685 u88 88),Z901⟩,⟨(R u93 Z1485 93),(R Z5392 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u104 Z2466 104),Z6156,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3546,Z7085,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7152 u44 44),(R u65 Z28 65)⟩,⟨Z959,(R Z4560 u103 103),Z7730,Z959⟩,⟨(R u93 Z1531 93),(R Z5435 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),Z6288,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3816,(R Z7396 u64 64),(R u72 Z185 72)⟩,⟨Z1096,(R Z4959 u106 106),(R Z7852 u64 64),Z1096⟩,⟨(R Z1813 u103 103),(R Z5538 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2705 u61 61),(R Z6565 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u78 Z486 78),Z4204,Z7497,(R u78 Z486 78)⟩,⟨(R u93 Z1287 93),Z5202,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1999 u40 40),Z5667,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u60 Z3002 60),(R Z6787 u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z606,Z4376,(R (R Z7617 u44 44) u64 64),Z606⟩,⟨(R u60 Z1417 60),(R Z5303 u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2305 45),(R Z5853 u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3376,(R Z6936 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R (R Z7231 u44 44) u88 88),(R u1 Z45 1)⟩,⟨Z989,(R (R Z4623 u103 103) u106 106),Z7759,Z989⟩,⟨(R u93 Z1582 93),(R Z5457 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),Z6352,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3866,(R Z7418 u80 80),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1142 u88 88),Z4982,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1849 104),(R Z5566 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2779,Z6656,Z2779,Z2779⟩⟩,⟨⟨Z530,Z4232,(R Z7524 u44 44),Z530⟩,⟨Z1335,Z5224,Z1335,Z1335⟩,⟨Z2156,(R Z5709 u103 103),Z2156,Z2156⟩,⟨(R u60 Z3056 60),(R Z6811 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4428,(R (R Z7642 u64 64) u88 88),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u60 Z1433 60),Z5341,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2331 45),Z6008,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3464,(R Z6991 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,(R Z7302 u80 80),(R u1 Z100 1)⟩,⟨Z1005,(R Z4696 u120 120),Z7789,Z1005⟩,⟨(R Z1654 u88 88),(R Z5482 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2579 49),Z6436,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z293 78),Z4054,(R (R Z7443 u64 64) u80 80),(R u78 Z293 78)⟩,⟨Z1170,(R Z5004 u103 103),Z1170,Z1170⟩,⟨Z1868,(R Z5600 u103 103),Z1868,Z1868⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6712 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z551,(R Z4282 u103 103),(R Z7556 u64 64),Z551⟩,⟨Z1362,Z5247,Z1362,Z1362⟩,⟨Z2219,Z5738,Z2219,Z2219⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6838 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4479,(R (R (R Z7672 u44 44) u64 64) u88 88),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1464 u124 124),(R Z5369 u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6088,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3505,Z7058,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z161,Z3761,Z7351,Z161⟩,⟨(R Z1036 u88 88),Z4939,(R (R Z7831 u44 44) u64 64),(R Z1036 u88 88)⟩,⟨Z1730,Z5516,Z1730,Z1730⟩,⟨Z2626,(R Z6508 u44 44),Z2626,Z2626⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4086,(R Z7474 u80 80),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1208,(R Z5030 u103 103),Z1208,Z1208⟩,⟨(R Z1950 u40 40),(R (R Z5628 u103 103) u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2933 113),(R Z6757 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z570,Z4334,Z7583,Z570⟩,⟨Z1394,(R Z5269 u103 103),Z1394,Z1394⟩,⟨Z2273,(R Z5791 u103 103),Z2273,Z2273⟩,⟨Z3333,Z6869,Z3333,Z3333⟩⟩,⟨⟨Z907,(R Z4524 u103 103),Z7692,Z907⟩,⟨(R u93 Z1490 93),Z5403,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2473,Z6196,Z2473,Z2473⟩,⟨Z3564,Z7097,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3575,(R Z7107 u88 88),(R u1 Z13 1)⟩,⟨Z924,Z4531,(R Z7712 u44 44),Z924⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5420,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2492 49),(R Z6232 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z166 u8 8),Z3767,(R Z7369 u64 64),(R Z166 u8 8)⟩,⟨(R Z1041 u88 88),(R Z4944 u103 103),Z7838,(R Z1041 u88 88)⟩,⟨(R Z1760 u106 106),(R Z5524 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2648 60),Z6528,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4099,(R Z7481 u80 80),(R u1 Z408 1)⟩,⟨Z1219,(R (R Z5038 u106 106) u120 120),Z1219,Z1219⟩,⟨(R u104 Z1962 104),(R Z5639 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z6770,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z579,(R Z4343 u106 106),Z7593,Z579⟩,⟨Z1406,(R Z5278 u106 106),Z1406,Z1406⟩,⟨(R Z2290 u106 106),Z5802,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3352,(R Z6877 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7163,(R u65 Z34 65)⟩,⟨Z970,(R Z4591 u103 103),Z7737,Z970⟩,⟨(R u29 Z1555 29),Z5443,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),(R Z6309 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3827,(R Z7401 u80 80),(R u1 Z195 1)⟩,⟨Z1107,Z4967,Z1107,Z1107⟩,⟨Z1821,Z5546,Z1821,Z1821⟩,⟨(R u113 Z2720 113),Z6584,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z499,Z4214,(R Z7503 u88 88),Z499⟩,⟨Z1309,Z5210,Z1309,Z1309⟩,⟨(R u104 (R u72 Z2071 72) 104),(R Z5676 u120 120),(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨(R u60 Z3007 60),Z6796,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4387,Z7625,(R Z614 u80 80)⟩,⟨(R u60 Z1422 60),Z5318,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2315 109),(R Z5972 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3386,Z6948,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3674,(R Z7264 u64 64),(R u65 Z67 65)⟩,⟨Z994,(R Z4651 u106 106),(R Z7765 u64 64),Z994⟩,⟨Z1611,(R Z5465 u103 103),Z1611,Z1611⟩,⟨(R u113 Z2552 113),Z6380,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3876,(R (R Z7424 u80 80) u88 88),(R u72 Z277 72)⟩,⟨(R Z1147 u88 88),(R Z4987 u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1854,(R Z5577 u120 120),Z1854,Z1854⟩,⟨(R Z2785 u126 126),Z6673,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z537,Z4254,Z7535,Z537⟩,⟨Z1348,Z5230,Z1348,Z1348⟩,⟨Z2161,(R Z5717 u103 103),Z2161,Z2161⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6818 u88 88),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z750,(R Z4439 u103 103),(R Z7649 u88 88),Z750⟩,⟨Z1444,Z5352,Z1444,Z1444⟩,⟨(R u109 Z2357 109),Z6024,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3472,Z7004,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,Z7322,(R u65 Z116 65)⟩,⟨Z1014,Z4925,(R Z7818 u44 44),Z1014⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5490 u106 106) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),(R Z6456 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z323 u8 8),Z4062,(R Z7449 u80 80),(R Z323 u8 8)⟩,⟨Z1193,Z5012,Z1193,Z1193⟩,⟨(R u109 Z1906 109),(R Z5609 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2841,Z6735,Z2841,Z2841⟩⟩,⟨⟨Z558,(R Z4298 u120 120),(R Z7563 u64 64),Z558⟩,⟨Z1374,Z5252,Z1374,Z1374⟩,⟨Z2225,(R Z5757 u120 120),Z2225,Z2225⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z6847 u64 64),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4494,(R (R Z7677 u64 64) u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1471 29),Z5377,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2421 109),(R Z6112 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3528,(R Z7069 u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7127 u64 64),(R u65 Z21 65)⟩,⟨Z932,Z4536,(R Z7716 u44 44),Z932⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5425,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2506 113),Z6256,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3794,(R Z7380 u44 44),(R u72 Z174 72)⟩,⟨(R u93 Z1070 93),Z4952,(R Z7845 u64 64),(R u93 Z1070 93)⟩,⟨Z1765,(R Z5528 u120 120),Z1765,Z1765⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6541 u44 44),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4108 u120 120),(R (R Z7487 u64 64) u80 80),(R u65 Z447 65)⟩,⟨(R Z1227 u8 8),Z5193,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1975,(R Z5655 u103 103),Z1975,Z1975⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z6779 u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z593,Z4350,Z7601,Z593⟩,⟨Z1410,(R (R Z5285 u103 103) u106 106),Z1410,Z1410⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z5818 u103 103) u106 106),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3359,Z6881,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R Z7169 u64 64),(R u1 Z38 1)⟩,⟨Z980,Z4600,(R Z7750 u44 44),Z980⟩,⟨(R u29 Z1565 29),(R Z5447 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),(R (R Z6321 u44 44) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R Z7408 u80 80),(R u65 Z226 65)⟩,⟨Z1117,(R Z4972 u106 106),Z1117,Z1117⟩,⟨(R (R Z1839 u40 40) u44 44),Z5553,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u62 Z2743 62),(R Z6600 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z513,Z4218,(R Z7509 u88 88),Z513⟩,⟨Z1323,(R Z5214 u103 103),Z1323,Z1323⟩,⟨(R u45 Z2084 45),(R (R Z5683 u103 103) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6802,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4403,(R Z7631 u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u60 Z1426 60),Z5328,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2320 109),Z5988,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3422,Z6968,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,(R Z7276 u44 44),(R u65 Z71 65)⟩,⟨Z998,(R (R Z4659 u106 106) u120 120),(R Z7778 u44 44),Z998⟩,⟨(R Z1629 u64 64),(R Z5469 u120 120),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2556 113),(R Z6400 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3880,(R (R Z7430 u80 80) u88 88),(R u72 Z285 72)⟩,⟨Z1155,(R Z4994 u103 103),Z1155,Z1155⟩,⟨Z1858,(R Z5590 u103 103),Z1858,Z1858⟩,⟨(R u63 Z2795 63),Z6684,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z543,Z4262,(R Z7547 u44 44),Z543⟩,⟨Z1354,Z5237,Z1354,Z1354⟩,⟨Z2204,(R Z5721 u120 120),Z2204,Z2204⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z6823 u88 88),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4447,(R Z7656 u88 88),(R (R Z774 u77 77) u80 80)⟩,⟨Z1451,(R Z5359 u120 120),Z1451,Z1451⟩,⟨(R u45 Z2383 45),(R Z6044 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3493,Z7022,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,Z7330,(R u65 Z126 65)⟩,⟨Z1023,(R Z4929 u103 103),(R (R Z7822 u44 44) u64 64),Z1023⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5509,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6476 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z329 72),Z4067,(R Z7456 u80 80),(R u72 Z329 72)⟩,⟨(R Z1198 u88 88),(R Z5017 u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1930,(R Z5617 u103 103),Z1930,Z1930⟩,⟨(R (R Z2861 u40 40) u64 64),Z6742,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z562,Z4318,(R Z7572 u88 88),Z562⟩,⟨Z1380,Z5259,Z1380,Z1380⟩,⟨Z2235,(R (R Z5764 u103 103) u120 120),Z2235,Z2235⟩,⟨Z3317,(R Z6855 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z883,Z4513,(R (R Z7681 u64 64) u88 88),Z883⟩,⟨(R u29 Z1477 29),Z5385,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2459 u40 40) u64 64),Z6136,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3538,(R Z7077 u80 80),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7138 u44 44),(R u65 Z25 65)⟩,⟨Z941,Z4555,Z7725,Z941⟩,⟨(R u93 Z1527 93),Z5432,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),Z6276,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z181,Z3803,Z7389,Z181⟩,⟨(R u93 Z1083 93),Z4956,Z7849,(R u93 Z1083 93)⟩,⟨Z1791,(R Z5535 u106 106),Z1791,Z1791⟩,⟨(R (R Z2679 u120 120) u124 124),Z6556,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z475,Z4198,(R Z7494 u44 44),Z475⟩,⟨Z1278,Z5198,Z1278,Z1278⟩,⟨Z1995,Z5663,Z1995,Z1995⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z6783 u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z600,(R Z4356 u120 120),(R Z7614 u44 44),Z600⟩,⟨Z1414,(R (R Z5294 u106 106) u120 120),Z1414,Z1414⟩,⟨(R u45 Z2301 45),(R (R Z5828 u103 103) u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3372,(R Z6925 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z7208 u44 44),(R u1 Z42 1)⟩,⟨Z985,(R Z4606 u120 120),Z7754,Z985⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5454,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2528 49),(R Z6336 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3861,(R Z7413 u80 80),(R Z244 u77 77)⟩,⟨Z1128,Z4979,Z1128,Z1128⟩,⟨Z1846,(R Z5560 u103 103),Z1846,Z1846⟩,⟨(R u62 Z2754 62),(R Z6644 u44 44),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z522,(R Z4227 u106 106),Z7517,Z522⟩,⟨Z1330,(R Z5218 u120 120),Z1330,Z1330⟩,⟨Z2144,(R Z5694 u120 120),Z2144,Z2144⟩,⟨(R (R Z3050 u124 124) u127 127),Z6807,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4422,(R Z7639 u88 88),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1430,Z5335,Z1430,Z1430⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5996,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3437,(R Z6979 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R Z7291 u64 64),(R u1 Z91 1)⟩,⟨Z1002,(R Z4680 u120 120),(R Z7786 u64 64),Z1002⟩,⟨Z1639,Z5476,Z1639,Z1639⟩,⟨(R u49 Z2576 49),Z6416,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3884,(R Z7438 u80 80),(R u72 Z289 72)⟩,⟨Z1165,(R Z4998 u120 120),Z1165,Z1165⟩,⟨(R u104 Z1862 104),(R Z5594 u120 120),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u63 Z2807 63),(R Z6700 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z547,Z4274,(R (R Z7551 u44 44) u64 64),Z547⟩,⟨Z1358,Z5241,Z1358,Z1358⟩,⟨(R Z2211 u44 44),(R (R Z5728 u103 103) u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6828 u64 64) u88 88),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z787,Z4470,(R (R Z7669 u44 44) u88 88),Z787⟩,⟨(R Z1461 u124 124),(R Z5366 u106 106),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2393 45),Z6068,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3500,(R Z7030 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R Z7341 u88 88),(R u65 Z130 65)⟩,⟨Z1030,(R Z4933 u120 120),(R (R Z7826 u44 44) u64 64),Z1030⟩,⟨Z1723,(R Z5513 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2615 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z343,Z4079,(R (R Z7470 u44 44) u80 80),Z343⟩,⟨Z1203,Z5024,Z1203,Z1203⟩,⟨(R Z1947 u40 40),(R Z5621 u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6750,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z566,Z4327,(R (R Z7577 u64 64) u88 88),Z566⟩,⟨Z1385,Z5263,Z1385,Z1385⟩,⟨Z2239,(R Z5775 u120 120),Z2239,Z2239⟩,⟨Z3321,(R Z6866 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z904,Z4519,(R (R Z7686 u64 64) u88 88),Z904⟩,⟨(R u93 Z1486 93),(R (R Z5393 u103 103) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2467,Z6164,Z2467,Z2467⟩,⟨Z3547,(R Z7088 u44 44),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3617,(R Z7153 u44 44),(R u65 Z29 65)⟩,⟨Z960,Z4568,(R Z7731 u64 64),Z960⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5436 u106 106),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2514 113),(R Z6292 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3818,(R Z7397 u64 64),(R u72 Z186 72)⟩,⟨Z1099,Z4960,Z1099,Z1099⟩,⟨(R Z1814 u103 103),Z5542,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2708 113),(R Z6568 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z488,Z4206,Z7498,Z488⟩,⟨(R u93 Z1292 93),Z5203,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2001 u40 40),(R Z5668 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u60 Z3003 60),(R (R Z6792 u64 64) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z607,Z4378,Z7618,Z607⟩,⟨Z1418,Z5313,Z1418,Z1418⟩,⟨(R u45 Z2306 45),Z5956,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3378,(R Z6937 u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R Z7233 u88 88),(R u65 Z63 65)⟩,⟨Z990,(R Z4628 u103 103),Z7760,Z990⟩,⟨(R u93 Z1590 93),Z5458,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R Z6356 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3868,(R Z7419 u80 80),(R Z270 u8 8)⟩,⟨(R Z1143 u88 88),(R Z4983 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1850 104),(R Z5567 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6660,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z531,Z4234,Z7526,Z531⟩,⟨Z1341,Z5225,Z1341,Z1341⟩,⟨(R Z2157 u44 44),(R Z5710 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3061 60),Z6812,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z724,Z4431,(R Z7643 u88 88),Z724⟩,⟨Z1434,Z5342,Z1434,Z1434⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6012,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3465,(R Z6994 u44 44),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3713,(R Z7308 u88 88),(R u1 Z101 1)⟩,⟨Z1006,Z4921,(R Z7790 u64 64),Z1006⟩,⟨(R Z1655 u80 80),(R Z5483 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2587 49),Z6440,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z4055,(R Z7444 u80 80),Z300⟩,⟨Z1171,(R Z5005 u106 106),Z1171,Z1171⟩,⟨(R u45 Z1873 45),(R Z5601 u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6724 u44 44),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z554,(R Z4286 u106 106),Z7557,Z554⟩,⟨Z1363,Z5248,Z1363,Z1363⟩,⟨Z2220,(R Z5739 u120 120),Z2220,Z2220⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6839,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4486 u106 106),(R Z7673 u88 88),(R Z802 u8 8)⟩,⟨(R Z1465 u124 124),Z5373,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2397 45),Z6092,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3506,(R Z7061 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3762,(R Z7355 u44 44),(R Z162 u8 8)⟩,⟨(R Z1037 u88 88),Z4940,(R (R Z7832 u44 44) u64 64),(R Z1037 u88 88)⟩,⟨Z1735,(R Z5517 u120 120),Z1735,Z1735⟩,⟨Z2628,Z6512,Z2628,Z2628⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4087,(R Z7475 u80 80),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1210,(R Z5031 u103 103),Z1210,Z1210⟩,⟨(R u104 Z1951 104),(R Z5632 u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2934 113),Z6759,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z571,Z4335,Z7586,Z571⟩,⟨Z1395,(R Z5270 u106 106),Z1395,Z1395⟩,⟨Z2275,(R (R Z5792 u103 103) u120 120),Z2275,Z2275⟩,⟨Z3335,(R Z6873 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z908,(R Z4526 u106 106),(R Z7696 u64 64),Z908⟩,⟨(R u93 Z1492 93),(R Z5404 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u104 Z2475 104),Z6200,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3566,(R Z7100 u44 44),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37322 ok37322)
