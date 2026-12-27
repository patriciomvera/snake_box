import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s34738 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 9076870055333542608976) (lf 57349)) (node (lf 18144022470681) (lf 116559775957036) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197728441) (lf 1098963530759962638) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 9003074034455920082956) (lf 7315726437) (lf 7315726437))) (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532865973856059428) (lf 7379517368183718068248) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614661) (lf 1062939682415673380) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930637) (lf 7305793440084505690132) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 918841536836894748) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 1135006070465789992) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027423944) (lf 140754334302278) (lf 14027423944) (lf 14027423944)) (node (lf 1135041812513849524) (lf 1107994367903711264) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782210711) (lf 963886874261880867) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 698139315229851656) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 7674584199774221926408) (lf 680011) (lf 680011)) (node (lf 3260681) (lf 8560181054193896308774) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3490125) (lf 1597579) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 112162266251316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 1130537656821645332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 828752500919402510) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 11678277678) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 711654505716105244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 1130531060959739942) (lf 1663051) (lf 1663051)) (node (lf 9298226494919463764140) (lf 6125057705276382412822) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83418980840616371656237060) (lf 954852741804097566) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857884217955877012) (lf 7527082324569524437036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1108013062084804712) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928128694) (lf 140753863868448) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 2214797333) (lf 109961363914776) (lf 2214797333) (lf 2214797333)) (node (lf 4362575917) (lf 1044920334828765192) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 1062950676256882696) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 936857586492899398) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 12885819456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839069255) (lf 91269867290656) (lf 5839069255) (lf 5839069255)) (node (lf 16577847527) (lf 7305793436785970806798) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797112474035109892) (lf 13690830915) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12819226767) (lf 9298059818845317169180) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947084) (lf 127555698122856) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856913489) (lf 7674737329858134196246) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283269) (lf 963864889196724268) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669479) (lf 9298023803242437673012) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151175) (lf 1130538762775740532) (lf 5839151175) (lf 5839151175)) (node (lf 1711436585126035516) (lf 7305793448880598712356) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1286299) (lf 117658213859356) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 101165472776204) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 8781695088973470040072) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 1071986466035187820) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 16912449648) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 135250333057056) (lf 5436416071) (lf 5436416071)) (node (lf 15638249700) (lf 7674521155976508391444) (lf 15638249700) (lf 15638249700))) (node (node (lf 25840603750407) (lf 734173610880778264) (lf 25840603750407) (lf 25840603750407)) (node (lf 12148170899) (lf 7379562407478526738462) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 1130534361507938372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 1107976775717404704) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546404981246148614) (lf 918844288233209928) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288703129) (lf 7896125307828606435400) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108003719927611542) (lf 828744803935240200) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162371) (lf 8707908128071660404772) (lf 3162371) (lf 3162371))) (node (node (lf 990895282651873428) (lf 11677319208) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575583) (lf 698140415144149006) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 7305649320498383061004) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 8781695121958818873412) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 1153056760107286632) (lf 77978150488493595035746308)) (node (lf 1297054836638056472) (lf 98967723868206) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 565315) (lf 747682760227078164) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1153056753933271052) (lf 7852630117) (lf 7852630117))) (node (node (lf 79791760605869319544422404) (lf 3539327) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234469) (lf 7527136356769936703512) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614601) (lf 1107975678689460260) (lf 114912455614601) (lf 114912455614601)) (node (lf 110016382146554406048989228) (lf 7674737328758622568468) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7748434236364146507923) (lf 963856087935901724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 918844280247222312) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 1130533262801600592) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 1071971067906097184) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900690) (lf 117655261069347) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564843) (lf 738675560167014408) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 1153011673687425032) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 9076843010646034153510) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3490127) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 138550545711156) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 747682760361295894) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 8560027918612425900046) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 12080144436) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 900805692213231644) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772246155) (lf 1098969578946330662) (lf 15772246155) (lf 15772246155)) (node (lf 7584210991) (lf 8560027923010472411158) (lf 7584210991) (lf 7584210991))) (node (node (lf 99516339626131) (lf 86868935335966) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 7822239236948668891180) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704470319253) (lf 1130534364192292972) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986913385) (lf 7674593222366639472676) (lf 7986913385) (lf 7986913385))) (node (node (lf 101715094462613) (lf 10201464856) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074909) (lf 1071941932593037320) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 7305793433487435923464) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 1098987173078532166) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 117661166649416) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520135) (lf 138001863180320) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781927) (lf 8560181040999756775438) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835723) (lf 14228676692) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 86868935114782) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 130854233006190) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657386792662171728) (lf 9076843001849941131286) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7822230218758660702340) (lf 1135006073083625524) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505322663) (lf 900818889037381684) (lf 135802505322663) (lf 135802505322663)) (node (lf 7986667543) (lf 6051171642093026263048) (lf 7986667543) (lf 7986667543)) (node (lf 139104664527037) (lf 7674737337554715590692) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1286173) (lf 94568603549726) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 1130512367516958732) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 9076861008551869251592) (lf 14967038111) (lf 14967038111)) (node (lf 3457321) (lf 1108016362565845102) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 7895918115857467949080) (lf 15772000427) (lf 15772000427)) (node (lf 4899528713) (lf 747687708499165220) (lf 4899528713) (lf 4899528713)) (node (lf 15638233288) (lf 1107966880112705556) (lf 15638233288) (lf 15638233288))) (node (node (lf 96217938911367) (lf 900803493190197272) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 7896107270340352737310) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747527) (lf 1130538759554515012) (lf 7449747527) (lf 7449747527)) (node (lf 8389566517) (lf 130854232637472) (lf 8389566517) (lf 8389566517))) (node (node (lf 118207768879251) (lf 963880277192015939) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717040857240) (lf 954873079682203720) (lf 101717040857240) (lf 101717040857240)) (node (lf 5839167513) (lf 9076473698983914684424) (lf 5839167513) (lf 5839167513)) (node (lf 3260675) (lf 1153049058962374692) (lf 3260675) (lf 3260675))) (node (node (lf 18144022421519) (lf 13422362664) (lf 18144022421519) (lf 18144022421519)) (node (lf 864796144030826654) (lf 101165472792590) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876131) (lf 936849886958714892) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 9076870048736472842308) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1153056760375722092) (lf 1335429)) (node (lf 352291) (lf 112161863598126) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 1130511268542185492) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 7305586271203111387150) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370117) (lf 10469531676) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684992677) (lf 900803495874592792) (lf 12684992677) (lf 12684992677)) (node (lf 128106595131529) (lf 138001058676774) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590605) (lf 1153055654958497812) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46731190542357) (lf 1134992876326379548) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 1135017065582231592) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 1130538760359821392) (lf 14430134419) (lf 14430134419)) (node (lf 974903) (lf 140753058463776) (lf 974903) (lf 974903))) (node (node (lf 1253401) (lf 85772107743256) (lf 1253401) (lf 1253401)) (node (lf 1466523) (lf 101165472743432) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 8707610875103090622472) (lf 1827019) (lf 1827019)) (node (lf 3178773) (lf 1153055656166457382) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3178841) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 116560447045686) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 1130531059885998102) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 1153011674090078222) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624500363) (lf 12886237248) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594852390) (lf 7379472334386467536924) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551710733) (lf 140748629696550) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040935654) (lf 936849887629803542) (lf 16040935654) (lf 16040935654))) (node (node (lf 99516339658901) (lf 112155286634531) (lf 99516339658901) (lf 99516339658901)) (node (lf 11437512784544503578646) (lf 954857686519414828) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134704470204565) (lf 1108015261108060268) (lf 134704470204565) (lf 134704470204565)) (node (lf 206716105818216) (lf 891813892295540772) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 84122707067016) (lf 94568469331996) (lf 84122707067016) (lf 84122707067016)) (node (lf 8389107741) (lf 1107970729612066824) (lf 8389107741) (lf 8389107741)) (node (lf 1810645) (lf 9076680864566774104072) (lf 1810645) (lf 1810645)) (node (lf 3490079) (lf 1071971072872398928) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 117661435084876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035937878814244998) (lf 127553751547936) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584161895) (lf 8781695092272004923406) (lf 7584161895) (lf 7584161895))) (node (node (lf 112711552966797) (lf 917539) (lf 112711552966797) (lf 112711552966797)) (node (lf 1425580) (lf 7379481342685233922078) (lf 1425580) (lf 1425580)) (node (lf 114912724033677) (lf 17181925560) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852679219) (lf 101166075904032) (lf 7852679219) (lf 7852679219))) (node (node (lf 30238650343447) (lf 1135007172595253302) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 9298113875234985246772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 5534689829625983565832) (lf 135804116164807) (lf 135804116164807)) (node (lf 9335178535360133824700) (lf 9002902910864219226148) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537319477261) (lf 105563719991326) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228309039) (lf 1062934733606715404) (lf 4228309039) (lf 4228309039)) (node (lf 14899970256) (lf 7231763265011608305676) (lf 14899970256) (lf 14899970256)) (node (lf 3457325) (lf 8560181070686570725444) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 83570400231448) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 882795697320525860) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 7674584206371291693076) (lf 15906726059) (lf 15906726059))) (node (node (lf 95668115988618) (lf 963853888912908312) (lf 95668115988618) (lf 95668115988618)) (node (lf 11363464594523139899412) (lf 954849989938020382) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1504262754050588742) (lf 1130531063107223622) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 139104664576181) (lf 891820483057057824) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615582834823) (lf 1135017065582231619) (lf 100615582834823) (lf 100615582834823)) (node (lf 499763) (lf 1135017065582559304) (lf 499763) (lf 499763)) (node (lf 696393) (lf 882780298318970888) (lf 696393) (lf 696393)) (node (lf 3449251) (lf 891813892429758502) (lf 3449251) (lf 3449251))) (node (node (lf 10551816850382935736334) (lf 917544) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702560) (lf 936833944174329870) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1892515) (lf 1107986672799105036) (lf 1892515) (lf 1892515)) (node (lf 3473723) (lf 8707908146763358076998) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 138550143057966) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 1130531059751780372) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1071934784021987342) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803497552822404) (lf 13087522846) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906349229) (lf 7896161310237346398232) (lf 15906349229) (lf 15906349229)) (node (lf 8560226109437932765320) (lf 1130512369261789222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1135037413930598604) (lf 1044917583901622294) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46732801187861) (lf 864780749256523806) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 1135019264605519912) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6241820741) (lf 1071984265065775208) (lf 6241820741) (lf 6241820741)) (node (lf 135805995245751) (lf 140753326932000) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 18143619768329) (lf 95667712540696) (lf 18143619768329) (lf 18143619768329)) (node (lf 2056347) (lf 891797947497889800) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 882806691161735176) (lf 2056403) (lf 2056403)) (node (lf 3162391) (lf 1044942878038360132) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 109964048269376) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 1107970730551590934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 1044936278150021134) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932939) (lf 13422362691) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040452267) (lf 7822239228152575868956) (lf 16040452267) (lf 16040452267)) (node (lf 51132458639373) (lf 108864000450630) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040902830) (lf 140749837615126) (lf 16040902830) (lf 16040902830))) (node (node (lf 117110136316053) (lf 138551552344104) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015777091751) (lf 900815590502498350) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 1130537662861443182) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2072701) (lf 1071957877390688292) (lf 2072701) (lf 2072701))) (node (node (lf 101165338624136) (lf 105563585773596) (lf 101165338624136) (lf 101165338624136)) (node (lf 16980123837) (lf 1130484879725854732) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 8781541966586139164680) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 1071984267011932264) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 14227996756) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 130852286480416) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 1153052356020912142) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918828892453707914) (lf 16912769148) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466419) (lf 9297969747952281223198) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 1044942876092203076) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880275) (lf 1107975676205760544) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327047) (lf 954868679756505152) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076653868811560468630) (lf 963870383332311094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 8559955857719852957704) (lf 135804116066455) (lf 135804116066455)) (node (lf 25636487230) (lf 8781587017975575740452) (lf 25636487230) (lf 25636487230))) (node (node (lf 103914386137229) (lf 117658348077086) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 1130537656284774412) (lf 516143) (lf 516143)) (node (lf 17181671632) (lf 7674521151578461880332) (lf 17181671632) (lf 17181671632)) (node (lf 3457327) (lf 9076689904751377694788) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 33538124849165) (lf 7895990173451506008088) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047094345) (lf 936838892849070116) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023324234301610) (lf 1044936278552674324) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 864776894858919964) (lf 1543675923) (lf 1543675923)) (node (lf 11363716799950764670996) (lf 819754091852234792) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1712209) (lf 1130534361642156102) (lf 1712209) (lf 1712209)) (node (lf 139104664330421) (lf 140750642249760) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532435) (lf 963882481382768716) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 1135023662652325972) (lf 417835) (lf 417835)) (node (lf 1549285556453179416) (lf 1107960283042938888) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3383707) (lf 1071957877524906022) (lf 3383707) (lf 3383707))) (node (node (lf 999886538786652302) (lf 100067101294636) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575609) (lf 1062934733740933134) (lf 12953575609) (lf 12953575609)) (node (lf 1990851) (lf 8560181039900245147660) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 9076861042636729712710) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 9076861061328427384936) (lf 155653)) (node (lf 35736342749213) (lf 117659287601196) (lf 35736342749213) (lf 35736342749213)) (node (lf 17248559293) (lf 1107970730014720014) (lf 17248559293) (lf 17248559293)) (node (lf 7852597349) (lf 9076861010750892507148) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740061028098481635332) (lf 3441023) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11068532857727317475340) (lf 7896026202248525037592) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147973) (lf 1130533259848810532) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930605) (lf 8560172037099036901396) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161191059) (lf 954852741669879836) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 954863182198259752) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 1044949473161969744) (lf 1728595) (lf 1728595)) (node (lf 1103514964915290292) (lf 140750776483872) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782145159) (lf 963886879429279828) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548443) (lf 1130484879457419272) (lf 1548443) (lf 1548443)) (node (lf 1558296054108602394) (lf 8707601867903835865096) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3293449) (lf 8560226090190170095654) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3359055) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 116560312827956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 1107970730417373204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 7231862345302922264590) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 11677491246) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 7379409283991684235292) (lf 1433647) (lf 1433647)) (node (lf 630859) (lf 1062940781927301158) (lf 630859) (lf 630859)) (node (lf 1135037413527748780) (lf 828752501456273430) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 86321931657363) (lf 954849988058832926) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 7822230229749414133804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 1130538761970434152) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1112522164304265398) (lf 140753998102560) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677893641) (lf 112160387203096) (lf 1677893641) (lf 1677893641)) (node (lf 4362575901) (lf 1130531058946473992) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1071957875511640072) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 1044943977549987910) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 138551351017536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 12349300768) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 8560172033800502018062) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121270128132100) (lf 13691805772) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040583343) (lf 864777994169024542) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082885) (lf 138004280049768) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722695761) (lf 8560181045397803286550) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6641530511650192507012) (lf 107213927350316) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669463) (lf 7527172400960118521908) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839151127) (lf 140754334679156) (lf 5839151127) (lf 5839151127)) (node (lf 141304224719085) (lf 7674728330355460833316) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302683) (lf 10469900316) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 138001058463756) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 9003056017858387312648) (lf 16980353181) (lf 16980353181)) (node (lf 3309863) (lf 1099008063799459948) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (node (lf 3154485291) (lf 7379400274593406222360) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 138005219033120) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108541542600) (lf 101165002129428) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3154370575) (lf 711652308504789016) (lf 3154370575) (lf 3154370575)) (node (lf 16308936883) (lf 7822284265248361283614) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 1098986071620747332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389566579) (lf 108863999754272) (lf 8389566579) (lf 8389566579))) (node (node (lf 84023517546408279848181766) (lf 954873077803057219) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 864792845495992472) (lf 918844282663174216) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108007568553853078) (lf 7231799291609604079624) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3187075) (lf 8781695104366632828964) (lf 3187075) (lf 3187075))) (node (node (lf 990895282651873420) (lf 12080021544) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292335) (lf 738675560569667598) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 7674584201973245181964) (lf 1925349) (lf 1925349)) (node (lf 3473717) (lf 9076843027138708570180) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 9076870070726705397868) (lf 1106053)) (node (lf 1297071879269629976) (lf 100067235512366) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 581699) (lf 1130494775867523092) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 6051198666989325418510) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205152083657170950) (lf 10939990040) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11611234445) (lf 864774698855563288) (lf 11611234445) (lf 11611234445)) (node (lf 128106595147913) (lf 140748495478820) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639757) (lf 8560181044298291658772) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220629) (lf 963856087936163868) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 954873077803057192) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309199059) (lf 1071971070926241872) (lf 16309199059) (lf 16309199059)) (node (lf 974963) (lf 1107999865461932064) (lf 974963) (lf 974963))) (node (node (lf 7896026202252887867526) (lf 117655261069379) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564827) (lf 1130493675550572552) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 828753600028393480) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 1153049059096592422) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3539279) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 105565330604086) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 101165472858134) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 8781388847497343172622) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (node (lf 61027123585063) (lf 918820090991149084) (lf 61027123585063) (lf 61027123585063)) (node (lf 1053954476615417994) (lf 1130537658029604902) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584210991) (lf 828753600967917590) (lf 7584210991) (lf 7584210991))) (node (node (lf 117108525670547) (lf 1134996726899245086) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 900814490990870572) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 1099008061853302892) (lf 134705007206597) (lf 134705007206597)) (node (lf 974965) (lf 8707610890496253411364) (lf 974965) (lf 974965))) (node (node (lf 101715094462601) (lf 138548666662936) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107765) (lf 1130534357481406472) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 7674728314962298044424) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 1107994372333289542) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074183301) (lf 3228003) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 13422690376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023044231) (lf 108862053597216) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 9002902898769591320590) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 14362632278) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 1134993975837786142) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 138004682702958) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662138960) (lf 9076861016248450646038) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7822230220957683957892) (lf 864791188510081078) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322647) (lf 9298059832039456702516) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426781003847) (lf 6124958618387998687240) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445872513900345131196) (lf 8560181053094384680996) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 18143888187405) (lf 95668115193886) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592303) (lf 1130517865075179532) (lf 4362592303) (lf 4362592303)) (node (lf 17248805073) (lf 9076870015751124008968) (lf 17248805073) (lf 17248805073)) (node (lf 3375405) (lf 140753461772398) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 711652311524687896) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 1130494776941264932) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 140747420729364) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206178758790) (lf 918817891968114712) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 900806794409476126) (lf 1482805) (lf 1482805)) (node (lf 5436399631) (lf 140754334285892) (lf 5436399631) (lf 5436399631)) (node (lf 7852433461) (lf 134152767569952) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421443301511) (lf 109958679560227) (lf 87421443301511) (lf 87421443301511)) (node (lf 105565532897432) (lf 9298113886230101524552) (lf 105565532897432) (lf 105565532897432)) (node (lf 712777) (lf 738665108095631368) (lf 712777) (lf 712777)) (node (lf 3318163) (lf 9076861023945032040484) (lf 3318163) (lf 3318163))) (node (node (lf 34636696838159) (lf 13690830888) (lf 34636696838159) (lf 34636696838159)) (node (lf 1581121) (lf 882790748645785614) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1044936278015803404) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 8560226107782356140102) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 9076897093423981297774) (lf 1597573)) (node (lf 417827) (lf 116559910174766) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 1130512368053829652) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 9076473702282449567758) (lf 15906709733) (lf 15906709733))) (node (node (lf 83572078723204) (lf 13087506460) (lf 83572078723204) (lf 83572078723204)) (node (lf 11611185293) (lf 9298059816646293913624) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035209) (lf 882796796832153638) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590573) (lf 101165136347158) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801155093) (lf 1135014318951071772) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 954875276826345512) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929188018558074372242) (lf 140754334384208) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 1071986461069115424) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619768341) (lf 86871619387416) (lf 18143619768341) (lf 18143619768341)) (node (lf 2056371) (lf 138001058430984) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 9002758780282980319240) (lf 2056415) (lf 2056415)) (node (lf 3195157) (lf 1153056755678101542) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3211609) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682161262724) (lf 117659958689846) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 1062934734277804054) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 8560036925811680657422) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 12885450816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 7379508363183486566428) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162629) (lf 140754334040102) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407344877742) (lf 1044936278686892054) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108525703317) (lf 112163272884264) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107957927) (lf 9298113870836938735660) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 1130538762238869612) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2072827) (lf 936849888569327652) (lf 2072827) (lf 2072827))) (node (node (lf 101165338640532) (lf 95667980976156) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559221) (lf 1130538755527983112) (lf 12953559221) (lf 12953559221)) (node (lf 1810637) (lf 1153029265873731592) (lf 1810637) (lf 1810637)) (node (lf 3522847) (lf 1098992670636671056) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 13691125836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 138004279394336) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258185) (lf 9003056021156922195982) (lf 7047258185) (lf 7047258185))) (node (node (lf 774704907278172292) (lf 1335408) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12886327468) (lf 7084360459103108497438) (lf 12886327468) (lf 12886327468)) (node (lf 130306960662733) (lf 891820488761327684) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577896691) (lf 891802890870751264) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836387863) (lf 900825483422752832) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 1135006070466281524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 666607513789169672) (lf 118211661586583) (lf 118211661586583)) (node (lf 25636552814) (lf 9076689887159191650340) (lf 25636552814) (lf 25636552814))) (node (node (lf 85837127663781805736280084) (lf 109961766567966) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309023) (lf 1130533258238197772) (lf 4228309023) (lf 4228309023)) (node (lf 17181688028) (lf 8559928838321111941132) (lf 17181688028) (lf 17181688028)) (node (lf 3522861) (lf 8707755023276515573828) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 7379472332187444281368) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 891802896575283236) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 7231871355800711905300) (lf 16040943819) (lf 16040943819))) (node (node (lf 95668115988614) (lf 83570400190488) (lf 95668115988614) (lf 95668115988614)) (node (lf 11363716799950764785700) (lf 9298113863140357341214) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1504246260973486094) (lf 1062958374113345606) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 134706483601589) (lf 936856480001851424) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118207768879239) (lf 1135017070347386952) (lf 118207768879239) (lf 118207768879239)) (node (lf 499755) (lf 954875278705459276) (lf 499755) (lf 499755)) (node (lf 5704851481) (lf 891787497707929608) (lf 5704851481) (lf 5704851481)) (node (lf 3482023) (lf 936849888703545382) (lf 3482023) (lf 3482023))) (node (node (lf 105014031999119) (lf 16912449576) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702560) (lf 1130517865209397262) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1990891) (lf 8560172032700990390284) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 8781695123058330501190) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 100067638165556) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 1062934734143586324) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1107963581577822222) (lf 16443613413) (lf 16443613413))) (node (node (lf 109961364447366) (lf 1335336) (lf 109961364447366) (lf 109961364447366)) (node (lf 15906218125) (lf 954846691403137048) (lf 15906218125) (lf 15906218125)) (node (lf 1044945627757707400) (lf 936839992360697894) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135037413930598572) (lf 1071939182068498454) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83417800140907063963435012) (lf 864777994370547742) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759972) (lf 116555749425192) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433477) (lf 1130534363923857512) (lf 7852433477) (lf 7852433477)) (node (lf 135805189939383) (lf 1108016358136594464) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 2214797335) (lf 98966247473176) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150015983770) (lf 1130512367248523272) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 891813890416492552) (lf 1728667) (lf 1728667)) (node (lf 3211543) (lf 1062957276547874884) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 30239321546759) (lf 112163071557696) (lf 30239321546759) (lf 30239321546759)) (node (lf 8412670170696942895236) (lf 140747891458070) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 1071957875914293262) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217674763) (lf 13423370312) (lf 42334217674763) (lf 42334217674763)) (node (lf 12819226791) (lf 7379562406379015110684) (lf 12819226791) (lf 12819226791)) (node (lf 59928551661581) (lf 138001998348358) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 7305793441184017317910) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626117) (lf 864785690951942188) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091735) (lf 7822239241346715402292) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 1108016360619688046) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436585663037532) (lf 1098979475154960420) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1269787) (lf 109961632350236) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 85221546655756) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 1153030365385375752) (lf 16980353237) (lf 16980353237)) (node (lf 3309861) (lf 1099005864776204392) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 57727112224777) (lf 138552693194836) (lf 57727112224777) (lf 57727112224777)) (node (lf 4899528773) (lf 138004682096672) (lf 4899528773) (lf 4899528773)) (node (lf 7047028777) (lf 675621310113693716) (lf 7047028777) (lf 7047028777))) (node (node (lf 7527046286980775231620) (lf 16912449603) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 7527091324072197799966) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 1130531062973005892) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 140748494503968) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 105560633008192) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 7822338327135587500096) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951430) (lf 675614713043927048) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 210014640652350) (lf 9002947946860493013028) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 121506572181645) (lf 10604118046) (lf 121506572181645) (lf 121506572181645)) (node (lf 516127) (lf 1107970729880502284) (lf 516127) (lf 516127)) (node (lf 843877) (lf 1107962482066194444) (lf 843877) (lf 843877)) (node (lf 3522863) (lf 8560226106682844512324) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723173) (lf 783709905562746904) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436416009) (lf 1130517866685792292) (lf 5436416009) (lf 5436416009)) (node (lf 1941613) (lf 1098979474081218580) (lf 1941613) (lf 1941613))) (node (node (lf 3422740499) (lf 900805692213452828) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740197) (lf 900818886352863272) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965261) (lf 1130537660177088582) (lf 7583965261) (lf 7583965261)) (node (lf 134705544077493) (lf 936857579513495584) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782145171) (lf 963882476215304259) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834534455200006170) (lf 698134917183275016) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761939) (lf 140746615422984) (lf 761939) (lf 761939)) (node (lf 3178761) (lf 1107986674543935526) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552459926) (lf 105564659515436) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744825) (lf 1130533258372415502) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990819) (lf 8560226075896518934540) (lf 1990819) (lf 1990819)) (node (lf 3408193) (lf 1153052359779008582) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548871) (lf 3195205) (lf 9076870068527682142312) (lf 548871)) (node (lf 35736342749209) (lf 11543642156) (lf 35736342749209) (lf 35736342749209)) (node (lf 17248559289) (lf 85222083526676) (lf 17248559289) (lf 17248559289)) (node (lf 7047258181) (lf 9076870017950147264524) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205143286557491204) (lf 3473791) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11068532865973856059404) (lf 819738702581776408) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 110514274869385) (lf 1071946881670430756) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 9002893894868871446548) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 954848888547205148) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 963870381587218472) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 1130531063778312272) (lf 5839167571) (lf 5839167571)) (node (lf 9298262528114529304756) (lf 1044949469739221024) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6715326495144419672198) (lf 963886874261880899) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056381) (lf 698140414741495816) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 9002749773083725561864) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 8707908129171172032550) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 117659824472116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943859833552900) (lf 140754333892628) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 7305649321597894688782) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033287691) (lf 13087653934) (lf 5033287691) (lf 5033287691)) (node (lf 25841409253391) (lf 7822131141761518780444) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 1071947981182058534) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 7305649325995941199894) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 963857187447529502) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 810742498443296812) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 140754334580840) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805122822326) (lf 828753601907441700) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 2214797321) (lf 116558433779736) (lf 2214797321) (lf 2214797321)) (node (lf 8389140541) (lf 1062934733338279944) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 1107986672530669576) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 1062958376059502662) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 112163608428616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023060679) (lf 16845832224) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 8781532962685419290638) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 14228414548) (lf 95118293049483) (lf 95118293049483)) (node (lf 16040452239) (lf 918821190502776862) (lf 16040452239) (lf 16040452239)) (node (lf 130306155323595) (lf 129754721378412) (lf 130306155323595) (lf 130306155323595)) (node (lf 13577312605488510992464) (lf 9002902903167637831702) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7822122132367603810436) (lf 954862087988478004) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968418983) (lf 7822320306140008218676) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986667591) (lf 140753998405750) (lf 7986667591) (lf 7986667591)) (node (lf 141304224719037) (lf 8560172045895129923620) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269907) (lf 138548935098396) (lf 1269907) (lf 1269907)) (node (lf 16980091037) (lf 882790748511567884) (lf 16980091037) (lf 16980091037)) (node (lf 1827031) (lf 9076842994153359736840) (lf 1827031) (lf 1827031)) (node (lf 3326247) (lf 1108015263054217324) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3375481) (lf 4764917767) (lf 4764917767)) (node (lf 11745468587) (lf 702645112269930520) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 17181138976) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 1044916484389994516) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9961448981879698046982) (lf 810737553325326360) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12282388627) (lf 7527172388865490616350) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 1130537660042870852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679253) (lf 127555697704992) (lf 7852679253) (lf 7852679253))) (node (node (lf 87421443301523) (lf 954873085252239432) (lf 87421443301523) (lf 87421443301523)) (node (lf 105565532897460) (lf 9298077857433082495048) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798001593970114710) (lf 8559964864919107715080) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 9003056033251550101540) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 12214255656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 747682759824424974) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 7231871351402665394188) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 1153049061109858372) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 9076897092324469669996) (lf 1138821)) (node (lf 303139) (lf 105564793733166) (lf 303139) (lf 303139)) (node (lf 614467) (lf 101165472841748) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 6051207674188580175886) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205152083657170948) (lf 10201096216) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15906218155) (lf 7822320290746845429784) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035269) (lf 140754334023716) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639725) (lf 9003056024455457079316) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46731190509587) (lf 85769423708188) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973625493) (lf 963880277192015912) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 1130534362313244752) (lf 14295916691) (lf 14295916691)) (node (lf 7986896983) (lf 1071984262045827104) (lf 7986896983) (lf 7986896983))) (node (node (lf 7896026205551489900678) (lf 117660831318102) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056383) (lf 747682759421771784) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 7305658325498614562824) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 9076861025044543668262) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 810742502000967812) (lf 109963377180726) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377215173) (lf 891797948437413910) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 9002749776382260445198) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 963856087935942684) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 1107976778201088038) (lf 1679437) (lf 1679437)) (node (lf 909415) (lf 8560036930209727168534) (lf 909415) (lf 909415))) (node (node (lf 117110136283283) (lf 1134993975838007326) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437260579116744491030) (lf 9298059827641410191404) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510330671253) (lf 1130537662727225452) (lf 121510330671253) (lf 121510330671253)) (node (lf 974953) (lf 9002758795676143108132) (lf 974953) (lf 974953))) (node (node (lf 101715094446217) (lf 86871887822876) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094009373) (lf 1098963530357309448) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 8560172030501967134728) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 1044949475108126800) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531652258) (lf 138551887888456) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035945575462789314) (lf 138001997414432) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9076870068535266164902) (lf 9076689875064563744782) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093893) (lf 14362001475) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953444525) (lf 7379472335485979164702) (lf 12953444525) (lf 12953444525)) (node (lf 121510062301381) (lf 138005085356148) (lf 121510062301381) (lf 121510062301381)) (node (lf 1657386792527921232) (lf 1153056754604359702) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7822230220957885309060) (lf 954863187500105782) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968320663) (lf 918833287546896436) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 8559928836122088685576) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345000124) (lf 8707755005684329529380) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 33537319477269) (lf 98966650126366) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362592287) (lf 1044920335097200652) (lf 4362592287) (lf 4362592287)) (node (lf 17248788689) (lf 1153056753664835592) (lf 17248788689) (lf 17248788689)) (node (lf 3391789) (lf 1108019661100728436) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 900803493189976088) (lf 15772016811) (lf 15772016811)) (node (lf 5436416069) (lf 101166076878884) (lf 5436416069) (lf 5436416069)) (node (lf 16040960235) (lf 7231862348601457147924) (lf 16040960235) (lf 16040960235))) (node (node (lf 86871016292486) (lf 954852741401444376) (lf 86871016292486) (lf 86871016292486)) (node (lf 29140480991253) (lf 9298059819944828796958) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449747471) (lf 1130517868967493702) (lf 7449747471) (lf 7449747471)) (node (lf 68727329169461) (lf 135252279214112) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985504407) (lf 109964249923656) (lf 100615985504407) (lf 100615985504407)) (node (lf 105565532881048) (lf 963880278936961096) (lf 105565532881048) (lf 105565532881048)) (node (lf 5839069209) (lf 747672307484590088) (lf 5839069209) (lf 5839069209)) (node (lf 3350935) (lf 9076870031144286797860) (lf 3350935) (lf 3350935))) (node (node (lf 10551816850933027127318) (lf 14227767336) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1441187619047702560) (lf 1130511268139532302) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1990887) (lf 1062950676525318156) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 9002947965552190685254) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 1153056760509939822) (lf 1138823)) (node (lf 1351843) (lf 117659421818926) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 1130517865612050452) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 738668406630514702) (lf 16443580645) (lf 16443580645))) (node (node (lf 900803497552822404) (lf 10940039198) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906218149) (lf 918817894384107544) (lf 15906218149) (lf 15906218149)) (node (lf 1044949476249747652) (lf 1130511269750145062) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307497500845) (lf 891795194289324054) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004465157) (lf 810737553727979550) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702859460757) (lf 963882476215304232) (lf 134702859460757) (lf 134702859460757)) (node (lf 1744981) (lf 1062977065811017832) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 1099008059235991584) (lf 7986896951) (lf 7986896951))) (node (node (lf 13745439023113) (lf 10200875032) (lf 13745439023113) (lf 13745439023113)) (node (lf 1400987) (lf 882790748243132424) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 9076545756577952743432) (lf 1826971) (lf 1826971)) (node (lf 3277077) (lf 891820490707484740) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 12214730806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 1071941933532561430) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798663) (lf 891813890819145742) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 7822230220953321111580) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 107764488822852) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 1071957876451164182) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516071190661) (lf 117658683621416) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957911) (lf 7822230230848925761582) (lf 101717107957911) (lf 101717107957911)) (node (lf 990909030104334484) (lf 140754334613612) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056435) (lf 1044936279626416164) (lf 2056435) (lf 2056435))) (node (node (lf 828746454143238280) (lf 98966515908636) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559213) (lf 140747891343368) (lf 12953559213) (lf 12953559213)) (node (lf 2072797) (lf 7674737322161552801800) (lf 2072797) (lf 2072797)) (node (lf 3244321) (lf 1107999869891428432) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 138552156323916) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 129752774836256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161865) (lf 9076861011850404134926) (lf 7584161865) (lf 7584161865))) (node (node (lf 918820095354028164) (lf 917571) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1573038) (lf 7379508364282998194206) (lf 1573038) (lf 1573038)) (node (lf 121510062301325) (lf 1130512371275055172) (lf 121510062301325) (lf 121510062301325)) (node (lf 16443662547) (lf 936838887815544864) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447000599) (lf 918839888039215168) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 7896107283534492270646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 828743704423596040) (lf 135804116164759) (lf 135804116164759)) (node (lf 210014640652350) (lf 8560226089090658467876) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85837127663781805736280076) (lf 112160789856286) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 1071941932861472780) (lf 516151) (lf 516151)) (node (lf 140752388325584) (lf 7231790286609372577804) (lf 140752388325584) (lf 140752388325584)) (node (lf 3359023) (lf 8781541999571487998020) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 7895981166252251250712) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899512329) (lf 1130512369127571492) (lf 4899512329) (lf 4899512329)) (node (lf 16040943787) (lf 882806691967041556) (lf 16040943787) (lf 16040943787))) (node (node (lf 783713206178758790) (lf 1134996726496591896) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11363716799950764785684) (lf 1134993975838375966) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1504262754050588686) (lf 1130533262130511942) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 139104664461525) (lf 1044942872669356064) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782161559) (lf 954875276826345507) (lf 118209782161559) (lf 118209782161559)) (node (lf 516147) (lf 9298113888429124780108) (lf 516147) (lf 516147)) (node (lf 696345) (lf 1044909887320227848) (lf 696345) (lf 696345)) (node (lf 3514795) (lf 1044936279760633894) (lf 3514795) (lf 3514795))) (node (node (lf 122606218043535) (lf 95669054717996) (lf 122606218043535) (lf 122606218043535)) (node (lf 175926223028256) (lf 1044920335231418382) (lf 175926223028256) (lf 175926223028256)) (node (lf 1925315) (lf 9002893890470824935436) (lf 1925315) (lf 1925315)) (node (lf 3522875) (lf 9076843028238220197958) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 105565196386356) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904130) (lf 1130533258775068692) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 140747018076174) (lf 15906676933) (lf 15906676933))) (node (node (lf 109961364447364) (lf 11544059948) (lf 109961364447364) (lf 109961364447364)) (node (lf 103915460010125) (lf 963853890657894424) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249747592) (lf 1130517866820010022) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1067481769849749676) (lf 1107967979624333334) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980732527781374738436) (lf 900806791725080606) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759956) (lf 1135023662652096552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704818709) (lf 1099005862830047336) (lf 5704818709) (lf 5704818709)) (node (lf 135805928259798) (lf 140753461166112) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1677910025) (lf 100065759117336) (lf 1677910025) (lf 1677910025)) (node (lf 1548349) (lf 936833943771676680) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 936849886690279432) (lf 2056395) (lf 2056395)) (node (lf 3277079) (lf 1098986073566904388) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 9463472261) (lf 9463472261)) (node (lf 56628540153895) (lf 116561118134336) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412670172895966150788) (lf 140754333909014) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 1098979473678565390) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932933) (lf 13690830883) (lf 42333143932933) (lf 42333143932933)) (node (lf 11745419407) (lf 7822320292945868685340) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947140) (lf 114361558589520) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856946281) (lf 8560172038198548529174) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670533) (lf 918841537910636588) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505339063) (lf 7527136372163099492404) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653250196) (lf 1130538762373087342) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1711436585663037500) (lf 1107986674409717796) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 237595) (lf 112160655638556) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 747682759690207244) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 8560226073697495678984) (lf 14832803997) (lf 14832803997)) (node (lf 3326245) (lf 1108013064030961768) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543626759) (lf 3375473) (lf 1543626759) (lf 1543626759)) (node (lf 10920940888539839889416) (lf 14362214486) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 57729259987013) (lf 134150821412896) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 828744804740546580) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 918828892453707908) (lf 16913031292) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3557187603) (lf 7896026205547059920926) (lf 3557187603) (lf 3557187603)) (node (lf 130305886822541) (lf 1062957274601717828) (lf 130305886822541) (lf 130305886822541)) (node (lf 16309182643) (lf 101166210138144) (lf 16309182643) (lf 16309182643))) (node (node (lf 84022336846697872777953286) (lf 918844280247222307) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107974297) (lf 9298113881832055013440) (lf 101717107974297) (lf 101717107974297)) (node (lf 999917328870719638) (lf 6051207670890045292552) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249050817) (lf 9076734923155465437220) (lf 17249050817) (lf 17249050817))) (node (node (lf 846763051944411276) (lf 138549069316126) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575607) (lf 140754333827084) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 140746883858444) (lf 827427) (lf 827427)) (node (lf 3375413) (lf 9002947964452679057476) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 7379508360984463310872) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 1044925283906158628) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930667) (lf 1107986673335975956) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 82814444134824463330082835) (lf 900827138327379996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973740181) (lf 918833285130780712) (lf 101716973740181) (lf 101716973740181)) (node (lf 7583965257) (lf 1107994370387132486) (lf 7583965257) (lf 7583965257)) (node (lf 1135041812513980628) (lf 1044943972181000224) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615985488007) (lf 112163273179212) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 1130480481410842632) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 828752500516749320) (lf 761931) (lf 761931)) (node (lf 3211529) (lf 140749837746214) (lf 3211529) (lf 3211529))) (node (node (lf 999903581552459918) (lf 109962706092076) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17248559295) (lf 1071941932995690510) (lf 17248559295) (lf 17248559295)) (node (lf 8929278100447367282850) (lf 8707908114877520871436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440961) (lf 8707908152260916215888) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155659) (lf 3227973) (lf 1153055660595642472) (lf 155659)) (node (lf 35736342732825) (lf 138550008840236) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231151800) (lf 738675560972320788) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 1153052355886694412) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205152082650513412) (lf 3506559) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11068532865973856010252) (lf 7379562404179991855128) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035271) (lf 1098968479434702884) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792233005) (lf 9076680871163843870740) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 954870333855924252) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 1135007169977434152) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933395) (lf 1062963871671484496) (lf 5704933395) (lf 5704933395)) (node (lf 1135041811574325428) (lf 1062963868517138464) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7895918115861830975622) (lf 1135023665269669972) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 85221278220296) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 9076536749378697986056) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 9003056034351061729318) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3457359) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 12080513076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747322053) (lf 738675561106538518) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041038983332) (lf 7674584203072756809742) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9597722763) (lf 12080930868) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 819740897712603164) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980235) (lf 1130534359494672422) (lf 13758980235) (lf 13758980235)) (node (lf 925807) (lf 7674584207470803320854) (lf 925807) (lf 925807))) (node (node (lf 117108257235091) (lf 963859941058854942) (lf 117108257235091) (lf 117108257235091)) (node (lf 30239992635415) (lf 9297969755648862617644) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 1071986464089030764) (lf 117112149942421) (lf 117112149942421)) (node (lf 1112522164304265398) (lf 7305658340891777351716) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84122774184073) (lf 117657945423896) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 1130533257969762312) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 140749837500424) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 1071965575314260038) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360903) (lf 116561655005256) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 107762541953056) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 9002893891570336563214) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093899) (lf 14227767363) (lf 112710479093899) (lf 112710479093899)) (node (lf 96218744414351) (lf 954849988058611742) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 138004548485228) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792662171752) (lf 9076734915458884042774) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7822230220957885309074) (lf 963869287243235380) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968418967) (lf 7896107282434980642868) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839052823) (lf 140754334695542) (lf 5839052823) (lf 5839052823)) (node (lf 141304224653501) (lf 9076680879959936892964) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269899) (lf 10603528222) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 1130511268005314572) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 1153049057083326472) (lf 1826975) (lf 1826975)) (node (lf 3424553) (lf 140753327554668) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 7379409281792660979736) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 17181925408) (lf 7047028807) (lf 7047028807)) (node (lf 15638249672) (lf 1098959680723746836) (lf 15638249672) (lf 15638249672))) (node (node (lf 96217938911371) (lf 819744752580083736) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 7822320294045380313118) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 1107993270875504708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389566549) (lf 129754720993312) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615582834835) (lf 963880282359513160) (lf 100615582834835) (lf 100615582834835)) (node (lf 864792845495992472) (lf 7896161336625625464904) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 712789) (lf 8781325793804024987656) (lf 712789) (lf 712789)) (node (lf 3219847) (lf 9076843009546522525732) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 12885426216) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 1130494775464869902) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 882806691430170636) (lf 1876163) (lf 1876163)) (node (lf 3408183) (lf 9076861041537218084932) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1153055660864077932) (lf 1204357)) (node (lf 319523) (lf 109962840309806) (lf 319523) (lf 319523)) (node (lf 680003) (lf 138001058529300) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 828744804337893390) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370119) (lf 10940022812) (lf 110511187370119) (lf 110511187370119)) (node (lf 95119232770189) (lf 7896107267041817853976) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 101166211096614) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307900154029) (lf 9076861015148939018260) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004497941) (lf 107212853608476) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 109958679560232) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 1130537660848177232) (lf 16309215443) (lf 16309215443)) (node (lf 974935) (lf 1108013059601661984) (lf 974935) (lf 974935))) (node (node (lf 7896026205551422750854) (lf 1135024764781297750) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 1130494775062216712) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 7674593206973476683784) (lf 1827027) (lf 1827027)) (node (lf 3522835) (lf 9076870032243798425638) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631049378) (lf 112162400469046) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111478853765) (lf 1044920335768289302) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 9076536752677232869390) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 12885426211) (lf 13624270987) (lf 13624270987)) (node (lf 11142112669538808283150) (lf 1134992876326158364) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 42336231399437) (lf 1130538757541249062) (lf 42336231399437) (lf 42336231399437)) (node (lf 909359) (lf 891813891356016662) (lf 909359) (lf 909359))) (node (node (lf 86321931657349) (lf 109962102112296) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512784544503578662) (lf 7822338316140471222316) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134705007206549) (lf 1108015258624950299) (lf 134705007206549) (lf 134705007206549)) (node (lf 958569) (lf 1153012775078117412) (lf 958569) (lf 958569))) (node (node (lf 828746454143238280) (lf 10469310492) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107757) (lf 1130537656016338952) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 8781532959386884407304) (lf 8389369885) (lf 8389369885)) (node (lf 3440927) (lf 1062963873617641552) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 116561923440716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 963880284776317062) (lf 114359611818016) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 8781587005880947834894) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 14362894422) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886327468) (lf 7822194193255813709854) (lf 12886327468) (lf 12886327468)) (node (lf 130306155323589) (lf 138005219573878) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986913395) (lf 747687700647411744) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 963870386754863158) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 9298077846437966217268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419007622332438) (lf 8781289765007005958152) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445872513899808129212) (lf 8781541981979301953572) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129505521685) (lf 100066161770526) (lf 51129505521685) (lf 51129505521685)) (node (lf 532543) (lf 1130531059214909452) (lf 532543) (lf 532543)) (node (lf 140752388325584) (lf 6051171644292049518604) (lf 140752388325584) (lf 140752388325584)) (node (lf 3440941) (lf 7674737355146901635140) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 15771984011) (lf 963853888912687128) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874309) (lf 138001058660388) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 7305649324896429572116) (lf 15906726091) (lf 15906726091))) (node (node (lf 95667109314694) (lf 963859940656201752) (lf 95667109314694) (lf 95667109314694)) (node (lf 64324987297813) (lf 7896161313535881281566) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449665551) (lf 1044943975603830854) (lf 7449665551) (lf 7449665551)) (node (lf 139104664576213) (lf 17181376544) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118208171548823) (lf 1135017068199903304) (lf 118208171548823) (lf 118208171548823)) (node (lf 516157) (lf 9298122893429356281928) (lf 516157) (lf 516157)) (node (lf 712729) (lf 101164196823048) (lf 712729) (lf 712729)) (node (lf 3416479) (lf 1153052357497307172) (lf 3416479) (lf 3416479))) (node (node (lf 10551816850933027127310) (lf 14362001448) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 175926223028284) (lf 891797947900542990) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892547) (lf 1098979473544347660) (lf 1892547) (lf 1892547)) (node (lf 3440955) (lf 9076734941847163109446) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 1153056760912593012) (lf 1204359)) (node (lf 1368227) (lf 11677859886) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 1044920335634071572) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 891790796242812942) (lf 15638241477) (lf 15638241477))) (node (node (lf 109960357789828) (lf 10603749406) (lf 109960357789828) (lf 109960357789828)) (node (lf 12684992653) (lf 9298077831044803428376) (lf 12684992653) (lf 12684992653)) (node (lf 936859236700815496) (lf 891803996086911014) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127393965) (lf 936831191234117654) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46731190509573) (lf 819744752982736926) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322458773) (lf 112157702848552) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704933445) (lf 1130533264412213352) (lf 5704933445) (lf 5704933445)) (node (lf 7986667575) (lf 1108015258624950304) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 94568200896536) (lf 1677910037) (lf 1677910037)) (node (lf 2056363) (lf 1130511267736879112) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 1153012773199069192) (lf 1728715) (lf 1728715)) (node (lf 3293461) (lf 936856486981271620) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 138550679928886) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 1130537656955863062) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 936849887092932622) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888523) (lf 13423108168) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745452175) (lf 7379517370382741323804) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162573) (lf 138001864130628) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040935598) (lf 1107986673470193686) (lf 16040935598) (lf 16040935598))) (node (node (lf 117108257235077) (lf 13087146024) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669491) (lf 7896026214343152943150) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364884) (lf 1099009161364930670) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056427) (lf 1062950678135930916) (lf 2056427) (lf 2056427))) (node (node (lf 101165338640520) (lf 100066027552796) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953559197) (lf 140754333794312) (lf 12953559197) (lf 12953559197)) (node (lf 1810589) (lf 8560181037701221892104) (lf 1810589) (lf 1810589)) (node (lf 3178789) (lf 1062977067757174888) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241189) (lf 117661971955796) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 138004547862560) (lf 1646665) (lf 1646665)) (node (lf 7584161833) (lf 9076870019049658892302) (lf 7584161833) (lf 7584161833))) (node (node (lf 918828891447050372) (lf 1597552) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1573036) (lf 7822230222052832739358) (lf 1573036) (lf 1573036)) (node (lf 130306155323533) (lf 1130517868833275972) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662515) (lf 1044925280483049504) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650327059) (lf 918839882200670272) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651826838) (lf 9298113876334496874550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 7305577260705321746440) (lf 135804653068487) (lf 135804653068487)) (node (lf 25636552766) (lf 8707800041680603316260) (lf 25636552766) (lf 25636552766))) (node (node (lf 85837127663780156267462668) (lf 116558836432926) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 1130534357749841932) (lf 4228243487) (lf 4228243487)) (node (lf 17181688016) (lf 7231799293808627335180) (lf 17181688016) (lf 17181688016)) (node (lf 3408175) (lf 9002902928456405270596) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964965) (lf 774702706307989528) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 936838887815544859) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 891813891221798932) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 810737553593761820) (lf 1204243) (lf 1204243)) (node (lf 11363716796102272647188) (lf 900814488306286632) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1504262753647902734) (lf 1071965573368102982) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 139104664461493) (lf 1107993268392067104) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488019) (lf 954875276826345539) (lf 100615985488019) (lf 100615985488019)) (node (lf 516123) (lf 9298122900026426048596) (lf 516123) (lf 516123)) (node (lf 598041) (lf 1071931485487104008) (lf 598041) (lf 598041)) (node (lf 3547567) (lf 1062950678270148646) (lf 3547567) (lf 3547567))) (node (node (lf 855771350710796430) (lf 98967589650476) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 175926223011872) (lf 1130531059349127182) (lf 175926223011872) (lf 175926223011872)) (node (lf 1925283) (lf 7674737324360576057356) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 1153049061244076102) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 109963242962996) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926090784102505085681668) (lf 1130534358286712852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 6125057700878335901710) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 11543273516) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 1134990677303492632) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 1044926383417786406) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135037413930401964) (lf 140747554947094) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 83418980840614172431630340) (lf 918821190502998046) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 7379508371979579588652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852433429) (lf 1130537662458789992) (lf 7852433429) (lf 7852433429)) (node (lf 135805928259766) (lf 1108019656671526944) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 18143619751945) (lf 105563317338136) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362575925) (lf 1130517864806744072) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 1044936277747367944) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 1107993272821661764) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 117660629778496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 90170355646496) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1107986672933322766) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 13691543628) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 900805694897848348) (lf 16040452263) (lf 16040452263)) (node (lf 100344237589254090412032012) (lf 138002669437008) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856946257) (lf 9076680872263355498518) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136348821) (lf 963864884028997667) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107859607) (lf 7822284277342989189172) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 140754334629998) (lf 1761367) (lf 1761367)) (node (lf 1711436585662906428) (lf 140749837729828) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 253979) (lf 116558702215196) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 1130494775330652172) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 8707908112678497615880) (lf 16980353229) (lf 16980353229)) (node (lf 3162407) (lf 140753059119208) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 1333122667058069512) (lf 138552827412566) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 40136939708425) (lf 135247849324571) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542600) (lf 7231799298206673846292) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1171471) (lf 734172511369134104) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 9297978755151535980574) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 1130533261996294212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224480056519836713138) (lf 1044926379994693664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517438318590189256710) (lf 918844280247222339) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288719513) (lf 7822338331533634011208) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553951382) (lf 6124994647185017716744) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249042624) (lf 1153035864822644772) (lf 17249042624) (lf 17249042624))) (node (node (lf 990878240020267148) (lf 11543085096) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575599) (lf 698139315632504846) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 7231862344203410636812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 8707908145663846449220) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 11068316684945203691532) (lf 7896017195049270280216) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7047028745) (lf 1130531060825522212) (lf 7047028745) (lf 7047028745)) (node (lf 68726792478765) (lf 140749837598740) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10134659219) (lf 918820090991370268) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 954862082686615592) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027432137) (lf 1130538759688732742) (lf 14027432137) (lf 14027432137)) (node (lf 1135041812513980596) (lf 1071965570347876384) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118208171532423) (lf 1135019264605519939) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 698136016694919176) (lf 1548467) (lf 1548467)) (node (lf 761883) (lf 7305649318299359805448) (lf 761883) (lf 761883)) (node (lf 3227913) (lf 8560172046994641551398) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140077751713934) (lf 112161729380396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559225) (lf 1130534357884059662) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 8781695091172493295628) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 9076861048134287851600) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p34738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x445e312804f08714456421880aa22721b43dc51118da61c8a887c487221b18f488347bd82020e6a3b6c76d0f7902ce0e380b2a2170aec15a839a906b216c41a5109815e03b2227c413089d441e2098450a20b104c88247058606188c36b8704a08700740c24827a086209a882c64b08a1440e3248250a20303fc0c250ff89fe17423bac5b70ee943f61e081e0a1f704f40958024a1f3049c09b8024a1ef17cc37f41e18b7a078287ac5b90a6943ce32390f188261152877c4130c961152832c1c120c943b610b864b04a543ae2d984ff09c143a6403878990c61e22825c1c12095208e43f8822a1cf2024872c85b0f2921664318858a1c71b4c37e50e18b66138286fc5b5077e4376399874ea1b721b440250d98c960942867c85910c6201a3b9c773104d431e43987cca15f1dc4417476f83821dba832c5c120970edc0f14ad59016210c3dd4aa98b7e1392540c80510da20ca3d3c5c10f4d1e8e3f088690f451dbe2e1876e90fb201443688508ef3070c0e380ec8cd313fc27c86691496283c1ec86a90eb221f43bc885d21b21b2a3b7c3c503c51d8e37483ab0e7d19a627f8a4b0b66172c27f876f20961d7485786690ec60ecc20282cd0cce0bac27c86a7218e06445408ad507b61d6443e877910ba1b2c32b90651551431e4f48657218d1d8e86785b30b9613fc3b7904b0eba42bc3348403080a0b34333876321b3195c4f447639986330483f909b218e26ec66084ad07ea42740f18123045a031c26880251e6a3e640298171048e184401d8409036e3acc7ba842100de200c7d187630c6e151c4078442a18f33044dd909d03c6027426b90c6a1af19b434d50cfa096100c86750d5a0461d5a867c5b309fe412c3ae90af219d431e7db8d9f034a431c53950d3a16a1b22867ca4d1376287c8678a2ca1a31904860871ea19f0fd437483ab07aa1c4416d810b0eae0bd4866c87d10fe1f72865c63b0cbd2a462f0871e8cd342bc825875d09fe16cc2028403059a199c3348a911dc9431e3418a929523310c548865715522c4457b81e30d06135c7734a91957e0fd4098813f152215d45b4496f8e5e3b92334c4f912de3ba43348eeb0e56431c3748b71218a2c42334c6670cd21bfc36990c99dca1cb477646698cce188c30d8ee51dce3b4435e8b0f1656087c5a446678cce1784334496fa17e430437f8eeb0e5625bc863cafb1692431632b90b892df1ba44b78b11165a08bc861c21f1da143062f685f30d6142fe2f085e30d6142f61fb8878a177190438f50afa09613fc3ae90aea1731a9c84690b78d9642d643e887f10b942ce3bc887d0eb142c60a090b0a15f42bc52550b1886614f2857c4f90d4e293485682cd13f942b683a868310ee42ae364885f8ee6217a83ac3ad20e942a63ab90a7a04621ba540c1c303f61a9c540887d0ef2217436586c90cae2bdc3418b10a14b220484bc87120c12a06540908d8d4e1d4a830c3a921192a06387871120c22a040b78b54a0c305b40c08a8ea0971dbc27f85cb0b66425c8528a39074641845168a4b07aa412a851c6a72145429651c8a4b13761e9c4fe86a707420f3c851d04d0eb1425e27f85b3212e28e452589bb0f4e27f41d09094a1430d6484fc38f0595427606681e2a137086410d839aa12f13fc51c84ff212d42661d19094a12f0e8c52590958d4e4082849c4a70b41424639983c30d2e1d4217ec1b105fa06da847c069012e0034076508d8b5e1ba439f508b8792416a844d06907e1421e3fd87a190e61e82842d06907dd07f607481fca107041c0fd50818ff61f7e43987dea0ff105420b85a0916f22ec45b8024a0fb0b6c17a507b819e08a415050798d0641aa83bc683050941d62d786830e8141ce16f906ea0e30e941d18ac0a0df09941dd839aa0db06f42d781d2a0d71ba41f7873d20d321c43fd5061839241840b6905e95ab2a8c5338ad520cf0ef4832c13107e9418e07189d2a0c3080c4e9505f9342081c4dd505d83c6077c1de8148a0b70b6c19850598b5e1cfa82bc139037105b60e1816d03f5415630a865ea0a7188421d50278f6e1efe43587be8edf13fc3b78a4b078e1a9c3ac887d0ef21fe481383df20a30dbc51c502794960f1c507904f14720f844e980e3204d413e35387590d73407c1b746b78d6e17ac35c40f181e20054079476f89fe16cc1fe876ea09b22243ffc3ef0eef1ddc3ff47db8eee1f6a825c3ef0ff241263bc887d2089411e35487110ea9411635387110ea5211e3b188470bbd410e4308884a0830f9c169476f878e292c51c876f13a60f941f38a2d141e1c44355875b10fa1de43fc83ef07420e8c4fe87a713751dbe1e3837d040a080c4d089bb0f4e0fd40f0813113fa042c5238a1f07421bac1f787fb0ede1f7c17c821f13d140fe0b881b6a07b1d6415988850fb321843ec503b8d4e1d6281cc6ab0eb140de09c81b2a06b0f7c3af47d590fe1f52819c0ff004940c60e181fca05f142429b487190e621c2816c06901d940ae0df83cd07e607bc814c7f90f5721fc3d55027837e1a9c1ed875903de409644387b1908a1ec2811c87f10f915f643e88850ef21dcc43788270e8215f427a5021879e1d641f9901f90fa21fc3fc47a7838203443bac3c103c50fde3ba87a683c3070409981e087eb07040f0436f87ee0dbc1fa501d894a137a80dc3c907e9406633c83950b41) (ReplayFast.packedGroup 6 0x1dec905921706ca0dac0c88085004e00ac8fd8e7109ba04e421e520b841e0c9412282a3242e0b3c14d91fb2415212643688490bbd1d2634c869d0e92454a929c6132471491610b82508e4b491431e87251eba198430a872b1eb51c9692a8f43005e494c79480591e661c94402886d0efa482e9058084a4a718f410b925304a1495631e848323b1494e1a08f32a49f00bc2b1924ba2e20212922cf491eae3ccc9228f29249617b42f086390c763d64335920b249d49460c89248a49f3d7431b820f00b6102c90f8811101e21b443588490ef6177c04286cf005e00ac7ad8f431ce2493629883110e05492e905805b2496491479486372486491e923871ea487482c192805b24863a9c1a1924b9eba487c407886b0ef602140178f430c2e1982921c05b0816151c221880f102a21ac42d877b0f3a490a924d21706d5491e2f28660a48b016c20582170c7e43b41288ea7064a0d047ae91f50a9a203c40a886b10b61dec3ce819d248702140018160a483184c330523f8cda1a72046d0350735022e0458001011948f61a08250a47710240178422a24f06a489352398c76198291bd2090d3148d636987430df91c96204802f0846158c28e87251eb60c44738523384da0e6a8b8d171100948c601785628e4b00bc21185630a2a3d6c30a8724a45f1854912522d83d23b52915d0bf0cc148a615e8f5909de389a913c6d30e39489631f8660a447083c31b8242a44318fc876521f881618d42a28442a43b14fc39051ff84b218bc0ce80890f0a1e0c3fb884310aa1f0c32e86bd23fe3d62145c29705160e6a90dd0db102148661888148a42f10147af521590861f0a909c191035a39c42a380f923f148462c884dea3ff083c12191ff04820c947ae82a30c821aec85d520f8536137406b46bb8be61aea906c3431eb9482e0d28ed4a38f0a5c0ec91c6a41317cc37e45638812183c28d84228ac315842c78562a40f01ec88252058a12157a901c51d084548068fa91f702c1414e2089052a3ff0cac8f251fd8e5e3ccc1888f5aa3f700b40148de2a3f3102c221815f23ef478c40a51f58c6a153422151f390861e0a1abc64700de114a1aac355070e0d5a8f8c03d235547be02e81e902bd47b62848538a3d71bf41718700a3cb083c8f251e990c61e328f3c00f001606128f2c62f00c6090a226c4130899478e42d879c864701d4228431f86460dfc18f51e18b62477e2e285d0a1b301ec86c51dd89fe1c1a8edc48d23b3185c32f51d7874a0e7c1d08b26a3ab00f4049801501ad06360d18e628313063400b8188a3a70854023822ca3a303fc0a147078b621742380c7070bca1c02351c01d018e417234fc6a30bc61a7a8e7c4ff09cf16cc27347d190c21f425aec6e90dd62d7283bc75f0bad1f4e43d907710021f4a8e6c6250469472e29385a0a39319b435951c7814e034a8e2c6d32387188437f51c18b6a1d7a8dfc33d066e0e6a8dec3e3069d46ee07f81869bdf37bc6f551b98bc61aca8dbcfad1f621af47d751b5903a21cc41251a98fee21523e6d1a90f9937be3978dee9f673ecc7d64223841a00cc13e82229f671cbc7d951b38da642ea8d8c0ff029146be05380eea35b029c07551ab814e035a392c6d30e051c8639085ed0e4946a64398880a107070c84185a0a34704ac8d142538c92094a8d3c0ef04ce029c15045d9882216c42d9843c8baf17642c285d68feb22241bd88010fe9469644187e990d21fa28d1c5bd07e946862088625224604ac21e519f8e3e1c741a6855ca33b0d0c2ae41e38382078a8cdc5c70ba1466605380d4a32f071c0e080d4a32b142c36f5193814e03b28c8c21904ce00928c7c72b1759463631c86b0a31700642fe5189857e1ad632286b49f9b1cbc7e651878c861ac28c2c2cd22c5460e20580670885460616286b6a2ff0b7c1cd517d86420db28bdc04d028945e610b86450bf945de3df877aa2eb45d451486e7144545d637486eb14b545ce04387b98f7245c6436877ca2df1efc427516d810e45ae407886b0ef545a63738c20a2cf29044e1820313b545962fe87350db216828b1c9af13ce080c4e351618c721982433c3cb07dd1dc63b8886688431024210515f90d6203a8aec20d04452aee55d8aa3040a298a72ec19f033239728adc9930406267a8acc3ab0e791b5639a86d4a2a3186c3a191510d35455e630872d18a14556204860508de10828a9c28d073545463af914f859a1ada36ac6d50b41453637c874ca29703fc0a240dd83f60f9c35b40d981b2003406e416d87ca05b28a4c1bf07a605440f65147837e0f5c07181eea28b1bd437785fca2871c3c3a9474f875e1a1c3a041fb838607ea0a6c5bf0e9d051e0a3800f0299027610a80410c460c3c119409b813a002c04d514180d6026a89fc04d086d1d9e00487670ec944f605584c701ad44ee03c84130ab211563238454a273185c21a50ed842e0cfc12847978c0e088a079d0ed0c96104c079818108a91dae3b58796a26f0d4c2af82df0a12052a89ac4870ccd14ae292852b0b4144ce10b863f049d0b1e05682c701d544c630a86608e47191c36983430e4544be173839aa25b16e4271512b85be0d427dacfad0e5a3ed2894c27305a5449e07f818aa24b12048835123882208540278024a24314242d0511f8906443288ec61d09b210f288dc86d0f2544665ff8bfd0b41)) (q (ReplayFast.packedGroup 6 0x125404d51ff80da108a3e2c7f70f8947de202836ca2df161c2ad5103894e138a63dc333073531e60b18f490c5a000c63d8c791ce23ccc233872d0e5e3d747ad8f5f220643640d58ea724161014713836506160bfc16a82c124d1440e0b184670c5a102c19283431d4e151c90991f708854366202836a9eb301a44074f578c821c7242ac06b10a936068b7865c90ab062c0078092901f024c3c9c00d01dd0d3610b834d220509763b3881080073604799800300b649d47a4400384ba36040b18f3304b23ca486c80028f07203c435877b0109000e0b18d811e92097412c8f29042e3ccc001833f00ee1e0a001c1631b023d24235862d0816097412c8f291d4e1e4c0398e27033a151c221880f1daa21ac0f4877b23f2000c0424805842e0d04324824c8f27058c6c0825d04b23ca4799842324f9094610b8251049e0ccc88546a38b821a8a3c1c251049619149144423842e48f212ecd8102c611fc6c087931e5201643c98f2908463ccc3c18d810a7e058c396872f1eba3d6c7af85590da63a9c12e8e7123fa49347a18605005e47fc7ab861b0e861bfa3c9c42324fe3cca12ec19d0da6058c015927b04ba03e43be8785064a21b43fb90bb100a1e4c42a8f590c56480c7a192351eae180435e865ca46b188491a87430a2a4714175811ea4071024302920288473ccc3c1853f1b02058c7a4840b0c5a016c2218811101e21b443588050ef61cbc7ad927b1ce2058c3968f5d249a3d0c302802f011215d42115297a10e0fb23c1cf331b02058c327872d0e5e3d747ad86d3252a3ca4107862f00b24a5c7538343222242ec3238f591e9212742778e2700e2449c738927b0f06210c3e182410d562c3a94bc1630e5a3d743978f5b252a3ca402c819d252e49ec0448e71005e49347a1529782c64a54794862f0f0a1e0c3fb884310321f0c8f283252222191c7a49277881649da94ac64906824442949c29b05ad4a4615e91aea51f01ec87751cb82061682296c52d23954a3610782ad04814a2e29092898812108a121c20f048549463389250a50f0efc1cd5285867e0daa129c077042e0d3412952838c3648d2940d27d02c5097602b927b04ba484a939c21724e549fe0b190d9842e43641a0927d8e5a3d7293dc02b24f3068c04452778a8e110a93ac05924ea085c794482f8b0620bc434883aa4eb016402b8f291d4e49ce19f90d8a4c702ac2d0524d8da64926310924ca47b192491e522d8cde16828d4c78523521972915d1710111484e07c819702c11fae0d687ea8e4b155c39251ed882601e42ac84529eab18f4228c41300de11423c5c86b0f15058e7aa816314df115c33347eb807e02623cec87f0fd60dea12ec79d10b61e020b1cf5504ba058c0378d8100f23a9c31e8a6f0cc1058e12e80531e92102c79991ed00d601b40348ea71e52389c31b920b0a8e110c40a885b0f3a3b540f4819b02c60c94924478d83361e32906c0f9032e147401c811ea41748b490951ed9eaa09748f680711c4e3d242778f5923eb18e491551eda3da3a9c7a48f290c6e083c799840b00a6151c221881710861f0c8fa8f5d065609147af82a32403101416a51f58c76498a8f6c63f24c529fe309923e94df185c30a8f4324163d6a418d0e705ed1776369871e84bb17746c08f5504ba204e209863d091611423f1c21721b11f260d380988a7b00fc04945398a72161c29e425d8bba360412e8191012600fc73881a11da91d960cd8ed484bb3d542ee8d811e663d2493984911e8609740d58093001e00fc738851d134a1d944d391ed0a12185429a85852472156a3b2c53f0a8a48340c5425d8bba36047a4840b1d4e01942a3825d041e18dc221881110da20143b287930f92024c013803f007a39c46f180f90a3a002408e80b9083d1f262a3840b00ca110c407886b106206b4738851d0af109767a48ea70a8e01947aa85dd1b02102c794825d042e18fc12881ad064a0d047388f5d01f2480217bc03501f214740e5811c84bb3d24753854700ca3d542ee840b1e52085c31f8251064a0d047ae856123ea29bc40a825d0e56216c3e48f5b0f3a21840b087e301f603e417b8e71062229fa3c6c0610816151c0f4844323f2204c00388630f1a0392939cc79012e010c01f803d1e8639c46f18ed50a3a072c5239271137510ee208843aa3d347a440952718b7a077a937c5970b22156a8ecc49123b149b601c851d01f2108c0b0880324d721ac3cc51fb882201248fd5269856e0e6a933c66b0d11499615181e72359498e33086670c2e125a930c2bd2265497e2f785f10049490e15180eea42b485440b51fb89ba10e226dc4db09961682392c5510b4117767aa87250bfe485c9218f5d24be3ca479980590bfe176c03f8f490bba49042f791faa4a30adc14680ad04e117767ae80590bfe17742ed8f570c123d6c33086391eb2487c40b880f108621ac3e1877b24c23d7402c8325065649447538085005639c418881a906d149863578244a4873ccc2ff85db0c76494c3328f570c12182c7ad8f430da6120c7a492430e3d497e2ff9224a4bb05d40db525b80b6487a92cc6d70735495e3a1875ea49f0d141a4839a8e4b1c947aa520b833a015c92747258e4a184c90592178c7a1982905c72524a63d74309807f1e92016c31a92410bde18fc7948f3323f7199c24b921f102e203c421886b0f86) (ReplayFast.packedGroup 6 0x49444e94dcf9c4221fc22c9251232a274a43fc00310fe3baa5b0c06d012d2a8e31d922686af28d40ad8a5c859f2a8c22c80031dd60b3c6e78e231c1a0d5c71280650a8e450471480031dd6388c6e784b516c2496c30984e6a28300d4316919f10e7486c221435780de21cc1ab8e28859f000c16791d922823d3a911c5910ba13d360369058859f41740018aa3032211648fc9223007e13ac02e8f411e9637847698f4d006a467c05081e91006201c3c587890f6a0394061820b054609cc1f582cea447000c22c8aa320ba47e42758f411e9637847698e6f006a467c87382f6a3f313ac7524eeb9dd601bc43991f895471164551887f244638a430b925ba3b2389400188411c55488e706804303220d5c71280650a8e18b42218815106a445a3d9c7b30b05445e2bc872f0a2a445a1abc3570e5a38ba551d05d10fe11640019223035a427492884eb1d4a3b4c92681e9154549462e381f8a49b378476981cb1cdd48d60508766a447000c82e84eb1e6148562989052a0bb01bc227487f800621fc82e91d908c238928ecc06f10e5417643f800320ba01bc8ec86391e9f13ac7a7505d90fe21cc82e487f80064854037887ea443129c0594c7598e631d42d05219a3c60022850c3e321414856001844f10fd465675181e91da142c625a842088b34654035845910e6453401f803d2162000a8cac06b08b221cc8a680431dd6000a22cd21500064534021803d08b200fc858d0b1232911660358458a42b01ac22751fd90fa47b222cc44f08b23d2c2378f40a3f311e42368f44a3df47b4302803910a2436c94451ed8c0a19728e6d2151e854686309865ea33f12d48aa51959c2a118e2758ed288b3118c22c8f449e9b12b425a84b71e823d348a8c61d087145360358096a28342fc420505d800621fc77586171082417289fd0c11ead44e61f2911d8b8e40c288bc43b0c4238b2858d11709d6382c8588dcea22f378473790b1839626ec84ec5b703bd417682e8e2b89d613a471550918b66175282ece251e9f13b47a75059857e4066322824e9dd711b42308f4092df4394004487f88f211847a544538c96114a439c63d08a51d2630d874890db065c936486b8c92467a434c06523f1218e0e0905c85ef068417b4861809e4682426c66d22a1212e39b9018908b25bc77545438822150a421c0690125210631c86628f2f08343cb483f8e66453241ec5b92161074e0de81d283df06fc0f748298b824272113c20d044d08861068220844b083411241d5837a07520ebc1bd03ad1076204841c883f102420f4425881210920f8c1bf03e107b60df81ec848b083c122423f841e08fa221c40b08850906107824083fb0f9c0fe480188e647f207ec80101f91ece40087b28f5320043d447ef908a1fba410c84510511fde42288208f0b1fdc3c248179086205a40fc861103d1f8643487e08f8f21a43e347ed90e61fb23b4c8730ed12076439881c8fe321fc3f847e590fe1f923dac8630f691e1e43687868ec321ac3b045df909a177a41dc84b0bbd160e4208582907320ec2c14837907a160a3f8c8370b051fbe41f85828fdb20e42c1437b8fde0dea3c7c7f106f51da63f6837a81fb1e3c07e40098ed200223b0c76100113d7e2f9869a9ebb07049384f5b8c8611327a4c5b723353d0e033922286af104c1ab4f3388d2496a191c41306453ca610a91cc9dab1cd48ca42238c1a088a0a6c73302993a9e208913e9ce3104488e4e27882244e2163c073058d1dd60e087748213071408446df8e6a1b7a138c21904e1093e10b824e849b085c12644ab882a12aa0eec1c103b9077e0e081de83cb07040f24235842a08d2119c215046508be10a822e84630854118424b842e092a21bc411086d10f6208843c8cf31cdc33c474d8e661d323a5c7330e95114e209845285d3086c1744513882e144a116c215045907e60e181f883ff070c0ff41f7838607da3a8c7330ea1378e1d890588873104421c4435882210d21a6c077069931e632391ec98ef01dc910485b84324942418c07324c1202e20891168f3316fc848479580c2019c70f454389a210e20b1c38f07120d42051c711136d000e0b18f4918f2019c7948003014601ac2a180611c4e024c0068765857a03ba391c5090ab5150e051800303563cca22ac16500490ca60d5914082c7028c0b1872d0e5e3ccc7ae8f5b0ab21c8a193c3050735073e07f9218839b01b410b82bd049d028e7998003014647fc940411d890a441a051cea70eca3a9c7948f33023a39c40518f5e823b018c63c8003014601bc001809310623b52051c16300c631e40019235090a3d0c204845700de104c317820f18ee06b47388ed501f214748fe80391016200c404884310d6216c3e187610f321e5400482f7023a027c6f181cf039a028c713832706520cac22a8f5c8653018c107824524ca0572193c53f02be079c07640a580de43c2051c06303d247bc05280a302ba150c19383290fe7160c1bd87f3107d20c60018043007a49347a188311bc549360018163004e010c7a1920388e6480a91ec647220d48d60318c79000601bc88381630c8e49f28fec039240547de3219106a20b01bc8824f5f82c647f479991f71ebd48a60368092a3f718748fd520b85aa41bc16b507387c641ca3f9c8450fe531e600181630c9e31e4396872f1e663d747ad81ad249a))) (q (q (ReplayFast.packedGroup 6 0x53c7b6927c80c701a40318fe70086024c80c806900c63f9c8cf900309aa380c0218097090a3fe417b8ecb0ac2151c78b810b039642744e042f780d2018c7f380431ec6024a031c0691c4a115c7e2880f1f1a018c04981ad03563c5c7478ecb083e2044212880921ca0bdc70184d52006122c7fc863708c510967e2806900c6024c0d68e8f0a3a00e4712845710024a248018611084a3daa20fcfc500d2018c04981ab1d9606b47478f171c4a115c86d911b083e0bdc7014063901e3e34712806300d200340208f6b04ae400c24584931ff23ffc27480ef058a402a407cfc51c4a115c0348831039a0af4801864b049618147fc8325067e3b2c4078065081206b4747854710d9109603480410126389422b84190916124c30c8ff91ffe08c4119829305d6380c27384b5084a3a3c0d38ecb0ac2151c5284425806a064428e820b084a2022712c069012e009c020803f007a3dac7478e030c2238947e283291d963c5c28e82f721ce4a22712c06908e6400c236845b1ffe443c7fc476b895a1402031c06921b23a3c888900310623e348cf8fe7007214747a8800d008200f47b58e030c2238940318fc4884b43947a3812080c7184428e80390812083c1948ecb1e2e03e403182f70f221dac87287610f7620248ae80bb08493896034845709164a247128ff89ea301a404b84571ea1467e0218491012d44460348fc5233e3b2c8888fe70086025c2428ff90ac2151c4f75111a1b23a3c26a8e03006211cc30288011ea22034020876d202244447b5519fa1b23a3c26a8e03006201a40d58093008601047f38f6b0c0a2004406876d202244468ae90e9880a09cc16b50d980d200fc86c4f5180d2210c874900310623e3404b848b09263fe47a880a71c56200c80c841f8072147420f9289095a18448f882931ed543a626a90e91ea33d447ff50e9a1d23fe40348489012d43a6421862d21d2457c2318ecb1ec706ac7e24f4783963c5a712ce2b1005135688884d51ffe3d8c053803d00d2025c22b919f1ed6181c7a38fe7082212147fc862d0cba213c8af8e2b08c63e347658217057a38941254f47a33e3dac034803d012e115c88884d51ffe3d8c7a391551f1a18a40e6519f80d200f404b8457222213547ff80a70526035c11885e1085207347f38f471f194446053803d00d244440498f6b0526474c06b80d3222f04c41de85c107e91356053803d00d2445c04991111ed60a4c8e980d701a604c41de84d507e9444603482572221445e034803d222e025a8aac03b0c0e197442890db222610848ae84ad04e647c288bc0a700d200f4244848f1ff23f9c8748e2b22234a447c650e980d2200c4008e8f21b33db40494f6380d23d8a7a3c62f1e8e3d4404990d91ec647b286cc85121b6200480cce8f1edb06b47e24f638d82402c7a9c2c5235d3d4627c84191c063d3e27384b513d53d1e01e8e030f161b048059011058a48047e24f4184ae3dac7e28ed3813a3a96397900c9cdf18bc12c824085db1df43bd91130f7e08948ae824104860e9c176826307a21da43f383309c63016412c927a9c5f1efc7158f43003a467a105c039041538ae31b80670f7e490c12042c985924062712c02502ee03aa3c5d1fd2281118e0329276800f1e2c2318e25000e000c7a68e2a9c5b151c7514e2185be0c6270ac649049d383613685fc9c171d143804de18a6210f23cac5eb0d311e2e003806d000641647a78463800e01b487742cf8b1e14d20aec6392481001e0038e151c3e0b3c001815d1c4a1e5471084630f1638342a3819b134d1e2e3c58e291c5645842f286151c5a1cac7ab8e2e8f1738843968e2f0f1638c2231c63708ae06440d581ad1c1a382c2a38443102a478c41a92130af20c94195851f1c5e38b488886411c550576167848b00de38a439690f31c5d001e00182cf08c6122c8fc800309d6017c16784630922122c22b80031e82001c769815d1bc1001e167848b1e62000c76984911e82115c0c881ab035a3a94737851d00723d3c8b085ff0c2a4a247a880070e560c9492d4f4589664552231c2cf0006118c7a28419092a01bc2768f6321e21cb432386431ed93d161678f53092a3d14037872d21e63d1a7a9c2cf000612147a5872d0e5e3d4c7a891171e9d1e2e1a190d88417147420f415da53249b2003c1e91006201c3c5926b0f6a0574105800707d649fc0724de19bc212d40508ed321d24a0401f8093253301ac752819b03d249f2940cde1014212d48748ed3006a017c7a781a71d4a07a49408803100e1e2c3c480e501860a8c13982d0a5031084926c5ff22c143a66f080351cde493428e80c121d2107a393d0c10e4d49fe15182d4a4fb49444c9527587d60b5a19ac335031549c61888532a4db00f404952658c8643c2930c5b10a69496e3908f52a43716cc26f51f989d63c9a7b1c4ed21e2190c7b1519f864a062a167c2cf013546560968108a28300d48cf51178da63d5a775c60f2511388e1be83589b9f010c43fc6170871118e275800288b30edc1fa42cf8cce417443f82cf007a064422c8dcf08c638347148e250c5a151c0328443102a20d488b85791c46146c3968e2d1c5e4a547104dcfa0ba21fc167803d032211646e781ad08c638347058e291c3e389431780670a8e110c408881521b620d440091171c45118e82e887f08b2000c8fc846303d2) (ReplayFast.packedGroup 6 0x4b2e30b848d0a853b4e0278ed2a593013490a45438092150a963c06308f63722962d0b11fcd4ade30b92b6a5871864960c30d04654ace03c910ca4b718442104f4f8c7a496a199c63300520cca110c6671e9e3dac962845700c637241108e0300524acc0fb900b010e1df486d90b125863f9a858c61121613d3e5378f4f0c7a4b027a7c6190cc63d3c962cfff14de121c960cff9201618c40318dc90442380c01492b303ee021c3bd84ef0f7e39544188f8d257f27c435582409e9f4afc7f382211c0607dc27c8f4ea57f29bc30c81f720164afc9608fff13d24b0e24184e91ff14b062468662a57f29bc0fb900b0c7a3fe42748fff091a27a295ec4a50cf14ae616f8352a567018c6e4805900aa3e344188e54a56318cc12052ad80c63724945c1a51e2d08867e29111201634cc69882d7052e08847c6863f10624aca110c0631b9229bc16b82931ed600b413981f720160164319808700c6372402c802d0efa1dec88987bf0442090c175928aa55318f4241905488cb18cc02c8333855a021c8bb8240841713a480541f7a016018c6e481f7004e0ccc8018a6f0416380c0248047008a3f9c7b58e8f04aa18447c68fc5106231dc72a8ecb00aa4ab4042877d21b64862105c3332006009c005800d00c637242328f8d04aa3dac7e2804f00963f9c74784651f1a18641058ff90c66018c6e48059034613bc0428e550efa1dec86d87bf0ac6403418780ef045e0a8c166824525170c941b2525b890e0c8a105c76500c6372402c820b01091d9603181a31b91082e3be90db221e3ffc25a820a88cb20c472a84ef24b63fe2199c027001600340318dc904b2096c7c68f6b009e012c7f38e8f06663fe427787651ca90cce30280631b9211dc12d8f6b1f8a09647c68d331a624aa4939864b1caa3b2c1288055032a0a441838085045e1df431190db251640320fbd00b00c637246998d3103ee380c19984651ed629bc801825908d63e347e292bd1ff111960318dc908ae096c12a90031f1a18fc22f8ff900f6443222fc0631b92119422f8fff23b63f9a199c0631b920ccc958900325723dac12a8f8d1f8a31dc9558ecaa5731864119823107763f1414492b91d9606446998d3105f60e6c1fc833b06d54ae60318dc9032a3f141868e8ea563018c6e48d331a62096412d8f8d1f8a3dac95a807b00e64ac295ad2bb04a21784119823105f60a24885839b0672092a199c0631b9200a46998d3106663fe495a8e5500aa02143be87872572400c12c825b1f1a3f147b592bd80f6192c12892bb85220c1c11652b980c6372405092b91ed609547c6807b24b713b492d52b98c7a018c6e480290c3208c413980c3095a4adc7f384b51ffe121c33152b7890610e295ac0631b9200a4954900310623e3412a80591ed602147e286190efa08cc86d830f201a49542b18fe6a55301d40318dc904b23e3415e8f518c96093a199c0631b9234cc69884ef1caa3d44801825904b63e347e28f6b00e60af4125824f06660ce42f0823304620c1c953c28907353d460318dc91a6634c44188f8d04aa3dac7e28619046608c4148828905f60e6c16083f905a907de80580631b9234cc69892a71ed6096c12a90031f1a3f14418863f1caa07dc14b8f5104a107de0318dc9254e3dac12a8f8d04b6400c4188e551f8a31dc765900b1e2e06640f492a9057607dc7e289931392087c4e6836105ad4aa641892a922654ace9548250a5633fe4957c4ef1ca94ab60318dc92557066478b52a99caa3d4603d8f50a54f018c6e48fc5254e3e3412c9003052649fa953cd331a620a7614e82930462474c2f085e305f609448858015049a09c419c839a853b0c1c14e52a5884221f432e52a380d2029c71552a18c4608ca94fc2df07c60d4a94ec5850abd4a6e2f08230a53304e4817528182d2042204cc06b0356026293fc619046149f62d8853524ef163c2e8525ba21e3ffa90cc51d25110a7614e822c9ec718448ae8ad525113b4e31f86191c4b4914127823320e608c2407c62504650bde0f489d480c7203c7c68f4d2016018c72a82f71ea1107e021848f012d0bde4078f8d1e9a402c03680631caa0bdc701803d012e12242768ffe85ef203c7c687e3064a01b417b8e8f00c639540508031083e12242298097013614fc0218041032205d47f38f6b1d961024106805d01f248640b0441f80c639547ff841f101f018c72a8ed32006203c249848b1c493d061498230901f203c1948fc4901f3b4c8018ecb101e0bdc747819701f23d8c0318e550c6e151c43481e91e2d3b4e7a08ed2a48703e4050803104b947e603581ab01250976205825d08c53b4e7e280631caa0bdc74791f91da63daa8fcc05f006e47e48fec7971f8a09cc88882d6a3f318bc3db87bf04820a8c8f8c2d51f8a444620290109c4b38947fc50d9844a3daa80cc04104593d8e22b8f632006119c2398ff91fce01bc02180969ec7115c0318e5500be083c17b8e8f1ec63f9c22d851d1ff201bc31e80970cc6010401e86151ed6380c806853905de02847b68ecb06520c7c5114f6d8072102407c896f24193d8e22b80631caa185c8cf884100de402c7a8c4ef1ff10bde01f82f71d963d1e03581a7012538962758ffe85ef0bdc78b486d80de122c04b480f9ff213560378812884b13ac7fc441f9f1a3d34276900a85ef018c72a81e90336)) (q (ReplayFast.packedGroup 6 0x9541048f6a844301cc16442098002018c6e48259259907de0318dc903ee3e3414e820904aa1aec0258f6a8413018c6e482a91fce00bc14e81f71f1a395402a80011a5e1094043877d21b6444c7e28221032206a478b8ecb0ac607a48068781084246a47b5915d0412400c152c61522c108263bf87b5054a02fc10442219f8a10940318dc91caa01541548fe7005e021c3bd87bf03ee3e341108243064a0da4801860521b244441b350d99f8a10940318dc91caa01541548fe7005e021c3be9113053a0bac18690d886d307dc7c680631b92395402a842505523f9c01780870ef61efc1108243064a3f143be9113053a4a2c7b583690c22176e175822484433f1421280631b92395402a82a91fce00bc043877d22260a740fb8f8d0bb618bc801928b1ed60894175836900c637241548fe7005e109472a8055010e07dc7c6862f200618a43bd87bf064a08fc15182210cc1485612082a30d6d471e2f987028f030aa47f3829d0c2246a47b5442580c6372415484751fcd0aa614e804d0d761092152c607005a18bc02a877d0ef6444c3df8797044a39bc12182db074e0a94154879d0f960a1235dc29d03ee3e340318dc904aa09647b58fc52586400a212c7811c061aec80192cb1ffe4b1c21246bb80c6372423f8425a38e1094801877b0f7e0a740fb8f8d00c6372472a8055000239bc151872f0d763f123c0c29d009a10948018781242a3a923c0c4570f023f1235dd00d249217b435d478183ee3e340318dc91caa015421290030c5e0964805877b0f7e1e0412044259caa4b4c2468424a5a7185c4208000a5a300ac23a9218a59f011c1184425884a3ffa14ec29d1f894b369359002a55f18940278230a5230ff41cd5011890e4aca14ec0631b923a3c0fb8f8d1caa015414e900308fe38c43bd87bf1cde1e06151920120211d963128780853b1d940fb8f8d00c637249568f6b04aa00ac72a8055053a29bc044429d94de1df486d80631b9200ac14e85ff0c2e4a42956d26b00014a4690c8fe6a517012c96152798b9240c2935c61922c11b5e36b82e8884b120c2124e258c4a013c71250ed80ee43b28f8c049086d43a6312804f087919d63fd83f08a870a2433a8270853b45840004221a3720002105c02f011107de00082bf23e103de081851281e717cc2f18702800303cc110900303ee0a747b590110002380c0318dc90052150c3be911321d103ce07b8ecb04163e3403b80631b92015402d8e551ff20af4079420b80c637240fb80590002380c1109003053a3dac01490110a861df43bd91130f7e1e5c139820aa4d300a404351fd857a0b42805c02900aa021a14ed00b053a07dc8e3c0631b924a2c0454543853a018c6e480011c0600a40fb808681ef0a740318dc90002380c01481f700ae150c07b8f6b2017471c8058fe6a38f1df486d829d00c637240008e030052088480186052432158c747900d2353012c18b92a0a01708848018625009e1cbc7e2900d1a670c3c1194781809e10ea07bc0631b92015c14e80011c06402c11090030c5607dc30384b91ffe03dc7fc878110c31dec8af84628f0307dc14e80631b92000470180570052150e9558088897300a431580fb8d8246a404340f78442400c303820d00c6372402b829d0002380c01481f71a5e0674044877d0ef6436c8898797044a09e4175872f201a03ec7f3848101ed03ee204921908424a2425784b90176145c3b080fb05ea1fc43ee40f780c6372414e80011c0600a40fb80890ef61efc07b8781106a113c883853f0bda178438185150af10a760318dc9044211fc80140f78442400c80580631b9201ec03a8f8d051e3952000c2212006018c6e4847f00c6372400080551caa01647c68053252100069568221200603dc7b5800103ee018c6e480890efa444c8fe420b8442400c0318dc91cde0a8c16984051f8903de00081f700c6372407b8e5500aa021c07b829d1ca903de2a18e8f008e0854000820b1ff2104c110900303ee018c6e480a700ea009407b919303ce1d9469980890ef61efc93588610a7e05e40af8eca9a67018c6e4805700b23b2c7c6817921dd150e1058ff90a8634cc72a486180ea018c6e480ef21e20a8c32588609a67011c209821500ea029c01281011a6634c48c980ef07ce471c934454380c6372402a800103ee021c14ec0631b92015402382212006402c3bd87bf053a3e34147c2ad1cdd00061058ff900c637240178fe7005a3dac31285431ffe00041109003201613b472a80a700ea03bc151828f109e1efc73792ce851f018c6e4802b1d1e00bc7f3802d1ed6082c7fc86250a863ffc80584ed1caa029c03a9123020203bc8c983e70442400c36080270c5607dc6998d310cba180c8068531062e1c0411a83c3051e0e6a2a1c4810a85082e1058027008e01147b58e8f03ee018c6e4805b255e47cc93c52af8442400c80881f70f7643a63cb90e91f8921867378f8c8417402c10592ae853b34cc698829d1f89082e8058221200618ac0318dc9014e082c7ff92cd25a200b4017802b1ed63f9c74784d12332218403884631d954b4678b92cd014e018c6e4805b20160884801862b03ee069423180891d961dec03880ef1c564b3e15e8f8ca59b082c7ff80631b92016c0fb88190f0a021c110900300c63724016802f00563dac7f38e8f0c4a134421e85311d49) (q (ReplayFast.packedGroup 6 0x4c829afc3db0eb14d761ee839aa6b70f5c81c42f9874e087c17c53598d4e15f481d47db8c3e08c227ac0e305661f6c27a52ed82164bb29aac75d0e9a43748e3c61b238e1a721bdcae114960dec9a39354a6af1d7486e53478b6e0edc4fe8683268e1d74526535586f62b844e98a4b1caa0edc2db89fd26aa4d5c52683af26464b1439e8a470dd24aac50f53578eba437426b85d6a6ab27f45229355149a1d749735355875e16ac9a9d3230e814d462d587408feb1c4416d87f50ead4d3e19f807722014d3636d820886f70dec4e9534b82b61d6c81281f0a6931c4476647cb8f3a1f2c14053478cf61a0c86e8a4ca68b01dc1255343874e0b6c10f82f10f9e0a1a3c7c61f045d0dee4d0820113750abe11c83d3037e0dec3c787e90fb20aba9a0c5b11ffd4cfe10f828106f20bca99ec3b7080d4cee3749158850b098c1425339878a437299bc68326291d3e2d5874ea66b0f140f047cf8fc21f3a999c68720d54c561e79314a6630fbc3fc902306594cbe437902320754cb612391bca6570f3c3ab532990f64ab2570cae113a54c9e1ed832ca64b0f6c38790a9a1524ab2991c86f20464c861ed903aa63f0b7c18e531d8b22138a98dc61d08754c663f78878a10b0e94842873ea62f1a041f790690e814c563538e4ea6271fdc25e53118e2e0cc48d28756a61f128c25e530d8b6e1dd41fa8045018a048c012530b85b64bf61d592fc8f5f1fa43d753098c4210e2983c64504994c162db83f4a493408c80650b38e221d5c924873095c32b8451c8203157626ec87e87a70b6e291c2b38a490b8a2ade28085d0950f2a1c55b835d15652176859885ca60714340845301a10a4b8a196c70f0ead0abe19681e9055d4bfe07181f0a5fb0bd43f088750e7d4be63b785c30536437297bc5090ab94bb6370831c865f08e41974ae195c2292a869c70f0e222d52570c3b521a64bb46978ae113760f6c1da92f7110221c497e836125f216d486e869725cd4bf633389e925f7195c7df52f9949a418450f52f78eae4bd63888a2ca5db2b842028a4b07b640ec3ae92ed14994bce25184f4a5db220443892ed1376378c1d885af0dce1d0433d8681148e29142d8866925e3488c27152ed910202d414992ed137621c43d08de320c216bc0eb86e1143e4bbe085831ea5db0ec44dd52eb82720c72974c6570e614b9e28085d6a5cb1b9c3748b44a1a7434c4d052e38b4e1d8a970c8710dce1cea96fc3110e01434e1008205137628e4570c7a715c1393e86987588e4f19043934ae1948a0b3452586b70a022ce40788a0f09f6418c7274abb93a608144d04a8795762a1c103820314cd2a1e543820115c14b762e3816c95a30f641ed8ad096731a9c59c52db87b61d5c81281eea5b3191c2264827904e13c296bc4a3258d4b563578758a5a71c3c85452cd821e074a963c759104e13d2962c5a70dce1cfa961c877103e130625184c0a55b1b9c6f152ab827e0fd2943c71120294936853873ea4931dc44415215a14e40ca901c8810a061fb28ecc7ef110d2ce63578b3888b316dc22c51118e2e1d5a86cd02320670f54806c7110ead400e2c785329fff17142e94ff98b62174a7f3c3d50e2242a43b1482b8c7e09323edc7db10553f1632384508fef1fdc43c4f8d8c4608ba7b5c4ab0b413c5e29b85331dd701348a84ecb8c361bfc2f986989d4b012c1164e8f8c3208ba72ac5b72095380e2db81e29b9301e42274d2f87ba0d7c203486180b211a431b808922d6110a416c1a723751f5e4cc80e313251ee630c87b5808208c235dc48b23b1148e3dc808a88bf01140a581c103b61682154c07120650a7638186fd05be4a1a13cc7f1105a148a104c10105d107de303802d0efa1dec88987bf0f2e089473783a704c6018e31780591cde1ed41214001841207dc06f80010d4a018c6e48d2f04423e3402c829d1ed600b415486bb00ea021c3be877b22261efc3eb91af1c06117c801862f0c0e1e5c7378243044a09e413a87b585b60f443da445f800207dc35d87d700ea46bc70182a900c637241108f8d00b2082414e8f6b005a021c3be90db08be121c24192c51ffd1f5e00082c503ed1aee7fc86bb000207dc1108f8d0c6e0aa40318dc9053a3dac01680590412037c3528d2f010e1df43bd91130f7e45741128f4304820e9c16d83d104c61ed63b487d70565146631b802d00b2021c3be877b21b6444c3df915f08424a248ae82251e86090422184a30a0a14641d382db07a2098c3f946bb853a3dac3039003249a0002154c1f70002018c6e4845708be3fe423582a92005117e03a91f68553000431c845e853b00040318dc9053a0aa422b91f71ff211ac80186390c32198a154c2a91d1e46a480686bb0e5e400a35dc04b25863f121b4d22b0ac50aa61548ff90002190c1b48fe70d76400c3c0c6190cc11aee0318dc9000207dc1108f8d00b20824212c02b24f645c49014369853a0aa47fc800123ee013c31284830466400c397900d061e3f12154c00105524b32164c5211dd50aa61548e8f23523a92154c2a9000207dc1108f8d0c6e018c6e48059041200ac044877b0f7e4852154cfc500c63724154830d03463a3a154c19122220db214ec0631b9207dc0388ecb2556018c6e481f700ea3fe4956900308d600041108f8d0c6e01c4765820910c2022a104c1f70002018c6e482211f1a) (ReplayFast.packedGroup 6 0x4f6e9f38bd0a72f4e5c0a780c101be01fc03e846b19ba4f6c92a93cea7b7070c9ed89c6a72f4e64060807b00da349e6798469174922de3df824088d7070c9cb846b08ea2e92235c0c100de116c67940c1a7c634540608cdd08e64e62060d3e31a2a07140e38411018200943bc846b23ee33cc23388b688d72fe410b8ca3072a0e2c235477f8ef22fe2235cd2705960ab445040c188d62f440e381c52246320401993e31a2a010c0268ba51836096c9f484ad0ef22fe4050805518aa067c0e5808301821e243bf53e980862e941ca846b0706071c0e2912305422f449f18d15038211fc4fe53a9936a27dc05f8a2088d74f8c68a93d31a0e070c9f38cdd08d600f45d28477272d11ae9f18d1527a6341c2358cf323ee349c315841327ce337430281c50382071c92f80d327be00941918273194608545fc8c8100be0ab401d82572751409e813915c88d74f8c68a81c308d64e5a9f3c04927cd11ae9e98d0708d611745d28cdd007a4f9e2689196a7c74f4c68393e3174a443c67981c318aa11a40ef53e585960b429f1c59f0b1a4f848cf84e50a014f8601e8096a7bf07140e3821700f600928b9d17322b94ea69d4915ca7bb0b1407853db83d231529e5c2bd27954f6612a8086a75b07140e393aca7af01dc19f824aa7ab0c3429b53d389f24f462ca858d0ba14f3e65182591a294f3630082590cb94f2e0e381c300e603d29e4c5af07621d029e3d02907e14f169ce806f19a54f0e03d8f50897311f4303825b09714f0627684eb19ed4efe2ca859b277b01ec325927321e24eee211855ea773321412d8d18a76f167c2ca858d0b362fc488c84e917dd4ed68199025229125be2338b98823f25bc08f4861833a151c43053b38382070c4498899040622d2669ccd308e64eca669ccd308ce33629d9c45b19dd4e7630e8043091e4e729d8c03f02954ebe0e281c70822010c01249fd948a26ec05f89fc93bf26bc4f580bf13bd4eb610a804100494eae865855e836b05d40da50f7a1ee1a6a9d4d027048108d60258234a2db016c8b68f32a74f077c61f53a580b6110a9d1c317029549c60e281c10b1a166c0a2927102854e8630e939ca73f0d0438f539d899e10e292fc1c5038e497a9cdc7110485148e2918222a733070c9cbc1df18a94e563958c86a727072c6285391a722013c0218b88a7232e540208c70a71f0f341f8483f8b760efc41f4e258c9601ec712538d861e08ba9c5c0bf03a94e2630e861b0a65422684487408ce71cdc33985a0a70f16f405780a70b420e140f153818ede0114795417f82f205fc01253778a1214d211ac31704691bde37886f70bf94ce61f285c9266706040fd51fb8bda178438151eb893e125c31e90f0957717240b781f88fc317240b781fa850f165c2c8855e85070a1c1b9828283bf1f840ef8abaa20b0f143a650638b864ce2795c5c320c5360e8f5831895c3360c7b082591e5508d63118234957f170c55f437b82663d720efc37b03be28e23ffc6690a01077e4e9837b03be4dda3fad3190e81077e0ef856713a60f343fa87570ffe2222543c173036d1ffe9c0839f0ffd1fd654387090e22292451681750ac206dc882835483bf2b844e981bf150e0f349c0839f26fa16dc4fe8a4703c204cc1e281b90366077c526803d00d61fd445b80c726651fd64fe850d02d2059c29a8a490e4228b48fd8f290e1e3cf43fa827700014e16342938389f64c529c0d37d143d4dfe43892ac950f274c1bd8a8726ee4df62db9066957f04c48314a8786f6274c5708a87157e28e41e685b523be27f452483a126612cae3878505094616948ec8756957f28e455f93770cf60f342da83c50ede418c3a8937d02161b845958b1f16921a145a14b2b873e0fbc3fc87fb20461f7c9bf903b16554dfe17c8b090d0a2c3a55fcabf1471418e1e283f4957f13e4101937f073e0f341f787f90ff6408c86387590d4e2afc595876f161e02d4831537fa62a2d2299fc3c5267e1dba9bec669267f135c0a651d781c61abc1594a87950e1f861bd8a388fa31ba41d786830e7a21d443b87e10fa24cfa543ca8714952b061f78ab1a03e1d5a543cae123ae274c1e6820326fe0c941bd937d150e2b04558537d949a475c1f787fb10e227f42db91d70d064df43a0873d026616ac37081df20ee14e42688a44a6ff0dec1b2537d8d060fbc3fd887125ca1cf29bdc5c526f31d7c2e950798b5e3f9a560d07915814cce9998a44a6ef26ec1018a38a6eb1ba43758b6a86f70dec52547dd8fca1f729abc5b526ad4dce2888108a6df0f7c168536b843e195c2028f34a0c7087c143437b95c2274c1bd89fd20c64dac34183af26de0edc0f085b707ea04c497293230e794dbe1bd906326de4daa9b8c03f012d4dbe57089d313fa26ec9b6d32320e94dae526934387721d746975063945a1a9c57089d306f6418c9a15369877243729a1c9fd26be220486387df10e24d0a9a3c65716214d0e507936913760edc2db8e5507ea02d49a3810b0262287c9a189e8a6d30f7c1d69075149a0ee42da875d21ba1d349b2867b0dc2287c99f89e8a6cf22049af506393a62b844fe936720c64d2c524536787b617149b3875d26be29344408683075e21c4727874109f2168c2e853678ba6175c2db85b509f226ec8568a4ca6970f6c38b934aa6cb0ecc1b08406a6c701cc1255361910a))))) (q (q (q (ReplayFast.packedGroup 6 0x71c24a9123174907360608a99035616542cd855d01fa07140e381c3039a077c669939d2246001c25784610fe503f606081ab0386023c034806d00de03f454c8add03bd2a6654c877f187d2b7606081ab011e01a4036806f01fa002c0d6858d0b364f146698ba52636027429b41cd8386310464f8c9708ce077a07ec5950b3615741ca838b0722184c0ae90cb05960d6407e81cd17ca325c2778ca4839b07345f78cfd19ee0ab41958549166d07362ca859f0b1a166c0e181cd1a76316488c832b0a9a07a456e41cd89de300c2a3832b0d5e2cda07ecbe117f230b2060c0c1038a070c3bf81cd184e01ac0c28343191203f43968c7c839b0734060806900da01bc0358be1185230b412b8c2f02ba2fe62778c34839b03042ca859b01fa07345fc8c050686156c04d85950b1a306e24485d0980b16542cd8c2f04ae4eec6144bf9838a16542cd81c3030a30bc12b8c2908461f8c2b241cd838a070c0c38c2f04ae30a47a68c3521de30b40e6824b057a2fe20e6cf4d186a30b460281cd17f130166168c35038e070c12480eb17f313bc5f040fd838a0e2c1c881c30c2648e407e81870cc22fe431f835897f30dac2028c3a8eff010413a40fd8cce16542cd848b0ab503063bf80270086010401e803f01fa178c2f58bf904e61a3c3468c1b177630fc62386110182313c25a8c05044e1eec88a925b2282115c3318c50980b301417582ef1d96317260dc1c10b2a16340e185d3033610145f840c1813612240604bf98b2a163428cc7db05ad03f63bf85950b1a03f43ed809b007a00fc02080430b3e0e0c1c890eb0a312fc68ad899081fb03f42c685950fb710142e940fd81fa0b52060c5950b36053c2ae858d0a6a312c62380c1180903f63bf803f0082010c0a7838b07220dac12483590c8e18ec07e45198fb6186c8be40fd8a3203f23edc38307221a648be801100261bdc1b6477f8126026c2ca88430efe01bc0368275029e0e541c5859b03862e940ae8491059649c42ae80fd17f22fc43ed8d0a97f30e541c5806d059601bc5fc84eb276d2fe60e18bef19ee1f6e15687da974b2e943f98bd109d612bc64b4bd197ea095c5f24ba58b2a167c2c6859b000631d42758be29533310412b8c508fe7326c12b8d028fb71f5c4e5815314291dfe9ce809b0126124c244806d24e203f413a85198b36163429a8595029e157416e846b018212be677825718e511ae638825719b10b7660b8257180d09d614a87da81fb166c2c685350b2a053c2ae8c9719263024060c5470a3a065c54c405381824f4c6838053174a122467984931a2a18b422b81c5038603f4401915f08c61cb46198d3100d633141a181ab030903f60608053174a11ac66e8d331902184401d8457038a070494492190a2a306c01f93e30289014e0298cf300b611ac66e8d33190200ec06084570b2a166c07e8c330aba067404280c100fe014c235849b19e6337422b877d0ef6436c8af92311e6634ac5518d3081fb030403f805308d6126c6798cdd1a663204308803b08ae06ec07e851922da328c1a68d3081fb34cc6408255194631dc66240bba2e249ea029c46b19ba34cc640803b0182115c9e98d07090e345412d8053017602240d28c548177014c3bf8c1b1a6632049e98d070182121c68a825b08d63374308803b041a102422b83990b3e07140dd81c10b2a166c0e1877d21b6444c9448421044a1e5c28a85a50a2e0bac1d3814b08be002c5e88275095e02fc05d876705ba1de45fc89ad0fe603f42c147f383d61fca3bfcd3319024f4c68380c1090e345412d846b19ba115c212805380a601543bf4d3388d63374060845727a6341c699800b004e01040258ba51836490c67984871a2a068c400880d0f0a38c40428ca300aa3d4415e8bf8a48734cc0208ba500b6012c60d80270182115c0d180851a660304020843f08d6126c30c8ba524861dea699cd331a2a4a5430c8233061e331294ad3d31a0e03046998d1509262e942438cf308d6337430c84571a5648c44019243a2be3ccc91c8d309a674a546998ba5013a3312699c46b19ba181432782150182115c0e281c1038e00bc6998cf308264f7c01293cf00a601e42128c3318360674044877d21b64a249188515274634aa699c46b00fe193c060843f0935349e3118d32916f200c15188b688d74f4c68393db27a6341c060848119e6123c5d2805b091a34543168457038a16542c6859b038e11ac6409123009e18946938c1b272e4f3c0398077198a2fe4619855d1a66151c9218d2b0a6e147c4c05397a7a6341c060848f174a349c60d81a308d63204312804f038e07148918029090233cc02d848d1a2a18b422b81c301121dec3df915f274a118c397853f186634ac03b8ca31e860c9469981b90311349e2358c81009e4f4c68380c1091a34540e281c10e5e34ac29893a288d74f4c68380c1091e2e94014846b183601349e98d070182123c5d28029091a345469392958e5e34aa693c46b183607140e0853102960c44662446ba7a6341c060848f174a123468a825b0c0e1204679805b0c5a115c0dd927b0ef61cbc396915f1a56331469893a508c614fc176929519450306060939908d62fe403a80691a4d11ae9cc80c108d630cc03580791a4d11ae9cb8ba508d633749e98d070382070c9f3809b17a231540f489ad0396306c9f1c1ad1989) (ReplayFast.packedGroup 6 0x2f7e1d2906a97b71cb47e64829838220a20fec1c303f92f461db81e08daf0c1436b493f8c4224fa5e0c3b926ad2ef62e19104976b12446e7445380f6114a5d8c04f1e512ea61ed87ab20462ea25d6c3e10fc12ea65c281ed0e12053c2af4b998b5a4e2a5c8c5c70ba52e361fa81e3014e43ea5c4c13d03c92e161ed875697030ec42d787a110e2074c9768de296ff169c08883b103a52dee1e7870f15620dba59bc3c12619047e0508031023d2bbe0a981ec8b07128c2d2858295bb40c40ef4a99874a4b1226cc5af03a9053634b814c8993132426c85a090e700bc302862d10e602243be877b21b6457c9448567274921ce316802f0c0a15d42b7887325111b5e08086d693030164737496f89124f8249fc04d1bc124962488f549213186c91b48a58016441a3f9cd8104811f2e623845b18951e0e308803b0f051e4601d861122b91e3600d918a8f07108456a915c8ef312349d047618ec2266c08889b48ec304640898990853f221c81942118c0a10820ddc481099e202a075c047053d009e02980c1004e03ac16e81bb114a08443f984238e86084e202875e8423494c07582dd0376084412a8ca90e5632b2108d395191107ae61f8255188106ee92981bb0d4a0b7414a827500160e541c5877927c906ee0ae82dd01d6184c5c48d3b052a33249c6872b1a6d03ae3099225018203ac5c28b8d0c2616541c583910b3648e42af835917620cac2a48b5902ba1a9c5d440eb818203ac0dd88a5009609d20ddc613038a16542cd81c3247206a40dd92710016061c90b855a8377030430981ba81d7030430980eb037748e45d8918f01824aa4333815d173212345d484e917390486027827481d716342cd853501d6030430986610bda1bf43a18bb481d703043099239231e2ec2013c05301822e44075861f04ea0a540258047271a009c027822f05d606ec0908ba10e5e2eb2090c1eb182e2f3468e8cd90346147430792d1101243949c9812083d7096423f8bbd181232a464992310346147440490e50242072c62041bb80a603ac30f8295045e0bac5c8938d04ea013c02585390016011c10e80c10b2a166c3c193cb0846157c3b0821103762fd45ef8c0117d611fc0f59230842330bc3968c38837706ec2a48d2119ce308c30292d103d7439c90641bb837607040e1878d0422084c49f8909124a0eb40f587ca8f1b1e44611878d17b51e463c8872d182d1e463c6872d17991e3602a80a11eda33643978ce28ec316542cd855f004e4e445c08b7b170a2dfc5d88409241a147407c80a100ba15243c889810ec103ae5c880c1095e03ac5d08add1722030425780eb17424f2c5bf8783170a01ec5cc896f0c5a2e1c3c682a315312b76211872d176103ae5c880c1095e1e0c56e80eb178201ec6778073166e13bc57793b897832e4406084af0f062b740758c7d005a067402b85950b36108c690855f17821dec042845708d2114c6774bc1a2be3ccc8778cee974b0a6c26b80d88f0707142ca859b038601dc1a6833f24e6156c0c740eb84b603042578b910f06002c82c93b901d64efc63940eb89de03ac5f1478380ae096c06084af17222e945e08c07034600ac208847f0b3e16542c6859b27be31d4316878308c52f0630e8411009a4f7c5e0931b087a133c24e4bc18a621cbc6434ba584b611fc25785950b364ef40e1849b274d2e460608ba510d321a45c84ba58182198c13a82950096009c02791fd17222fa4660805508fe303465a81a324962002331c663172122964528b909713329412a8c848fe7322c12a8cb0895f1fcc2578ba0966f2fd412d8be295df191415f91c895bb30bc12d8c26953303045cc84ef175219148e448a5991e095463648699982096c63647f38fe6327c12a8c7c8fe7096412d8c688cc7330412c8c8e895f2e3412b8b88839b2fd40f48c2e81fb05d40d940eb838e070c15e80ea818303f406081cd038612bc3f9866303bd1fce660806d042e4ebc2398cb48cc716542c68c1b1e9a332465c87f3057a198a3f9c06d1e9a33240e381c301d6198e2778be8895f3d34309863f1062198c5f4849309164f0465e41cd8182071c0e181cd205a2fa20e6c0c10efe07346608c8f01fa0e540e281c10716071c06f87f300d612bc14d8bc110d20b2c66482ad114a26cc45081cb004a00fc60648698c2616542c6884109261742257c395071612bc16847f381fa030461581e907220e2c1a780df01821dfc0e68cc1191e0e541c581c3139e08e44e584af82ba0b2a14fc61f053e08c20e6cc6d04ae323a07ecc43018316542cd81c3018206ac07e81cd042e108c9d7855f05ba12bc2298cd303be455a257c217084607140e3809124be0094922835f2766455a16ec63f2481073606081ab0b2a166c0e682dd0c26122c9d586ba85bb03f40e68413275a03040d68395071616342cd81c3153212bc29a82dd27a212243bc81df23ee11cc1658d19193e305c5fa82ad0a3a284a257c0fd008611ae242809685bb11ac64941cd81fa1de407e80c1039a184c333809124be19820e6c0fd018206ac0d681911532073422b80910fe64e7413a859f0b2a16342cd82dd184e2f8c63e8c75180e31a407c81e90a8e18bc43442dd8b36163429a85950aba2f4416e8c9f1852325c604862d01f207a42a3886885bb070c25782dd04ae11ac617851d03d2151c57747f3838a)) (q (ReplayFast.packedGroup 6 0x101a3a5cf8d0f1e1d2a39ec6830e7950d61cf82f497bf1a0c5ef543385360b4aa18c39f07e550be1d28740a85b01248d5542b8bba1b4c9fb51658c8e4592a14c7011e411da613183a70ed1509e2d587628e7b1ba439e50b185b642c29a7c3db269e0cb2a12cf2b27020522a11c871186505361e1814ca8430f0c1cd42b187520ac28a6c85f2299507e30f8698a7e30ea49f893faa83b007400b80ee8f471e8c60346dd8dba1444174541ba10e4c32649c3db19250bce16d82f2a833122404a54178fc21c82a0ac01d001e035297ec6ed0b4e044c97e5413873e4c32a08c3a307e5435686a87f8a81f0eac619540da7f642f4971540ba52e301a11bc37905b208da9f8c11927e150260aa9310a80f0b941a954058c5e090a9f7c5af27dd4ffe9ff87f8a80719ec9b452bd8c7a17f284bc3e525790ac684b8674846f0d4411b82b0a6230f5498850f78c3643daa00c6190465058e15a8162a7ff1eac0f752d3a5a641829fec6150cc217b437f53efa7de41829fdc3a90b5204640e953f985b6220444187df0fd20bd40cb833098770f4c61d53f78bc21bfa9fac10505d1203e027880ea7e7185437f53f18f460bd29f7c87907ee301a9f6c00f002e024a9f5c5af25f94fa602392a0a7cf12242ae4edd9dba3b929f2c047008a0c626eec0d91bb94f8e1df9295080d4f7e99487f8a7b7063c0d853d3879e40ea140c3a105014f460058144a70f0efc9c38750a79f0c74025831aa79b005400580d6a7970f6c0f653c5877e1be42dd8750a783195c61341ef87b607ba9dfc711217143d6219814121e943561e790d4a7774e5c0208318a773115c5f753b78bda19829d7c44509390fb61e483eca75709dc39e52ef8dc24bba9d3c3a521294e8e21390f4a743186c34d539990be1b1a967c3bd18aa04fc967539786324e2c118539580d2464a919c61f0d351d6e38b875aa2431cdc919417d8bd61a6a0bbc17d02ee009264dc735193535b62dc91209ad735d46b682571ad54e4e00580eea72300340495295a52a2ef29c6d26d007a005406951178dc6211a65ac6d315221bf2614c5110b4120a61d083f28d472f8c1de81c10b82445c41486a3196a30a2967d38b259e0c629c5c3190c460c72620c2df18814e1e18d861f19a54d5e1d792c4a6a31a1c78c534f910e1ec45775329a0462e1298ed02318194c361e783f2830b01c40c252f9a0464b561ec92d4a5db41a46f152db89662fba159c3d90d520aca966c5b909bd455e0889156a57b17240c081fea557191c38f52a98b0a14d2953c5990b1614d294ac3111e5549ee1dd8f2b0622496a921c5a9248549c62e18f2b06221d4292dc5c30ede0a6c3a852478b520e8c921c11103a53b7612b8edca46f05c4996523187a2411a90cc63b248d41b61d8906c9c1b0f6c706935ea42f1a9c78e520f85be0d3a8fec1fb00e240c28e4c09324da00fc0ee518f90de408c5fa518b8dfa0c6a8bec06b0309365e38892da9b1336246cb516d90b21a2261ac5bd1869456e31d871ea2af0ec483687a92651453632a86caa283479c0358092a223144c2d0510587b62fd40ad8e0ca1df0f6419650e785c20e6a86cc06b0315433e0368e14a16701b4922429f8f620a7a858c151066131562de8c54a107053c1ac506b87e61fe481192d49b13362412b8dc69973042c65c503985c20c6a816c379056540361b78fcd8ff2408c1e7900c9edb05bc0d94f6386ba03f27aac61f06413d461c482a09e830f3c1f890d90ff13ca62c3855c9d97012429a4e6f84d60e6a718c173088e1582706d02503d937862c3859709c9373e25d8f969b03161498e44558e6e09a41cd416b82d61152652c3a5194a0fca69dc069012d33060688cc09a6f19ec39e4d33837234c68a681b29a570714170906e99cf16bc1d88d2b03a503a60748ce69a5742f46f14d2180ee093a68ec6fd063904ee8678688825304a409d802498e716e46394d15879a4f1c5774d0ba05207ba683c02101d933f629091ee99ef05fc0fd4cf3871e0e0418d4ce781ce0092671c1fb2106062a66ec2e30dbd334e18d831d009608c2662c2e1004930e62dc8427187214ca660c5c103c932e6370832098db04e46364cb582520092658c26b0595328e1fa8ca303c532b684d8e0d073532a6023927e994b1fec4388a989947011406b4c9f83c60fd402291aa99370b8c1cd4c978736426c13485fc99274f1c8a44c8f83f640c403880ee99170eec17d92a69913012421e4c87803a062a642c6d90bf932063408f18814b127c052849498fb01b41254c7586f20ac2639c42709bd31c6056827098db109c29c4c6985f60e6a62ac13f03c92e362de8b8c989f142c2994c4b84d24af2620c3e5073530fe0238f4097c70ef45f14c3b82b607b261cc59709bd30d61dd813f01a20792619c68126a130be09c8538985b0a8413282d4985704c41de81e498530ef41fa4c2787aa42ca439c45d10e5308e31793cc983707049c3442588e610923c5c46f0f150cce02f83328d4700343514c0d87b240e2604c3c325f1301e1d492cc980b11fc718428f80b20a3a019c0332161300e01d8f62980300e490c4335820a0cd25fcc049241d2e661d68b9897eb0f5488844d9876213624b7c06f12dd2fbe01d925a97d7188c9c64be988ea48c2164c03905912f960d4934e905b01ac4164be38b7a4aaa5f0c3e12239) (q (ReplayFast.packedGroup 6 0x1ccc34c400594de00120ffc59d0b16138407584de800b0bdc0ff8005174611a467842f7800a07fc23f8467173507fe00280410e52500440781ff29b633c20ffc0050e52203c02094010466187c116838d0d1201a42c9806b03fe16742c5829309ca20ec22e8d1717ee30c45e784bb05ee314a41dd4db19b51ca622b809b000a1ca441d8a6f19e11ca623387289077001422b858b0b32536ca6e8765013a4f52394c5930b161ccc5378cc306c24de2344c04108ae025a002c4570d123dd4002468988fe4af4a808cdb0b26104c10a858b0e6e16741cc862522ca348c40786890e56347a344c30f1985194e3948cb7289a33920ddc66b0d7a1a22002d2bd1746194c95e8ba329f606eca808b9729ae164c20982150b161cdc2ce83990c4a45945d99489171e115c31492bd1746538c42b87bf0cb600149cd41bb842a54045cb862529122e3c10794d70c862eac2c984130b161cdc2ce839922ca2ecc3148457009e4af45d18479173e06eca718ba710b219ac41d86cf175e349c5c954e3a9ae190c5d5880b095a4abc13992bd174606ec5d394e324cd540623992bd08ea2e8c22b8f74a57b085430c92bca9ff1ac469454fd8e5e333267eccc3196e333460786c319f9522639b873508265222955c735255553ee23c8b9ea9f31cbc672523b8c0a11dc91d54f78e5e33eaa26c7350e665132a7ac07501dd48763bd915f243a18daa79c7350e6633fc3948cfb289b0c3ca2654f18e6a1c7438f853f064a4732a77c70f1a8d47368e68636a57b1cdc39a8413257953b625694eb808e0a4c8d554e988264592915d22b2475539e39a87330df953962748d38810712ec21040298052020a919c7370e6648ca8c3c737230d538e39b87330d7a2e9c919c2952465082e23b820aa9c3436c5f4515b8e6a456aa6fc55d0e4153762338cbaa9b7119c2398cd4a9b3178438e54d78e6e1cd410a84110c4a17f2a6ac6090a3612cc20e54d38e5a333a301c6050c063392a68c76509fe43a2a53c3b9294d52a62d894a8a99f188481754cda99a29843438a52a99b1a143418a5483bb0edc0ee54cb86020822a64c619052a08baa63c30d23a51fce31787f29d9f35ac12d82591d9d53160fd81dea987171c1f081faa9830db41a954bf805e182c94453e9861e4fa23e4c06b007e1f22a5ec4a509c552ee19287bf1e854f6601693d8a9730a4c9574ca9852632a28c1c53f0c6f18dc8c154b783363582a5ac03b044d52ce1e78ab128f152c62d8853296e7165c2c4853296632cc43438b729eef171497b4f37952a29dc05f8a649b43368479b82551eed52be2dc8532a95b00fc5b053d1802e4f42a55c3b3290a101aa54c5330b1e174a67bc3e119ed529e3ae874ca05f16c4817522da7121a6439b922ca94b0b6ca0453ffa7fe0dba975c2df06ba4baaa51c3cf2145528631e844ca93f26e4a4ec70f073e526e86a930ca9330e7c3e654978752074a899c0732265496e1e1925a90e7016c439548f840a523a0f8c3d303e152562d88b9085db00dc176406384b2018a0fbc25903ed4d562da93549c5f01c471747f5874a1fd212ec06504b907561d181d4a9270c6c96483189dbb0ebc39f40db802a002c06d41d5a52e0752489c1251db9241e48386e712255246310843ca17b42f43a7548f879a2bba8ddc077237552363a789fa87d30fa41cd548b927e33caa44c64b0bf9322626e8c88869b0d342ad4f8384b609547c1426f84de19e2a43c3bf0ea152161c3837d0635520e00e800f01ad040e0818144a903170c3a8547f815a0e6aa3ec00f05c204b49cb4c55877a31528cac50d23293b56286818e85c70b8c76a4c4183863102a3dc12907e951e61d2930c9dbb144476e520982ea483a350c61b24121a82a3bccd30bda1bf2a3ac6150c320c6aa39c14f0ab951c6874831aa8df0efc37b8750a8db0b841c982e322214a0629a85370df610e28cac2e123293b7617092809dab1bcc76a4ed19dba3b4264bc3bb192d51ae37985369b9f373c7d75469927e0c6aa33c61d0869322630e8c889b070eec6c14f7580de010404b4d0b879a342a79ac0411a7531a61838c689e4b06c418681b69b173cd4792825704b6362a792cd7d04b23c9279acf351eea09546cf54658c421bf261dcc3b145550b6a168534998b426c662839aa8c717b42f086fca317085410d85fb0bd2462aa30c31d0da634769c58d1ca8bf0e841d28a06990f00546435331802e002c0a541f182b607c2843cb99210e20a23e6c3cf26610a1614287cd1819324e1028c92a8bb1f7417a4f9184723e426f5cdeb039639e29ccd3991109516e3758c26a8071634a018026a8b316ec8a2874ca373458431c91b8a7e31bac9f85457981a429c61953eb8dd24faaa2ac5091751514e8538740a8a3474c75281dca89f0784381544d8c461bfaa25c5bd03c55126065812f03b931f61a18366868f0d1c63e539180d24e440765393801a4e4aa23c1ab03f55116006800b01d946960208092990b41fc64285a098fb04143adc6db05d10cbe1ea87170eb646941974c75847231d419741af849631f403b81aea88741345fa54418d4e4b5aa1fd21525c550f60ad9310a87705cc03481b68f5f0b6c1ec871702b60cbc3d781f099ef172467b4cc187823302a1cc39f21292e262de83c101962e22a1bc2571b794dbe2e492049db7087c76d4f8da6de) (ReplayFast.packedGroup 6 0x91411081ff09c2346c30c88571a5212cc3058005187e2f5c01a80831006201c406915f0f121e143018bab00b60214665928b183e067c62d46038c3230fc5eb859d0b26162c2cc87b904e6180c88c86538142030a301c619000a20c46538067243e48e469e44e1844213a412281ff10ae34a425986c314a5088612281ff0e6e1ccc1108cdb0c32194c1108cdb048a335c39b84e10d7e463467044e1848a335c301822119b618641228cd703fe1cdc39a82150c7217f42708bc7096e25f2270c2211952336a24cc04100d2125404b4221848a335c0988593071a13a42758ce117da088464a8259196e2e5c0208843288e4f72098c4e10cfa2f1c0758cdf09323044025824503fe0a4c0988bb28cfb138433e8cdb09323044025824519ae07fc13a8cdf096e2c2a33ec4e1048a07fc39b87330c3219f4329c69919bd126612284e103fe1cdc3998499283e337a24cc24509c2335c0ff80050e6612645888b090d0e12dc57b8293178d1266270867d19b618b4002824519ae10fc24c86530bc2188c3858ce90e2a53c464a4715821647fc67e470b89c219f441d46538cfa138466d870b0ca633a2385c4e1048a335c39b8735042a1c2c2fe86410c051c2e12284e119ae07fc49984b7187e2f1a33ec4e1048a07fc39b87350e66085430c867d19d218ec2fe893912661a0449b467d800a138430c92250e221c3c8e68c948c0713a467044e1848a07fc20580050e6e1cd4399821509c200e4301860b0e2a186443e84b3163224cc49884210bfa200c31486390c762c5c35f867d1a7a1c2c423487d8e2a186430184e1021609140ff887d254e539a43ec10b0b161ccc2cc853b1a1e14844c48b1d0d022c6a38ac60309c200e4085824503fe00142c587330b321c54311853b15fa18b443e8d0f0a422c74589868123dd21f67a2887d16ed2bf66828d1f0966148458947158c06182c2708039048a07fc20580050e6e1cd4399821515fa34142598b19126624c42108b170cfa17f440186bf0c521efc68d884722f219046508d230e2a3d0a57ec603048a07fc57e84b316171b0c58b4afd8c5a180c30584e1007209140ff840b000a1cdc39a8733042a30fc57e8bcb0d7a12ec0418d0d163224cc49888030cfa17f442386410e16344257ec60b0c5a197442890db1e8a020c5e54603848a07fc39b87330c06507c684460389be138408592a7048a10fc00286030c9e125428e8b0a8c07138408592a7048a07fc21f80050c062c542908b0b092a215c57e4603896a2c4c2908d2d29ca057468f44e18b16166427091a90a66180a5bbc62d0d8647b258acd2d01d62f62301c4e1235209140ff843f000a1ccc3018d0f16ee2f0c5e58b1509322ee258ad1a91a1e1ccc5e78b151a112f3e30c82f6978709140758bb31a112ee658586e716212ece12281ff087e00143998c3f0526186424c8b1116121a1c57b4b778c061384025824503fe2ddc5e58293026308b48ea813101b12dde301824503fe138442b8d092352343c3998b158976262658c86e71625020e01a808290af1cdc399941e8c07138430184b3096a262442b4afd8c3230fc5e949898096186461f827517a5215e25a84b310ae2f0c0758cc690af46a4122843f000a1ccc304830d0c3e34b442b89888c0709140ff86031625215e42b84988c0709140ff8933000a2c2421f87370e6a164c2cc8215092a18642fe863b0ab6159c58a44e1848a07fc60a8603254e13845898733163251348b44603896612d460e80eb1771138612281ff182a138439a87330dfa091460a843f000a1cdc39a83850e660e4c10a8c21063a26241198013008217f424c84e90c72307a270c3850b161ccc1c985990c3e188c9c58c1d184214ec2598b1316321bb457e424589be180ca7c85990b1614cc301824509c210fc002887316ee2ecc585849b0082215c397862d18422004401915f08c647e461b4bb38a3614745d7885718412ddea7e8603848a138421f80050b16166466d84df0a66347c28d8b0b16ee126a122c4e11766336c21f8603093600142c587330b32137c2998d1f26ea146c3958b451986348c18682449767180c21f87350b261664397872d09be2ebc6a0825910d632aa301c4df09c2162c2cc85330c06336c68f8b779986146c307843f000a164c399859910ae3064600880921ca2ecc2ae8c310a8e48343748b76976701048fc46038b32162c2998041000a18b4301872f19ca2ecc2318c3723f253f25d9c0051022436c6008c2110ae333257dd4c518cd263639a8649273d091666d8c190592200c3df915f131a18a432486411942346c03386370a7e0914390498d8e6a1c7438f853f068218dc6504245864a1abc122498996222c2c3768afa90af010418681ad27da052226fc62309bd20ee3298cda8c13012c96045638d4e2632270c4e10c32102c2c587330b3248cc8b08661244a18a431d856309be14cc42b866b107618244c48ce91a8232bc28d8be9041e2de488b88028c13182c3048ce4931319ac2c9843f0b3218ec2ad8629081615147998989102e1c2c2ef48579a5a1cac000483b8c32138491991610cc218ec3538563800a33846948d3d005e182c799881121b6158c6008d392352307a394c8dd0d02230a270c4e10d13124c33344e18c3213845d786610c761cac5d944e18c32137e39a873323524a9c37e42f78e6e)))) (q (q (ReplayFast.packedGroup 6 0x235a00dc4050bad004e32984130026104445d849b003647e40d688fd1076233c2b388c88037104c00d80130822024c24d490789fe22ea480c2db287923f62098417112717142ae456387c249e2269c5f50bce134c2b1487d9126080c44c48578b8e21262db85d29077104420b92608f130f9c3f046538026006c22b80970822104c32987890fd711a423f84751fa11f2e22d84671b59194e2f385ef08ae104c3e5845b0ca51f2e2f385ef08ae10442098da908ce197c6d6467d88e636da329c4730cbe36da2b1c5b50d3109163738f14804319f439c85f50bce008412285b30b6e1a64480890f0d0213ec78342458042158c2fa85ef23361ac432982448dcb13a478d42458bea17bc35884131dfe13b41228e168ca713ac27482451c31158e2fa85ef08263bec2e886b10b8a3c243728f0b0a8a158a122c01b1a0d03b62748f008043091445d87390cfa091432985f50bde13fc076890112fa16dc01086b10d4e316a076c7390cfa091432984ff0bea179c34c87cb0d02235a010c5f50bde1ac4209801b082a105c01087f30b423c0c78e85c709de03b470e47cb9e32315c3f946538bea179c00984110042070462388fd0ca613fc06a89010d322eec25d80528ca707042ca85e70bf21c1c48386fd18b9091620984110ca61fac3e582448fd7104c626845d0f12314a122c7eb0fe6104c3c482448fe7105420b85cb0b9a16823f5c6530826116c78146538ca6104c20884611de119f633e841308221e243f58ef108ce3bd23f5c67d08b619f43c4841308e63bf23c4c4570bde179c32f4715a17a2e62386c35d24111b8e2d79313279119fe42f86c48cfb19f433f88c88cfb19f4371470b87ce07ea371c6e30ca71c2c32984110b9617346248c4720fd1c2e2088ef28dcb17bc2fc871c8dc722ec27c841108261254367c5ef0bce198233fc411082e16c433f85350dc2042c673467f8822105ca58467d8a361474673465388223be219cc33918f5180e2f085eb0d39180603687ea810f015423e80868bbf016c01691728a77181c32e45218a124aa497b44e18df24baa26fd2dd282d020e30580828933126474a85491e0112662a385451d390bde29a93090a6d09161228f0508ce3bea122c47908c23bf20ddc03b251104c62da94a6800b06ec002813129ae203c65f830f1a1e1cbc3958d110c763412109c547187900160028131101e09148d4830f05ee202c240848d091e535c6078cc3172632eca6986491922301412c821285ef164c2c5828f8cd2174a122c131048a1894304858b0b3214dca6842458262091424694fd198509160988005101619a46684221890a4172109c77b29764872098c131037713e42c9858b0ba104ee15e93c2826304ec0dd8131000a084c66a8cf10812182c30c8221251651346098cfb0592200c33086290c7218ec31f8cf919fe326433586cf041e211a110c1311975084e09d92bd19864af409d8d25033f1ccc109413b827604c465d8131289a53da09dc13b033e51348c3872f1a7107fe12c80590fe5067e09d9187199504ee09d81ff0442067c0dd8b93048a436c1478cb7199a20048d48c0e851f04ec0dd822103fe067c5c9824521b62fa465b42458d7a001410a885118463244a44862329f907fe110819f03761af43008005048a214442790db0f7e51340ff828f172e2ebc04182c916fa12645c1428fa89a436c0dd8601000a0bdc1478c951956020c1648bbf1816126614994c685ef06ec35290db093218ac3358601000a137c107825900b2090c19282f689bf32545f3808300ea46bc5df44998c0200141cb838d05460b2c4c08c95010600bc5df94ed04210bde86d81bb0c020014396944d255633a46a08409297e1b944244245a89a06ec002872d0e5e2ebc6a08c23131a32aa110c19f03761af43008131000a33545cd8cbb0442436c4288c2319322634a794221800a020c5e4829327d2474c67d830d0592304a0cfc131033e32ec098809d29ed07fe2c98599277906ee09881bb246633d20ddd2bd037648cc68b41bba4661cbc26f8d2c833f12247ba413b826233b495e8d050276513465f413b8e5e343a098c24503fe067c42b813b02622f2c023823129d62fcc27790bf1a1904c612281ff026208840cf82f71a0a06ec42b813b1a1218b4205800509323a941868cbe8933181404191150976343c2c587330b32305429d8521165e25d45ba867f0dc6177a09dc273044209140cf82f71a0a18140028d090932343433586bd05262f2c25d813b010512660cf824509320a4c5e54499833e0914684827304420bdc6828605026210fc0028737006a12ec041880723121e2464e8259173e12643298bf28377181400287370c46215c61f8d09179612ec041880710b2180c13981bb1a1a462464e825909c1180e5f58cbe89c32e7c04e8cbe85ef09140ff861905ee18640cf8221048a001439b8735042a34242708d0d0c6219ac30185fd0c7618fc6888c9d0cfa32a45e5467d841e182c20580831006457c423870d0c6d180e0cf82451a121384686866b0442182c30c8005002649fc1398c3f179612ec04188070d4e45b2270c7372319067e39b819f231a088427084b3096a09140ff885717a653ac2758bfa89c3067c270918109d62fda270c24503fe10fc00284e1092a2d8a270c24503fe215c39986c31a6a084c663419f89d2) (ReplayFast.packedGroup 6 0x2c96009947a9643004c64b4b1b802651ba58cc01319892c5e00994588253004c0944177802605da0b5c01302d51a8e00986a281d3004c0744b15802632b2589c01317192c360098b369617004c9d6417f802605fa584c01321f11bde00986f695fb004c87d4afb8026464257bc013228917f600985fc804b004c012498d88e24b6a4c4c29b235521ae88385eb095507de02c81f70a991e362c887651016130c383411d80de047205dc0bb25a11bb602184368c6338541a9824a833f00b402b808880cf019c318819f0dda1cd42c9859910d6534a376d20700cf18c40cf878d00ce11fc5c940678c62067c3768b0f0e662c4403387370b26162c2e8866916121a0466386990c3653f2376c0050dda31ba4becfc50ab924be2c985992556537a3c6c631033e00141c2858b0e660e4c2cc878d125e1f2418c94d312cf1c048e28534925f0e4c0028735070a1ccc4978319238600141c983850632162c39985990a6a1c02497c593071a4b2465b8473298a31123c6c19f29fa18c2376c25719211aee35d86ed16421a0459246ed8d0e1a0c5a646bb969e2c9c3428b528c63199c0cf8cc2806700cc8b892688a9b01649ec4343938608044d4419f833e019a111c257005a26043cb82a32251084e002825904b631aa033c005191a1aec68082131a4a088c4be8c25068633ac308845b1802200c8af854d1966019c31b921f0a7e18c46a3454d99a21aec68082131a4a088c4be8c25000a32341a18ceb0c22116c600880322be1e345db851d0b32162c29a8c770dda47fc61e854d16cd1e360028c8d04aa3ccc659898d1a8d0d0e00986bb1a02084c692822319a2185c8658d470c6a25f46128005191a1cdc39a85930b32156c2a283430f1a259c40a85fd23c618fc659825500ce2edc0218099187a0cac90943438426349435d8d0108d211845db86891a25088e1098d250d7633442c985990446456c8ce863084471aec2c985990ab6351c49783430d7634041118c3d1a8e0e341c98af719660d641958b0484470d0c1098d250d7634046688c7719661c447a187c1222611a41118bb6925f084c692853f29de18c639a85838c761c721a1c2131a4a0d0c3188d3f0c7214fc39a85828c631a9c58743438426349435d8d0119a22c341a18d3f0c621e3440c87c50dda32cc03392be8ddb164c2cc86ec8f1b18dc2218cb300ca31dc61e434380262c341098d250d7634046688005191a1cdc39a85930e66166431c892f162241542fe8d430bfe185c6758343102218dc65986ed98ee26342b243438076436c88981bb0dda0892109cb0b19a20014646821304ae096c65991ff176d084e35d8d0108ce33444c68cb329e217843c68721064a0d0c10991cc8f1b1aec68089891a7e119c0028c8d0c5a33442c985990a7e157431b83290f1a00b45db49898d76340439a85930b322624659886b161526265858005191a095c23389888f1b001464687370e66204440b911310a61e5c29d82730d7a1a6c69a46bb95f6351c2c9838d072616643c68ceb15fa30f42af854908a632cc1ac832b16aa11cc23a8d250d762eda57ecafb1a8e1cb49598d248f1b2bec3c6863d15f92c2e3968d4695fb2bf46a3478d95f6351c3c68afd8e5a34923c6c7370e6a185c3c6910695f7164c1c68c7915f62bf46928647247a1cdc39a806f0f1a2edc30b847519d52bf63238afd08a22eda57ecc79187a33440028c8d005a096c02b819d08fe02243bd87bf131a4aac659832528092bde00982170e6e1cd4233845b1a4a33ac31f86170bf9088e0028c8d08c2119c22d8d131a4a33ac965939d17ba088c69a49898c8253c24beccd1000a32344be8bb704b6199c692497d835a026a4bad37525ca2d2a4b9c5090a6525b61c7838106310a0e10f828292cb25947498d6f032a398a4b2ce5d1aaa064c6b04961a5aa40948a3494386ba4a7a49ec39f07dd24e61d183ec8a9b15346a3493787464c32487c3dd121d24ce1ad912a855b3b8478d82ad1c3524c61d69242921f0d6c95c490787b62bba47ecd8904aa096c7c548dd8356158246bc4ef1c35233ea29935e91930f3441448c3859a08c245dc8710e7522d61e6941091330e94619487da8461fea41dc2df272d1fce1ad84068e5313ec96146cfa836074a260c4fb09811ac61e281e4863b0ecc18e46538dce42122fcc71104723dea2fac70f214a2e122f7c3ab26010c7616f835b0639179e16f835b07ba0d3a2c1c71d29dd134e3848415a0464232209c7a90b0510462ca85d280271b3c00940218b8a156a009c0210026104c2088495082a235c27f88b5118623741d28c33082f21bc81193d2882b235c35385f50822104c24a85ef0d6216d439984f90026105420b84d3276616843f985c7116a0f3c43e875920c6221433d90aa89a73c7462c87f28043194c45d4013802600842eb85e70bf2171c1f085d3080e16d426983b511ba23f47e345f98bce00842eb84f911ae22641ed86a71c9e19ec5e087288bcf00842eb8653120d0086329841308221d7401085b30cd2466c24a88ce80431d7400986530bea179c20985f908221a6441d849512da25cc4b080210d02077c8cd85b10dfa25943738fc290771d742fa85e70d3223243f9883b00a523263ae8013119123f647e897d0d0e250a47ec6810d0624f2467c97303be0082464c5f50bce1a64663883b8e52)) (q (ReplayFast.packedGroup 6 0x338a1bac3d118e908de1ba8236928b0ee49aa4941877a2c9249ac39128d91cf61d3873c925700146454921800a4ad248cc00518d11b7e1e990b085cf0b9c36f48f7878a1e6434b80d1198246a461648ef8a1a14d2472c2e502ce46f2465c023116122ae6088023123122563999420911f0b6c988488b91de223c44a88b10746234c4459095079e0e8c4a383e707ca22844558c37208d222e44a88b111de223c1d188e51862251c44587e10f9a232a472c8d3112a22c44779099111d2256477875d178219ec47288950772223c39985f1043217ec10d892111164d0c455871f0e2235141cd83df11ee2282490c75d11ca22541dc87330432086c10093b518ca4d7445548f787ae234c3548e4f09f2175a477c8d30e6617dc2f885fb16f623bc4bc83df1156228435986a90eba1c7c94348ef9162234c49088951e56042c5bd83c7078a24ac445937d03c223bc45388c50dd623dc45083e311561c4448a90cd0ead23de15188f6925708149da88ab07c62284493c6b926b524863b783c516f6234c2fb85f10bf60f9c1f288a111561acc354871f0e223f2447b943324e223bc1b349178f4e22fa48ac2db286923de92d82d291eb0c441b348ef8bd217ec9be944e91db0efc62048e7a03e48c2472c1c30e662392470c655277d237e6c682571b6d1bfe0d5855e8ceb16d48cd43098cae1b1a04cd39926bd008e33a888f061223640118915042a2502011c3090cea02642f48011004617ec37f8143205e302c4a7430991de19d404c888f0bd2004401185fb122e237c44780990cea23bc48b83a311ce0c2447a88e1079a4e3c6528c590ff623b4370892686130f3c44780990cea23bc48b83a307e21fe447387090b8a23dc2848ba9125624d4184830b205d23de44783a307e21fe43d5894d0cea17a410b8011004617ec10d8215028a1bf4490832127960df484188f691cf223c04c867511de245c47383cf126e25343fd8871128a24d4184830b205e32524a2c70912a2261c0c0936e922f081c4c188e7a672239a477c675111e23bc48ac2071115240e370890291df223c1e78ab1126d237e37f8143205e255446f89870b521b3a33ac099111e17c42fd898f11de19d41ae89150b62142409c85350e3e16c46448b36922b0264477888f131e19d41ae891507460fc43fd8871192924561e387e1122d19d62f485fb0dfe251460583a30cea261c62c83c7079a1f844904675874624544a493fb27e21e841ba8674922b0e8c62c940d078e0f343f08914928b17142d88973205e06a497b8c1d0e0d23be4c788ef0bd217ec37f85f10cc22112493c7a1128923be4c78099111e0e8c10b88ef06fa48243f08917124e30044954927842e0264477837d24121f8448b898f111e08544934c0187e61fe44a89328931f02642e283eb0be217ec4c792dd02de1c7c2af858726f1263e4a3888e9307081c10188e092ab300446f8ce6929f237c73d44118b1a10424a3c203112925061e78927874616bc4934935879e0e8c10d82150b5e316465c86ce924f316497786ce8133223c04c894e91df086c10a8c7a81330f3c04c898f173e0cb447a888925ba1ddc4958665840624da04cc3cf0bf617c438e83a307d617a410b8011043608542d78c9711de329462c86cf03aa260c37086e9021602d44a3831f06420df41dd893506b225048438955179602643328c2091df081c10188ef25ba249a64bc3a30f99253e1e78c97065a40cc4a74c97879e223c1d1904c91cf1c444734c9591b24ab44624b8f84ae2e3a644cc1d23bd31ee18c8139231531be38385b1200531ae16d92fc98bb51543fc4c59a5da0fc24a6c3a3252e491a48bc3cd0792245a4a2d06d1207042c81748f7a71e1fe43fd87ab0f42491c8a4894c91bf23dc46f88ec91ef23dc48189448d63170c3584c578d5e038c9a549518e222542629c48f0a71302e6058c018dd23002626c46f2549312646c86e9114d23961f083b92135237e472811911bd06860d081a51aa930f60d081a503363542481c10f120530de80f8866986322c4103888e984b16cc9784c219d9e35ac76f82551dad307e0a79310983b17c400c912498330f3c60ad2e320d250c247bc111022623da609c4ff0b9d30464588203111d303e1d4820728152fee27f85d696f7070439983c5213525e60e08bfa92ab25e45bd895498172524375898698031b9c4a24bfb87ba0edc84d4bf789f64bca5f9c6f925312fb63958fc297cf53344ff8a050d02281a5eec7cb1b512f6600a800b01a91c4e0ad871307a6416a5e9d3c703d92f3e16f932c979716c421390eb0b2e14d25e4c139205d2f0e2b58668977f169c3f64bbb87ce44725dcc0ff07e92ede1f38012971b2e344334bb397521fe25d7c3a10f992e6e1db85b71c062e6c1fa4baba06247f45894b9f879e081c196901f126d2e6ea618b6717c12e5e1d290888d9f0e8c3674b938b8e07f25c6d2f90ff12e0e1e78207073e16bca0540138b8e447400981fa96fb081468a4b77805a095402c902704852dd6048808f00492d9e053804500252d8e818837d03c52d562da85c7078a0fd47019381223a07ec05380128377184428e81ba96a701d42274b4f8cda190c2fe402980aa00a25a6c3a5271d047e836811f09b12cde2e287228c8b191415f833904990aa60248c89087a18843a8401380260aa2593c01319ed) (q (ReplayFast.packedGroup 6 0xb5c26b82d123560f7c65880d6806700b4770805900563bdc30880bb1cd218cc0198ddb0536012445b82d0810f18dc29f8e2e80cb3b8478d82ad256101260158ef717de12b40168ee100b200bc019898d1bb600040228a7f13123c6c2328e1a805b021c0328d7900563bdc0168e69007220c470d805501861df486d8048818729bc042408780ca35e40168e69032a3bb463b8e9c80cb20c470d806d00ca204c780406589de018e7a68f1a805b00b40318087090e0192043c0630a7e114c032c49918ee3bb2031ceed005a018c6bc84930c01018e0158ef718ee3a740248809106a48bc78f8475033a146c2bc404980563bdc9178be91e3d00b6785802d22664f0c024402d805a3c2c15f892480932ac4780402d9062386a015c02b1e1e00b46bc806303fd00ae0438f01005a35e4032848f1e162ac40158ed9010e3c040168d7900ca123c78580491dc23d34372402b80561cbc8d48f1e810f00b43c68d78805b00ac0168f0f010e3b649458eec810f00b4787808724aa3c02043c02d1e1e021c12a80c2810f00b4787808701873b8441881f31c35021e015802d1e1e11a402680871e164b2c3bc8ddb0002183413e85de810f13ac0fb8e1a805b00ac09d802d1dc2021c78080fb1e1613ac70d8073018503ee0328457005613442678ddb000203ec76c825b0a4606440ce811b1d3903ee26684d100ca10a4213802d1dc201fc015804d0186182400b8077036e218c0a2402d80ca067c2148eed005600b43048ed8805b03ec3bd87bf13020a8c3be91131dda0964016879704e63c8c20282d2833f00ac09dc93f097103ee032845701f6153476c411b81fe013421384d1099a218c8a540fb9dda016c015408780f6021a061c02b009a3184061825b1dda248476c40c38186416478d40c3810e3c04316806508ae00ac0268c611dda248476c80c31d3a0674231916b033d030e10b802b009a03fc5f2833f049603a446b408780ca115c63084811e16416478d862b0d822d5476c825b005a14ec42991f3010e04ec70d406580564b2425c405b8c4a182201bc64508d500ae0618f0f1dda01940618f0f00b63c0477680b7006e35e4734802b18be181c12d80fb1dc2016460282ed0efa1dec0a791130f7e06c4112824305d60c941b384051e4503ee0618f0f006e35e412d860700b63c0477680b71cd2068c23f802b24e601ec74e81b120b229b402b8f1b090203ec78540b78c5e18ac7708f1b00f6416202dceed01863c3c73480371af2016c032ced9009e349c25c405b80b618b421f81a308fe00ac62f860704b602243be877b1e46444c8af8405044a4e9423182eb09320bb4770833f06c900de0618f0f1cd2010c3c38ed90c0e21043c68f010c5a3bb47918bf9080a204440a88192236444c8f187c5006e3a740d5928506d63b8419282571e8500de01b820d01f201940cb854724260974192809f06ca0bac113811b04e602dc0e480d31bb52fe60618f0f0c5a010c23191f91d392ac62758e1a928f481c770478d808612143c6492589da3c6a420c04301863c3c22b84671e021e3603780968f0f030c31fcf0f1dda027425cc72f1e3d03d624083228187030c70d861701ea35e449284911082312a0ffce1b124a3c0430b8491097103d606180f51c36185c0ff848d1082495462541ff9c363c2c27581fe81eb030c70d80f51d3a01e478081f383e6185c24684b9908211ae2778f1a81eb39a40d180c300fe053c0d8807f01ea3b642358ee100fa095431e848314da476c23d8f0a88d7386c31f807b23b609de78081f389d63c2a07ac00b01ea158424c89a681eb32a413a863d09064adc8ed87650f1a44b2061ce69018601c4034807500e63a746bc8f011dc206540158c1d08d211ac8b586368187318c63082771db2447c7808ab11dc2013c73480631af200ac0d1846904ea32a493f94010002376c1398291051211ac3be877b0f0e457c31b849909723c2c27484b71e36030c162809f01ea07cc58c44b9891a199a235c059010909ee0dc894684ef39a413b88311dc109de13b8f011e9e07dc785427780c635e401b81f71e164b2c6ed81a308d2095402c80890a461dec0008e2b001a1de20ffd11f1e0107de0248f0f03ee120c78080491e1e185c27491611e3507de0248f0f00c635e412a847b13d1018e034919e809307dc6ed80a717f2000436180631af211e4034804904ae18bc303865d109e4a8c2358f0080c707dc6ed80a717f2000436182570c0e037c62f802d08fa308c0ff8851109e0a8c88987bf0f2e089413d827700c613a47808075235d07de06f8c5f18ea35e402c847d097207da63acc751e0213a478d82c51dda48047914c75808601a42354beb8e5e3c7c5f58eec986f1cbc7918eed1e3e101404e8ed904ae3b847a68f1b186e386c634848909da3c2a634c405186e386c7a68c4b9e3613bc7804c37857a0b52618c72f1e463bb478f8405013a0b5c16a8ed904e60af43c8cc030f223b842b387b722be18da60ec07100ea1262608c4ff2599302e1e2948098030d7c3904b8b805e48aa1b4c02f08ea0da25bdc00f0016062a5aac0051c491f2e23487ca964b11b4a6a4ab1800a3b4a4c7c03f1e8d261e5bd8b5492670f7449949738b6225ca270c3bf09c1260e30894b492f31a3c6254955800a320a4a8c0051715253e0028c7e929300146464947a3fa) (ReplayFast.packedGroup 6 0x255484d401187fa100c469888b11b217dc2f480110432006400f80730d3622743418053198e2c62039c3fd0806234c2fb85f10022086400c801f059a228435986a91992332c58c40659136234c2f885e90cc24bea031c8d91892421202bc3e7112901563f1834c806f16fc3a84033842a00941358afb2536093a016c07921e100ae0168f0f00563bdc239802d006e00ac031849b006500de0168f0f016e00ac77b80631af200bc01b802d1e1e01543e087c321b647cc91d85751dda015c0444055805a3c3c01b80631af21cbc78f80551c3601d4032808b032206740d18eed1d3a39a402b831124e603fc770898104860a8c19280ef01e2449c00681f50aa6052460d91d080cb00ac77b80631af200bc01b802d1e1e1df48f990db10a648ec10891ed0a2a12b479180870002020c35e8ddb1ea63c6a02ac02d1e1e00dc0158ef700c635e4017872f1e3e01542128e6900ca48ec1088515095a01cc3be91f32226214c8f68f231dda021c00080830d0a376c3cb80451a4e3b62039c0631af200dc0168f0f00563bdc02a84251cd2402c1058ddb032206740228eed039e3a72032c0631af200dc0168f0f00563bdc02a84251cd21cbc78f880d0f0a1db4805820b1bb606740228eed1d3a3c8c6939273080a3b641118ee080c700dc0158ef7005a3c3c3028065000201cc78586c30966018c32e8c4d0f16214401c803b1bb6436c7348ed90526107411a851b1e3d018e0168f0f0c5e18ac0318ee080e700dc019802d1e1e00ac77b84891e021cbc7768f1f1e46101404e82d71db209cc634879080cb1dfc76c80651e3600b478784b90cda00ac77b80370c363c8c3a190d70d3209cc256878280cb00ac77b877f1db200dc0168f0f0c5601cc0328f0b0f16376c8aa84ed1c35019601b8033005a3c3c01580651ded01ce0168f0f00563bdc01b80330d823c2c032c4891e0230c446b4037806e000403280bb1af101960398ee1005a3c3c6308c6304b63bb40328ed8817700cc0168c371e1d01ce0168f0f04b2095c6bc877f1db100de019802d1e1e00dc770825900e500de019802d1e1e00dc76c825b00e730dc6bc40379dda00ac77b802d1e1e1814630803720b23c6c35e8921008e376c04184bb100e2164933827317d500de6308c63002a002c039807b1c363c0477692bb01760a2401b40bba57608b411882fb0bc2178c885824d04e20ce2032c61f052a09d4117800d00160c1c17d8251221617ac1388339049500ce0158ef7017600cc6bc80c31e3e019486d80d70002020c6ed8b0f005a3c3c12d8eed27d23b6206bc0c31e3e00b4787802b1dee00cc6bc802f00ca436c10884ad247614540438f22818700cc6bc802b1dee538403240bb805a3c3c0158ef7006635e4017806521b60844256923b2226181432b80bb1e1612d43608f451bb63c6c0008f23053619b4426869d1e3e187c37582251db102ee0198d7900ca00b4787802b1dee00bc86d876b0421021e3a1890880cb00cc6bc802d1e1e318463187c1010e096412d8eed1dc23b649038f0101763c6c82c8065002a002c98392bb0a860ce205dcc6109de386c15e80730f262482043c7c10efa00cc6bc802b1dee00b4787860510e61cbc7808f1f1dda3c8c05b840500ae082c05d8191033a39a474e831124e60d9c77083250485015e02c80571dc249cc74e4065805a3c3c15182bf13023b82019c0331dc200b47878eed0c0239a40328f010c5a00ac77b88011006457c23183291d390196019894680930b949b9403380663b64016863e806700b4787825713d100b60198d79005a39a477681ad013600cc6bc802d1cd200fc77681ad1086386c249848b04ed00b6776802d1dc2012476c8a6f006635e40158ef70376200c8af86670926122c7858f0109d618dc70d853f093213a403481ab1e3647e49f68855030e0b14006833b03ea323a024c0331af201243c086391e3600cc6bc84d501d901263448f0a806700ac77b8475005a3b840158ef700660124734806524d63b62032c0590c22095405d404980663bb40168ee125163b64152804902ba0002024c25500563bdc3088059005e31846318f1f0a362fa41b48c03100620340c8819d04e609f43df876d1d3a376c11280ff008a0bac0a1814905a207640ed82a305860ae4299823f0736142c192820880673bb40168ee100b200ac77b803300020124043928b0bd2185476c8f1f04aa146c5f483691806200c0ce827d0f7e3a746ed8b6700c9021e78d8033000219ac0158ef70c1600b477086331dda0164017820f0812317c024928b1db209540438f1f0a362fa41b48c03100620340ce87bf108e1db412082430da2089415587690fce416a043c02d1dc23bb4024928b1db20954019800100563bdc3058059276e0c449f987030a2a14bc5c5819106da10149b4404980563bdc01980010c1639a4968880d0f0a00b4770805900563bdc01781a3010900ce776802d1dc201640158ef7005e00cc12a8ed925165324734830f03463c7c92582c880673bb40168ee100b200ac77b80331db24a2c73480bb0c1e3c7c18794c8806700b47708f1b0c663bb402c802b1dee00bc6308c630c2202ec73480331e1601246ed83331c363d3c42d8f0110c23a740d480c304e645743db915f010d030e03882d105ae0a8c16083ff04820e6c3e18335102e460a024c29b008a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf1c27b84f101be13f456e42b9883a0ae43ae88f90b5a255a15cc2b9122216b44bf433f8b8a10742d985d311aa17c431c88b30eba0cfc46d4639883a22cc3ae88972672224446d88ad037a0f542d782ec8be317142d985d111aa13e420e85f10bbe246c20e9339129609e447089528bbf08442ef828e8be317142d985d1055623522efc41d12360edc2ef42ab89f20aac3b99360883b235420e85f0851f16cc14785d08c6f21c43d0906d1206378a316c5c5240918ae0dd8025086614d230fc6f90f31107627e841c8c1f019c2d0441d8816103420e460d889a113c2f0800b087118062b5857711e117f655d816f240a14242ae85fb8c8e0c8a2fbc3c10eea03141fa80cb042d17c613c88b88bd309e42b888b8860f102c20684fb060e40ea2efc5770ae2238c0f089228b7f13ec27842ed881e1034176427d8812103413e45438ff2504a297c3a32945148e8ef91c10bad0ce6103894c84f309e427f852307d60ce213cc52f04f2150a2a6c42f26ed150e44b867511b511ae3f6846a8a5f09e444b85c70a5e1c1c463452f84f2225c7a488910b5e06f4291840f081a4c6454c4523916614bc25e88db0a461024206854309f213fc46a827d1181150e459852f0b8e1c1c46385670aea23345d6888c8a7713ec963452f84f2225a291c279112e22cc276c2111121135e37087410cf630e225ec75d0b6a2e42212c4090816103449689290b561a0435384bd236a13c213cc279084a1d7445984d704f216d4205840d11aa1a9c9908883110a42bc3b984f709da07a48ef85228a17103c205850a8a47103c20588cd0a171c3c2a744ed881a2354353840b264222143b984f701c622243bb84d704f216d439988c923be17442ca88a3113e2334a099105115241cc45644d784f210943ae84ff0671109621285d709fe2302232c6a7258d109646a8369881610341b443398816103445988d50672107618393d286d313ec99083078d4e209a164c1bf081e1034183427984f2236a156c13f205d09e61648465083a16dc1f58425055a15bc0df898b04f24c844c2888106d209742d5897a855b17148ef833309f20ab4460441d883a06fc486856f12161714990888104ba16ac19988fe88cb0b2420e88b308ca13b42d585a711fe135c48244ed840a06fc207840d0fe21fe45a644d7874a13fc2d8820523be3454485446591660e940df84d704ba16ac27681531182119446644ed879a08145e944d7840a1fec5a6446b91020cb2232c4ff0175109620e81bf081e1034085819708ca11ac9e587ad10e22efc12e85ab084a0e9425cc3cd17a5109647c8959084a255c27f84272746034429c859712761b8463983af1a6d11ae10288b288cb042c20e84591121118e3538e0c884b25645e58956883b06fc207840d040216bc3f887ed0f3e1eb48368201032e4f2a1a6c5b70ba10cee2d58681172d0ca62d98c128593236c19481bf05920cec1a6845902160da446382798812103c20685a70dce09e21b4c7a70666164427f8be3084e31cc87b8c6e869b235419fd321037e220412e85af11210cee46d8329059213fc83b42c985920ce6460833589f62352164c1bf081e1034156895711d60b2415588c7177e2092156c1bf0812103c20685ab0fe2206c25e84bf0d0202d44ad8e5505590ca646d832917f606fc207840d11aa23042d586810fe90cce2d990fe86530fac3af43078f6607b2176d1d920750b265e882ad855a0ae62d785ab11fd0ab60df840f081a20dc3b982ab8816103427886a711a90a9634093c884fb1a0437142778b924bda138c3b322fd0476323811c84bb103420787ec849f1a2c08d424d8d9642d49af424b8b6a1d42121c5c702ee07ea120c5490a8a3aba11fc02502860524062944a846b0f040f1422f84ca0b2a113c387213d088e59c8f1c82273abc2a28eb6822304440898a6302322a32089c10f02262af2088cab314fa04445a2401180222d9a10dc01116e908660088b4e842f00445db40138022004a10ac011175508460088b9a841f0044593420b802225020ffc011163507de0088c8483eb004458b4129802204a20f9c01129d105de008817682d700440b541db80221a8a074c01101d1073e0088b1282ff00440bf41bb80222c220cfc0110ded06560088afc828b0044586413b80222bda08dc0110bf90096008802481f749643a640ed947626f410189d481af1dc441c40c387b240f205dc5b723bd02de57080b71f0a09546df40b784b6095c6c8408ba29240a480d40899e72368c12a8f788107038c039c2630565019647e8d891e5e09647b440638e2200aa011c70f0055007e926932680331a042d583cf172d0046008801911620fe41ff84051136007c208909a803f17c42f482171966252412b86611a49006644583cf11a623641d283ef0ff621c401188d9074a30cc45f87a7113a1a0ca1785a7118a2f8c45388d900c62f7c2d589171139004644d888b00220b5c00c83c111950066445801100321d7c10a8f3e8033222c008801905aa17c42f4801f04ae01943308fbe80cb222c00882d50032007c12b85f10bd2198481a8cc32135007e2f885e9042e17ec10d8c911efa40d458a4019838607044558c428023234c445806508060ff400888a71136006416688a10bee17c435986a91996332484d401991a623642fb85e90d362274341821f00a6) (ReplayFast.packedGroup 6 0xbe487e85ef14ad0be617c8a0285030a0c0b689d917a2295c9be8a2525c621bc81182f914060b341408a5c85f305b4141937d144a0eb452e428382da276406689c104060ec451f8a5d050628cc83c9033144a22041b08871255a378c6198a570dc2294409c905718da20f4698428394ba05b44ec80cd1382080c51f828308060be450182cd142a4d6c440887120c24ab46f18a250b7a295a17cc9d90c7e2702141c9d9019a27041018a3f07ba29740b68d2f26ca0ed42f88a2485034d6c50a416d93b203344d38205040228fc4e0816d14be1d74141828114650a0e3ae8c09140604c43708bc10cf611640858e55016a0f7431c89ef144a0be43e7828282db276406689a7040a28fc0b68a3303121c840a8871107ef3b342028eb682db27644d38a5d07b603341028a3f040227040b68a25075a280c16687a713de2854528865707ed05b64ec89a714ba03341028a3f0402270422c8be314ae169c373816d10de408c5c28709121e46ec499416d9dba05b439d43f78d521a0442e86c686431abc20442a387ce2eec0fd816501d1090e2db8e0307ea011412142858d060a12121c3e50486029c88e428183120544390934884f73cac008876e842f4854962416d94061a0433540cd8502276406684bd147e05b44e0898707ca0f9c5198a1514ba082e60688890eee406a0b6c28113b2033425e8600819b297c14089d902da27041088a3f074a16dc0668a0307821dd41fa80cb018a085c3458a14819b0a044ec816d1382084451f85c70cea28541f38bbb03fa039c14089d902da27042db820b144a084451f83cf14be50c460a87fb14ae21c413e874f14a20334121827a82db297c0b68a3f076217f213dc321146505b652f816d04f60b3450a427b850227641f08a5d0d4e0ed42e391fd17c20ec40e182a325aa1adc647888118b602bc05687a110e241b46f193c91866042c37086e70dd219ec5288a57144a469c2d991dd063a246479a827a82db297c501828113b21c545288a5d20ea21e41fb886f2046171c3539045146605b44d38b7f215a295c27e91dd14911a2e35790208ceb0f3c1d0906a8cd71e9c52846458d0222ea140c28112c228521b7c3b305be2e042f44321874a3d0208ad3cb022a07ba140c2810642289451f839f0bf90c8619082810c8a0dbc16683b7144a280c2029451218627ba1b7c3b7144a0b341b78a028c8b0a045128a5f14ba0b342f8ca03075b1f444f74321850228944e083a9064217f451f432193820a041908a5f0eba0b3450183b9144a0dbe4f7874b1db50c86166864485030f6c1d681c1077a16dc9be89a70be2297c39993b514660f8c16f907322420e6c501826104d618e451f836f07421fe43fd93ff20422f4c81190c701be1a940a787570e124284124824703fe067c094867b0642087414046398eba4f8a2f8d37d134e0f6c2f88a3f28f20e9464987f90ff628cc3d5902310e20f8c16f93cb0eae053c3848359048e329452b8c55232a031c5288c3314b917c69be89a7059a1164501813f14ba0ebc3418a570b4e1d0443788710f5617a48a48a32875b270431c8a03075a19ac52f8a5d0be2425451f45f1877e0f7c3ae85f1080d19ae31c8645940618fe9b68a5c8c730b34300ca3f074617f684a8a5c8be30d841ad89a7276a28ca08ac25d0dd201749f7906119ce21e407c811507ee058426c92350f3517a63d68881170a4f2c384814f121d0c261668a1513de1aa418445df885647aa2dec6e125d5168e1d992ea83eb0ee40fa450b840e24da276c3a30406056c5e943078a1e337213bc10f20f907661f085c9060e158a0e7c1d9027a102c00881cf00ea09da266c5491fb110968408914883b18ec2078660818f031c0668024881f18543098c0a881b3cac2e48509025604f42058c1b02fe009422382768817172428485bd038207e48188b6302fe0e34931440984c6030a1bbc3a517190da638882c98dbe1fa41644307802207ea15cc5c30a121be409f853684fb06547ae4279878a170c15486b1009a24fc21e861d181509762f4825d04f209f415c830712d226145e88600860f09f415c830704f20da42b5896286d309e45e8856b03be24749a788e885730ae412e827911f615ac4854307857213b413e42c991062e1215cc27d060e15ac13c830705720b241b48970859306f4207840d0b5e1fb42b5888105910da615c83070e1e097413c836926861c84015856b03bd0da62b5856f11d10cd61ed820115dd0ae618381bd2986053c15c85af0b8e09e4176856b12e10c1e12e88cc85934c9c48e42b9881e1034417850a84bb097413ec41d1165097613e85b7042217142e882ed11aa13e412e8369084909f612e85c505da0ae446a889104fa236a15cc33504b90aae252811a84bb0aac12e85c504f2102477c85d32682175c26684351d4e25dc3108e6b0a3e3c82155c8d50eba171415582b9051e15c42bb88db04ba171413c8891118e22342fe86370d4e4d9c44b42b985561d7412e897f11fe0ae413c895f0ae215dc4bb83070c6e0f6c1648881029e2e1419fc7090c590aae2e282110556177c48f42ab8b8a16dc15585d084bb0cfc13c85c504ba16dc55b4307923e2eb4475425d91aa171419f825c85db16d43ae85d284bb0c1c176827904b90c1e2d182b90ba50bb60de8377060e23fa12ec6a70816103412e82ed104a)) (q (ReplayFast.packedGroup 6 0x26ac48c891b14ee234c343871510de29943d59023042229ac9e5932720662e140a78a9d150a1c24316890f15361c04122491b9356244434f8681080a3b9a48ccc8126a229da48bc991017e265a488c9a3122226a248ac183121d244648889150422264a48ac9ab059a26644c883b128ad244616689ab12221a042d5899928ae4d6c1d58881133621c45f1873b0dce2692488c8ff1321243632b89948ca3194432a8442823f03e408f421587820852485c6e30ee924260a7862c8033006454a8a97274e2a2200cc9a9135600644cf4905a09221ba481c717296523fe99090a7054923f6991940e846f1c2411b48fb8b761be49c348f98aea293a0f2c12903c923d61ad8e2091e305540a989ce91d70a244b6437984d62362178c37905e123a63de814891c74e048d88f2a80471c840114115a0c221bc3d5811491c30e841cf89f690530f3c41448dba91a290a46cc3e322fd235e4d680bf139123561b68eee8d57205c01244f584c60f5c25186ab09e91d3e530874f140915362a684aa91a729dc3a78a9e84a7094c2ad48cd8d4e285a2a6c677073513b62dd854c83430f4c276408b840a022a0c6c1a10319226e1e0889a84ef0ea413b427187ba09c2465c42718212326034926c87a30f4492448c787463162283c5070fd9231613382690955230605f89fa917f0e84433417f82fe07e2137c4a904dd1ac601e86b0917725844d948b99432038c4ee47f387ba1fca3e1c04308791de63e180648eb71d6c3bc48b7881e197a448c8910ac1229e453866091670f7431a4051835606a4028877a912f092444b48b18dd62bca456c1bb037122ae1818702915347ec33048a7888a18ec2b0438f8b0a4842084c38f02122bea451c5870b0a1572450c49d092e185c8b0489fa1d2522a44ec5e51521226e8d186e2912f1c6c1aa48918a1e1c7a446c50910e621ac04a488b8c8e177243cc267016521ce021803f0a6921ae035806f25ed0b9e28782e684a7094c2ae4863a40e3f141aa404982f60122173c71905cd21864b3853690bb06e449f849a90b7000c6ce82551ee52166021949090ab000c7d682571ee5214e4298da6831b06346b747958bc21e5236ec59b0db91ef60e287bc90a7068c73f485180d647223c2c5090f091b762cc86dd0735213600283b505124a42423c9b9145628f43658a1c908311fc2398daa907b16ec5f94839892a010c24e4837877641ea3cdc6fb0f3520c6284855b00f24812417c30f1859209e08c86ce80af099402b48258086454240cc3a50746271240bc1c5185120560db93b103651e5e3cb80c900491d863b089bf134a043c5114813879a50c2346c0e3142503ce34680f31815203605784aa900f060c0bd802490072d745a086e7167d1fd61cf90210d4e294a3f3c58725391f3e2f0863b087a126a34ac2df06b11a3e34a868f02351e5e3cb80248f8b50043e1c80f09351a6622a86988f2703143c947b79d7206746d347b390d616823cdc431295d1e5e57d92208f27032c0bf46b1807e1ac200ec01d0a223daa3c8c17512851dee0b9877a8dc70314371478b82e6157403781b08f0f0b9444a47858782161c288823507ea032c0a4478380de50623c0c4ab0be617ac38f41798b920f9c81881fb02f203a21bac71106e91dee0b480248ef32bec1cd476d804a086c543476b888e15723b4c1cf07e91d9e32b945a8ea7005c00581488e9b1a9c54e474ba67e175a3a0c4ff084e125a37bd0a104922c52372c3e7130d1b8e065802482c30584004d1e300111b6636c81070a251b7e349868d02351b463888b588d970b6c9f846c78e222c122a1c7ab0a851ace2f28f5e8d5b16cc2e584ff0c1d1a8e035818e8d370f04a244675818e4192335c28905220e6a0eec12f0196077231fc5a7285d18d639a912e8bef012c119425d8b6e17da08fc25d023d002612e80088c0309743b345fd81be053c92845f98782090a2f8d31d10dd17be24685328b7b067474f44d7892a191c05244098b5e301a1b7c2e501d10be635687530c6a13c2140c4d70e7d05b61ad836e819b0a040b684bd147e0f3c52e80cd25ba28cc82288890eee0fbc1d1839f13822afc51240cd82da0a0425e8a3f05f229741e180cd134e081c4e08f2b130e496c12183e714661c8447a8a150e221aa414142f982da0a0425e8a3f079e280c1d082f925ba28cc184c71115810be60b68281097a28fc06689a7040e2704820898685071adc7e44281850228fc52f83a529462972140c16d17c20a041668a1513de29741f08a5f0506101417c868114a20c2496e84df14664d8c2fc430993de297432b816d0b8e269c2ba8a5723ba2924333809b0102367a17cc281059a28541ec8a5d0d5221741844283850229741668a150d52297c0b68be113de0ed41f08283134e4b74a4a936514664d8c38091751f210a0e0b683e1080e28541ec821113822f8406f89ef050628941ad8a3326c61c8438882391f250a0e830810f10de4fac3ea902c8503297c5018281147e29743af816d0d06171c99b938309f2424452842819406297c0b68a5d0d0608444e0907510ee217c141416d850203340b689d905f228fc10189c1157e28941cf83cd214629721d6c65704990be6140816d13b24d0c5e08a330cf61c445c2888510be2974141c6a70d8e195c4f7428194be05b44ec83db05060a0451f937d144a) (ReplayFast.packedGroup 6 0x270a531c0e31365297e2a48d5d1d52096475040f993f626e451d80f914812976035818694af283407189d082d705ac0fc45818b0213c2528c16f036129262ea8aba8d8f1c3c36342238d6e088a51fc43f28e518ae1d29316865f0b6c19745b98b7218aa4b6c35d12d9249661e892490cf0ecc43349e9873e27a2335c0050cd508562e382149273081c49c4787838a1e1a02bc1c300ad00760e2801c8f9f191c3e740fb8e6a03ea08ad079022928ce10d903f004928965f68000942b195c10f936b1ed1280e5a8821f163927be10f86571e763a3c7dd42f3a0464c9c06642f1874e087c179427f85e209fa212c42513d30f241f749d9a12a276a4e0cffd1fb612ec6fd42af85b60aba47ec16711f916e60e385b8934f052c0e291ca8b7316e42d084a70c55268ea4f89b493333b1c2a38fee931b19ec727498b8d0a1302322c39f0c89233635788cc9313159c0664985826a02440dc49818d4e09324bfc3d50a7525ee8198a3492ef0c6c002896c92e324444f3496d85be48dc0928379838e0de2193c315064d25a61f182470d29258e12486948fd71f8c3f590b292b32564066495f8fc649143f5c6490ac11f2e16f88d9000a0c6a343c681098119f634387eb0f9619f24add47519a5256629f802292af0b7c1d9910b0bcd255652c893113852246448855c92a7142487a47f38ace275a0e9c3b30fe5047e0b9812480bb017408f81d2929b0d740ba871b06aa192c2b046318c62179a364c6a70d91252e2f693f69293159c51e49478a8213c2368c70f0da125161d089b092870e943e649418f9a03321ebc3d725fd1e7616d83a70ff61e743ef82f28c5716e4315479d8ff21fec3ce8871275524ee12c8e1e925b059ca0342ab89ce44b421882aa908321046c28f6504b23cb2494c37f1c45003e007800b031d2106420825704b6364a420cf8704aa370a3d2c92910821e92494c46d08f211ec6d649259cb606746a949239b7a119c6da4921809a10e248fc079030d2476318834e8287002c0a1491b918a1682349c6930dea302a188c1b7062206c248bc077036d244638888d291fb0b94093930291a74f7c33248b39f9a24da0bfc5c902fd229e1ec91d68c07180c92041999b46066475a486786b60b7ca3a8661244a18ec49947dd9ede101479c4751881e45823a6d3f90ead08de81187d50f3a08dc3aa43078de20c1a042c45701091c562d68c0e8d3b0f6438a466da87a0dc432243758d520dd49184645879e510a2fec2032131175606f853a8b87229c33345058fba1c4a114c4fb261d049609281350049036e2e19067266a418c8e38bbc803300644d180db045213d4108933917c2037c4d48991133a26ac27d868107621d42114c9a3045226a406d84f513561a042d5899313220ec49a944f58b8a0bb2114c9a301b608a49a08be30eba26a44c989ab11fa266a114c0db082a26a44c989a507b608a220ac5c5109108a62d2875d207626ac44086e70c89036e4d189a901b610544d580cd13221c3c114441581b610544d585ab17c608440668993133611ae37483ab003d10560b080cc84530a9420a886e82c3159c4d240db934612f43ae80db1352058416686a701e21adc3eb8e5882c3058409886ef1782186c3ae86030d3a036448b871d0cda3824703870f0e9905863ae8c091caa04c45e0861b0eba16d41dc87331946180c91f80a902c20b4206dc9a90eba04c45e083b90e66036c16686b704520f7430d867b051a265401388b30539036e23581311782186c25e875d0772180c34e894501b2245c2f9866d0e3a036c1ef840705fe4484a018bd50d4e29c2235c75d181239540e081311782186c3ae85b507721ccc651869d128a02a43368271045226a213ec5b50eba1752114c7210d4e405438785fc81b71adc1148a9d14d63cdc53d870f0d5e038c7028e5701b646b2114c6a7202a1c3c282846b09ea29a20afc4a3037e0f6c0af41fd84520092073c5090b62171c0fe8bbb01ce05e40ca8ecb04f917f63888a82897f06fc59540199346267c00c88d3097e26a21e8c3d10ff112fe25f85fd12220f9c4cc45fd89f612fc1e586a9066217f41f2899c8bfb447406f92d6866348c44448777110a1f6444187e90e22219c1b98371056617f419849119222447229dc4a30d4e14ea25fc99f1346264c4d493d311121ddc27d83cd0d4e128c96381e9037e2fc448d80cd0b8a13ec25186a727a622143b984f1087e220c3f488810eea02d425f89a517c6226c59b92f71336060c384908b133912fe40e85a50fda145c25f491b82be26945f1893d133524663708c26922313ec06f83cf2881234e4d189a9133e4e144cb415f8b4a057a38ac6a9094613ec38a475187aa4d6238ac0e3258d0dd644287d911061fa41ba44f589f613d2282c70f14e911ae3878a7884a316c429b40e1a1de0382122c38104d6328a0afc50508d503e634280f8801300240af40f98b5a091200cc0190ea226a407c82cd04a103e607c89a884a31d7438a40f993461ccc2da83b90eba2f0430181310c361a74336867101f2395438a816183820f7c20393cd193e094416540f9922e3772070d3cb03de2e1407c80e10e2205823a8c9a9133e0f3c827461587861a4c30a87508f4b3f6c23a8dbc8f0f09941f187868e2b1adc90b46878fd62f72122c0bf17321e9440f84c08033268c00c89110d3e))) (q (q (ReplayFast.packedGroup 6 0x26a437c84148563289c9be89a900660ac45308733276a28d40e0927520e62582019ca2703ce00cc1f582050b4500ce5138033138616dc8338be3082a26a2019c34314820d5c019888110e204c45308a2704024ab44d48bc914b10d0e1a18a4106ae00cc44088710262298451380cd0e42159c52c8be3138608046f189a906c204e413181b9036614e4035919e868729041ab8a2707660dcc066856714b24bac5f1834286e7289c520835b06ae0ecc16f831b279e074c019888110e20dcc0e381c1038a201c01289c30bce080403681b713510dce2e28005026229844268a050e9e4d5c5298a591ada25cc26191e08067289c1d983db065a40cc5c280cd146a1c2416f835b063a243c49993cf063603fc0c18807000a071c019827086af2904513835706e62e143848711146a243c0ba89a90402270c5f184158aea29621b9c3570b8a1b84440887106e610544e182ed1bc629821b9c8850fb2220443886e1144e1d745308de313862f8c52c92c526ae0dcc50282cd114e285a1abc6e1144e03341ab875d264e298444088711bc6270c5f1856714b10d5e066870f0dc2289c0f381d306ae1c8453a8a6114ee26a40c4820113864a5475b4a77944e074c51a936507be315c50b4a758e420d5c51a80cd0e1e289c0f3903311023b3443881891bc629c69be89c28b47459c9be89a885630f3451383a50562270c9be89a916fa32942d180cc92c3258450b4637891211422d1c2ad14b10a7e1588a410b4605b451a829f229226a41b08eee85630f341d882b107e61fec3d087f90f5616bc4688637019a523c81581ed194a017231bc3b107e61fec31b8ca514b10ac61e682b08b471ce400fca610b5e0ec43af8a7114b21db4066801f08d644149a786e1144e28d42d189a894e30ec4a0692c5144e21bc43890230bd225ea51fc17d234124162eb91c10ba10f2e482907486630f2c19847818aaa1e042d04a038d4e0e8c103902093df070c62085a1056e19dc63849778e1200fc496913692c70b7c4bb931e922f42cc48b924492871b0474d4909843e47d4484473787261ccc39b8cc727420c6a484c6a71e7103a60e182b721ce03a2465c6a711634e648a14827919616448ee417d8bc205f2409cbc117cd14f629e93ba900b0e4c00283189007066477448018ade00623fbc7f7281d1f7e248804308751f4e2398801150215e23e7c5471df91eb61f1871b12c51e7613f8689036d1db61ed863711021eb45c281ed0e1224223b3c92d02951d2e5d988128e6b04e437c85368e271c4c39a82571d66151c7d147359ee2151c75547139c5a3cc22dec5bd1af51abe5ec93e08d3716dc83381e08a67171419944f7910e1ec4442877301c61abc1eb8a3f09ed12fe2e3911d1836004a212c7350e6e046a207d33103610e9e8a6888485b316a416c437b884e31cc3a1853285eb080ca4e42d98406209a154c2a915ae1b9c56c42a98dd222c213fc26304fd0a8e380869f22ea2f9c7e1427f97b63eea131c6e10e562f6c7de41e180fa0b5a0eec4d123e101f60f082cd03c207743d380db019a2eb42db91df028a01f428041f783ee2c743748afe83ef1b9c3758b0080fb036c0668173002e00547188447011e1db4078880500f907860f085b701b64dec06641e181b603340a283c10b6e1a6c3d381e10eea477c2e282a901e61ccc00a80db019a070428084ab1c62111c04787cf0936103c0fb415f887e1572091c39f0849036e9be81230fa6036c3d3815f11c21f320afc1231439036e091827f01b641dc27c8a1d1452289c99b89f681b7036c09186e5266a098c0af427f8246036c12e90fd04c643f40af4263939a288451183cf097d057e5698b3d02be2cfa099c5c70545048e0998bd101b6098c22c810b0422048c13f83ab0dd2159c17a82d915e24f0456342f5946a2c0c3e882cd16510b6616d945d0e2509fe13f8af515e62b2c3b38ade84ff4c9c44187e90e26159c5ab412397a2098c3808211059a0d7c0918a750dd2159c5788acf13de2b1a131cbd10eba2f0409882cd0e96471a091c4590246042c72a8bd126860b341af827f07561ba42b3932711021f7c438915904c619d491b82d905e909fe05a93271102431c3ef856716660e9c501827e82671c3c29f879d0e4200ac40187390ebe16dc37490170e0204cc87e837b292a41dc2e9858f0ad614d40ef84d1091e520c9e693da900752643ce80db1456290c372890113a11e76a4c89430f3a1ce4380875f10064b74538856715c529c679092dd0ad611ac0ef85a70b562fec5ad4943a1fa0b5a3ced49914e115fe1d583ef210a15fc3ce40dba6fa036c4a187d397a21f4a4a1ca7726fa036c4a18a1c94ef4df406d8a29266a1f4e2b38a22850b463c39f426396621a0c3408b2e81b7526406d8a0d17a229da06dc0db04c6395405a8bd10fa61e9c1d5856714b20a1450047d38756159c52c9457149d098e06d83ab1482159c51e90fd06f627ec05a82630fa61cf206dd49901b529de2b38a1294eb159c57940db94e2036c53a875d0e95036e53880db14eb2f442b38a5a81b71d7460480da94e3290c99a894887d308241f4417185be0ed4697835f1c4206cc0dc884d02e22c2a1b7c2cd164505de1f38177049242841b7835891ef0b3447b4a6f98762742536ca37113228ba0fec3bb06ba0de44b682df1c4248dc0fe4a69a7de) (ReplayFast.packedGroup 6 0x11ac3608fb688d71afc8db44159d6206746ce425b84b6353471982551c51096e12d8d4b04ae352212dc25b1275096612c8f8104aa3d2a12cc25b04b23c9a1f8c0031f0650dc6c743a587e211ec23c84611b6d0a7e1d2829e87e3248c23f84691fd50fb6353801285330a641cd43e59aee067474d439583363ad21b4c93f02024654a3843578b0e49da120c2411f550cbe2a285471d910c863cc875e85e30df47a842d38b6a18520d1cf9b1f5e12d46f64197987a24940d181971ab50ac692a807923d50abe340872905490a9e2d3865285471884125429f90fa2d320dac35d0369076614c8698839f0e5448d4037a63610dc82980368333162491141418fce477a08ac5e128ed007e2fa8114802704ac52c85670026298400f89db0b8e05041768a408283007c4ed80cd267228d40098a6107d60f240a089a9039e270c372876f03321e4c1694199819a007c4ed9339028207640098a61146a0f244d481cf13861dbc00f89db0b8e07e405380df0dca285c09580dd119a50740778321284a01a4502927b03310766066801f13b64ce48068a348283007c4ed87890281073e09585428283007c4ed9339146a0f240098a610b6a477c55d84f901be007c4ed85c70256296446692c70946294c2b8828e8257004c53085b50e66007c4ed85c7038612f4520829f0282270c10389a9039e0334284812b02de2aec2d0855d015e53d20e7c01f13b6004c53084bd148207643e64141802629840a083c3003e276c99a8be30ede3cac12189a9144e073c51a94a501990a7e00f89db0026298425e8a4103b20f3c1f887f920460cb4066829f1e8228d20ecc01f13b6004c53084bd14820e8c1cf89c317c6289a0a0c01f13b6004c53084bd148207641f292dd130e26a44e18141053f007c4ed801314c20f944c389c325ba26a425e8a41030218b438490d50a150766502801f13b6004c53084bd14820e8451a81d9019a1c4499588890eee0fb445f812b142d076600f89db0026298425e8a41175e2812095c01f13b6039c3c489c3040e26a2009c12b0026290400f89db03b2296454c886f204615d44d492dd12f5076600f949513b505065cf80cc8257004c019c7390ebd004e0098a270dd200cc4d4801f13b608444e1810f0b5e05049858a348027004c52c80330aea26a2009c141146a04ac00993410199050600f89db26720334019856f1351004e00f89db0422270c1d885af02560334009902f0dc2485439f4013803e276c09580cd23c213e428483d50b6208444e183b117c2037c1f085c7038607640a0801302f202bc46686b70b421ab481992c717ae294c258857c825700cc00f89db064a16c410889c3076216bca618be100e214fc142818b0dc203fc08385368067007c4ed821113860ec42d783e10b8e2eb496e80cd146a00cc513836109be159c1428a590dc21c1c82b868904fd00ce00f89db25ba28d45d680cd0422270c1d885af0dd20a1200fc03305d604ac4d4829f003e270c2db80db17a2033452c84f523be298438085a71fce1d8c51a886f06be05d481181b7170a1a24384827e803f007c1588a60803f0a8c066812b13520a7c0199343026228d4370801f140a27c428282f0803f0a7c09589a9268628d415180cd00660ea400f82cd13e2285c3d782af054e0cba158c5af0546033423580328547072409589a9053e00cc2e284f514c241e48308a3510de0f741af817501fa408c0db89771709007e09589a9053e00cc175801f138601f406d8bd1019a29642e284f514c2169c7f38571146a0a3c1af82a2803f0a7c09589a90066007c52c86cb27f628d43d4934310f64184530401f825626a414f8033003e0334387802b0bea1c849a18a60803f0a7c27a801f26810a7e01981e714820e7c14f89c322ce527425c88d305b203340a787090c5a296214fc12b135200cc17581e082570d0c019812b06d228d2095c35714821714019829f03220bac1588201138607042db84591caa011437b85d1082a04ac2d187090c5a2cdc41888070f06226c33a80ab17ce1a7c2d081a5174d168e019829f14c22e142bb8881051e21c4a138a52856300cc14f8a6106ae2904158819105d629a40e085b708b2395402286f70b8a168c2e846f78a1214440a445a38b8a00cc5d4886f0ec616ac52984c70d590ac62e28033053e0ac453086e905d64d04a1443578b8a0a7c5308033079a0814a188c1906ad150e19c8a5886e70f8c37b429f882a0dcc06685c5053e290410280330a121d2a1b9c29f148208140198543291d0a7e14f83438ade0332158c2011092270a14fc75d0aea4d0452c4033944e0ac4520803314c204c437c8a590517159c27a80cc80670a2c51a8033144e4ed414f8a7113510a2e4f88a2700660ac452085e90f420f741ad82df05160b34502834314c24d0c31c88fb12aa26a21a1c2b11482289c14582cd140a00cc2f4887106b60b7c0b6935713864b3c52c428b856229041ee8a2706b60b7c019834314c205b44e181c11caa0b44622828a86870f7416f83b30e6616d43ae93692806454c16842b180660f6c51388d10562270c48883a3146a199446984b90ff21c24387814f0f56408c06681ef0c5a296419c85a9135207543678791006202840708a168563289c9be89a906e629841a182b086e700cc9a780cd0b8a0f6c6528b4d06af317452c4343a6fa)) (q (ReplayFast.packedGroup 6 0x20403143a5893a0e94031428f8346379c2598de884c719f403142238836018a10bc7a705a107f682581e083cb0ef40f241df8aee018a095cd2b03f9018e03189c282231b9c14240638cd20d0c03181df0b920a3c4aa86b280c7088c2e3828f044612f4526806304c6085c4dd84d913fa04ac52282cd054a17c450740638222098c10b89bb00c62dfc52340638446171c031874c8223044411184bd29860f840e1826300c6085c4dd8a9316d624c459682cd16e22c4434886671dca026c9eb892b1841044611184bd00c6085c3808111028e1702111c2230cd225dc4e9422393a61cec204822302622f042f491c68447088c204473b8fa62912204c66904c6085c4dd873b0812293239dca1f0bd317a4359c0630f5d17a64e985e90d66074a023c005008e0a4c06981c7015209c2359c217137605b43ae87d316ca1d740318a93269e261c5b745e993a6098c0318217137628b4359810b20da1cec3ae85e88d671d3c4e98a2d00c6085c4dd902f0df21db42f4d3b5152515fe2e290bb11e9088e166822284c715fc13184bd13a5098e1318a1f0f3e408c3d08b850bd24bd2111c75d044515fe3d4887b0f3e408c2bf86b30f461ffc10b89bb15d641d4566903b059a2b423ffc66904c61e7c3d587a1042e26ec483876d13b62d1a3d1c57f0cd2098c3d0821713761acc8ab8ae713b62d12359c57f0cd2098c3d08b4b13b62bb22bfc57f0cd21acc8f089608d6703342b386b30b62291a359d19b0aff171c2bf466980c62682131c66904c61acc3cf902300c612f43d187ff264e2a3a3ffc66904c61acc03184bd0f461e7c81187ab120e4c845b647a394ce15bc57446b380c62a4c2b78b6e8cd31ea443d879f2046085c4dd86690eba41845b89049145a4ce49908aec8cd30bac9a08063042e051c0888e6a8b8325d473342638f5221ec10b90611375018e13185c1268213d45d681df0d6628b433483610f4632d403147a38cce2112334c5c1175a077c27a8263268219a2359c3dd06be34bc0ba80fd06fe06dca56834e8b83098c2e0835f25ba077c77746698e0225d479045c18b8228b416d874f03be530c60f80cc8b83098c33481df0b8219a40ef826316921e8c6979343076a2d2c58f86831e3228fc87b817d0d661c7449d47a38f4619a613183e1292a4d940668567168917060e9874e84c71d744698bad019a098c2e3856716d61ffc383426391a62eb406685c1145a085c4dd83b10b5e171c1ea832d25a60a14440887104c62d2497282a50e0e19a45a1426386c20f8426f866704c5234e2e081df12ba25ac5b285b30cd2234a4b5c95d03be1704516821713761d3c2e2828f15ca40cc3b6888126fe2d7a4aeca4d0b82077c516874f13a6085c4dd903311fe1db4440937f16d117062e0875d25ba257452681df13a6085c4dd816d11fe25ac00f8a2692bb077c10b89bb12ba2d94572801f02da2d0a2e0c5b30cd2477c96e81df0eba033452689d3042e26ec0b685f5143d085e10b85c113860edc4f88a0501b634bc066866923bd28164d08a05138608440ef821712ef261c4bb4a05938608444e949f1842e270c10881df0e9e261e2e2828e92f71d7499f827c8e774d043a742179496261c10b897b13e21ceca078a1e93e321dc40f886f042e270c72a80b5130e27c42d584c093e3408c4e1821126422b924bdc21713862f8c4bd85b720ce006410881df130e274c52392e113b74ed42f48a2c842f085c526473b8e7625ec5f1933b16851cee39d87630dce2d0c5f18b5e842f085c973875d1471261e97389870eba270e10b8a38930f29343408a4492f7169c2d58b5e842f292c1e78217209d250638780cc842f077c2e3898725ba28b410b85b5128215fc8ef494192f626ec1d18940930f417c4bdc1df0b8e3d242bfc28f0a01085e0ef83eb0afe41c45268217148e1d7ca4a457f83be171c2bf937d17c61d344b0c575148d1d3614780188aff0fac0f08a1f07921d3400c8a930f4e1ba42bf8a728e9b0e7c38883c9149a1ba43a6493b92761cbc39590089277401c39690168fa7270c49d84ad03ce077c4b087d3003225ec2e2850917521e7c4c349c3927612b40f381df149a16ac4b087d3003225ec2e285090eda2ea44dd886f0ec62f8c50f498783ce077c3ae883f109226ec2d68c07143d25ee0f381df12ef4d3c06647d387b6079c0ef8bd126860d7c4dd85ad12ee03341968881110e1e843d893cb029e06cc0858139292e1f4a4bbc1e703be1db4526496183ce077c3a789558a02478249dc1e703be0cfc3fc9050867f0f6c3d5902327961d5c993814f067e0332088c10b08b2044246bc8d713a924966ca85491abd248e0cb8018923716442e948fb8eca524a47acb37106247da469d1df0e9d234610189c4917f081410389ac914f15d451e487d8872533c21b47d3a0da2d2a3d7ca470aea26823d1c1df0e9f1c84869802a8e97024c04d806f092918c616f83dd0c611cfe1d988f48d971b2c51342af8b5e0aba205c0b1073507e69c085c90816238c0fc42778f4609da394c5e529b11b2e37486eb16f11a662128b148d2319549a3465384024fba319c6332519188651e8207137d168e4b9804d205d15f63888ab88a8745bc2e945059d4606746be44b99d5e06746cd44b5966e0d1c97b44b18a3a1f4a127c691049d11ae8db846b1f821b0c7dc446ba36e) (q (ReplayFast.packedGroup 6 0x43205fc0130a5e02f6009853300121a6c4de89b9053e271416b8049201a26da004c69b03f6049c00489af135a03b400984fb0d4e0eb204fc5ab0c5502762d8809d26ed00260fd809f0d36049c00480b503f603b411181ab017a150c4c482030b5a06f405f84890026158438482af14860f6c08640bfa3be05042da8709017d02762e2841f090a027205ec223011e049c0fd869b035606b42d880bd019a47842479376817b16c407680d70a7214d4370850306ae122424980bc81af23d420f80d682af159c2a140d786ae16c429b86e10e1e4c9c441877125d2004a004c1fb03561a6c09380ed0446023c004841f090a0d5c44980cd035a035c0e581191cc2151c74440d786ae224c06680d7023313ec00940d79bee151c6ec40098d3607ec09380ed044606ac0d680090a8616c429c93770a6a1b84066850306ae1224249809f017b16b40de88f50026128c32b832f0e12035c3984009817a1a6c0fd812701da16b40de822303560f6c004835d075e1c4405f8989021b16d42e291df09121d5c2ae84a3240502fe1ed82032152290a004c0bd0d3600240fd812701da088c1b289890406287437581190a2a06b40ab80bf13f60434024c091011e06b40248afb0436071c0d587330b6a0f0c8ef91bf091215820abc203143a04641d485ad037a075c28b8412821b1c043af8e90817b07ec04fc9d107461f7c4e8409d86ae1572004c0bd035a145434d81fb024e088c04780910356159c06680091baa235c04e83a7139902764e38e5f06ba244c1dd89cf12be2bec739832b1d0e0274736830f04563a143979239120d027610e82570542494c4834009819a02f411181fb021a045c08c81cb0a3e37d404e8ddf041a06ac6eb808f0322271c4e6835d1226273c4af821b1bca027c11d8008817b1a6c111808f0356080c47a8567019a02f408c81cb0a3e28745e38dd7178a37d41ae830b122607a417f83af12be086c6e88de5015a08e41cd82c1141902f60d6869b0356088c0fd812701da159c0668203115e23d40478e5f1baa02fc05e80b913f614841ae83af12be05640ab8e730c0208f440884431d02135448386570025148628a8127035a28741d3c6eb1d0a027438085b507863ffc0438c2c844707ec34d87ff044601bc04b85b110e6142445f4223824e07ec34d81ad11a61abc29086ed074e1a2411147ff8ae2150a111c7ff120e03b411185438a86275a483ce83039637ca3ffc7ff0ae22a921d3c69b03f61f741d389af11eb080c4f34521835606b447a8521117d23d609381ad008621f445f48d580860bdc21b48d383560d5c44988bf8ad6033243dc87b08c2116c7ee487b9fae11b47f642f78b620bda40bc5c506ae25f40a045898b12246a409c5770025049e0fd812713a21a6c402c9ad07461f7ea518012824f1a6c3ef80cd0b8a14cc09387ff8ae2150a3efc69b035a15ac27f857b0ace150a3eec3a70aee2b223e9c79905ad07ee0d585c703f60f9c16a47cf8356171c0fd83e7272649423d7c7cf1d311cd6165826505ad1976387949a8cb73f1437f46599f3a116c7d4445788ae19722bcc4570af111d622b92888843115c210444388ae110a031c47500c518c632c806288ef11dc031447388e6018a27ec4fd00c515c62b8806288e311c4031446f88de018a23dc47b00c515b62b680628ad715ac031446988d2018a233c46700c51186230806288bb1174031445b88b6018a23fc47f00c511f623e806288f311e403143a78cb6018a197c32f074d04462d381108b830d6c31841f9957607e21b4c0ff06d1073e1cb81ce897f19ec40943e58b820f9209ec13d097d0916132824483fb30ac0fe44b58b8a12d2343c5ab0d0d18ce1ae89628b7716ec39a44d98b76136202fc05f0c6507fe2da81fe8db3155436c47a9870a20123d2c6170fbd1e8e2da94868f3f2f0c383423787b208da02ec3b100b91db60c888d48bbf002c2ef474f884a2c8232ad05d2942127a2bdc357274515ce30b89208287005c0a1446d88da018a279c7a7003107362b98062824f16cc03380130ba2018c2848655039a16e40938817098623ba0e6c5b300ce153438485090ba213e403181730f1621ac97b843f0c8e0c8c0e689730dc241543988865104615ec6b684a109e607a46b284751d7915ee66c847517410736261852d24aa07322a6c509106248140b485b88a8726fc1018a3c875f28ac10189b6874f3b0c2a48ff4843f15342d041f189360e9427f893e82b717142a1409980261a9c00c815b09fe018c27c8099074e41120adc099064a00643d382110b6e004c2e885d70b8a1d74066818917ea1c8438b8883110e264c85787b102b607c4763899713560ebc34186a709d6233c2bd854e813300643d389970026087c4ca865700261a9c1088993133a02641ee86830c7226aa10fc99b00261a9c00c87a7132a0edc10f9451142a47d43ee474d898e35b22bfd0c10afd1cee759819d1b3d1ace2ec91de8d23192c03d85c521e119f60e081c30cd322fc4e88201137117c6390827e830f01ac86c9139030d0b3e86e85d3273a0b3a2f4c1b9031a00622e4c1b112450d662cd85970e4a154c1ac45c1834a066c6b345778caa018a26cc6ef189d127e3d2849f00c512de25b8dce854745441518438893b00144058765098635b2220c44100c5106e1c7833288132cdca1585a28103) (ReplayFast.packedGroup 6 0x174c2e28342920f4df447fc575003123d69e986a7216d0dde52a837714211aee2e2850924c2123c38340958b6202544468b7a896f1aec25b84671fa523ce00980ed0d0227144ee8203148523a6679827091af077c3eb48d39a9e018c72248b18ae2275a307c60f1b5611a47e7460f80c6116c6da447d8e4a4b6223bc5cd0c1d11c62f0874b002a441a237c47708fa11c42378d9e88ef3e5c6ce84771f5911f66cc847d1f3121f69e88079032d21ee5618ac927062b1243ad2d91eb637248504827988e018c28b48059d52359412a8eac8fa707a476247d1a27e0b2a3e7cdc904c51f367ea84691b5d148639a87cc80bf1d0c78b40298a42018c7f08f7f1c86017c8bb80288f8f17143f180551125102e20585a08eb717a4753849e896f1aec7ef428f90f631e413f41a3834612dc147474b8bc610c4255473587462512395c4671ae5145e28b8d74839b073451e46ff8b66035c0ef801881af05d41ae80d7036d1bae1ae82df0766179ca3081b7026a2d8236ec5e718f224ca364c5850b0e46742ad46659a16199235dc47308b63fc2357c4fd0d4e15dc126440988823faa0b0c16101990c8e0c48c8707c2171c647416180261a9c2b581610cf6243445841618032209c0b0420f8a662f8425e85c7038647846b684a70986083c5b9895312960c8c204414d84ca0f8c83988e8803f00643d3814d0d5e0b343368c6518ce007c4cf93a71355007e5358a9f151629944798911003e2a148398a268d5f1adc07887d713521a9c72c466d80321e9c5f844eb89d213ac71d452b8a56519232dc9990a921514760462b8c5615242a28e108c5739342a38e128a5f06144b2452180c611fc6f9451f9b8e11cc6d9451788e635c224cc4991c8211cc724449988b6119c7214423801200f469944139c7e1cac71e4401913a09fa1fdce4b1ca6117472343d3a8c609fa1d6d02f1daa09421d3c0db019903be05580ee86eb09ac13280d286df119c22d8fe2865f1d7c6dd85451b9903be26384aa814f029c8c9817901dd0cae2e28d6c864303c4077807129850c3e0098a550fa227aa185c3eb137a1a6c00c820513a9090619f87f88227044c2a3824085ff35bc0cec19d1d25066e01581a5033635a2177c74b093d0b3e2db80db1ffe0332095c3e302550a7e27d86c8847b17144c4423b8b8a03344a485c713a20f6c2e280cd065a2204438823d0b2216142c7856b0ade13fc4cf823b14860dec5fd425f8b5a26e211eca3b0946171c4e883db037e1714066823d137216b400986a709f60cb444088850fda1dcc4a3423d8b8a033406d856f133d08ee2e280cd0b1e036c4dc8de320c21b8450e813904a106ae1da8d2e8213158424481408013002400940fb8bae3fe4247858f24c102762d8875d04750026004807f013a195c0d580fb1802006c244849303cd03ee004807f0356101405e409d813a01fc0d6800908b206aca61835f01f62a8455383d312021c443ab8aad110213d42998871155e503c55540fb813a002403f81d7011e02441b081ab06be06b411e875d077204c42da8bc105da2fec2eb82cf23f6471c2c786df02120fe407d423d93e641e44f2409d80120d8451389e30cae01fc0048361013a288c11e825f0036300424484ff06be06ac49781d7011e02441b081ad08b2171427a80bd112622441fd84010a221b743ca821b0eb602a49d486bb1bf9097e03f81ab04be122419785610199097e0a08988847b1a2400d409d80fe023c00481ab035a0274600822b019a0cbc8cf868924f908ee1dc82cf0bad08ae244848524f901fe0048361035a11640d5835f117e13d4115823b047a01fc12f857116762d441ba9033166a2204438907506dd097e2b88ab480ff002433388bf045608ec31884f506c206b40d5823d0e0201fc8ba8e8c80ff002445f822b047618c40d5835f298606b427a8361047a15c403f829f05521ba41778b570e222e1444187c704bd0a7e0048667117e08ac11d863109ea0d840d681ab047a1c042029006847b16c4817850912ce18b211dc22b0356002445f84f506c206b422c835f047a17142bb8c27154e2be411d8b06847b1b8481781f68477418437488750ee21cc438487110ae24814581422b835622fc11585c50cb6002445f8587047310147ff422b8b8a4bdc2b88a5883cf0cbc06640098356079c00492510f9e34ea111c7e71ffd079e048800902660b52004c69b001220144e841d7838e071410d4127912a0b5a024c729247100260eb804300922d840d580090092049c82e80cd0932079c84782d5024e44fc390833d0e69087661682d6841b0eec61641fb86420b5a0ebc1d70092199a0ebc1270092002482e810c824f01242e281ab035a205c06b8fff03ae010c09384d1083e21ac3c5843b29a2143c2f082d702b21d7a0ebc5c500920024333810d1f8a1bfc0d5881712de035c7ff85011bc21d7c21187d2821b043477e845b1de905661e186df1859049e021887c821b119c2398ef081f33ffc06bc5870fce3f144494049835a1a6c00480910092033406b80f907b6279c00980cd220a28ac1ae8a1d0e1e195c196802b11061ca43b8823324724ba476b82ef1cc903e61d1865c81af26e433689b706ba268a05fc6b9170902f62e285d70ba612247944049817a004c0d58533037e002434d80bf147603e42d683db11fe290c0248a2b0e22))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc4fc83db0b4e1b9c129886f20461d5c38481a113ee194c4cb817506be24b440a41db813a03341078a01048a272411b89f907b6169c373825310de408c3ab87090e7216dc72a8459008a076c380826704e2477c1af879c84e3099c2e286f70abd099e0ba91b083b7045448a81da84a7378c3b189b113ee04541ad81db03062f3c1684237a066429c11b4245975a15d44cb420f813a03342e2824513924ce42b189f901be0f54009820f23ba14ec4ff420f8b62466c99c8067041e1402122c3db0b8a004c12991dd13fe4cbc1224253802615dc8f084f9130109468f085c502ea0d7c7bb9205036e191c31b4245a81e0a9412989f6834317141c5838d078e0f7c1f083dd13ea27244fc871103421d743ab8a07110221c411b8a010b6214242d084a109ed08de2ba92e3255a265c4fb937d136106861ef89f50b8a4d04500857110920bb419989b1140e27fc1d894570025027611b81a113f609144fb825113924c9c440888710e21ec404e8997066a094e5f189b0813b036c1b08139036626c40dc809d00d6281c6f186e1063a0eb2128c70f034227ec1f085c7097a094426f94950f3e0002128c56f132d08de2b38a00834314840d089f707d61a6c5f189970ad228020d0c56f132e09144fd869b136208dc4fc81a11392171c0098331111e27d40a7870a848b09142b7899701b626c41d48251140e16bc2fa828513924b744fc42518ade265c9a184bd13f224044e442458dc21ba40988a06846f26c411b8b9f132d08de96e82f5139107ce0718a0a83a327944f189af20f227ca04ac06b012907160718a10833719a400c417b81c626cc1018a0c82c71d7434d413fa6fa01f2000c4bf0d3e0002057c13f015e058c49f804d087a185c023840082c70c7c42c85e8815f04fc02383b302c60da449f8139290a52ac18d8391072602bc4908573080102be00c8527127e16c40bd81c50b9612042d0819b03a2156c3c08015015e447488041d1864606245c9818a83373ddc0cd41c5a336477c0c4819b8e4225040cd417b976a123c8ef85f082c716c409f804707660c6418f85e905c2149446a822b091e1aec8cd80cd0e421a8c089413fa1d2202c09f8301060617a4128848f06ad04fe95782cd21d21adc466813f26823324426413f8766091495782cd21d2011c35b88cd027e0c8c09c905701f6075c426413f80a640dc00c4053872a3ba2023c3b303a60f7416f875d027e171402381cb000a43a40b185b10a121a7c5f38053043d058e16f83dd06b60ecc1668163038a483c0bd8183109a071c89141cb85be0d6c1d994690e7d07169e1825282c7165c2cc859b0a1e0e6c335852b19e5011e09f85c503a61d7416f835b0766011c0b182cd10ce07149e1825309361424287806d03e634720e2c3dd06b60ecc90789330e1a060c2ac849b131e4694710416390ce074c3ae869f17ce014c09f804705be0d6c1d98163038a442c0028736838b0b7c1ee835b0766483c499870d0306156429e849a82c71adc4668fc0808f074c3ae82df0766019c33380470d3e2f9c1cb80530dba442c9e1404783a6199c033813f2672045402380130eba0b7c1ee835b07660b342bb8163038a0434133839b08aa19ac1468cf3096e1b840e5920f0f92098a0e5c26100260b1c35a81cb1fc23f442778e428397072c6ff8df909de374a0e5c4bb137a295450881bd1bc60744354823710dd07169e186dc82c704540e9804705be0d6c1d98e21052a213402981cb18a104fe16f835b076604fc1228162827f04fc1ad81d30bd20d6c1d98e210f520b7c02093bb11d6213462081c503ae297491485e682c7074c09f886706b60ecc7108115008e004c3ae82df02c604341cb8295109a15dc25b81cb982e33645e684bb039626f209fc2df06b60ecc09f824504e10e5e34f8be7096d09c60b1866704c64dc43e4806d0bcd099e677845b19b10916405949282c7114c36e413f822a074c023875d05be0f741ad83b3027e058c2c685b10b9a0e6c44f8867093e125403781f305a2263c4ab41f3859a263c2e0416383a6058c43382cd076604541ad83dd05be1d74023813f00261adc46681f30386166c2ca859f1a3203c488c865713c2038c4e341f383a6219c16682df07ba0d6c1d9839b0cd6099c4628cf3064224fc88e81f30b421b5407bc52901ed07ce2e5849f09ae20b44874163876604541ad83dd05be074c3ae8047027e1a7c5f380530736058c0f98cd2843f102c10f41f38e5209120b1c2df07660f741cd835b127e219c0f985e10e52243c1a881631a4107ce16f83b307ba0e6c0e9875d06b607cc122c16305a107ce91390e30c92191c09c812d0a52483c24d8495105a061c2e589ee827f0e641cb8005063604fc0ecc69f17ce331a09fc2a10c360762023c2df07ba0d6c1d98bd901b250549f28047004a2bec16691970e7e0c6c055827110ce170422a893f0b16164c033898f09364f0c49985590e5207ca08ac7cb0b6e09140e083b308b204fc1f683df0c72045464d937d1caa084448684050df91f2e1f687cb1caa02d4108890713aa27744e583d90eb22204009881d0d0d241e22c813f07b6241c5098a4f01c614ec00947cb8eba4a5435b8fca8dfb0064166869f279a47545f3910107ca42fc85d86fd144904561ef835b05be23643e582cd022a44843508be729fd24369be80190b6e) (ReplayFast.packedGroup 6 0x36a207cc175102d03967d187a51f29034e0ba80d30012218a069c1750282019c0ba871b0aae154488380150016199c24f80b90362034c26484db1849034e75384390e9614b205cc0b91a0611fc5ce40b988f611e45d04037806e4d0c12880b8806f03e401b875e8173019c0ba80e50e0100de34d85c501f205d42da87430e8a174428080b901a600dc085810f23f611444494037808600da087c5110216378401e814b0845034e0ba81b10622199c964933123f6441c13140b981f217142da85d10a021d0c34d92dd00ce05d447e85090c5a02e497b86ef0dea16e438d8fc5240e046c32f801500161e2c252884b046614c46b68aa90d6e12bc0699185104d042e033817501cb0c440728f6281f34d0407c835d03b61c0207cd25d01db05d407c40e78dfe3ffc0ba835d10c61bfc8ef85610e32253428080e70dd61d7a073c24f0f4503960ba85c506ba218c2ae85970ac203e44a68315250625b41ae86b7219e038690785e707121d7c33c819e817317141ae817502724bdc43181b4815f004c04ec04700bb0ec4619887710be207c437882320461a042d681bd09464c8427d86a7055e423417c92d517ee4c3c3f886c509e202e422e854b00c203948f48442808f02744ea80e71442038451d8115137a22f40768a550b5e011c51790331102221c3d088710f62378c95686e1149e02bc9da8d9700ba4f2a057c0e71442038451d8115137a02744ea820100320d8409c80af0a71011e0738a2101c2011c51d40ed81ce28840708a3b0eba20fc1458a4e81c3042c4de809d13aa039c5108911145e0e8c07683cd117a526c32e938f0cca1c2406687f90ff61eac811833f0f42293c2d492430d9e075400c811701421e440708a108217039c510937d00320704076809d13aa4ed4517810b14aa1ccc08787f9271e0e844ff90730026249c508410f81ce28849be801902162954399809d13aa03b49da8a2f05be4d3c06683bd03821eac81193cb03de4cac9af814f01be1c243528307021e0de446c896904da1eb41b98129033e3d540ff410f813a275407687ab038a07ba085c0ed013a27541e68ca5169a090452740ed87d6039c510809d13aa03b4102937d0031039e04e89d501ce28ec08582030615042e07387f51475039e0738019021626f40878a5509ea0d0a087c09d0ca62752085c0e70032042c175809d13aa395422c80450ade03342e286f709ea29543748013021e2ea4432886f0e7a27fc44d89eb10621c24974410f81ce23e400c410b813a27540738019040226f40e085b71caa1164022810b0b8a0bac37b810f0026044416689eb142215d432b86a9149e093427c91e082230c3c4ff410f8e662f0413e85a1053644f2085c0e706860062073c09d13aa039c5278bd1137a042c06685f514aa4d0c4808a2e8217039c5278bd1137a13d452a907904a228ba073c2eb013a275428a80e7145e4d0c1af8a550e020eac962886f2046042c4de813f097e1a7c5f68b848217039c517934314aa0eac1af92c510de408c1ee851505d602744ea81c90ace03340ba80fd036e2e1401f87090ecd039e145943f14a9027604e8a2f267203340738800813b042c51080e700320b6c04e8a3b042226f408784bd27d62952085c09d1476011c51783b301ce006425e8a55042226f42d783b117c2530c03880df0b8e070c1ea8575149e16c408580cd23c2142427c922d00264d6423284bf09420b342d08005234d042e2d8853f050a062c370850d025a14da073c09d147612f452a8211137a16bc1d892dd175a28bc06680e714420d840578111050a293c3708c2e81cf4b74517809d14760f545d680cd097a295410892d31379027604e80cd1002027406680e714424b743228a2e813b039c5109339145e04f452a809d0216006209ed339145e08dc50887890dca00644de82071165039e073801925ba28bc0bc80cd0f1204f20bcc0e700324df464b89bc827b08dc508410b8f120dda073c0e7137a2f8c47c40e7879e039c52a8b9f0672033452793390df228bc2d18013066205e450840e7840e16bc1e783a30d9e0ce4463810b149e1b84817865d019902765c18c6b137a529452785b7019a142404e837d0ed2380a04ec5b7042a447409e942d213900ce04e80cd02da27ec01989970d3626c439a80e71402083c12189c912220b644fc89f7048a1a2c4fa42458f221c24a4d4243a5ba3d044fc40e782da27ec01989970d3626c404e80cd01ce083e10189c925ba1e2412289f881cf0274066816d13f600cc4cb80e7107a004ca1c89f681cf05b43af820e806705b44fd809d019a00cc121820513924ce44fc82071362039c122c9f5046f0cc4009403382da27ec1e78033139208dc5038ca5169a09045004237806627240b689fb013a0334121833f0ff208dc9c742438aea2802019c16d13f60f3c04e80cd0066281c009824514020ce44d883c50dca090c4fa833113f1091600986a7204208de47082b90e6900ce0b68033041f0274066820f26822802107c16d13f6083c503945f013a0334962886f204615d44cb869b13620f3c652820313924ce481989f8841f027406681db8b6a3ffa0d0c241282505b604e80cd02da13d4503416d813a03341078a01048a272411b89f907b61b9c2d3825310de408c3ab870903b626c40d0816d121e08040ba8996834326c450082451392)) (q (ReplayFast.packedGroup 6 0x3e8c05e84890ac201b40728009042a08dc3978fa9250646cc7d28fa70d7a004a11bc4891126143c03680e500120c943038f951d5e3dc401d825723ca1cbc3e08fa92226176c38142158912031c10d88930a1e16642b0806d03ae039400487eb219e0d24135829d02d503b624480091e6103962e285b123c21424435887324c203b404b406d8b8a01b48f0886b083d01b6021806d0c4a5344359406d8f1a002479885c50f1a106400480e500da0ccc42c816b8e5e3ea2036c4190b8a1e3400480e51dc6010c10a8d3b012e1dec0b58e3500da3abc0f48f7104ae271a093c1270ebd081e2b0863b0b8a22420ffc20708f207fa103c20708c211b47e84207840e3f6a10ac00d002a025a107c4671f29081e22d8fea83ff119c2398fce83fb12cc02341fb94c626b20f7c6170d65076e339826e839316c417b80b9001a1eca0d6c4fd002505062d981c721250476284926082333ddc08e862c81af477c2da85b3022e477c8f080d70392175c24f81ad034e050494191df0b66011c08c8fb283b3004c27d804681af035c30d81db03b200248ef85b30b6a47840f78d830d4107be3bf81d881af076400481b323be16cc8f080d70b6a045c0ee84950299076e8ef85b30b6a045c8ef85b523c21c040ec8009036616cc06b81db092a07762ac827e83b716d43809175051d07660dc85d7080a148a0eac8d113b907260268e70838b175c7ff8487114506d6316888b12e506967f984691b81067e01b8364829b067c230814c833f3e5c22d8fa0833b414c13f418b8c8e0f4a0accfdf08da3ff20a6c46d1f2904f677d84791df9040623084671e0903ce1dd882f0f45024e2c585930ba61ccc3af858b0b26174c20280930d6e2334665409381e60b3404940f38b16164c1cc859d0b32174c356873303b1024e39985930b164de203dccbb0a8a333a03bc013135e02744f94053a7e617ba00ed10f24dd00462db83c107ea014c00e83c104ca00441f187bd12150046029801d078200440e092450bda08248854053827e0b341e081c107260e34029401d827e0b34008824706c601ec00e825d027900761e085b707ea004409f801d001601ec03b86f71125007600e890a80a70db4132889507361d7c668401d80220b3409f825d002e4fb4288810101fe014c92283e30f0e53041a0875f0f6e0072029c5c50c92192c2b24011827e0044279401d8ebe007a008c13f00220b341b3805304ba007442987b7220206249a08752803b0b3400e875e80a7004409f83c1012603cc8e4806900de04fc166801106c6033412e87a700320534393805311e2383c2778eae82ab3a4c2a38ee2829b0d8c08940f38022024c09f85b70b8a03cc01f86f70aba1e0c8ef40f387824c12049c13f078209742db8bb922f90076008801d04ba03cc358813f2282024c0378785112503ce358813f059a0d9c12e809300de04f200ec01d027e0044166836711ee0974079813d819a0624390811281e704fc2db80f30c2a48642e18b3711c503ce2e28733027e16dc0e0817904f22cdc7bb8781002a410a00ec13f00220b341b388f70032097413985b7029a007413c9255085a12044078d8b23be0d9c06681890e421b1c079873b0c5e3dea00ec14d027e0044166836711ee006412e8273003a18a42f0863d0c8e1114066818901e725942fb873b0a0a1c3c3038eb71b4a3dec0aa8b76803b053409f8011059a0d9c47b80190e6609742db813d0b8a111c0ac80f3003a50920acc5c50e6616dc0e086930a1213649bb85a1023612a40ca413d827e062409e414d827e0044166836711ee05340c588b702b1062e0a6813f06ce18f40acc50108dd05361e0827917120a8a008c0111e560f8c1328011029a05643a8827b059505660a6898f027e00443c383c102b22e2411f925b00f214c40bc4159827e238a0a6c0112702004409f82cd06da0d5420e88f700320f0439981c104ca0f8c31a832504ba09cc0c5814d0d2608cc0ce8159054218a432088970cf60b2c06688431b1621ec0a98eab1d663584751860716ed06760e080110e6604fc1e0818b029a0b341b68355083a23dc00c878707c609943718c0924b614c4177813d0b96210c43587d083173cac008c3c10b6e00441fa41798936098a094cad508e9032e4a88b8f1745004600880cb0ee900463d3813f003209941f183c104ba16dc0f180c50252214407f88070022033448f82cb227e0b3409f80190ebe0cbc0d2876c82530b3409f836d038209941f183c10c6a0d541a7839305ca053411f8179044e04f4037812882f30f042db81e3059a04fc1b688c9027b0bfc07394b6825312d47ab41178f2a4902088c00b10fd043e22080cc81db069c9f3407580ea4422073c1a50339035e30e87c281a715dc9df40c78a22224a03ec0c701a61d7c01b817507ba06dc07e8251011e02442e0891d05ca0b4403e814a81a70d7c3af40c7806e05d416a835f017a06da01bc0d700ce034c01b817525ba17142e680ed0012218c07e92f7112600fc07385970a22269c0b181fd03ba1404333810d018e50ec08787dd022207dc31886ca82230fec23387d2821f043432c8eb31c7207a415440ed81a6140406b8175036e0d7c01b81fa81af4d040ba80ed059e3ffc11181b1036e1b2406b871b2662441a07cc47f00c63f92069c17501a603e40db86c923bd042e23d846108da) (q (ReplayFast.packedGroup 6 0x29e35b88cd202901a603480a684433a4c0aa854909aa088417b40e785f2077c07382f509123ddc1a142f9a3c20d0a17bc4d700550bd6a5b82fe85df1adc009870f05cf1a9c7e442e5841e0892170c56d019902e624f80b907490b6e333812c85a70b4c454879885b33cf42a28f30858b1adc1628bba859713a42778e36858f23044dc41298c2204a44c142af8b6204e4a3542a9a5a62732152c567137d09c61b78fd908e63fd20a1c14308fe201212cc25904e1091e23d824708f215246b2413d8372010c6994101820204f2151c38f0ba10a762e2855d247a157a08fc1b7023e06e2147c9af138e25c44f241ef874a125c02681ee851b16d48ef428b8eba175a142c0bb074d09ee2a38efa84e3237c6bf426d81fe012c012421d828e45ec1d9903883ff1adc13641959ab2119c6ab41439ac611cc6b2412d893e13fc0318179023a04b44b985090b6217140ff84a5094e131426381950286112c09d8e550ebe4d020cac11d12e605e488381950c8e252c3168bc123a2012c9a08745043904b64b986f30a1216c409681390f36254c2e284ff111a199c0bc827103fe018e13d847f00c6336213dcba108e62e52138c4a5094e046c225802484df16c409688ee8263175c3448667076a1234098913504de0334138827a83474ff48988361034509ee13c856f295200649fe836120ad09e62b380af94b602bc4df4271876a175c89a826f019a04fc400426f8b8a056c2e9921907ba1b242034131859a46e417681310b8a2a8c4668941202909b6466880284d74ee456a8982845f0b5c11782d484cf26744d58903133d098e33e8c4284a7267c5e089aa84a3277405789ac821f0cac087424f8b66130c23e424788f211ec6e2424586da1a541b541038a12040a121c75f278a0db2120c2e7023503e607c851e83fb07f422d87cc83ff11dc2e940bd9026102202fc667017a017c280809b093d02f602f850103fe035c32a405f817a101428094670b6241dc1ab805e817b3bac41285e8807702f401d42378e1e0dbc7fa422d845a15142a38ebe845b133475d42258a2e11fc0318ef4839311fc39541119e1a11fc6bb40b98172044488640b9844a183403385090b8a16c405c85a108e210e4490800b0391089671384350dda10dc2f088a5074908562e285b11119042e085860e841f19a45f8420787da11047fd41fd8f9a018c6dc41a3a0ae518a0a6c003087e17142d9833300fe14244398f77166e019c04b40dd80fa171419982ed0012004c35b88cd05a204fc03b86571f710236046848f01ca01f42e282ed06660024166869f002612fc06e937d00ee195c7db40dd8e0245d47e1408d80fa0244001843f0b8a0d5c2ae81750b8a17441ab84950bb222742ad407d800610fc2e2849306ae01f203fc07f0006199c04680bd817a116c7cc40bd887e117410740a98b8a05bc06e40978b8a1dec2aa8140811b010c21d90530f4a00dc001843f113a237413f406da3c24d042848501007f130c356403b812e3e8a001c06d017a00fc046814d08e607f432784950c0a17142e885b50b1a162c06b85d701ca00247da8fb30ab21c0487181b305d60494311823f000605ac01d8855044a1eec88a8421034602a419383fd0a4507f60cc80d7243607620a6c08d017a00fc03680091f2e035c0048f9b01db1b0c009408d80da0234076814c82d700240d987eb12da433a0a6c0091f3103b626a806d00123e52046c5c5017a00fc036835701da00e4245807d8ab615740ba9218807300e424a80910b8a17442da858d0b16175c072800900fa3db40d9877b0ab2023413f862325421c143da903520dd03f6311827e811b066407882d1052621e203ec03900fa125422285c50ba216342eb81a70212023416a871f113a1b6c42687b4811b00e4048819901ae486c05d80e5011a052ca0a8013008e13ec4e0408d8b8a17442da858d0b16175c0928313060209ac046407d812217142e885b50b16002407e807d120a0b34116831312d900e624a8445012217142e885b50b1a162c06b80bb01ca002401c817501fa01f408483e30e3224140a6834502d623a418a896c82d7175c380862708061a620a6c3e311ca1c340a5403981ae0534004853f032200e47d6816b0a3615e441990db08ea2c9401d8f6082d73eec8d9815988d6004a01cc0d7029a17142e880090a7e06443f381a71cf2147401c8475101220d42bc414d8c22182c7b040ed817a00fc0cc806d01ae486c004814d09aa05640fe8fac817b01b4072800900d650ec037808f157600dc04b8207021a126476181e91161025e2398f94807f01b407280090322025c048803d007e00dc0d980bd1cee39d426a84731cf102f629f80bd0c9e03b42ac84b10e5a3e7a05ec0bd0ab2199c7d140bd817a3e5426a8f98817b199c84e8ee51f7a14746f5857c812f01b4004853f0322025c2448493017a069c076cf951f4612c473b40bd812e124c2448009036602f48d4816b1f4502f604b848900123cc4036809701da086c2f080bd091215840728009042a3dc412b872f1f524a0c7d285dd1ee218bc75785ff064a479485f87bf1f4e213c11b421b8912031c10d88930b3202f42b0800903661714199849303ae03943f590cf04d6493c11f86270e8e1a7c166875e847f0c5470542378d7a115a10ac097091200242498fa281db1224249800901da) (ReplayFast.packedGroup 6 0x109c499814a8053003420281b700f243c42f585ed227606e407f840307fa1d7494780010052127c04985cb0b9a00b40c781c317c220342d08513004606ec104947e805b0004499894b04fd00a620281b703b244ec00084811f6900862f293b680030084014800106be06e43338867001a0e9c1ee892d005a13fc3a085df029500b6000835f00524d0c00681a3019a045c51284bf059a0bba000c021001a0e9c3338001066613fc3a08bfb0b8e125c2ef84050806033430b81b9036e489407f818f029606dc038828b005222840d182ef059a089c4ad40018cce00a4006819123ea07644a08001059a20ac01888cd1f1e372c8008059091a3fa401780850efa436c5f4901327fa1d7409840018c062f040004029801a0122010c021001a0e9a010c63d001a008401681b68043199c243800d0562199c24184870516068c63781990c7a490490d8361001a0be400ed33121e100360148667005213d400685b1004647842848487091a014c01086d312e500360148533018600741b0800d280210141ff83f908220714021813100fe0d1c73782d0801b00a400e8361001a01f4747840500ff14cc16785d7038a0364246805080fb00a400e8533080a04c200ec02900fa14cc32784f5175a06e40ec81a3022e025c31d801d025e289404684be803b00a404b863b09ea14cc08b807d0346007425f8a24803b00a403f80970c7614cc03e848d037207640db81690c9e04fc166801d0295025e014853300fa01fc24681b903b206dc0b481750c9e19842f28097017604fc166814b0e3e007600e90b9002502ee01486610bca01f40db817509ea14cc08b81a3097e1c7c51240978052198430c807d036e05d448b84f50a66045c0d181b9175a26140978045012e12fc6d081f713be380204bc1d90c9e0236166801304a22334126407f805201f40db81750a6606e40ec835703de18f403f80bb09ea01da03fc6610f8e186442d4029805213d403f8003087e17142d880230a121c8c7bb81a710c101fe014807f011a037203fc07f005313d4014836106be025c07d880f080a3ffc16793410b0e1c048ba87c7108201da07dc11d01f606c401484f502f20d7c04b8361036a4b7c3f180c3080a0ffc1fc82cf0822088c9a6839b023e1a7c25f900e823f0a2442081d0823b00a40bc835f06c203ec0da84f522e903ee014817906c213d40d48559023a1c04202893a812f00a402ac5b30471012e2e2811d08660bda014c0c30b8a06e40db81730052008c1d98125009616cc29981411ffe154c04b8179070e23ea025c04b0052008c07d81b903e205e48749485012e52aa025c029036e15642a9937d02ea06e427a85c504fe0c5c02a8d8b00ed00a601481b7037203fc06184f50b8a1c040258e55050a04fc097913d08be1b6413f404b8e0203fc0a5804d03ba05e2014c11f036e05cc0dc80ff018613d45d685c5032219d42998029026e0bda014c70102960134022804b288a05e490391f71b1607dc40980291b8503ee280875a812f06e40db8173024a04d41d98175018604a407d8533012e0672094c1c70b8a05e424f85530ab2173413f86d70815047e0db8175037203ec0bc855904fe1b5c2a98173018617142d89341115a071c08f83fd268103ee0db8175037224fc026827f0aaa03ec2d8813926820d1c1fe81b70ef6071c06185c5023f100c20540fb809a227421e40c38b16024c8ef4031919a1adc1d9802326fa033401881c30b8e12f4a618be107c2059464780ad09be250464d8d3d0a26050413c4031819a008c9be80fb07ba4d0c16f82a5076603c446686b7004600c45ff8bfd0736098406189cb0186284c9928a18806322e48a1888110e24ab401840fb86c2033446686b7004603ec3f981f30e2e1c847e440fb80461fcc46680232696017e2b38a3080631a344eb401d919a00c4433872d0d6e0d849be894100be1a2400e811e80bf477c2d981d91f6100760db8173175a13d435b801d221e07f4299801309f203c416881a310f2104c5d288b917da1c44126868115b5010e2eb815b2022088a018c72d0d6e0d847dc4023a6fa0bac28a813900860bd417c802307660d8482b87a9130a023c0eb822b00be107c629826f023a033407d827302e22bec39086a317c20f848cc839b06061c3c73e8df11f3e0b64018812881f70d841d9883b0d4604cc168405f8086008c1b0898520ae0ecc09c82f505f216c48cd91df00be20eca3e86a280bf010c011836120ae023c09c835724c2467c2d885370df60abc8ef919b0456075c07d82f505f20b340b886b7035e1c84351864d07fa04143a7402385ae010c09c82f50b620be413880cd00461c3c02f872105c64df4180949523361d7c9e286f90dbe14e42178481091a04cc35b93450c990c060ec82ff802643148b142f98b9200240d942718b623ffc41e875e80470334011805f808604e4270835d0ebe03ec82b40438086017c09c8271001204f2021c05f00864f142dd84cf06ad09c609c81b906c21d7c13842f7812e15320e4c1c91aea11a477e42718b6208de7ff88be80bf04e4930835700be1a2409c811d00be417400480cd1a66010417b873f0e4209c436886c70c6208da17bc1390a721be42d892610b1e4de202fc139023a06c433387ce808714042d892e700be4f1409c907706ae0d8494092610086415a17ac4ff0af5)))) (q (q (ReplayFast.packedGroup 6 0x74112402f802a0db417d836b1eea0014333801f00c60b541f1920a802b007c33380150b8a481c21f85b30062362c3ed802e8063000c04d402f803e199c00a85c5240e16cc2578d8b093e019c16a8031005e01e42a981410b42131c028836b06da06040f282e48063127c03385b30c8e1c9425284c50236189c2ee8037067a0cdc905836c805f1714902802f06ca0dac9be82250e161ffa017c03707c6091200ad20720ba4b646e480cd028600542a4847308fe36c200fd2550f1a481c00f86431eb647dc017800b006200e4257804b217e10ea025c5c508620aac284842509b500e63128765187e0aaa018d1f700163d6c2e2878d240e00c4a68849d0cc6349c02d902e806313448c391f700f23d6c2e2878d240e16cc2578d8b049e14643ed8c2d077624a41b2401f8f1a481c018801f00724b646e480cd002a11fc492825714be361a01cd2070f1a12bc6c584d1099e130c2d985c50a320bc43ed822f185a0dfc07a85e1070a0cac2d0843b06b2362c0268039288a29441b14039906e0eec1328c2d272600045f088d704b5007e01884c3000a5344312804f101e08c44bc811b0c8e007c2e2832b1062497a00fc0cd003e00042b68160803f37245a984d118aa1e3490382d5045e21d41c583e70072172c011801f041e16f201cc0cd09a2315430f84c30a5a06c40cb820f04cd00c601c80310c4a012661f8c2480631e3490383f10062010e2d991de80731e349038121035a0fc2018d2d91b92091c066402f8c3a0862016c497021500a62d9842521e2046c00b84a5222100860d3800e803b0004033856b0ffe033402581370b8a0bda00ac8050a9237147c482551ecd003e0078015003a00240108001029a033419985b309fe163c2c8907706f61a6c0ab8220804300bc0168021003a02440ec8029001206cc42291a92192075c007803100021d7c92b8745185900c636980f7127e000434d80d501561d7c38e87330b6a191c2d085cb092900b60108001003a02440ec8029001206cc422893f005a432434d8015001e030c00180e5087e08fc0438893018e165c0a5830502d600c438d828e806317748de86b701c100b600e8009036621148d490c90da6075c047800f00023b448678649248a0d141a4802d0b8a039411f890504361a62016c01d001243240d9884523523b4432480cd005a12240aa402d814a0072014c49310da0d5c74b889304f60332010c1d90042000400a869b002600748b18657001206cc0148489005a04240f3402d802a0004384869b05fd00a6004808f1f6a3ecc8d4893f10aa3f6c32480390149008600e8091092621b40108357112603340ec85830cb5007600e843f0006417200ec01d0a02053445f401d902e03343338028802b171c385801c801f007400785c70e15003e1678001002a003c2eb84f909fe12240168047002600c49c283cf262a4f4c33d88f31112437c2da877721ba24f41e189f68063175c00a84ff00020b3c0238013047626e42e9805d0b6a290a017c00105ad00b60668f030a8e3a7a00ac00f20ba0052014c1ad0179007600082d4802b033422088130cce3fda007c0031ffe10fc451400d8b661742000c00d000200544a087210012003c3ae83b91f1a0b34053400f800200740b68013001a033400a89410e420e9c004800f0046017c2b389bf0796296a007c013001e0b14173401d801a000400a89410e42002416688cd050500569a192dd001a000406683a7001200540d581d3001d0056000840326864b741ee800d019a0e9c0048015059a003c011863305be518c91393bb034e0d4a007c16d001e40640098657003a28a434188ca803b004c4848a14802b4d0c96e800d019a0e9c0188015141228644e585f513650056000800d074e4d0c066803125ba1adc07888cd001238ec0fd88b901c60f64154400f938e27cc4d785f513c50006000800d117d0006000801d074a05e427f800f080a100c2e585cd10ba06e40db804d01fe00543e28001003a05e40078405037200341d381b701fe01341d284ff0806172c2e6885d002a052c29383fd0eba024c2f88a33038e14b410f922d015602c41a38a25054212fa00ac00d004643a421e831b0396178c49a880d09562f8400a818e801f000400e83a509fe05e4007802306c24d94874885d2909003e000800d001e4b7425e94950e021c8449d400f8b12000400e83a509fe05e400683a7001e0d7c0d58d2f10ba06e40db80d917620e040268167146602cc07882bd1b16277c6f7400f801a1c842088001003a0e9427f809302f200341d38029037206c41ff83f9001e24eca48802d17821bbc9fa839b0ce21d22016c3a509fe24ec4a590ed0ef201da014c00103e224ea00ec00d074e000401485d717f61204016836106be00bc17c80490086082436b85ed29520072024c00d1801010e1fc83ff0822175c049839b251e010c878800b266252a4693804900ca01da024cbc10ce207d2021c3f90bae024c20885eb008652a44a58749178100be1fc83ff06be0d842eb80930822003400081a900f244ec87885ed27ea0e6c0178be1031e041c9308043a3f624ea017c0ad056e0c82016c029001a4a3c00081b9036e03fc03c913b21e200b40c784bd292a062a016c3dd06a20dfc6974029801a4a3c1d38001080a06e40db80ff00f244ec01485b309fe466c24f85df031e) (ReplayFast.packedGroup 6 0xc27f802c801713fc0038003057e09244bc811b085200b2002c0050006001c27f88a0800b0b5c27f8007000600146cd8fa11f4e004c36086bf1f463e9414a82dd1e6209547b8400585ae0b5400283ed0012332427f8fb1000e000c3a084eb057a0b044cf89a5133a02241e48015052a19ac153880f06061e8c4d5400589fe002c7d884eb0012332466582d705aa001c15e82c101120a4400a866b0856203c00294cb01d206140cb400b85ae0b54004800709fe13a465f8cbd05960af4160885b05220054335842b101e0014a6580e90a5d001e2d98009001e002c9f680071eb2477c0c392508017002400680070006002c00993ed14ba026c0078495084e1adc10b80cd02c215a44eb8153002e1ebc4a18e96802f08044df400b8012002c007801f00060024003800d1192005c91c93ed019a2974315856f0fad005e004800b001e16cc30982a2801b1714004800f0019001e004800f0b66477c0038009001e16cc8cd400780124e44004809b001e005c0058007003a139c87082d70d2e1644027401d8b664a4c15140078012002c003809b001e0b341ef819921d6486c01e938d0c2603040ae9229076e4cf411386990eba05f200bc003000e00249f68a5d001e026c24a8839245210a406687130efe0122003c009001e006c16b8009001e16cc8cd80092722001c0078042800f00249f68a5d001e006c001800705863d347ab8244800f003c00d80cd04e6026c2568979002e002c00a836b06da001c1f182eb04d608bc8ff822c802f003c00d809b092a20e42149229023608bc32683e30e410016002880f1a564aba007c4ff0135002e248809a8013000c005800909fe003c24a802d002a1ee2007c00909fe002c00781211849003ea5c800a8013002c004880f00461d92004c0030016199c0bc804100120084699400b803a002c00780170922199a00bc00105ae005c14d801f8332438200ec01d0bae000c00f87410016007400082d70ebe0b4c2918001019a0b5c16a875f0e6604ac2d9919b050a2564012c00102ad007e333800a803b002c007c4ff0ccd002e001800b001e0e942688178801f002c00080030b6600f40a6800900420e9c007806b084613fc24a81d70666466c26e8593272a0b5416b82970f2e04141ba839b05860562005c003001605340048021074e00745e5801f00020b5c27f85b323360ccc7688c250026150c33d8697047607549e990a70c7d007e00e800309fe1254214800b03ae023c41c8001029a033400482d505ae0ad415d82bd0f2e007c324811300f6041414c8c24803b000c0058021001204f401d400b80020e940bc84cf05ae30b41c1837f00160e9427f800105aa0aec15f85b3003a000416b82d504ca049a00ecfff040e0332005c3a509fe05e4267800104b20b5c61683bb088200041d284ff1b16067c06640038b66002c27f800300520094000919b005e190c32582d7003a138c1788075045d007600584ff004a000416b8697003900be0128001001600bc214802909fe007c16b4025801600bc21484270f1a00a427f8025003e0b5c72a83330b8a43c443e8160804b002c017878d0052013400184ff0c96362c00d800b005e00a4026878d0006192c224842b0c8e190c02880250d2e0b5a012c4ff0b663604881834d004a012c16b4051801600a427f80511b02013a025cd8b00620bc416a804b02ee34ac1b14051805216cc0be8235001600a4026802f0f1a192c001804b0b8e013e3af8328809b18f42419241239d00be005802921d613fc0cc4029805e00a416b402f800200bc037926c805f00bc001800b17f60ccc34884051b1500be005863d0cc2120c27f8613083500a6014800b09fe0a6c20d40298192033c00584ff0b661e342148483099600bc94780290063032c109894f04aa3282014c78d0006002c24185b309fe033c0648429099600bc94784af084e00c4224811b005209a44bc914f0b8e4a3c03c84af01a2012c16a82c3052e0e6c17e840e80631e3400184dd0016120c2d984ff019e032421484cb005e4a3c05b80310199012e1078c20807300042b78160806349948798003251e002c27f83f10e1e0fb40769004805f17149d78447084a1aaa00fc5b302361a3ca5e401d800241da00bc5b30545000e005800309fe16cc31e84830c32046c252901d01d64382001c00b087e005c03784850082469400190f10bc200541184017801613fc24f8429085630fc13a8c24802b0a5414991ce801700547ba801d000200bc00f8017089e11346e481610016178411882cd03fd007e13a82950f1e002c16883b3220e0f7c0be875d080d005e00e8bc10b8a00c433380151eea00bc000801f0b66174c1fe812d002e00e427280fd187d00e614380790316441a00bc001240e44ec2a886470bf61c7ca61829d069e483c00b800b044e0524466818d0fae234a018c01d002a47dc00590bf11861ada017c015003a00bc03c80011eea00c422681610bc218240cb403180aa0072017c5b30472113a00ec01f0cce005400e88bf0b8a3dd42d982d505ae0a54149829109ca378425380f9044a078c017855900f209b48838535031a06e42f0866d0ebe09fc4558056805f06dc38582e4803b00547ba8667003e0074227844d001617841198231052a0a4c079875f01f1007600a8f750cce007c01780370d360d941868a511e4a)) (q (ReplayFast.packedGroup 6 0x150c8b185670cae4ba4066802f0dc2092a01cc0130006011c4d68b8511061fa484581e90a7500de1f5869b007e009c0098003008e0cec4e28733006e0fac34d803f135a00ec0958038807f0fac01383a32146004a01dc03f00760fac34d8003008e004c021805d03a900fe01f804380760e8c1f5802707e61fe402190232642004a021c03b0746276201fc01d0b6a0fac34d80130ba213e447a865722c500ee1f5869b0026000c02389ad0d3a26ca01cc3eb0d36028c05f4037a87226d2017c0130cf6035c27c86cc8057004c10589ca802f4e14019400b8baa2eea004c00311fd001e1e08e03018a4c14022825d0f2605fc46686b700d20f92001c01d00060ccc00981ad0aee23d2001c01d066622fc2d980070006002401b80168013002401c80cc801300742d985d32672004c000875d001200bc4c889ab132616bc1d89321110221c4005803b0d5d002629981de800f13fc8ef40038026010c00486a70006001c024801783be267a003c01312b214cc05485770cce3c32001c043001228ac1ea80130d4e1d6444387b113a229bc9da80cd133e1a6c003875f002e28f442383bf0056035c12586f10006279a015c4ff0ae1005e0a691e109fe15fc3338110801726444d292ad1355001e003800a8013004c01f8009000214cc2bb804b009a00ac3168571002d013600986670d4e4344786404b803a053c8f3804d0e2200ac3338c79009602540e4404d8026118c4e7404b8cce227463c843b021900fe00080130386530c25e821112b214cc0258577009a00ac33386d918f20404788803f0219013600b8711014628dc8ab899c8087010c0008013009a2674353804f0aee199c04d89e5000602048608dc0809f00742d984ff23be1c1c02f80cc809b0074199801d0b66174427c80d30025012e00e809500da0b6a021c01d008616cc0098a2b009201345c890451106221485787d90ee6013c3859251141a037c039875f13f615dc025404f80261a9c0a7816f009e0332026c049133e0734021899f009a033402481c300da085416d404d8ada012600e83328087010c0248a2b141a004c4e8935b110e1ec444287d901060f5c4fd8151009a267a024c0130002002429988cd0d6e15dc33380f111ae3942021c043009200040268a2a809f1c5c0d684410b02153a026c01d0b66174c199800110261d7c025c9190f3101263d382cd041d010e00980430092083c3538009006614cc02583db26be221442f804d0aee06b4362867b0d06094c10089c4809b007413e8bc109f22632025c1df1325012600e8043002600cc02489d1139e25ec00490450d4e277429988850d0606b42bb867e80930074024897b133e28ac38882c9143a2f8c4534049803a16cc02484ff23be173c004875e809300740e085b300ce012422c8e55001200bc022804b009a168489e8198809b143c001857513d9012e00e874d23c1012600e937880870074199801300021abc4e840418e6623b2004c9410011007e410801e807b0f54184403b89fe0a02018c5b1271100be0008098805b058c1674029a6fa00040f0402787b60f3c4e84025858e011a006d02f12e610bc24091d100190086240800c803b171406685c50072007411d401f837a16b4251800f0a821fba00ec01d0b8e007c2e280cd07da450c4448777079e08f44eb8023127a273200fc01d003e1adc2e380f10b8a0e9c06685910b0a163c11d8013119a4d7c4428773004205ec101856b17ee396402385cb0ebe159c1bd89be8043007400f88cd26be22243bb823b0b8a0e9c45a88ba803f171400e83a7019a164c1ed80210476441401287f91052009c4d889b70256007a013c0250ff208ec0108936804b171417940218b8a00741d385c7002608ec9e988890eee080c1ed80cd004a008c00fc93d1369007600f85c5019a00849a78021003a007c5c286b9133d008600f85c5019a171c10780210ace08ec4d2949917c6266a010c2050475007e2e280cd0b8e15bc4c9401d8b8a250200dca3d134a2e7c4df40098036002447880cc803700040c4872107ed005e3888a30802b140405c400f894616fa006c1031125002e97385b3046d00260008160800f171419440058a1a4982001c00300160012001c66700060024003800b001a0e940bc84cf09a20b5c00784c30026019c3188015117e0cac2348cee802b2e840878db6801f05e41d294d1185a0eec0a380130ec218c40ca84691d1500360058007000600343338179099e134400794d105aa0b5c1068010801f002c16a82d7186a0042006c0070006199c1d2400b8b66003427f919b0012003c0068007000613fc016842b00161d040b088a1002a006c1f284b909d2105200ac1610312219c8d8801b0319003e299800d8cce002e003800302f20e942678bc109a2395427f84c3001216cc00785c5001a0b3495780130c621f6c434806700da14ac005831f22ea3eea007c00700060e9427f800905c20582006c00700060e9427f801307da18c435b81a480171d94964821c800b0024002836b06da13fc2d982d505ae002c0068007001216cc0e181c10b3e009c107867b170e138c14981ea801b0b5416b826507c60b7c90588950b261d7c2e74005800e000c3a084ff000a0b5416b800b001a10a400a8663001d005616a83e305ae198431d912b05a641da007cd8b006241cc407400d800e) (q (ReplayFast.packedGroup 6 0x600080050006004c003809d008e26b472a8115016a27343fb8686800300140018013000e027400080190ade03340238be104224ce406f897f136d001e0018005000200642b780cd0aea001c3ae80470026296c00489dd17c24ce406f897f146d002600e8005000e1d7400986a70006011c2518707012613e428485b100020064990869d110a221c50c87730f620f7c278843f1eee053c9e58201138a07041db8115096a087a003c003000a000400c8575003a001442482ed1ff2000c0574005803a00240668003000a011c00986a70016003452185b50e6600444428773001e2fdc21f80df000e16b42d289b9147a07043b79381078a07e428484b523c22cdc7bb85a1043e03bc89e834b0be6008a003c01d0006011c00980050d4e00444428773001e10fc44187e9000e00640058009019a003452187330b6a287400b868513f60f0c2ba8a3d0a1212d459b8f770e1231f40a78263043e0f1c1a5905b1455005e0018047002600143538011110a1dcc5fb800f00c2217c440881d0012003452184a303b222bc11484c10d8a02d401a80a108ba1814328876f102226e486d8601037a141c23a4011803a00240668005002640ec82283c7004e4ccc515400d803a00140058a1d00261a9c00480cd0006011c34085ab281e0eac4379457119e408c50689d1208a1c2c0c08a2a8017000c002800b000e229c00c400b803a001400480cd0006011c009850917c647844dc85010b5a017452193c50df219ec4b98419090208a42ad84d3103500260018801000f001c002870f0006011c06d89b900261a9c846801f110d001e00e80cd0016001400986a70006011c251800909f240ec29d8881110a221c06f881d10e21dcc3d88abb001e274452b843f037e001c0a7817303da00344dc85ad0fda140c2ad8709002243148c240158026000c14f80468023000c0238005137216b400989fb004a262a006c0050006011c0a2802d11b5001e002800b0026000c023853b01be2aec4e881bf207600a412f800680170f1c3f08026800f007400986a70006011c2518006801300744824007910222143f687730a06057c0074005801a001400383cf005d00160018013008e005c0068009000a28c439980030016006400983eb008e004400d89bf0c4203342d685fd0a161b3c4eb87f90ec2070c84b87d5008241cc06f82610566284a008c00d0012001451887330006002c00c8013038217e44eb8205124e284c8398010801b0034066800300162002006c01d000a002c0018509001a00c42ad871b0c76008401b89cf00560052010c01d001a1424001800b0062156c38d80208063111431e8015842a0052010c0050026000c20b8a6c801b4d041f5875f0006002c00682150cce0052006c0392672007401c87330a1216c4001800b00320fac9a0803b051a00342d081c704c6008492b8242804340bc2d18973100e0082006c01d0b620fac005803b051a000c0cd934100721ccc28480190026011c2cf8031278a00343a2813b0cee19cc0ed803d0306201c276804504da0a8401986850d4e3c4a01ec01d240a46fc073403b803a0fac9a080390e6614242d8800303820f142d08031049604ec0ed93812346328c48588070ed500c6284866f0062495c1204039800a00ac4e780378006002c00c8205000a004c2fe81a1136e0ae450d402b800a000c00580190026103450189b6800b004c001800503b24c52011c01d002207041e187330b6a000c0e783e91e55001e0048a5a800b0fac001800b0032011c0098681000a16b400389c50046022c4ee40238ebe215a003c003008e00142d680130d0a00cc33d8023019a0f24192800b00320f0c12586e1000e4f140ef8039006e1034051802b136900e6001800b0116006201bc3c90006002c00c89cd0e2200ae995839f27f1001e001804700261a1401980050b5a002401180cd001600644df808b00710016001804700261a140198681001219ec01180cd0792002c00c808b0e2200141dd802b04964f1437089d7000e26fc49c87f90ffa408c3b8803a8057007400483eb14b61d7c7fc40058006002c00c808b008e004c34083eb07920014514875f13ba1c5442b89c4800b000c0058019006e022c02380130d0a00cc004867b004603341e483c30496001451189d70e2a001c4df40058dc20c9400583eb06ce000c00c808b004603340158011000a066c4d6827713990016377805705d24fd436b800502322592015c023019a002c001801903be00ac206803d0006002c00c8013136a28244738938807b0f24001800b0032011c38a89e907a226ca015c7110006002c00c808b07922734015905b0326048a01bc7110fd21ff401e89e9006d00f600987e90fca219444183c90dc200ee39886bd0ea900e600389d6806f000c00987e90ffa011c34080090cf6008c06683c907de0e74125881914b60ab451440238006002c0118018805f000c009809f008d00260058008804750241b8803c80170f3c01180130006011c0058a490199002e1e7832d11121ddc1e7800b07460fba005c3eb0d36008c96e89b70792004c00180470662002c4d940238026000c0238017003a0fac34d803f007624140498023025626d41cf87de80470fac01b869b007e26b401380130006011c1d780a3170a2204441888510e21dc442f8899138a0f0c01c89b50046) (ReplayFast.packedGroup 0 0x10006011c00380130d024c84442885f0029)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34738 : (runProg 6 (evenMask 217) (s34738,get4 s34738 0) p34738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h28 h39 h44 h60 h63 h64 h72 h80 h84 h88 h103 h108 h112 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34738 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,Z7813,(R u1 Z3 1)⟩,⟨Z778,(R (R Z4806 u8 8) u72 72),Z778,Z778⟩,⟨Z1645,Z6158,Z1645,Z1645⟩,⟨(R u49 Z2523 49),Z7028,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z161,Z3882,Z161,Z161⟩,⟨(R Z1117 u24 24),Z4992,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1845,Z6382,Z1845,Z1845⟩,⟨Z2748,Z7248,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z440 65),Z4156,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R Z5350 u84 84),Z1341,Z1341⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6600 u64 64),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z2995 u124 124),(R Z7459 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z557,Z4649,Z557,Z557⟩,⟨(R u93 Z1486 93),Z5962,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z6798,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3355,Z7599,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z904,(R (R Z4829 u8 8) u72 72),Z904,Z904⟩,⟨Z1735,Z6224,Z1735,Z1735⟩,⟨(R u113 Z2556 113),(R Z7084 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3994 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,(R Z5057 u84 84),Z1146,Z1146⟩,⟨Z1871,Z6428,Z1871,Z1871⟩,⟨Z2785,Z7307,Z2785,Z2785⟩⟩,⟨⟨Z485,Z4226,Z485,Z485⟩,⟨Z1358,Z5434,Z1358,Z1358⟩,⟨Z2156,Z6666,Z2156,Z2156⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7487 u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4741 u8 8) u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u29 Z1502 29),Z6006,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),(R Z6834 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R Z7697 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z959,(R (R (R Z4855 u8 8) u72 72) u120 120),Z959,Z959⟩,⟨(R u39 Z1770 39),(R Z6298 u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2612 113),Z7128,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4015 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 Z1182 88),Z5155,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1948,(R Z6510 u28 28),Z1948,Z1948⟩,⟨Z2846,Z7362,Z2846,Z2846⟩⟩,⟨⟨Z505,Z4346,Z505,Z505⟩,⟨Z1395,Z5606,Z1395,Z1395⟩,⟨(R u44 Z2191 44),Z6704,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7522,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4762 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),(R Z6058 u28 28),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z6870,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3500,(R Z7723 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1042,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1042,Z1042⟩,⟨(R u44 Z1823 44),(R Z6342 u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7180,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z317,Z4054,Z317,Z317⟩,⟨(R u93 Z1286 93),Z5258,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,Z6556,Z1972,Z1972⟩,⟨Z2946,(R Z7421 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z536,Z4556,Z536,Z536⟩,⟨Z1451,Z5755,Z1451,Z1451⟩,⟨(R Z2239 u108 108),(R Z6768 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3317,Z7552,Z3317,Z3317⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4785 u8 8) u72 72) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1582 93),Z6106,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2506 113),Z6950,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,Z7755,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R Z7842 u64 64),(R u1 Z18 1)⟩,⟨(R (R Z799 u8 8) u48 48),(R (R Z4813 u8 8) u72 72),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6182,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),(R Z7036 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z165,Z3886,Z165,Z165⟩,⟨(R u88 Z1122 88),Z5003,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1851,Z6394,Z1851,Z1851⟩,⟨Z2757,Z7257,Z2757,Z2757⟩⟩,⟨⟨Z455,Z4165,Z455,Z455⟩,⟨Z1345,(R Z5373 u84 84),Z1345,Z1345⟩,⟨(R u109 Z2110 109),Z6612,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,(R Z7464 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z561,(R Z4677 u120 120),Z561,Z561⟩,⟨(R u93 Z1490 93),Z5974,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),(R Z6805 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,Z7621,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R (R Z4836 u8 8) u72 72),Z926,Z926⟩,⟨Z1750,Z6242,Z1750,Z1750⟩,⟨Z2575,Z7089,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3999 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1165,(R Z5078 u84 84),Z1165,Z1165⟩,⟨(R u109 Z1917 109),Z6438,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u63 Z2796 63),Z7314,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z491,(R Z4239 u120 120),Z491,Z491⟩,⟨Z1377,Z5447,Z1377,Z1377⟩,⟨Z2172,Z6676,Z2172,Z2172⟩,⟨(R u60 Z3054 60),Z7493,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z594,(R (R (R Z4747 u8 8) u72 72) u120 120),Z594,Z594⟩,⟨(R u29 Z1506 29),Z6014,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z6839,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,(R Z7702 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,(R (R Z4862 u8 8) u72 72),Z980,Z980⟩,⟨Z1801,(R Z6312 u80 80),Z1801,Z1801⟩,⟨(R u113 Z2616 113),Z7139,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z283,(R (R Z4024 u8 8) u72 72),Z283,Z283⟩,⟨Z1193,(R (R Z5204 u84 84) u120 120),Z1193,Z1193⟩,⟨Z1956,(R Z6518 u28 28),Z1956,Z1956⟩,⟨(R (R Z2864 u24 24) u64 64),Z7386,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z509,Z4462,Z509,Z509⟩,⟨Z1404,(R Z5613 u120 120),Z1404,Z1404⟩,⟨(R u44 Z2199 44),Z6734,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3202,Z7531,Z3202,Z3202⟩⟩,⟨⟨Z671,(R (R Z4769 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1554 29),Z6068,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z6876,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3512,(R Z7728 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),Z4931,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1827 44),Z6350,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7200 u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z343,Z4083,Z343,Z343⟩,⟨Z1304,Z5271,Z1304,Z1304⟩,⟨(R u39 Z1983 39),Z6564,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u60 Z2959 60),(R (R Z7440 u28 28) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z542,Z4567,Z542,Z542⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5770 u120 120),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u44 Z2246 44),Z6777,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3323,(R Z7556 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z729,(R (R (R Z4789 u8 8) u72 72) u84 84),Z729,Z729⟩,⟨(R Z1604 u127 127),(R Z6126 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2510 113),(R Z6984 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3575,Z7764,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7848 u64 64),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4817 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6196,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z7059,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z182,(R (R Z3979 u8 8) u72 72),Z182,Z182⟩,⟨(R u88 Z1132 88),(R Z5017 u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1860,(R Z6408 u28 28),Z1860,Z1860⟩,⟨Z2777,(R Z7291 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z472,Z4183,Z472,Z472⟩,⟨Z1349,(R Z5380 u84 84),Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z6624,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7478 u64 64) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z565,(R (R Z4733 u8 8) u72 72),Z565,Z565⟩,⟨(R u93 Z1494 93),(R Z5986 u28 28),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z6813,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3412,(R Z7631 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z932 u84 84),(R (R Z4842 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,Z6272,Z1755,Z1755⟩,⟨(R u49 Z2587 49),(R Z7094 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4006 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1170 u24 24),Z5092,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1934,(R Z6446 u64 64),Z1934,Z1934⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7345 u28 28),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z497,(R Z4277 u84 84),Z497,Z497⟩,⟨(R Z1383 u28 28),(R Z5490 u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2182,Z6682,Z2182,Z2182⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7513 u28 28),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4753 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1510 29),Z6022,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6846,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3465,(R Z7708 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z87,Z3794,Z87,Z87⟩,⟨(R Z986 u84 84),(R (R Z4870 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1814 u103 103),(R Z6326 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u60 Z2633 60),Z7159,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z293,(R (R (R Z4033 u8 8) u72 72) u120 120),Z293,Z293⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),Z5225,(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨Z1963,(R (R Z6532 u28 28) u64 64),Z1963,Z1963⟩,⟨(R u49 Z2902 49),(R (R Z7400 u28 28) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z518,Z4506,Z518,Z518⟩,⟨Z1408,Z5636,Z1408,Z1408⟩,⟨Z2229,Z6748,Z2229,Z2229⟩,⟨Z3209,Z7536,Z3209,Z3209⟩⟩,⟨⟨Z685,(R (R Z4773 u8 8) u72 72),Z685,Z685⟩,⟨(R u29 Z1564 29),Z6082,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u112 (R (R Z2483 u80 80) u108 108) 112),Z6891,(R u112 (R (R Z2483 u80 80) u108 108) 112),(R u112 (R (R Z2483 u80 80) u108 108) 112)⟩,⟨Z3531,Z7735,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1091,(R (R Z4948 u84 84) u120 120),Z1091,Z1091⟩,⟨Z1831,Z6362,Z1831,Z1831⟩,⟨(R u113 Z2714 113),Z7207,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4099,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1328 u28 28),(R Z5294 u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6580,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2979,(R Z7444 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z546,Z4583,Z546,Z546⟩,⟨(R u29 Z1469 29),(R Z5784 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z6783 u80 80),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3333,(R Z7579 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z750 u47 47),(R (R (R (R Z4795 u8 8) u72 72) u84 84) u120 120),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6138,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6990 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3594,Z7782,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4824 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z6212,Z1712,Z1712⟩,⟨(R u113 Z2552 113),(R Z7078 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z3984 u8 8) u72 72),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1136 88),Z5036,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1867,Z6416,Z1867,Z1867⟩,⟨(R Z2781 u120 120),(R Z7301 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z478,Z4210,Z478,Z478⟩,⟨Z1354,(R Z5388 u84 84),Z1354,Z1354⟩,⟨(R u44 Z2147 44),Z6658,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3041,(R (R Z7482 u64 64) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z570,(R (R Z4737 u8 8) u72 72),Z570,Z570⟩,⟨(R u93 Z1498 93),Z5994,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),(R Z6829 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3422,(R Z7691 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,(R (R Z4849 u8 8) u72 72),Z941,Z941⟩,⟨Z1761,Z6286,Z1761,Z1761⟩,⟨(R u113 Z2602 113),(R Z7122 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z256,(R (R Z4011 u8 8) u72 72),Z256,Z256⟩,⟨(R u88 Z1178 88),Z5131,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1942,(R Z6498 u28 28),Z1942,Z1942⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z7352 u28 28) u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z501,(R Z4308 u84 84),Z501,Z501⟩,⟨Z1391,(R Z5547 u120 120),Z1391,Z1391⟩,⟨(R Z2186 u108 108),Z6692,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3158,(R Z7518 u28 28),Z3158,Z3158⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4757 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1530 93),Z6036,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2360 109),Z6852,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3489,(R Z7719 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z999,(R (R (R Z4885 u8 8) u72 72) u120 120),Z999,Z999⟩,⟨Z1819,(R Z6334 u80 80),Z1819,Z1819⟩,⟨Z2647,(R Z7169 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4042 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1254,Z5245,Z1254,Z1254⟩,⟨Z1967,Z6546,Z1967,Z1967⟩,⟨(R u113 Z2933 113),(R Z7409 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z529,Z4527,Z529,Z529⟩,⟨Z1412,(R Z5694 u120 120),Z1412,Z1412⟩,⟨Z2235,Z6758,Z2235,Z2235⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7542,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z714,(R (R Z4778 u8 8) u72 72),Z714,Z714⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6092,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u112 (R (R Z2487 u80 80) u108 108) 112),Z6924,(R u112 (R (R Z2487 u80 80) u108 108) 112),(R u112 (R (R Z2487 u80 80) u108 108) 112)⟩,⟨Z3540,Z7739,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1112,Z4973,Z1112,Z1112⟩,⟨(R u44 Z1835 44),Z6370,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2731,(R Z7242 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),Z4147,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1333 u28 28),(R Z5340 u84 84),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2030,Z6588,Z2030,Z2030⟩,⟨Z2991,(R (R Z7452 u64 64) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z551,Z4598,Z551,Z551⟩,⟨(R u29 Z1477 29),(R Z5848 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u44 Z2264 44) u48 48),(R Z6791 u80 80),(R (R u44 Z2264 44) u48 48),(R (R u44 Z2264 44) u48 48)⟩,⟨Z3341,(R Z7584 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4801 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u88 Z1637 88),Z6150,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2518 113),Z7003,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3614,Z7789,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,Z7835,(R u1 Z5 1)⟩,⟨Z780,(R (R Z4807 u8 8) u72 72),Z780,Z780⟩,⟨(R u88 Z1647 88),Z6162,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2524 49),Z7029,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z162 u8 8),Z3883,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1118 u24 24),Z4996,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1847,Z6384,Z1847,Z1847⟩,⟨Z2749,Z7251,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z441 65),Z4162,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,(R Z5356 u84 84),Z1342,Z1342⟩,⟨Z2083,Z6606,Z2083,Z2083⟩,⟨(R Z2996 u124 124),(R (R Z7460 u64 64) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z558,Z4650,Z558,Z558⟩,⟨(R u93 Z1487 93),Z5964,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6801,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3357,Z7606,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,(R (R Z4831 u8 8) u72 72),Z906,Z906⟩,⟨Z1736,Z6226,Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z7085,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3995 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1148,Z5063,Z1148,Z1148⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6430,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2786 u120 120),(R Z7309 u28 28),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z486,Z4227,Z486,Z486⟩,⟨Z1359,Z5436,Z1359,Z1359⟩,⟨Z2161,Z6668,Z2161,Z2161⟩,⟨(R Z3049 u124 124),(R (R Z7488 u64 64) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4742 u8 8) u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1503 29),Z6008,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,(R Z6835 u28 28),Z2329,Z2329⟩,⟨Z3454,(R Z7699 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z960,(R (R Z4857 u8 8) u72 72),Z960,Z960⟩,⟨Z1789,(R (R Z6306 u28 28) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z7131,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4016 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 Z1183 88),(R Z5197 u84 84),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1951,(R Z6512 u28 28),Z1951,Z1951⟩,⟨Z2852,Z7364,Z2852,Z2852⟩⟩,⟨⟨Z506,(R Z4356 u120 120),Z506,Z506⟩,⟨Z1396,Z5608,Z1396,Z1396⟩,⟨(R u44 Z2193 44),(R Z6708 u64 64),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3195,Z7523,Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),(R Z6060 u28 28),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),Z6871,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3505,(R Z7724 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),Z4911,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,(R Z6344 u80 80),Z1824,Z1824⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7191 u28 28) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u39 Z320 39),Z4055,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1287 93),Z5261,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,Z6558,Z1974,Z1974⟩,⟨(R u60 Z2947 60),(R (R Z7435 u28 28) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z537,Z4563,Z537,Z537⟩,⟨(R Z1460 u84 84),(R Z5757 u120 120),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2240 u108 108),Z6769,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3318,Z7553,Z3318,Z3318⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4786 u8 8) u72 72) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1590 93),Z6114,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z6951,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3568,Z7757,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,Z7844,(R u65 Z19 65)⟩,⟨(R (R Z802 u8 8) u48 48),(R (R Z4814 u8 8) u72 72),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6184,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z7039,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z3974 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1124 88),(R Z5008 u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1854,(R Z6398 u64 64),Z1854,Z1854⟩,⟨Z2768,Z7259,Z2768,Z2768⟩⟩,⟨⟨Z459,Z4167,Z459,Z459⟩,⟨Z1346,(R Z5375 u84 84),Z1346,Z1346⟩,⟨(R u109 Z2115 109),Z6614,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7466 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z562,(R Z4679 u120 120),Z562,Z562⟩,⟨(R u93 Z1491 93),Z5976,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),(R Z6807 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,(R Z7622 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,(R (R Z4838 u8 8) u72 72),Z927,Z927⟩,⟨Z1751,(R Z6250 u28 28),Z1751,Z1751⟩,⟨(R u49 Z2576 49),Z7091,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4002 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1166,(R Z5079 u84 84),Z1166,Z1166⟩,⟨(R Z1920 u103 103),Z6440,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u39 Z2797 39),(R Z7321 u28 28),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z492,Z4246,Z492,Z492⟩,⟨Z1380,(R Z5469 u120 120),Z1380,Z1380⟩,⟨Z2179,Z6678,Z2179,Z2179⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7496,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z599,(R (R Z4749 u8 8) u72 72),Z599,Z599⟩,⟨(R u29 Z1507 29),Z6016,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z6840,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3460,(R Z7703 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z983 u84 84),(R (R (R Z4864 u8 8) u72 72) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1811,(R Z6314 u80 80),Z1811,Z1811⟩,⟨(R u113 Z2617 113),Z7142,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,(R (R Z4026 u8 8) u72 72),Z290,Z290⟩,⟨Z1200,(R Z5206 u84 84),Z1200,Z1200⟩,⟨Z1957,(R Z6520 u28 28),Z1957,Z1957⟩,⟨(R (R Z2865 u24 24) u64 64),Z7390,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z510,Z4471,Z510,Z510⟩,⟨Z1405,Z5615,Z1405,Z1405⟩,⟨Z2203,Z6735,Z2203,Z2203⟩,⟨Z3206,Z7533,Z3206,Z3206⟩⟩,⟨⟨Z682,(R (R Z4770 u8 8) u72 72),Z682,Z682⟩,⟨(R u29 Z1555 29),Z6072,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u112 Z2469 112),Z6879,(R u112 Z2469 112),(R u112 Z2469 112)⟩,⟨Z3527,(R (R Z7729 u28 28) u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),(R Z4933 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z6352,Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R (R Z7201 u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z347 u72 72),Z4087,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1307,(R Z5273 u120 120),Z1307,Z1307⟩,⟨(R u39 Z1984 39),(R Z6568 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u60 Z2962 60),(R (R Z7441 u28 28) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z543,(R Z4573 u120 120),Z543,Z543⟩,⟨(R (R Z1464 u84 84) u124 124),Z5772,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6779 u80 80),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3326,Z7559,Z3326,Z3326⟩⟩,⟨⟨Z741,(R (R (R Z4790 u8 8) u72 72) u84 84),Z741,Z741⟩,⟨Z1606,Z6130,Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R Z6986 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3589,Z7770,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7849,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4819 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6200,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z7066,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z3980 u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u88 Z1133 88),Z5019,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1863,Z6410,Z1863,Z1863⟩,⟨Z2778,(R (R Z7296 u28 28) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z475,Z4184,Z475,Z475⟩,⟨Z1350,(R Z5383 u84 84),Z1350,Z1350⟩,⟨Z2133,(R Z6628 u64 64),Z2133,Z2133⟩,⟨(R u60 Z3009 60),(R Z7479 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z566,(R (R Z4734 u8 8) u72 72),Z566,Z566⟩,⟨(R u93 Z1495 93),(R Z5988 u28 28),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z6815,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3413,(R Z7632 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3726,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z933 u84 84),(R (R Z4843 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,Z6274,Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z7101,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,(R (R Z4007 u8 8) u72 72),Z244,Z244⟩,⟨(R Z1172 u24 24),Z5117,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1936,(R Z6448 u64 64),Z1936,Z1936⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7347 u28 28),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z498,(R Z4280 u84 84),Z498,Z498⟩,⟨Z1388,Z5492,Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z6684,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7514 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4754 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),Z6024,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u112 (R u109 Z2357 109) 112),(R Z6847 u64 64),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,⟨Z3467,(R Z7709 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨Z988,(R (R (R Z4872 u8 8) u72 72) u120 120),Z988,Z988⟩,⟨Z1815,(R Z6328 u80 80),Z1815,Z1815⟩,⟨(R u60 Z2642 60),Z7160,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4034 u8 8) u72 72) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z5236,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1964,Z6534,Z1964,Z1964⟩,⟨(R u113 Z2921 113),(R Z7402 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z519,Z4515,Z519,Z519⟩,⟨Z1409,(R Z5648 u120 120),Z1409,Z1409⟩,⟨Z2230,(R Z6749 u80 80),Z2230,Z2230⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7537,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z694,(R (R Z4774 u8 8) u72 72),Z694,Z694⟩,⟨(R u29 Z1565 29),Z6084,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u112 (R (R Z2484 u80 80) u108 108) 112),Z6895,(R u112 (R (R Z2484 u80 80) u108 108) 112),(R u112 (R (R Z2484 u80 80) u108 108) 112)⟩,⟨Z3534,Z7736,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z4956,Z1095,Z1095⟩,⟨(R u44 Z1832 44),Z6366,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2719 113),Z7217,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4105 u120 120),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1329 u28 28),Z5296,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6582,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2982,(R Z7445 u80 80),Z2982,Z2982⟩⟩,⟨⟨Z547,Z4584,Z547,Z547⟩,⟨(R u29 Z1470 29),(R Z5798 u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2257 44),(R Z6784 u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3335,(R Z7580 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z767,(R (R (R Z4797 u8 8) u72 72) u84 84),Z767,Z767⟩,⟨(R (R Z1630 u24 24) u64 64),Z6140,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2515 113),Z6995,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3595,Z7783,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4826 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,Z6214,Z1723,Z1723⟩,⟨(R u113 Z2553 113),(R Z7080 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R (R Z3986 u8 8) u72 72) u84 84),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u88 Z1137 88),(R Z5038 u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1868 u108 108),Z6418,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2782 u120 120),(R Z7303 u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z480,Z4211,Z480,Z480⟩,⟨Z1355,(R (R Z5399 u84 84) u120 120),Z1355,Z1355⟩,⟨(R u44 Z2150 44),Z6660,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3045,(R Z7484 u80 80),Z3045,Z3045⟩⟩,⟨⟨(R u44 Z572 44),(R (R Z4738 u8 8) u72 72),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1499 93),Z5996,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),(R Z6830 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3424,(R Z7692 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z944,(R (R Z4850 u8 8) u72 72),Z944,Z944⟩,⟨Z1762,(R Z6290 u64 64),Z1762,Z1762⟩,⟨(R u113 Z2603 113),(R Z7124 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z257,(R (R Z4012 u8 8) u72 72),Z257,Z257⟩,⟨(R u88 Z1179 88),Z5138,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1943,(R Z6500 u28 28),Z1943,Z1943⟩,⟨(R (R Z2839 u103 103) u127 127),Z7353,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z502,Z4327,Z502,Z502⟩,⟨Z1392,Z5591,Z1392,Z1392⟩,⟨Z2187,Z6694,Z2187,Z2187⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7519 u28 28),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4758 u8 8) u72 72),Z618,Z618⟩,⟨(R u93 Z1531 93),(R Z6042 u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2361 109),(R Z6855 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3495,(R Z7720 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1005,(R (R Z4887 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u44 Z1820 44),(R Z6336 u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u60 Z2648 60),(R Z7173 u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z298,(R (R Z4043 u8 8) u72 72),Z298,Z298⟩,⟨(R u29 Z1255 29),Z5249,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,Z6548,Z1968,Z1968⟩,⟨(R u113 Z2934 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,(R Z4539 u120 120),Z531,Z531⟩,⟨Z1440,Z5718,Z1440,Z1440⟩,⟨(R Z2236 u108 108),(R Z6764 u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7543,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z715,(R (R (R Z4780 u8 8) u72 72) u120 120),Z715,Z715⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6094,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2490 49),(R Z6944 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3543,Z7742,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1113,(R Z4975 u120 120),Z1113,Z1113⟩,⟨(R u44 Z1836 44),Z6372,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2734,(R Z7245 u28 28),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z420 1),Z4151,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1335,(R Z5342 u84 84),Z1335,Z1335⟩,⟨(R u39 Z2033 39),Z6592,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2992,(R Z7453 u80 80),Z2992,Z2992⟩⟩,⟨⟨Z554,Z4599,Z554,Z554⟩,⟨(R (R u29 Z1483 29) u61 61),Z5954,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2298 45),(R (R Z6792 u64 64) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3351,(R Z7586 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4802 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1639,Z6152,Z1639,Z1639⟩,⟨(R u113 Z2519 113),Z7010,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3615,(R Z7793 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3633,Z7838,(R u1 Z11 1)⟩,⟨Z783,(R (R (R Z4809 u8 8) u72 72) u120 120),Z783,Z783⟩,⟨(R u88 Z1650 88),(R Z6174 u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2525 49),Z7032,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3884,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1119 u24 24),(R Z4998 u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1848,Z6386,Z1848,Z1848⟩,⟨Z2750,Z7254,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R Z5357 u84 84),Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z6608,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2997,(R Z7462 u80 80),Z2997,Z2997⟩⟩,⟨⟨Z559,Z4651,Z559,Z559⟩,⟨(R u93 Z1488 93),Z5966,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),Z6803,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,Z7618,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,(R (R Z4832 u8 8) u72 72),Z907,Z907⟩,⟨Z1737,(R Z6232 u64 64),Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z7086,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z3996 u8 8) u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1160,Z5066,Z1160,Z1160⟩,⟨(R u109 Z1905 109),Z6434,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,Z7311,Z2787,Z2787⟩⟩,⟨⟨Z488,Z4229,Z488,Z488⟩,⟨Z1360,(R Z5439 u120 120),Z1360,Z1360⟩,⟨Z2170,(R Z6672 u64 64),Z2170,Z2170⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7490 u28 28),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4744 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u29 Z1504 29),Z6010,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),(R Z6837 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3455,(R Z7700 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z962,(R (R Z4859 u8 8) u72 72),Z962,Z962⟩,⟨Z1799,(R (R Z6308 u28 28) u80 80),Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z7133,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z281,(R (R Z4022 u8 8) u72 72),Z281,Z281⟩,⟨(R u88 Z1184 88),(R Z5199 u84 84),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1953,(R Z6514 u28 28),Z1953,Z1953⟩,⟨(R Z2861 u64 64),Z7367,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z507,Z4442,Z507,Z507⟩,⟨Z1401,Z5610,Z1401,Z1401⟩,⟨(R u44 Z2197 44),(R Z6710 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3197,Z7525,Z3197,Z3197⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4766 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1536 93),Z6062,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u112 (R u109 Z2409 109) 112),Z6872,(R u112 (R u109 Z2409 109) 112),(R u112 (R u109 Z2409 109) 112)⟩,⟨Z3506,(R Z7725 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3858,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),(R Z4917 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,(R (R Z6346 u64 64) u80 80),Z1825,Z1825⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7196 u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4070,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1292 93),Z5268,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,Z6560,Z1975,Z1975⟩,⟨(R u60 Z2949 60),(R (R Z7438 u28 28) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z539,Z4564,Z539,Z539⟩,⟨(R (R Z1461 u84 84) u124 124),Z5759,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2241,Z6773,Z2241,Z2241⟩,⟨Z3319,Z7554,Z3319,Z3319⟩⟩,⟨⟨Z722,(R (R (R Z4787 u8 8) u72 72) u84 84),Z722,Z722⟩,⟨(R u93 Z1591 93),Z6118,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),Z6961,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3572,(R Z7758 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7846,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4815 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6190 u28 28),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z7054,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z3975 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u88 Z1125 88),Z5014,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1856,(R Z6400 u64 64),Z1856,Z1856⟩,⟨Z2769,Z7280,Z2769,Z2769⟩⟩,⟨⟨Z466,(R Z4175 u120 120),Z466,Z466⟩,⟨Z1347,(R Z5376 u84 84),Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z6616,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3002 60),(R Z7475 u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z563,(R Z4680 u120 120),Z563,Z563⟩,⟨(R u93 Z1492 93),Z5978,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z6809,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,Z7625,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z930 u84 84),(R (R Z4839 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1752,Z6258,Z1752,Z1752⟩,⟨(R u49 Z2578 49),Z7092,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4003 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R Z5082 u84 84),Z1167,Z1167⟩,⟨Z1924,Z6442,Z1924,Z1924⟩,⟨(R u63 (R u39 Z2804 39) 63),Z7326,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z495,Z4247,Z495,Z495⟩,⟨(R Z1381 u28 28),Z5471,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2180,Z6680,Z2180,Z2180⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7498,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z605,(R (R Z4751 u8 8) u72 72),Z605,Z605⟩,⟨(R u29 Z1508 29),Z6018,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z6842,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,(R Z7706 u28 28),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z984 u84 84),(R (R Z4866 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1812 u103 103),(R Z6316 u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2626,Z7143,Z2626,Z2626⟩⟩,⟨⟨Z291,(R (R Z4027 u8 8) u72 72),Z291,Z291⟩,⟨(R u88 Z1229 88),Z5212,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1961,(R Z6524 u28 28),Z1961,Z1961⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7397 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z511,Z4486,Z511,Z511⟩,⟨Z1406,(R Z5621 u120 120),Z1406,Z1406⟩,⟨Z2209,Z6742,Z2209,Z2209⟩,⟨Z3207,Z7534,Z3207,Z3207⟩⟩,⟨⟨Z683,(R (R Z4771 u8 8) u72 72),Z683,Z683⟩,⟨(R u29 Z1556 29),Z6078,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u112 Z2475 112),(R Z6883 u64 64),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3528,(R Z7730 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),(R Z4942 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1829 44),(R Z6358 u28 28),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2708 113),Z7205,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4094,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1315,Z5275,Z1315,Z1315⟩,⟨(R u39 Z1987 39),Z6572,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2965,(R (R Z7442 u28 28) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z544,(R Z4576 u120 120),Z544,Z544⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5775 u120 120),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u44 Z2251 44),(R Z6780 u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3328,Z7562,Z3328,Z3328⟩⟩,⟨⟨(R Z747 u47 47),(R (R (R Z4792 u8 8) u72 72) u84 84),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R (R Z1627 u24 24) u28 28),Z6132,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2512 113),(R Z6987 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3591,Z7773,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R Z7851 u64 64),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4820 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6204,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7068 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z3982 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1134 88),(R Z5025 u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1865 u108 108),Z6412,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2779,(R Z7298 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z476,Z4202,Z476,Z476⟩,⟨Z1352,(R Z5384 u84 84),Z1352,Z1352⟩,⟨Z2136,Z6654,Z2136,Z2136⟩,⟨(R u63 Z3012 63),(R Z7480 u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z567,(R (R (R Z4735 u8 8) u72 72) u84 84),Z567,Z567⟩,⟨(R u93 Z1496 93),Z5990,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z6816,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3417,(R Z7688 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,(R (R (R Z4845 u8 8) u72 72) u120 120),Z934,Z934⟩,⟨Z1759,Z6278,Z1759,Z1759⟩,⟨(R u49 Z2589 49),(R Z7119 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,(R (R Z4008 u8 8) u72 72),Z247,Z247⟩,⟨(R u88 Z1175 88),Z5120,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1937,(R Z6494 u28 28),Z1937,Z1937⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7349 u28 28),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z499,(R Z4290 u84 84),Z499,Z499⟩,⟨Z1389,Z5514,Z1389,Z1389⟩,⟨(R Z2184 u108 108),(R Z6688 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7516 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4755 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1528 93),(R Z6026 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u112 (R u109 Z2358 109) 112),Z6848,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨Z3471,(R Z7710 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,(R (R Z4874 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1817 u103 103),(R Z6330 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u60 Z2645 60),Z7165,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4035 u8 8) u72 72) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),Z5237,(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨Z1965,Z6536,Z1965,Z1965⟩,⟨(R u113 Z2927 113),(R Z7403 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z522,Z4518,Z522,Z522⟩,⟨Z1410,Z5666,Z1410,Z1410⟩,⟨Z2231,(R Z6753 u28 28),Z2231,Z2231⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7540,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z695,(R (R Z4775 u8 8) u72 72),Z695,Z695⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6086,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u112 (R Z2485 u80 80) 112),Z6907,(R u112 (R Z2485 u80 80) 112),(R u112 (R Z2485 u80 80) 112)⟩,⟨Z3536,Z7737,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1101,Z4960,Z1101,Z1101⟩,⟨(R u44 Z1833 44),Z6368,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2720 113),(R Z7238 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4114,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1330 u28 28),(R Z5308 u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6584,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2989,(R Z7447 u80 80),Z2989,Z2989⟩⟩,⟨⟨Z548,Z4593,Z548,Z548⟩,⟨(R u29 Z1473 29),Z5800,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z6787 u80 80),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3337,(R Z7582 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z768,(R (R Z4799 u8 8) u72 72),Z768,Z768⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z6146,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2516 113),Z6998,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3596,Z7785,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,(R (R Z4827 u8 8) u72 72),Z883,Z883⟩,⟨Z1733,Z6216,Z1733,Z1733⟩,⟨(R u113 Z2554 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z3990 u8 8) u72 72),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1138,(R Z5043 u120 120),Z1138,Z1138⟩,⟨(R Z1869 u108 108),Z6420,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2783 u120 120),(R Z7305 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z481,Z4215,Z481,Z481⟩,⟨Z1356,(R Z5401 u84 84),Z1356,Z1356⟩,⟨(R u44 Z2151 44),Z6662,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7485 u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4739 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1500,Z5998,Z1500,Z1500⟩,⟨(R u109 Z2325 109),(R Z6831 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3427,(R Z7694 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z945,(R (R Z4852 u8 8) u72 72),Z945,Z945⟩,⟨Z1763,(R Z6292 u64 64),Z1763,Z1763⟩,⟨(R u113 Z2604 113),(R Z7125 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z265,(R (R Z4013 u8 8) u72 72),Z265,Z265⟩,⟨(R u88 Z1180 88),Z5150,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1945,(R Z6502 u28 28),Z1945,Z1945⟩,⟨Z2841,Z7356,Z2841,Z2841⟩⟩,⟨⟨Z503,Z4336,Z503,Z503⟩,⟨Z1393,Z5599,Z1393,Z1393⟩,⟨(R Z2188 u108 108),Z6696,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7520 u28 28),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4759 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z6050,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),Z6857,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3496,(R Z7721 u28 28),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3826,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1013 u28 28),(R (R (R Z4890 u8 8) u72 72) u120 120),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1821,(R Z6338 u80 80),Z1821,Z1821⟩,⟨Z2651,(R Z7177 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4044 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1260 29),Z5252,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1969,Z6550,Z1969,Z1969⟩,⟨(R u113 Z2939 113),(R (R Z7412 u28 28) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z533,Z4553,Z533,Z533⟩,⟨Z1442,Z5736,Z1442,Z1442⟩,⟨(R Z2237 u108 108),Z6765,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u112 Z3306 112),Z7544,(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4782 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1580 93),(R Z6100 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),(R (R Z6945 u64 64) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3563,Z7745,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨Z1114,Z4981,Z1114,Z1114⟩,⟨Z1837,Z6378,Z1837,Z1837⟩,⟨Z2736,(R Z7246 u28 28),Z2736,Z2736⟩⟩,⟨⟨Z429,Z4152,Z429,Z429⟩,⟨Z1336,(R Z5343 u84 84),Z1336,Z1336⟩,⟨(R u39 Z2036 39),Z6594,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R Z2993 u124 124),(R Z7455 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z555,(R Z4608 u120 120),Z555,Z555⟩,⟨(R u93 Z1484 93),Z5956,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),(R Z6795 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3352,(R (R Z7587 u28 28) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4803 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u88 Z1641 88),Z6154,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2521 113),Z7022,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3616,Z7803,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R Z7841 u64 64),(R u1 Z12 1)⟩,⟨Z789,(R (R Z4811 u8 8) u72 72),Z789,Z789⟩,⟨(R Z1655 u80 80),Z6178,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),(R Z7033 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3885,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1121 u24 24),Z5002,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1850,Z6390,Z1850,Z1850⟩,⟨Z2754,Z7255,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z4164,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,(R Z5361 u84 84),Z1344,Z1344⟩,⟨(R u45 Z2090 45),Z6610,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2998 u124 124),(R Z7463 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z560,Z4666,Z560,Z560⟩,⟨(R u93 Z1489 93),(R Z5970 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z6804,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,Z7620,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z35,Z35⟩,⟨Z908,(R (R (R Z4834 u8 8) u72 72) u120 120),Z908,Z908⟩,⟨Z1749,Z6238,Z1749,Z1749⟩,⟨Z2574,Z7087,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3998 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,(R Z5076 u84 84),Z1164,Z1164⟩,⟨(R u109 Z1906 109),Z6436,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 (R u39 Z2795 39) 63),Z7312,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨Z489,Z4230,Z489,Z489⟩,⟨Z1374,Z5441,Z1374,Z1374⟩,⟨Z2171,Z6674,Z2171,Z2171⟩,⟨(R Z3051 u127 127),Z7492,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z593,(R (R Z4745 u8 8) u72 72),Z593,Z593⟩,⟨(R u29 Z1505 29),Z6012,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),(R (R Z6838 u28 28) u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3456,(R Z7701 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z979,(R (R Z4861 u8 8) u72 72),Z979,Z979⟩,⟨Z1800,(R Z6310 u80 80),Z1800,Z1800⟩,⟨(R u113 Z2615 113),Z7134,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z282,(R (R Z4023 u8 8) u72 72),Z282,Z282⟩,⟨Z1186,(R Z5201 u84 84),Z1186,Z1186⟩,⟨Z1954,(R Z6516 u28 28),Z1954,Z1954⟩,⟨(R (R Z2862 u24 24) u64 64),Z7375,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z508,Z4446,Z508,Z508⟩,⟨Z1402,Z5611,Z1402,Z1402⟩,⟨(R u44 Z2198 44),(R Z6712 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3199,Z7529,Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4768 u8 8) u72 72) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z6064,Z1553,Z1553⟩,⟨(R u112 (R u109 Z2412 109) 112),(R Z6873 u64 64),(R u112 (R u109 Z2412 109) 112),(R u112 (R u109 Z2412 109) 112)⟩,⟨Z3510,(R (R Z7726 u28 28) u64 64),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),Z4927,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1826 44),(R (R Z6348 u64 64) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7199 u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z340,Z4074,Z340,Z340⟩,⟨(R u93 Z1293 93),Z5270,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,Z6562,Z1976,Z1976⟩,⟨(R u60 Z2958 60),(R (R Z7439 u28 28) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z541,Z4566,Z541,Z541⟩,⟨(R Z1462 u124 124),Z5768,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6775,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3320,Z7555,Z3320,Z3320⟩⟩,⟨⟨Z724,(R (R (R Z4788 u8 8) u72 72) u84 84),Z724,Z724⟩,⟨(R u93 Z1593 93),Z6120,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),(R Z6982 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3574,Z7761,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7847 u64 64),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4816 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6192 u28 28),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7057 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z176,(R (R Z3978 u8 8) u72 72),Z176,Z176⟩,⟨Z1127,Z5015,Z1127,Z1127⟩,⟨Z1857,(R Z6406 u28 28),Z1857,Z1857⟩,⟨Z2770,Z7285,Z2770,Z2770⟩⟩,⟨⟨Z471,(R Z4176 u120 120),Z471,Z471⟩,⟨Z1348,(R (R Z5378 u84 84) u120 120),Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z6620,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7477 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z564,Z4686,Z564,Z564⟩,⟨(R u93 Z1493 93),Z5980,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z6810,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3410,Z7628,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z931 u84 84),(R (R Z4840 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1753,Z6270,Z1753,Z1753⟩,⟨(R u49 Z2579 49),Z7093,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4005 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1169 u24 24),(R Z5086 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1931,Z6444,Z1931,Z1931⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7344 u28 28),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z496,(R Z4274 u84 84),Z496,Z496⟩,⟨(R Z1382 u28 28),Z5474,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2181,Z6681,Z2181,Z2181⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7500 u64 64),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4752 u8 8) u72 72) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1509 29),Z6020,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),Z6844,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3463,(R Z7707 u28 28),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z985 u84 84),(R (R Z4869 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1813 u103 103),(R Z6318 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2628,Z7148,Z2628,Z2628⟩⟩,⟨⟨Z292,(R (R Z4028 u8 8) u72 72),Z292,Z292⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z5215,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1962,(R Z6528 u28 28),Z1962,Z1962⟩,⟨(R u49 Z2895 49),(R Z7398 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z4490,Z512,Z512⟩,⟨Z1407,Z5623,Z1407,Z1407⟩,⟨(R Z2215 u47 47),Z6744,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3208,Z7535,Z3208,Z3208⟩⟩,⟨⟨Z684,(R (R Z4772 u8 8) u72 72),Z684,Z684⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6080,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u112 (R Z2482 u108 108) 112),Z6887,(R u112 (R Z2482 u108 108) 112),(R u112 (R Z2482 u108 108) 112)⟩,⟨Z3530,Z7733,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),(R Z4946 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1830,(R Z6360 u28 28),Z1830,Z1830⟩,⟨(R u113 Z2713 113),Z7206,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4098,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1327,Z5292,Z1327,Z1327⟩,⟨(R u39 Z1996 39),Z6578,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2978,(R (R (R Z7443 u28 28) u64 64) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z545,Z4582,Z545,Z545⟩,⟨(R u29 Z1468 29),Z5777,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R Z6782 u28 28) u80 80),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3331,(R Z7563 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z748 u47 47),(R (R (R Z4793 u8 8) u72 72) u84 84),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z6134,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6989 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3593,Z7774,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R Z7852 u64 64),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6210,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7073 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z3983 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1135 88),Z5027,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1866 u108 108),Z6414,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2780,(R Z7299 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z477,Z4206,Z477,Z477⟩,⟨Z1353,(R (R Z5386 u84 84) u120 120),Z1353,Z1353⟩,⟨(R u44 Z2138 44),Z6656,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3018 63),(R Z7481 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4736 u8 8) u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1497 93),Z5992,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),(R Z6817 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3418,(R Z7689 u28 28),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,(R (R Z4847 u8 8) u72 72),Z936,Z936⟩,⟨Z1760,Z6284,Z1760,Z1760⟩,⟨(R u49 Z2591 49),(R Z7120 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z255,(R (R Z4010 u8 8) u72 72),Z255,Z255⟩,⟨(R u88 Z1177 88),Z5128,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1940,(R Z6496 u28 28),Z1940,Z1940⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7351 u28 28),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z500,(R (R Z4300 u84 84) u120 120),Z500,Z500⟩,⟨Z1390,Z5526,Z1390,Z1390⟩,⟨(R Z2185 u108 108),Z6690,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7517 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4756 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1529 93),(R Z6028 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u112 (R u109 Z2359 109) 112),Z6850,(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,⟨Z3488,(R Z7718 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z993,(R (R Z4883 u8 8) u72 72),Z993,Z993⟩,⟨Z1818,(R Z6332 u80 80),Z1818,Z1818⟩,⟨(R u60 Z2646 60),Z7168,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4036 u8 8) u72 72) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),Z5240,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨Z1966,Z6540,Z1966,Z1966⟩,⟨(R u113 Z2928 113),(R Z7405 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z524,Z4519,Z524,Z524⟩,⟨Z1411,Z5691,Z1411,Z1411⟩,⟨Z2232,Z6755,Z2232,Z2232⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7541,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z696,(R (R Z4777 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1567 29),Z6088,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u112 (R (R Z2486 u80 80) u108 108) 112),Z6922,(R u112 (R (R Z2486 u80 80) u108 108) 112),(R u112 (R (R Z2486 u80 80) u108 108) 112)⟩,⟨Z3538,Z7738,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1102,(R Z4962 u120 120),Z1102,Z1102⟩,⟨Z1834,Z6369,Z1834,Z1834⟩,⟨(R u113 Z2726 113),(R Z7239 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,⟨(R Z1331 u28 28),(R Z5317 u84 84),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R (R u39 Z2003 39) u47 47),Z6586,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2990,(R Z7451 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z550,Z4595,Z550,Z550⟩,⟨(R u29 Z1475 29),Z5841,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z6789 u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3339,(R Z7583 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4800 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1632 u24 24) u28 28) u64 64),Z6148,(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R (R Z1632 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2517 113),Z7001,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3613,(R Z7786 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,(R (R Z4828 u8 8) u72 72),Z894,Z894⟩,⟨Z1734,Z6220,Z1734,Z1734⟩,⟨(R u113 Z2555 113),Z7082,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,(R (R Z3991 u8 8) u72 72),Z194,Z194⟩,⟨Z1140,(R Z5052 u120 120),Z1140,Z1140⟩,⟨(R Z1870 u108 108),Z6426,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2784 u120 120),(R (R Z7306 u64 64) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z483,Z4219,Z483,Z483⟩,⟨Z1357,Z5433,Z1357,Z1357⟩,⟨(R u44 Z2152 44),Z6664,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7486 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z576,(R (R Z4740 u8 8) u72 72),Z576,Z576⟩,⟨(R u29 Z1501 29),Z6000,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),(R Z6833 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R Z7695 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z957,(R (R Z4853 u8 8) u72 72),Z957,Z957⟩,⟨Z1765,(R Z6294 u80 80),Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R Z7126 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,(R (R Z4014 u8 8) u72 72),Z267,Z267⟩,⟨(R u88 Z1181 88),(R Z5153 u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1946,(R Z6504 u28 28),Z1946,Z1946⟩,⟨Z2843,Z7360,Z2843,Z2843⟩⟩,⟨⟨Z504,Z4345,Z504,Z504⟩,⟨Z1394,Z5601,Z1394,Z1394⟩,⟨Z2189,(R Z6700 u64 64),Z2189,Z2189⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7521 u28 28) u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4761 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),Z6052,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z6869,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3498,(R (R Z7722 u28 28) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1015 u24 24) u28 28),(R (R Z4892 u8 8) u72 72),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1822,(R Z6341 u80 80),Z1822,Z1822⟩,⟨(R (R Z2675 u120 120) u124 124),Z7178,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z300,Z4050,Z300,Z300⟩,⟨(R u93 Z1281 93),Z5256,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,Z6552,Z1971,Z1971⟩,⟨Z2942,(R Z7417 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z534,Z4555,Z534,Z534⟩,⟨Z1445,Z5754,Z1445,Z1445⟩,⟨(R Z2238 u108 108),Z6766,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7545 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4784 u8 8) u72 72) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1581 93),Z6102,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),Z6949,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,Z7754,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R Z1116 u24 24),Z4985,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z1838 44),Z6380,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2743,(R (R Z7247 u28 28) u64 64),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z434 65),Z4155,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1337,(R Z5345 u84 84),Z1337,Z1337⟩,⟨(R u112 Z2067 112),Z6596,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2994 u124 124),(R Z7457 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z556,Z4615,Z556,Z556⟩,⟨(R u93 Z1485 93),Z5958,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2301 45),Z6797,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3353,Z7591,Z3353,Z3353⟩⟩,⟨⟨Z776,(R (R Z4804 u8 8) u72 72),Z776,Z776⟩,⟨(R u88 Z1643 88),Z6156,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2522,Z7023,Z2522,Z2522⟩,⟨Z3619,Z7810,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34738 ok34738)
