import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s28112 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 7181033515) (lf 7527172387765978988572) (lf 7181033515) (lf 7181033515)) (node (lf 1062963875027697804) (lf 1044920335097200652) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 140203773452463)) (node (node (lf 11342520453) (lf 900812295390167080) (lf 11342520453) (lf 11342520453)) (node (lf 16443154597) (lf 9371756731943835041836) (lf 16443154597) (lf 16443154597)) (node (lf 119311441649815) (lf 972891879123910736) (lf 119311441649815) (lf 119311441649815)) (lf 9372063017957968232630)) (node (node (lf 29139004465171) (lf 1008913531129298998) (lf 29139004465171) (lf 29139004465171)) (node (lf 2056363) (lf 1008901982364893230) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 972855590743736334) (lf 17114603743) (lf 17114603743)) (lf 3195139)) (node (node (lf 319523) (lf 1117015860944044099) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 9371846814931498893376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 2097220) (lf 16040927463) (lf 16040927463)) (lf 3506491))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 9371954881531346681884) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448841) (lf 16845668388) (lf 5436448841) (lf 5436448841)) (lf 7986913395)) (node (node (lf 9887797121270128132100) (lf 963864884029186092) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819292327) (lf 9371846803936382615596) (lf 12819292327) (lf 12819292327)) (node (lf 8120901719) (lf 82472499068936) (lf 8120901719) (lf 8120901719)) (lf 17249018103)) (node (node (lf 450583) (lf 1008911876090232867) (lf 450583) (lf 450583)) (node (lf 12685058205) (lf 9371810779537410097204) (lf 12685058205) (lf 12685058205)) (node (lf 17248821469) (lf 936830091722784788) (lf 17248821469) (lf 17248821469)) (lf 3178765)) (node (node (lf 99517413499013) (lf 7379454319987958022172) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 8265105225299742343240) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 135255768875116) (lf 136904835915977) (lf 136904835915977)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 878297595318222876) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 819747499480105000) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839151123) (lf 15570526312) (lf 5839151123) (lf 5839151123)) (lf 16443662517)) (node (node (lf 112711552966797) (lf 1008913530592428078) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711688375) (lf 7896017207143898185774) (lf 16711688375) (lf 16711688375)) (node (lf 761931) (lf 7674737322161552801800) (lf 761931) (lf 761931)) (lf 1040507)) (node (node (lf 5972877333) (lf 963880284506996808) (lf 5972877333) (lf 5972877333)) (node (lf 12819292335) (lf 9371954894725486215220) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 936831191234412566) (lf 1892547) (lf 1892547)) (lf 3440927)) (node (node (lf 100617059377319) (lf 6641611578635998052380) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035271) (lf 9371954907919625748556) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 1071975465952673860) (lf 15906726059) (lf 15906726059)) (lf 3359063))) (node (node (node (lf 10134560903) (lf 1008892084880695324) (lf 10134560903) (lf 10134560903)) (node (lf 16308920467) (lf 9150593959243499175976) (lf 16308920467) (lf 16308920467)) (node (lf 134155184308372) (lf 118757658394692) (lf 134155184308372) (lf 134155184308372)) (lf 136905775538391)) (node (node (lf 1155209) (lf 1116991674574110772) (lf 1155209) (lf 1155209)) (node (lf 516139) (lf 864786794288775214) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 134149814779916) (lf 1663131) (lf 1663131)) (lf 9445881521099734106334)) (node (node (lf 12684861589) (lf 1117004865827602499) (lf 12684861589) (lf 12684861589)) (node (lf 1597507) (lf 9150503894947532996662) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 114360215797796) (lf 7852564517) (lf 7852564517)) (lf 3359023)) (node (node (lf 11342766245) (lf 9371756723147742019612) (lf 11342766245) (lf 11342766245)) (node (lf 15772262603) (lf 85221278515208) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 8781713142954398154832) (lf 130307497500845) (lf 130307497500845)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 9371846795140289593372) (lf 15772000427) (lf 15772000427)) (node (lf 7449747527) (lf 1044920335231418382) (lf 7449747527) (lf 7449747527)) (lf 139654017663150)) (node (node (lf 900812293645844612) (lf 1008898681950502947) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702322458773) (lf 8264961094718503436332) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 1130534362313244752) (lf 135804116066455) (lf 135804116066455)) (lf 66528440393833)) (node (node (lf 29139004465157) (lf 107214598537270) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362575917) (lf 1144009971320455214) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401323098192) (lf 7969930266636251168782) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3326211)) (node (node (lf 1368227) (lf 123158389555296) (lf 1368227) (lf 1368227)) (node (lf 1035945575462789314) (lf 918839885421969472) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577847527) (lf 17181491270) (lf 16577847527) (lf 16577847527)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763674276) (lf 7084324435803647606824) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 663625) (lf 891803996086911014) (lf 663625) (lf 663625)) (lf 16577880243)) (node (node (lf 11610988683) (lf 1008913530458210348) (lf 11610988683) (lf 11610988683)) (node (lf 16577388711) (lf 9371864818334892130348) (lf 16577388711) (lf 16577388711)) (node (lf 12691900407449987498056) (lf 9127362568) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 141303956283625)) (node (node (lf 5838659603) (lf 1116998271643877440) (lf 5838659603) (lf 5838659603)) (node (lf 4362592303) (lf 900818889842688052) (lf 4362592303) (lf 4362592303)) (node (lf 17248821457) (lf 90170020102166) (lf 17248821457) (lf 17248821457)) (lf 3375385)) (node (node (lf 8412526040113757855906) (lf 756690507627036700) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933703852101) (lf 9150593976835685220424) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108474212521) (lf 17181884534) (lf 128108474212521) (lf 128108474212521)) (lf 3408201))) (node (node (node (lf 1105927) (lf 819740898585133084) (lf 1105927) (lf 1105927)) (node (lf 855780147877691534) (lf 9150449844055423057960) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728659) (lf 15973179502) (lf 1728659) (lf 1728659)) (lf 1117027414004498612)) (node (node (lf 122891) (lf 819754099167117364) (lf 122891) (lf 122891)) (node (lf 16711590057) (lf 9371756733043346669614) (lf 16711590057) (lf 16711590057)) (node (lf 1810643) (lf 1153030365385375752) (lf 1810643) (lf 1810643)) (lf 2056427)) (node (node (lf 153937533648916) (lf 1117002666804314147) (lf 153937533648916) (lf 153937533648916)) (node (lf 1581121) (lf 7527136373262611120182) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 8781587010278994346006) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 127005875364007) (lf 7895990175650529263644) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 9150593984532266614870) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389501035) (lf 7969930297422576746566) (lf 8389501035) (lf 8389501035)) (lf 3490135))) (node (node (node (lf 11208351879) (lf 1116982328255512604) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412501) (lf 6641611587432091074604) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 135250333057092) (lf 48934106488855) (lf 48934106488855)) (lf 136905775440087)) (node (node (lf 1543675923) (lf 107214464319540) (lf 1543675923) (lf 1543675923)) (node (lf 1564861) (lf 9150485876150976970798) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 7674737324360576057356) (lf 8389402717) (lf 8389402717)) (lf 9408965512754617893054)) (node (node (lf 157234323701774) (lf 112163273277516) (lf 157234323701774) (lf 157234323701774)) (node (lf 680003) (lf 963870384137617462) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 130852890460196) (lf 15638241445) (lf 15638241445)) (lf 3522863)) (node (node (lf 15637749927) (lf 7896026204447548293148) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 936833943771676680) (lf 1679437) (lf 1679437)) (node (lf 130307833036972) (lf 1153049062452035672) (lf 130307833036972) (lf 130307833036972)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 918820094212669468) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449698319) (lf 10403102742) (lf 7449698319) (lf 7449698319)) (lf 7449976913)) (node (node (lf 11476770955) (lf 92369916493864) (lf 11476770955) (lf 11476770955)) (node (lf 65424633159703) (lf 7896071249239915102252) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 140751985139800) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1693419988264583272)) (node (node (lf 99516339626117) (lf 900825483422752832) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 8264961099116549947444) (lf 4094074909) (lf 4094074909)) (node (lf 193520556769360) (lf 1153052356020912142) (lf 193520556769360) (lf 193520556769360)) (lf 3482023)) (node (node (lf 29140078370853) (lf 136347764326467) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575395639430) (lf 963875881695756352) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 130855843250256) (lf 16577781927) (lf 16577781927)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763625100) (lf 774711503206318120) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223433) (lf 1269828) (lf 6510223433) (lf 6510223433)) (lf 66528306159669)) (node (node (lf 10537246853) (lf 107213927448620) (lf 10537246853) (lf 10537246853)) (node (lf 135801968418967) (lf 9371909854331165917228) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509769) (lf 127552476479496) (lf 123709622509769) (lf 123709622509769)) (lf 16712114393)) (node (node (lf 118209782145159) (lf 105561438314560) (lf 118209782145159) (lf 118209782145159)) (node (lf 516151) (lf 9150503893848021368884) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 114359276273686) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389)) (node (node (lf 30239724216359) (lf 7084324429206577840156) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 9372062992111659581512) (lf 48933166948361) (lf 48933166948361)) (node (lf 1049465172316979368) (lf 140750776483908) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457357))) (node (node (node (lf 4764803079) (lf 878307490923020316) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 8265042157312772997160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564352149) (lf 16510050422) (lf 14564352149) (lf 14564352149)) (lf 69827109511223)) (node (node (lf 11745222795) (lf 918833285130903604) (lf 11745222795) (lf 11745222795)) (node (lf 136351657132200) (lf 8264961095818015064110) (lf 136351657132200) (lf 136351657132200)) (node (lf 1827027) (lf 8560262102494514708488) (lf 1827027) (lf 1827027)) (lf 114852565098911132447113276)) (node (node (lf 1269907) (lf 109964250021960) (lf 1269907) (lf 1269907)) (node (lf 175926223028284) (lf 864791192335286326) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876069) (lf 8781623039076013375510) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 8486322021408760414342) (lf 9371729701549977747484) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044953874766045382) (lf 9372062999808240975958) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7315693645) (lf 8560262136579375169606) (lf 7315693645) (lf 7315693645)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 85770229014556) (lf 13356032135) (lf 13356032135)) (node (lf 11363716799950764785684) (lf 6715425585324827770924) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 65426780905495) (lf 1130517868967493702) (lf 65426780905495) (lf 65426780905495)) (lf 140204310421687)) (node (node (lf 12013707411) (lf 864791188510081078) (lf 12013707411) (lf 12013707411)) (node (lf 2056381) (lf 9150503890549486485550) (lf 2056381) (lf 2056381)) (node (lf 8389369885) (lf 8707836057283482812428) (lf 8389369885) (lf 8389369885)) (lf 141303956119745)) (node (node (lf 157234323701774) (lf 1008923977362178134) (lf 157234323701774) (lf 157234323701774)) (node (lf 11953832472922519257092) (lf 9371954895824997842998) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7986815079) (lf 114360350015526) (lf 7986815079) (lf 7986815079)) (lf 3359031)) (node (node (lf 128104447385737) (lf 9371765730346996776988) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 140747891343368) (lf 59928820162573) (lf 59928820162573)) (lf 909419) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856059428) (lf 963856090486456348) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1504262754050588686) (lf 1071941933532561430) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 202317522370664)) (node (node (lf 24740957888523) (lf 900827139401121836) (lf 24740957888523) (lf 24740957888523)) (node (lf 11437512784544503480342) (lf 9371810775139363586092) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287348809) (lf 1108016360619688046) (lf 53332287348809) (lf 53332287348809)) (lf 141303956300021)) (node (node (lf 810733704834072708) (lf 918841539252813888) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389107741) (lf 7896071253637961613364) (lf 8389107741) (lf 8389107741)) (node (lf 123709890961617) (lf 108861583835156) (lf 123709890961617) (lf 123709890961617)) (lf 3178761)) (node (node (lf 99517413531813) (lf 139651063988348) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 9371954901322555981888) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032777) (lf 129757942218856) (lf 8121032777) (lf 8121032777)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 112163272884259) (lf 4630814725) (lf 4630814725)) (node (lf 11142112669538808283150) (lf 8264952085320225423400) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15101206729) (lf 13959913552) (lf 15101206729) (lf 15101206729)) (lf 68727329300533)) (node (node (lf 13758603405) (lf 918841538044854318) (lf 13758603405) (lf 13758603405)) (node (lf 12953510069) (lf 1116987273910353964) (lf 12953510069) (lf 12953510069)) (node (lf 16711885001) (lf 936823494653018120) (lf 16711885001) (lf 16711885001)) (lf 16712016089)) (node (node (lf 963870385950048390) (lf 1144021520621748288) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1040447) (lf 963869284625989684) (lf 1040447) (lf 1040447)) (node (lf 1876163) (lf 130851950936086) (lf 1876163) (lf 1876163)) (lf 3490077)) (node (node (lf 56627600613383) (lf 8264916049926136627228) (lf 56627600613383) (lf 56627600613383)) (node (lf 57729796874249) (lf 963882478765523020) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 1107999865461932100) (lf 7449976939) (lf 7449976939)) (lf 3457359))) (node (node (node (lf 2617434119) (lf 918841536836894748) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 8265060171711282511912) (lf 12148170899) (lf 12148170899)) (node (lf 120960776290452) (lf 108862053597252) (lf 120960776290452) (lf 120960776290452)) (lf 113039213253971786519593014)) (node (node (lf 1171597) (lf 1008905279020367907) (lf 1171597) (lf 1171597)) (node (lf 499763) (lf 7527136368864564609070) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 1153052355618258952) (lf 1728715) (lf 1728715)) (lf 1720444884832075838)) (node (node (lf 1279072873654419468) (lf 963882483530252364) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 17248559295) (lf 900819989354315830) (lf 17248559295) (lf 17248559295)) (node (lf 7852630117) (lf 1153051257046138902) (lf 7852630117) (lf 7852630117)) (lf 3162411)) (node (node (lf 57727112241189) (lf 7896017197248293535772) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769480) (lf 1144037459111149664) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315497005) (lf 8560262142076933308496) (lf 7315497005) (lf 7315497005)) (lf 3539291))) (node (node (node (lf 4899282953) (lf 1144021518205829148) (lf 4899282953) (lf 4899282953)) (node (lf 12685058213) (lf 7896017206044386557996) (lf 12685058213) (lf 12685058213)) (node (lf 12618104419557713690646) (lf 1071965573368102982) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 140204310192311)) (node (node (lf 7748434236364146507923) (lf 963870381587324982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056383) (lf 9150548926545760272430) (lf 2056383) (lf 2056383)) (node (lf 1810637) (lf 7969669057857863204878) (lf 1810637) (lf 1810637)) (lf 141304291655872)) (node (node (lf 1843393) (lf 117660831416406) (lf 1843393) (lf 1843393)) (node (lf 1630279) (lf 7896107289032050409536) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 13288128580) (lf 7449927719) (lf 7449927719)) (lf 3506487)) (node (node (lf 3154485291) (lf 8265006121918684200988) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871693) (lf 738675560435449868) (lf 130305886871693) (lf 130305886871693)) (lf 8523735087) (lf 3359083))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 90068884478223274941366282) (lf 7896107269240841109532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132620) (lf 1107970729880502284) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139654017663206)) (node (node (lf 13490004101) (lf 900827139132686376) (lf 13490004101) (lf 13490004101)) (node (lf 16443154581) (lf 7084369473998944649260) (lf 16443154581) (lf 16443154581)) (node (lf 135804250415255) (lf 1130522267685158992) (lf 135804250415255) (lf 135804250415255)) (lf 9150697582724241866934)) (node (node (lf 1946329093) (lf 1116992774085738550) (lf 1946329093) (lf 1946329093)) (node (lf 9224227824150015983770) (lf 9371954891426951331886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 1044913185855406094) (lf 17114587351) (lf 17114587351)) (lf 3219847)) (node (node (lf 352291) (lf 1117015865977405536) (lf 352291) (lf 352291)) (node (lf 127008023060679) (lf 7896125303430559924288) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 114362497499206) (lf 16577798375) (lf 16577798375)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 1116978477817331740) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223437) (lf 1044925283906158628) (lf 6510223437) (lf 6510223437)) (lf 7852679251)) (node (node (lf 9887797121271134789642) (lf 963877534184423468) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12819292311) (lf 7896125292435443646508) (lf 12819292311) (lf 12819292311)) (node (lf 6510288969) (lf 90169080578056) (lf 6510288969) (lf 6510288969)) (lf 136905775456473)) (node (node (lf 712727) (lf 1008911880586788928) (lf 712727) (lf 712727)) (node (lf 12684992669) (lf 7896107282434980642868) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441489) (lf 7969930269934786052116) (lf 141302345441489) (lf 141302345441489)) (lf 3195149)) (node (node (lf 125906229502117) (lf 7527028272577902870556) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745223) (lf 9150548940839411433544) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608430249) (lf 17181802604) (lf 128108608430249) (lf 128108608430249)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 810737553593761820) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 7379562412976084877352) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470512451469747699730) (lf 16846225512) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16712114405)) (node (node (lf 7527046286980775231620) (lf 95668451377198) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711606441) (lf 8264952088618760306734) (lf 16711606441) (lf 16711606441)) (node (lf 1007709) (lf 7969885227341442498568) (lf 1007709) (lf 1007709)) (lf 1007723)) (node (node (lf 5972877321) (lf 1008916274136809507) (lf 5972877321) (lf 5972877321)) (node (lf 17114325175) (lf 1116991671956865076) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 7969885235038023893014) (lf 1892515) (lf 1892515)) (lf 3473695)) (node (node (lf 96218610196615) (lf 6715398554930970476572) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455614601) (lf 1117004866096398412) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 140751984590916) (lf 16040943819) (lf 16040943819)) (lf 3408215))) (node (node (node (lf 11208302727) (lf 1008895937198424092) (lf 11208302727) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 1008898683830009896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 138003205521476) (lf 1761367) (lf 1761367)) (lf 140204444672231)) (node (node (lf 1712269) (lf 98964368424995) (lf 1712269) (lf 1712269)) (node (lf 1007679) (lf 9371810776238875213870) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 17181016076) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099734106302)) (node (node (lf 12684861581) (lf 1117004870861127756) (lf 12684861581) (lf 12684861581)) (node (lf 565315) (lf 918834387863830582) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 118758262374436) (lf 6778560549) (lf 6778560549)) (lf 3408175)) (node (node (lf 92919941079177) (lf 7084369465202851627036) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 137997836648456) (lf 13758980235) (lf 13758980235)) (node (lf 130307833233612) (lf 1153051260938453072) (lf 130307833233612) (lf 130307833233612)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 7896125283639350624284) (lf 11745452171) (lf 11745452171)) (node (lf 5436399631) (lf 10403086356) (lf 5436399631) (lf 5436399631)) (lf 139654017630382)) (node (node (lf 1006739467) (lf 1008898686447255592) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 819749698503360556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 140751448268880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 66528440393817)) (node (node (lf 99516339626131) (lf 1144014371850010678) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362575901) (lf 7084369478396991160372) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401323098192) (lf 8560226076996030562318) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935)) (node (node (lf 1400995) (lf 1144037459110920259) (lf 1400995) (lf 1400995)) (node (lf 963880284776317062) (lf 9371864829330008408128) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 118761215164496) (lf 16040911047) (lf 16040911047)) (lf 3473729))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 7379472340983537303592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 794705) (lf 1044926383417786406) (lf 794705) (lf 794705)) (lf 9224480056519836713138)) (node (node (lf 13758472331) (lf 1116987276527599660) (lf 13758472331) (lf 13758472331)) (node (lf 16577388695) (lf 8265105209906579554348) (lf 16577388695) (lf 16577388695)) (node (lf 15101272279) (lf 108860778528776) (lf 15101272279) (lf 15101272279)) (lf 17249018101)) (node (node (lf 5838659591) (lf 1116998268757762112) (lf 5838659591) (lf 5838659591)) (node (lf 532543) (lf 9371846808334429126708) (lf 532543) (lf 532543)) (node (lf 9445746397716005191888) (lf 91269531746326) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3408153)) (node (node (lf 8412490009117514285188) (lf 9371702679952213475356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 1008916276016054344) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835670185) (lf 936857579513495620) (lf 136904835670185) (lf 136904835670185)) (lf 3457353))) (node (node (node (lf 1006706695) (lf 878301993364799516) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260774) (lf 864783495753891880) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 16846274670) (lf 16309215443) (lf 16309215443)) (lf 2023543)) (node (node (lf 3154239495) (lf 864790095440904244) (lf 3154239495) (lf 3154239495)) (node (lf 16711688361) (lf 7084369475098456277038) (lf 16711688361) (lf 16711688361)) (node (lf 1810635) (lf 7969930263337716285448) (lf 1810635) (lf 1810635)) (lf 14020088513050675347516)) (node (node (lf 153937533648904) (lf 1117002671837872200) (lf 153937533648904) (lf 153937533648904)) (node (lf 175926223028284) (lf 7896071254737473241142) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 1153035863883120662) (lf 1990851) (lf 1990851)) (lf 3309861)) (node (node (lf 6715398561535624495238) (lf 8264925057125391384604) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107668971721) (lf 1008923972597448790) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742797) (lf 8560226107782356140102) (lf 7315742797) (lf 7315742797)) (lf 3539287))) (node (node (node (lf 13355835527) (lf 1116978477548462108) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 6715398563727063498796) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 17181139012) (lf 65426915254295) (lf 65426915254295)) (lf 136905775440055)) (node (node (lf 5570207763) (lf 1144013272338382900) (lf 5570207763) (lf 5570207763)) (node (lf 1548467) (lf 900815591307804718) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 7969930265536739541004) (lf 6510321693) (lf 6510321693)) (lf 141304358969569)) (node (node (lf 19193315342) (lf 1144026463994478659) (lf 19193315342) (lf 19193315342)) (node (lf 1630403) (lf 9371909859828724056118) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 134151425392676) (lf 16443613413) (lf 16443613413)) (lf 3375413)) (node (node (lf 128104447402121) (lf 8264961085922410414108) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710733) (lf 972862740790706184) (lf 59928551710733) (lf 59928551710733)) (node (lf 1067481769849749676) (lf 1153051261475323992) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 59926403964941) (lf 9371864809538799108124) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449665551) (lf 16845553686) (lf 7449665551) (lf 7449665551)) (lf 7449944145)) (node (node (lf 13624254603) (lf 810742501865848876) (lf 13624254603) (lf 13624254603)) (node (lf 11437260579116744491030) (lf 8265006130714777223212) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076798002144061472918) (lf 140754334449752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1693419988264583256)) (node (node (lf 10537312389) (lf 900827140743299136) (lf 10537312389) (lf 10537312389)) (node (lf 8389107765) (lf 819754096549871668) (lf 8389107765) (lf 8389107765)) (node (lf 15101321433) (lf 82473304375316) (lf 15101321433) (lf 15101321433)) (lf 3514795)) (node (node (lf 88255274378863047984037892) (lf 136352529088632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 9371909865326282195008) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 17181573200) (lf 15503777959) (lf 15503777959)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 9371720700947792756776) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 2056260) (lf 123709085556937) (lf 123709085556937)) (lf 68727329415221)) (node (node (lf 11610988677) (lf 1144008874291871788) (lf 11610988677) (lf 11610988677)) (node (lf 135802505322663) (lf 9150593961442522431532) (lf 135802505322663) (lf 135802505322663)) (node (lf 136904298930391) (lf 135249057988616) (lf 136904298930391) (lf 136904298930391)) (lf 141303956185305)) (node (node (lf 100065692762246) (lf 107215269625920) (lf 100065692762246) (lf 100065692762246)) (node (lf 8523341879) (lf 918833288352202804) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 118757322850326) (lf 1892581) (lf 1892581)) (lf 3391773)) (node (node (lf 25841275035655) (lf 7379472334386467536924) (lf 25841275035655) (lf 25841275035655)) (node (lf 57729259970569) (lf 1144024264971616328) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150634525732254580904) (lf 972891874627551300) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490125))) (node (node (node (lf 1543626759) (lf 900805692213452828) (lf 1543626759) (lf 1543626759)) (node (lf 1466419) (lf 9150485872852442087464) (lf 1466419) (lf 1466419)) (node (lf 16443482329) (lf 16846340214) (lf 16443482329) (lf 16443482329)) (lf 66528440279127)) (node (node (lf 11745222791) (lf 918841538447507508) (lf 11745222791) (lf 11745222791)) (node (lf 136352328237224) (lf 9150404811357684154414) (lf 136352328237224) (lf 136352328237224)) (node (lf 1827019) (lf 8707836055084459556872) (lf 1827019) (lf 1827019)) (lf 2089087)) (node (node (lf 1269899) (lf 1144024269602144328) (lf 1269899) (lf 1269899)) (node (lf 21475369022) (lf 9371810780636921724982) (lf 21475369022) (lf 21475369022)) (node (lf 7852597349) (lf 9076770944255903072278) (lf 7852597349) (lf 7852597349)) (lf 3309863)) (node (node (lf 8486322024707295297670) (lf 6715425576528734748700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972891882211819656) (lf 1144031961553010774) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7315693613) (lf 8781623065464292442182) (lf 7315693613) (lf 7315693613)) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 107212853706780) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148170917) (lf 7084360466799689891884) (lf 12148170917) (lf 12148170917)) (node (lf 12618104419557713788998) (lf 972886381565771846) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 135805995245751)) (node (node (lf 14161191059) (lf 878307492667850806) (lf 14161191059) (lf 14161191059)) (node (lf 1564851) (lf 918829989817319470) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 1153051256375050252) (lf 1843421) (lf 1843421)) (lf 141304291852512)) (node (node (lf 1581213) (lf 1117010368419266646) (lf 1581213) (lf 1581213)) (node (lf 97926681079912863791333380) (lf 1116992771468492854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 127554489745446) (lf 7047274567) (lf 7047274567)) (lf 3408183)) (node (node (lf 15637749897) (lf 7379562406379015110684) (lf 15637749897) (lf 15637749897)) (node (lf 59928551661581) (lf 698136016963354636) (lf 59928551661581) (lf 59928551661581)) (lf 909415) (lf 3178857)))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 11068532857727317475340) (lf 9371909845535072895004) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1504262754050555918) (lf 140754333909014) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 202317522370640)) (node (node (lf 42333143932939) (lf 918828892922937388) (lf 42333143932939) (lf 42333143932939)) (node (lf 93696104730988573316399126) (lf 7527172396562072010796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769431) (lf 140754334695542) (lf 66526963769431) (lf 66526963769431)) (lf 136905775554793)) (node (node (lf 1237015) (lf 963875884313002048) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 8265006135112823734324) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 114359142055956) (lf 141302345474265) (lf 141302345474265)) (lf 3211529)) (node (node (lf 95119098552453) (lf 6346436651858344083484) (lf 95119098552453) (lf 95119098552453)) (node (lf 40136939708425) (lf 1116998269026631744) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032745) (lf 130857453863016) (lf 8121032745) (lf 8121032745)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 756694358065217564) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594852390) (lf 810740300225347624) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 123159329734856) (lf 16846028880) (lf 123159329734856) (lf 123159329734856)) (lf 13724918087124272316468)) (node (node (lf 13758734477) (lf 963865983540813870) (lf 13758734477) (lf 13758734477)) (node (lf 12282405033) (lf 6715425586424339398702) (lf 12282405033) (lf 12282405033)) (node (lf 136904298930377) (lf 972852292208853000) (lf 136904298930377) (lf 136904298930377)) (lf 9445854497302812360920)) (node (node (lf 117659959222406) (lf 918844280247222307) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953575607) (lf 9371909858729212428340) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 134150485868566) (lf 1876131) (lf 1876131)) (lf 3522845)) (node (node (lf 56628003266567) (lf 9150359765465805717532) (lf 56628003266567) (lf 56628003266567)) (node (lf 57730333745161) (lf 9371909871923351961676) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261412394) (lf 140751447654468) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539279))) (node (node (node (lf 4764917767) (lf 963859940924637212) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 918826691282436136) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269854691476) (lf 138001997414468) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 113038991888536552793096246)) (node (node (lf 14026924173) (lf 1008905283517022260) (lf 14026924173) (lf 14026924173)) (node (lf 499755) (lf 7896071250339426730030) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 82472767504396) (lf 2056403) (lf 2056403)) (lf 141304358953199)) (node (node (lf 1279072875734867988) (lf 1008918477656555596) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1581245) (lf 9371846809433940754486) (lf 1581245) (lf 1581245)) (node (lf 7315693637) (lf 91270471270436) (lf 7315693637) (lf 7315693637)) (lf 3375405)) (node (node (lf 57727112241161) (lf 8264952078723155656732) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874766045320) (lf 1144050653250683000) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 68726792429645) (lf 8707836094666878156880) (lf 68726792429645) (lf 68726792429645)) (lf 3318163))) (node (node (node (lf 9740205152082650513412) (lf 774711505823563816) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12685058197) (lf 8264952087519248678956) (lf 12685058197) (lf 12685058197)) (node (lf 119311441748167) (lf 1107994370387132486) (lf 119311441748167) (lf 119311441748167)) (lf 135805189939383)) (node (node (lf 1220629) (lf 963877534855512118) (lf 1220629) (lf 1220629)) (node (lf 1466539) (lf 963865986091106350) (lf 1466539) (lf 1466539)) (node (lf 1810589) (lf 90169483231246) (lf 1810589) (lf 1810589)) (lf 141303889002688)) (node (node (lf 15033958556) (lf 1144031961552699459) (lf 15033958556) (lf 15033958556)) (node (lf 5839069255) (lf 8265042170506912530496) (lf 5839069255) (lf 5839069255)) (node (lf 7986798663) (lf 13959299140) (lf 7986798663) (lf 7986798663)) (lf 3359035)) (node (node (lf 3020251147) (lf 9150449837458353291292) (lf 3020251147) (lf 3020251147)) (node (lf 130306155323533) (lf 747682759690207244) (lf 130306155323533) (lf 130306155323533)) (lf 909359) (lf 3285391))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 8265042150715703230492) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097464460) (lf 738675560569667598) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1144045712696983726)) (node (node (lf 110512261111941) (lf 918826693899681832) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915996881045) (lf 7527091331768779194412) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164807) (lf 1044949473161969744) (lf 135804116164807) (lf 135804116164807)) (lf 9372063017957162926262)) (node (node (lf 3557007381) (lf 100066497888310) (lf 3557007381) (lf 3557007381)) (node (lf 1548349) (lf 1116988373421981742) (lf 1548349) (lf 1548349)) (node (lf 139653010940118) (lf 140747018371086) (lf 139653010940118) (lf 139653010940118)) (lf 3260675)) (node (node (lf 417827) (lf 123156242071648) (lf 417827) (lf 417827)) (node (lf 118210990497927) (lf 8265060184905422045248) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 118760544075846) (lf 15638257863) (lf 15638257863)) (lf 3375425))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 9372062967922403770396) (lf 130303739076749) (lf 130303739076749)) (node (lf 663629) (lf 11141341222) (lf 663629) (lf 663629)) (lf 7986896979)) (node (node (lf 9887797121271134789636) (lf 1008900885470511148) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16577454263) (lf 8265060173910305767468) (lf 16577454263) (lf 16577454263)) (node (lf 8120967257) (lf 91268592222216) (lf 8120967257) (lf 8120967257)) (lf 16712130793)) (node (node (lf 5838659591) (lf 1008911876090257472) (lf 5838659591) (lf 5838659591)) (node (lf 1564735) (lf 8265042163909842763828) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 1153035863748902932) (lf 15101272273) (lf 15101272273)) (lf 3244301)) (node (node (lf 125906229436549) (lf 7895963154052764991516) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964745) (lf 963880279742267464) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835899593) (lf 17181818990) (lf 136904835899593) (lf 136904835899593)) (lf 3293511))) (node (node (node (lf 11074183301) (lf 810733699330375708) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971431) (lf 7527136365566029725736) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761491) (lf 15838961772) (lf 1761491) (lf 1761491)) (lf 16712114357)) (node (node (lf 1171471) (lf 95665833664558) (lf 1171471) (lf 1171471)) (node (lf 12953493673) (lf 9150395804158429397038) (lf 12953493673) (lf 12953493673)) (node (lf 1558312547454173258) (lf 8560181037701221892104) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 2089211)) (node (node (lf 5972860937) (lf 1008916274136809539) (lf 5972860937) (lf 5972860937)) (node (lf 17114325167) (lf 1144013269855338548) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 1153030366324899862) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 100616656707719) (lf 7084333436405832597532) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668906183) (lf 9372062994310682837068) (lf 128107668906183) (lf 128107668906183)) (node (lf 9224444023324234301610) (lf 140753058463812) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424599))) (node (node (node (lf 13355786375) (lf 1008892084880957468) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 9371954888128416448552) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 130852286480452) (lf 48934106587207) (lf 48934106587207)) (lf 140204444672215)) (node (node (lf 1712265) (lf 98966986260532) (lf 1712265) (lf 1712265)) (node (lf 417835) (lf 7896107279136445759534) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 972854491232108556) (lf 1810525) (lf 1810525)) (lf 9445881521099733975230)) (node (node (lf 14832345229) (lf 112161125793868) (lf 14832345229) (lf 14832345229)) (node (lf 581699) (lf 9371864823832450269238) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 127554355527716) (lf 15906709733) (lf 15906709733)) (lf 3457327)) (node (node (lf 128104447402149) (lf 7379517370382741323804) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772246155) (lf 891797947497889800) (lf 15772246155) (lf 15772246155)) (node (lf 130307833233580) (lf 1153052360450097232) (lf 130307833233580) (lf 130307833233580)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3277175) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 8265060165114212745244) (lf 15772016811) (lf 15772016811)) (node (lf 7449747471) (lf 16845537300) (lf 7449747471) (lf 7449747471)) (lf 1144045712696983726)) (node (node (lf 2885787659) (lf 1008898681950724136) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 7379562415175108132908) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 140754334384208) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66528440295513)) (node (node (lf 10537312403) (lf 900825483422728227) (lf 10537312403) (lf 10537312403)) (node (lf 8389140541) (lf 7527091336166825705524) (lf 8389140541) (lf 8389140541)) (node (lf 193520556802136) (lf 8560262105793049591822) (lf 193520556802136) (lf 193520556802136)) (lf 3416479)) (node (node (lf 1466531) (lf 1144037463741677664) (lf 1466531) (lf 1466531)) (node (lf 1035937878814244998) (lf 8265105220901695832128) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911015) (lf 127557308317776) (lf 16040911015) (lf 16040911015)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674252) (lf 7527046293573482151976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436448841) (lf 1071947981182058534) (lf 5436448841) (lf 5436448841)) (lf 2007157)) (node (node (lf 95118293049483) (lf 94568939749420) (lf 95118293049483) (lf 95118293049483)) (node (lf 100617327796375) (lf 9150548925446248644652) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 114358336749576) (lf 14564384969) (lf 14564384969)) (lf 136905641238745)) (node (node (lf 5838921751) (lf 105561438289955) (lf 5838921751) (lf 5838921751)) (node (lf 8523358271) (lf 7896125296833490157620) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 10066886678) (lf 843877) (lf 843877)) (lf 3424537)) (node (node (lf 8412526037914533249156) (lf 6641602571436743295004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 9371954905720602493000) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 972886377069330500) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375437))) (node (node (node (lf 1543577607) (lf 864780749122306076) (lf 1543577607) (lf 1543577607)) (node (lf 1071952929991475342) (lf 7527172394363048755240) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 16375832692) (lf 14430134419) (lf 14430134419)) (lf 69827109511271)) (node (node (lf 122887) (lf 878307492533633076) (lf 122887) (lf 122887)) (node (lf 105565331554472) (lf 7527091332868290822190) (lf 105565331554472) (lf 105565331554472)) (node (lf 2056413) (lf 8560226073697495678984) (lf 2056413) (lf 2056413)) (lf 14020088513050675216444)) (node (node (lf 153937533632520) (lf 109962102538312) (lf 153937533632520) (lf 153937533632520)) (node (lf 175926223028284) (lf 8265006136212335362102) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990819) (lf 8560262110191096102934) (lf 1990819) (lf 1990819)) (lf 3326245)) (node (node (lf 8486322024707362447522) (lf 9150368772665060474908) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107132035209) (lf 9371954913417183887446) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792478797) (lf 8707800060372300988486) (lf 68726792478797) (lf 68726792478797)) (lf 3211609))) (node (node (node (lf 11208417415) (lf 1116999920441557020) (lf 11208417415) (lf 11208417415)) (node (lf 11363464594523139899412) (lf 8264925065921484406828) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 65426781003847) (lf 17181925444) (lf 65426781003847) (lf 65426781003847)) (lf 136905775308983)) (node (node (lf 5570224147) (lf 1144021519816441908) (lf 5570224147) (lf 5570224147)) (node (lf 1548459) (lf 9371846805035894243374) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 8560226075896518934540) (lf 8389369933) (lf 8389369933)) (lf 141304358969537)) (node (node (lf 19193643030) (lf 1144026468625399884) (lf 19193643030) (lf 19193643030)) (node (lf 1663171) (lf 9150593966940080570422) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 135250937036836) (lf 15906676901) (lf 15906676901)) (lf 3391797)) (node (node (lf 11342749833) (lf 9150404801462079504412) (lf 11342749833) (lf 11342749833)) (node (lf 59928820162629) (lf 1130522262853320712) (lf 59928820162629) (lf 59928820162629)) (lf 130307430383788) (lf 3260771)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 8265105201110486532124) (lf 59926403915789) (lf 59926403915789)) (node (lf 1504262754050588742) (lf 891797948437413910) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 7315726417)) (node (node (lf 7453250302387237781643) (lf 864785697394393132) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544503578646) (lf 9150449846254446313516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798001593970114710) (lf 1130533264412213352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1693419988264484952)) (node (node (lf 12147990677) (lf 918839888039215168) (lf 12147990677) (lf 12147990677)) (node (lf 4094009373) (lf 7379562419573154644020) (lf 4094009373) (lf 4094009373)) (node (lf 15101321425) (lf 7969669061156398088212) (lf 15101321425) (lf 15101321425)) (lf 3547567)) (node (node (lf 88255274414891845003001860) (lf 139648916504700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 9150593972437638709312) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 129756868477016) (lf 1908841) (lf 1908841)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 25841409253391) (lf 7379481348182792060968) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432137) (lf 13288824902) (lf 14027432137) (lf 14027432137)) (lf 68727597867061)) (node (node (lf 13758472325) (lf 810743593928343587) (lf 13758472325) (lf 13758472325)) (node (lf 135801968320663) (lf 1008900882853265452) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272265) (lf 17180983304) (lf 15101272265) (lf 15101272265)) (lf 17249018089)) (node (node (lf 117657878806662) (lf 1144019869408149568) (lf 117657878806662) (lf 117657878806662)) (node (lf 516143) (lf 8265105214304626065460) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 127553416003606) (lf 1925349) (lf 1925349)) (lf 3440925)) (node (node (lf 56628003282983) (lf 7527046286976412385308) (lf 56628003282983) (lf 56628003282983)) (node (lf 57730333810761) (lf 8265105227498765598796) (lf 57730333810761) (lf 57730333810761)) (node (lf 1117020816129196200) (lf 1044949469739221060) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3359055))) (node (node (node (lf 2617368583) (lf 900827138327379996) (lf 2617368583) (lf 2617368583)) (node (lf 3691421747) (lf 900812292772921384) (lf 3691421747) (lf 3691421747)) (node (lf 14832836757) (lf 2097307) (lf 14832836757) (lf 14832836757)) (lf 66528440148023)) (node (node (lf 95667109314694) (lf 963869287243235380) (lf 95667109314694) (lf 95667109314694)) (node (lf 136352328220840) (lf 819750798014988334) (lf 136352328220840) (lf 136352328220840)) (node (lf 2056415) (lf 1153040260990173192) (lf 2056415) (lf 2056415)) (lf 1720444884832141422)) (node (node (lf 1286173) (lf 963882481382768716) (lf 1286173) (lf 1286173)) (node (lf 21475369020) (lf 7896107283534492270646) (lf 21475369020) (lf 21475369020)) (node (lf 7047258181) (lf 1153040261929697302) (lf 7047258181) (lf 7047258181)) (lf 3326247)) (node (node (lf 1384489) (lf 7084360458003596869660) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747592) (lf 1117015861212676192) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8389501005) (lf 1153040265150922822) (lf 8389501005) (lf 8389501005)) (lf 3473755))) (node (node (node (lf 1122313) (lf 1144003926019784732) (lf 1122313) (lf 1122313)) (node (lf 12148170901) (lf 7379508371979579588652) (lf 12148170901) (lf 12148170901)) (node (lf 12617969311018801217558) (lf 1130522267014070342) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 140204310323415)) (node (node (lf 12013723795) (lf 900819991971561526) (lf 12013723795) (lf 12013723795)) (node (lf 1564843) (lf 9371864819434403758126) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 82472901722126) (lf 15101305037) (lf 15101305037)) (lf 141304291852480)) (node (node (lf 1843357) (lf 117658683932758) (lf 1843357) (lf 1843357)) (node (lf 11953940559313576148996) (lf 1144014369366966326) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274535) (lf 129753513033766) (lf 7047274535) (lf 7047274535)) (lf 3424567)) (node (node (lf 1044928033423917192) (lf 7527136358968959959068) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947140) (lf 698139315498287116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449927727) (lf 3211625)))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 11068532865973856010252) (lf 9150593952646429409308) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1504262753647902734) (lf 747687708499165220) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 202317522337872)) (node (node (lf 42334217805837) (lf 918841537910636588) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388647) (lf 7896107278036934131756) (lf 12282388647) (lf 12282388647)) (node (lf 6510288983) (lf 7674476113383164837896) (lf 6510288983) (lf 6510288983)) (lf 16712130805)) (node (node (lf 188435) (lf 963875879145463872) (lf 188435) (lf 188435)) (node (lf 12953559213) (lf 9150449850652492824628) (lf 12953559213) (lf 12953559213)) (node (lf 15101305049) (lf 127553281785876) (lf 15101305049) (lf 15101305049)) (lf 3293449)) (node (node (lf 125905692598437) (lf 6715371533333206204444) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852103) (lf 9372062987713613070400) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047028777) (lf 17181769832) (lf 7047028777) (lf 7047028777)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 774708756574732316) (lf 10000343173) (lf 10000343173)) (node (lf 11142328842320922066958) (lf 7379517376979811090472) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1728595) (lf 14496784472) (lf 1728595) (lf 1728595)) (lf 13724936101522781798452)) (node (node (lf 95118293049477) (lf 963877534318641198) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711606453) (lf 7084360467899201519662) (lf 16711606453) (lf 16711606453)) (node (lf 1117015867454570696) (lf 1044909887320522760) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2056315)) (node (node (lf 963870385950048390) (lf 918844288233209928) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575599) (lf 9150593965840568942644) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 135249997512726) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 88859811084653856798556166) (lf 774704906136551452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135754527527676485877828) (lf 9150593979034708475980) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040960235) (lf 1044953867785797700) (lf 16040960235) (lf 16040960235)) (lf 3277139))) (node (node (node (lf 4765048839) (lf 963856087936163868) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 8265105207707556298792) (lf 12282388627) (lf 12282388627)) (node (lf 134154915823764) (lf 114359611818052) (lf 134154915823764) (lf 134154915823764)) (lf 113039213249465437307715638)) (node (node (lf 1171593) (lf 1008905279020490804) (lf 1171593) (lf 1171593)) (node (lf 1007677) (lf 8265006131814288850990) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 90169349013516) (lf 1728667) (lf 1728667)) (lf 141304358953183)) (node (node (lf 1279072875734867980) (lf 1008918473160097859) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 17248559293) (lf 7896125297933001785398) (lf 17248559293) (lf 17248559293)) (node (lf 7315693605) (lf 11006410788) (lf 7315693605) (lf 7315693605)) (lf 3391789)) (node (node (lf 57727112224777) (lf 9150395794262824747036) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 10402988040) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1153040265822011472) (lf 68726792233005) (lf 68726792233005)) (lf 3375457))) (node (node (node (lf 11342520455) (lf 819747494782369827) (lf 11342520455) (lf 11342520455)) (node (lf 16443220149) (lf 9150395803058917769260) (lf 16443220149) (lf 16443220149)) (node (lf 122610110881991) (lf 140750777180230) (lf 122610110881991) (lf 122610110881991)) (lf 9372063017957968363734)) (node (node (lf 1946329107) (lf 1008906383028650038) (lf 1946329107) (lf 1946329107)) (node (lf 1466523) (lf 9371909855430677545006) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 17181032462) (lf 14832738461) (lf 14832738461)) (lf 3162371)) (node (node (lf 1335331) (lf 1144031966183538774) (lf 1335331) (lf 1335331)) (node (lf 6912925767) (lf 9150485886046581620800) (lf 6912925767) (lf 6912925767)) (node (lf 7986798631) (lf 14496235588) (lf 7986798631) (lf 7986798631)) (lf 3391803)) (node (node (lf 7181017131) (lf 864776898684125212) (lf 7181017131) (lf 7181017131)) (node (lf 1062970472298815690) (lf 10403020812) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 8523735087) (lf 3375473))))) (node (node (node (node (node (lf 1106053) (lf 3195253) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 900805695703154716) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472298815628) (lf 10403037198) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 131407344877742)) (node (node (lf 13490266249) (lf 918841537642201128) (lf 13490266249) (lf 13490266249)) (node (lf 134702859460757) (lf 7896026213243641315372) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804653068487) (lf 1071971070926241872) (lf 135804653068487) (lf 135804653068487)) (lf 2039929)) (node (node (lf 3556941829) (lf 100063880175670) (lf 3556941829) (lf 3556941829)) (node (lf 4362575925) (lf 9372062977818008420398) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 7969885230639977381902) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 1351843) (lf 123153624596547) (lf 1351843) (lf 1351843)) (node (lf 127007083520135) (lf 9150503900445091135552) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257831) (lf 127556637229126) (lf 15638257831) (lf 15638257831)) (lf 3408193))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 846771849111306380) (lf 1144000075715805212) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223433) (lf 16845684774) (lf 6510223433) (lf 6510223433)) (lf 16577896691)) (node (node (lf 10537246859) (lf 1008900880973979692) (lf 10537246859) (lf 10537246859)) (node (lf 12282290327) (lf 918828890305691692) (lf 12282290327) (lf 12282290327)) (node (lf 8120901705) (lf 747672309497905160) (lf 8120901705) (lf 8120901705)) (lf 16712130777)) (node (node (lf 5838921751) (lf 1008913531800387648) (lf 5838921751) (lf 5838921751)) (node (lf 4362592311) (lf 9150485879449511854132) (lf 4362592311) (lf 4362592311)) (node (lf 17248821465) (lf 1153049057888632852) (lf 17248821465) (lf 17248821465)) (lf 3293453)) (node (node (lf 6641602578041397330052) (lf 8264898035527627112476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259986953) (lf 9371909869724328706120) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899561) (lf 17181868148) (lf 136904835899561) (lf 136904835899561)) (lf 3342663))) (node (node (node (lf 738671712145571973) (lf 819744752848519196) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 131403384938639) (lf 8265006128515753967656) (lf 131403384938639) (lf 131403384938639)) (node (lf 1990867) (lf 16846258284) (lf 1990867) (lf 1990867)) (lf 16443547829)) (node (node (lf 3154239499) (lf 107214061666350) (lf 3154239499) (lf 3154239499)) (node (lf 16711688373) (lf 810743598760230958) (lf 16711688373) (lf 16711688373)) (node (lf 1827037) (lf 8707754990291166740488) (lf 1827037) (lf 1827037)) (lf 2056435)) (node (node (lf 153933104447496) (lf 1008916280780783688) (lf 153933104447496) (lf 153933104447496)) (node (lf 1144019871287656622) (lf 7379562420672666271798) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925315) (lf 7969930271034297679894) (lf 1925315) (lf 1925315)) (lf 3522847)) (node (node (lf 100617059360903) (lf 7527055294175667142684) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125705) (lf 1144026463994871884) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 140753326932036) (lf 1941613) (lf 1941613)) (lf 3473751))) (node (node (node (lf 10134610055) (lf 1008913529384468508) (lf 10134610055) (lf 10134610055)) (node (lf 64324987412517) (lf 1144006672785571880) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 138005084799044) (lf 65426915254343) (lf 65426915254343)) (lf 140204444672183)) (node (node (lf 114358739894408) (lf 98964368547892) (lf 114358739894408) (lf 114358739894408)) (node (lf 11585104751533025017898) (lf 8265042160611307880494) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321741) (lf 140746884153356) (lf 6510321741) (lf 6510321741)) (lf 9445881521099197104318)) (node (node (lf 8117414155484147122316) (lf 112158508154947) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 8265105215404137693238) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 129753378816036) (lf 16443580645) (lf 16443580645)) (lf 3506479)) (node (node (lf 11342766217) (lf 7527091322972686172188) (lf 11342766217) (lf 11342766217)) (node (lf 1053954476615417994) (lf 1130512367248523272) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1067481769849749676) (lf 8781695132953935151192) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3309943) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 9150503880653881835548) (lf 1417261) (lf 1417261)) (node (lf 5033746447) (lf 738675561106538518) (lf 5033746447) (lf 5033746447)) (lf 7449976937)) (node (node (lf 5033271307) (lf 1008913530189774888) (lf 5033271307) (lf 5033271307)) (node (lf 30239992635415) (lf 7527136367765052981292) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 1071975468972752984) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 66528306077785)) (node (node (lf 12147925139) (lf 900825489529700416) (lf 12147925139) (lf 12147925139)) (node (lf 4094074925) (lf 7896026217641687826484) (lf 4094074925) (lf 4094074925)) (node (lf 193520556802128) (lf 8781623034677966864398) (lf 193520556802128) (lf 193520556802128)) (lf 3449251)) (node (node (lf 1351717) (lf 136350381604984) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 9150548936441364922432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 129756331606096) (lf 16577781959) (lf 16577781959)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 8264916056523206393896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223437) (lf 1107976778201088038) (lf 6510223437) (lf 6510223437)) (lf 68727597867123)) (node (node (lf 112711552835723) (lf 94566322036780) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968418983) (lf 963864886579478572) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885015) (lf 118756383326216) (lf 16711885015) (lf 16711885015)) (lf 16712114409)) (node (node (lf 118209782145171) (lf 105564056027200) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 8265060178308352278580) (lf 4228309039) (lf 4228309039)) (node (lf 843811) (lf 108861718052886) (lf 843811) (lf 843811)) (lf 3522841)) (node (node (lf 1368103) (lf 6715389547731715719196) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 1117002667073142856) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117020816129425576) (lf 1044943972181000260) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3391821))) (node (node (node (lf 2617319431) (lf 864776894858919964) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260750) (lf 7896107275837910876200) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443449555) (lf 16846323828) (lf 16443449555) (lf 16443449555)) (lf 69827109511255)) (node (node (lf 385039) (lf 900827139937992756) (lf 385039) (lf 385039)) (node (lf 136352328237236) (lf 7896026214343152943150) (lf 136352328237236) (lf 136352328237236)) (node (lf 1810587) (lf 1153035862943596552) (lf 1810587) (lf 1810587)) (lf 14020088513050138345532)) (node (node (lf 1286299) (lf 109959484866627) (lf 1286299) (lf 1286299)) (node (lf 175926223028284) (lf 9150449851752004452406) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 8707836062781040951318) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 8486285992611741450374) (lf 783712105391308828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906121) (lf 1117010363654537302) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478765) (lf 1153035867104346182) (lf 68726792478765) (lf 68726792478765)) (lf 3277145))) (node (node (node (lf 13355901063) (lf 89620667662364) (lf 13355901063) (lf 13355901063)) (node (lf 11363716799950764785700) (lf 783720901484331052) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 65426781003799) (lf 936857584546742342) (lf 65426781003799) (lf 65426781003799)) (lf 140204310421719)) (node (node (lf 10134659219) (lf 864791194952532022) (lf 10134659219) (lf 10134659219)) (node (lf 1548443) (lf 8265060175009817395246) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 1153035863212032012) (lf 6241755165) (lf 6241755165)) (lf 141304358772929)) (node (node (lf 19193643022) (lf 1008923970718318659) (lf 19193643022) (lf 19193643022)) (node (lf 1728707) (lf 1008906380411404342) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 17181212708) (lf 16443547813) (lf 16443547813)) (lf 3424565)) (node (node (lf 15637749925) (lf 819740902410338332) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 1044920334828765192) (lf 44535388872717) (lf 44535388872717)) (lf 1957999) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 11068316684945203691532) (lf 9150548916650155622428) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1504246260973486094) (lf 1044920335768289302) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 1657385143260479568)) (node (node (lf 1155085) (lf 900814488306286627) (lf 1155085) (lf 1155085)) (node (lf 11437512780695877238806) (lf 864785694777147436) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 1108013062084804712) (lf 1777753) (lf 1777753)) (lf 1693419988130267224)) (node (node (lf 12147925125) (lf 918839882200670272) (lf 12147925125) (lf 12147925125)) (node (lf 8389107757) (lf 7527136372163099492404) (lf 8389107757) (lf 8389107757)) (node (lf 17248821471) (lf 90169885884436) (lf 17248821471) (lf 17248821471)) (lf 3383707)) (node (node (lf 88255274414894044026257412) (lf 139646433460291) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166964805) (lf 1008911877969543232) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032805) (lf 17181638744) (lf 8121032805) (lf 8121032805)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 109964249595939) (lf 4630683653) (lf 4630683653)) (node (lf 61026049777679) (lf 8264925063722461151272) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206733) (lf 16845946950) (lf 15101206733) (lf 15101206733)) (lf 66528306044981)) (node (node (lf 11611119757) (lf 900815587817930787) (lf 11611119757) (lf 11611119757)) (node (lf 9076653868811560468630) (lf 9371954890327439704108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 891787497708224520) (lf 16711950553) (lf 16711950553)) (lf 17249018073)) (node (node (lf 117659959222418) (lf 1144019866924638272) (lf 117659959222418) (lf 117659959222418)) (node (lf 8523341871) (lf 9150548929844295155764) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 129752439291926) (lf 1990885) (lf 1990885)) (lf 3473693)) (node (node (lf 30239321546759) (lf 7895981168451274506268) (lf 30239321546759) (lf 30239321546759)) (node (lf 48933703852041) (lf 9150548943038434689100) (lf 48933703852041) (lf 48933703852041)) (node (lf 1117020815994978472) (lf 1071971067906097220) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3408207))) (node (node (node (lf 4764852231) (lf 918820090991370268) (lf 4764852231) (lf 4764852231)) (node (lf 12282405043) (lf 7896125290236420390952) (lf 12282405043) (lf 12282405043)) (node (lf 134155184308434) (lf 2097403) (lf 134155184308434) (lf 134155184308434)) (lf 69826975031351)) (node (node (lf 9597722761) (lf 963869282075697204) (lf 9597722761) (lf 9597722761)) (node (lf 516157) (lf 7379562416274619760686) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 1153049057083326472) (lf 1826971) (lf 1826971)) (lf 1720444884832141374)) (node (node (lf 1279055281468375052) (lf 963882476215304259) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1581247) (lf 8265042165009354391606) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 1153049058022850582) (lf 7047258149) (lf 7047258149)) (lf 3522857)) (node (node (lf 22542605918217) (lf 7527082315773431414812) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258696) (lf 9372063005305799114848) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8389500973) (lf 1153049061244076102) (lf 8389500973) (lf 8389500973)) (lf 3490139))) (node (node (node (lf 2751537159) (lf 1144000075715338268) (lf 2751537159) (lf 2751537159)) (node (lf 99517816152213) (lf 7527082324569524437036) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788950) (lf 1044943975603830854) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 140204310323383)) (node (node (lf 14161207443) (lf 963870386754863158) (lf 14161207443) (lf 14161207443)) (node (lf 1564827) (lf 8265105211006091182126) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 7305586271203111387150) (lf 15101304989) (lf 15101304989)) (lf 1157564758855778496)) (node (node (lf 15101075613) (lf 117656066375747) (lf 15101075613) (lf 15101075613)) (node (lf 11953940561512599404548) (lf 7527172407557188288576) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986864231) (lf 17181229094) (lf 7986864231) (lf 7986864231)) (lf 3473719)) (node (node (lf 1400875) (lf 7896071240443822080028) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 698140415009931276) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1040495) (lf 3309929)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 1008892086760243228) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 11007123492) (lf 1712209) (lf 1712209)) (lf 202317388120144)) (node (node (lf 9887652997285959254020) (lf 963864889196724268) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16577388723) (lf 900814491796176940) (lf 16577388723) (lf 16577388723)) (node (lf 5973401673) (lf 78074452492296) (lf 5973401673) (lf 5973401673)) (lf 141303956300009)) (node (node (lf 188423) (lf 963877535526600768) (lf 188423) (lf 188423)) (node (lf 12685058221) (lf 864790092823658548) (lf 12685058221) (lf 12685058221)) (node (lf 15101305041) (lf 17181081620) (lf 15101305041) (lf 15101305041)) (lf 3326217)) (node (node (lf 99517145063557) (lf 7084306414808068325404) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874311) (lf 1144019866925105216) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751456828358694338600) (lf 130857722298476) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 878296495806578716) (lf 11074084997) (lf 11074084997)) (node (lf 11142328850567594852366) (lf 8264961092519480180776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7718232147) (lf 16846094424) (lf 7718232147) (lf 7718232147)) (lf 16712114419)) (node (node (lf 112711552835717) (lf 1008901980485607470) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953510057) (lf 7527082325669036064814) (lf 12953510057) (lf 12953510057)) (node (lf 761939) (lf 140746615717896) (lf 761939) (lf 761939)) (lf 1024123)) (node (node (lf 1543675913) (lf 963880277192015939) (lf 1543675913) (lf 1543675913)) (node (lf 17114341567) (lf 1008905280899776564) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 17181098006) (lf 1990887) (lf 1990887)) (lf 3408159)) (node (node (lf 88859811120682653817520134) (lf 9371720694350722990108) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 1008918475039309900) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726091) (lf 1062968266563715140) (lf 15906726091) (lf 15906726091)) (lf 3342675))) (node (node (node (lf 9597689991) (lf 963877533110681628) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 963862687556223016) (lf 16308953267) (lf 16308953267)) (node (lf 134155184259220) (lf 138002668585028) (lf 134155184259220) (lf 134155184259220)) (lf 140204444672243)) (node (node (lf 1712271) (lf 1008913530995081268) (lf 1712271) (lf 1712271)) (node (lf 516147) (lf 9150449847353957941294) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 118756651761676) (lf 2056395) (lf 2056395)) (lf 141304358887647)) (node (node (lf 10537312397) (lf 1008918479804039244) (lf 10537312397) (lf 10537312397)) (node (lf 2105537) (lf 8265060179407863906358) (lf 2105537) (lf 2105537)) (node (lf 7852564549) (lf 108862657576996) (lf 7852564549) (lf 7852564549)) (lf 3457325)) (node (node (lf 10920940888539839889416) (lf 810733703155580956) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 630859) (lf 16845438984) (lf 630859) (lf 630859)) (node (lf 130307900154029) (lf 1153049061915164752) (lf 130307900154029) (lf 130307900154029)) (lf 3408225))) (node (node (node (lf 13490004103) (lf 864783498371137576) (lf 13490004103) (lf 13490004103)) (node (lf 12148056213) (lf 810742499248603180) (lf 12148056213) (lf 12148056213)) (node (lf 135804250415303) (lf 140754334302278) (lf 135804250415303) (lf 135804250415303)) (lf 9372063017957968363702)) (node (node (lf 3556941843) (lf 1008906378532118582) (lf 3556941843) (lf 3556941843)) (node (lf 1400987) (lf 9150593962542034059310) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 936826793187901454) (lf 15101321431) (lf 15101321431)) (lf 3187075)) (node (node (lf 303139) (lf 1117015863829921888) (lf 303139) (lf 303139)) (node (lf 5839052807) (lf 900825486912454720) (lf 5839052807) (lf 5839052807)) (node (lf 6912794663) (lf 15570108484) (lf 6912794663) (lf 6912794663)) (lf 3473723)) (node (node (lf 3154468875) (lf 9371810766343270563868) (lf 3154468875) (lf 3154468875)) (node (lf 990906280989769868) (lf 85221546950668) (lf 990906280989769868) (lf 990906280989769868)) (lf 140203773485231) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p28112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xad40e94f5382be04627a8c5530d1e364272bc1891cad3d3e279852a9e9b11a41c04f4b85060d7c16a4e57854e395a7a4c06b1ccd3c962c88f249e8f16f436d86029e8b16fc2714f43854e04da7a0c35f0df53cfe3fb871d8fb61c7403d4e6380e2398a243c5bd0bc512162438484871f01bc1c7445188a2138a79ecf350b613cee01e80888ef720bc3bd82e69e731514303438d86d616141e4838c88c3062472b445d88ba13242304f378cda124279ac5350c0d3cce26c84d309153cc617d82489e5f0aac09c4f2d84f60b5213ac27b04ea0c0a1c7c58506d60f141c74f2b8892138a794c5410a86008a789c36505223c2478e87a59e261e92242c48509c53a6e1b58583078a3a6a32fc65f0a9d0ace0288f16855f0abc159830283a306240e84f278b7a179a792c2a903a13c8e2de86069e430d8c01683749db31ccc39f47959db21e5278fc02d1e1d3c760c0857f037d3a862c38ea09e3716043034f1986ca06042bf81bf07020a3423186829e2f0d942bd846707013c5672c87a09e271f6c3a94f1189a60ff2787c3630abe0dd2249c1610bd9124624884d109253c360388e789e171114247405985220162784c57b08e20e02783c7db0e393c16030808880b3060402c438f89020e3a781c00b000e04ca780c007026901662ba8059037d3bfe313869d0d050e261b583889dfb01ac1c64efb8d820ce436b8ef99bf605b272bc0711cad3bde23f83889deb04ec58f831714e504ee1868307061229fa09bc13b002604da779c6671d393bc60c38043034d17b607781188bd317b429a85e89ddf10cc27a84069ddb209c3afc8030ebd36462b9859e854b189c324429f854a0a7c181419381de04d2018c17f006208540c946858d8a1bda340c6810a7e1a126c7cd8f1b22183c6c641d38b22074a775c33d1cd51dd640b87749dd3111c31548078f4220744034ee78316081c011452f802a153a296c52d0a5e064a772c36500ba0e02771c25706053b8617782ff044d3b7e0c4858d0a9d3b7630587189db701ec3a4c7491db3207438d4ed78c161fca3cfc07b0f3e206c38c4ed5840a0922410c5810b5d1c36410870d0fbe1432769c329069d2056185834e8e1f1c3c40a4ed1861a1b2a1b9c36306e53b3e40d879e9d9b133c27083fe9d9705fc0c946cb8d7e1b2a764c6bf06261b2a763c5810b593b161b1855507560dca761c607040a0c0a760c555075e167a75fc4f907fd3af636285030cf21b9275dc331024205b275cc335019e05ba74ac3291d293ade18b85dd0d9d3ad62878eb386a23ac63f287e70f19381e27685d51c0d3abe19f86e69d5b11dc755c7c50e811c0e0c3803f0ade0a040f681ac8e03001438187009d53170c1f3439180de0e42753c50f0db23a966fc87dc8e5b205c396439186d612242c783909d470d143744ea183120a9c0f481d09d3f155c0c94e9d86861b8a74dc47f071d3a662b385ae9d2f097c1814e95861a0d42374c6c50dd13a4e22284e29d230814113479b8fb61e6a747c81d0e913a361e08e518b0a3a2a3a6c0f106051c2e385874c812b054c04a47cf8ff61f3a39ece510e790e2e1b5838a9d170dac1c64e8983123a2273cc36b1cf13a260e885870b260f5a737ce6f0e793a1e2f7824e9d0b105c741c7110e851c5e38b873c9c17006409947b99c161ee2740c5bd0c0539fe1af8d3e9cfb396c40f4e7b8d8a074c2c685910dd139e62c9838c9cef06240e94e7581ea04ca739c0ef026539c621e84588f6b1ed4737c82f0fb939b6089810d004539ae102824e9cd313e422c4e6786d60e42732ce530a1d398e1b58593072139860c4859303a5397e27a843307fd397637586ed172d202e222845e8e4b202c3924e4b8aaa392a72dc82f0f69396640e87949caf164c0e847c1905e1f0272ac7330fbd1c4638887b88ebb208c3ae47178e2e1f742874e539c0a1f7a728c82f103d1f263f387c88f8b1c3c3e24e4f863a38b23e6c795103a1f32726c76f102e1cd2725c55b0c3d1b8e36286e29c931e5440e87f49c8f18d418986cc9c8b16f42f24e438ffa186a720c5890c0538fe102824a9c7b160c2d645b7840a17840ce82288b6b16d429985b69c7714fc2a286029c7314cc29a86029c6f1c4c4144e35812e38ce2e38e2c905b162433f47fd905a20bc3fe48018e22200270dc3151c3538c66fc881e8dab1b042fb86d49c4f0c447134e2f831606341814e2d840a08b26fac6c10bee37d2715c3e309c538a62cd861c8e9f1afc3a74e278d7e13c431a86cc9c4b1e1c399c8230e651d66706834c8dff0c7c10281991c460fec11442038dfe1d641014e238332388618f82268edb208c3b64e1f86da0dbc2714e1d81f618b422d4e1b89e2175c3674e1984ae385270bc30d0616281a70ac205063e0c0a709c4f102b5384607d81489c1f1afc31a834d0d96383670287868e9f13c4366460b90361d3a304c6090a7a182a3c7c34d0e2b1c543c747698e2a1da23f5c6ff0fd614c2705c80310651d9640187648ec320bc3b04e09888a116a703c61b0d9e1ffc702c823104137fe3608dfe9c071e14700c82f0e7937fe2fb83390db237f60b78dfb906a1d163f387449bf320bc4164df7863e08a26fac32d0db21ce61a8882d105e1e12389c7130e710d56215850e86a70d5416b83529be713ac185815a9be30cac0b64def87c20ff26f6c32706a5) (ReplayFast.packedGroup 6 0x94417a824c8da3139c80686d0a07b175c81e505d868a1b9a137c635062e175c3658825104e1dbc3af826ea0b715bc0d541cd8b22073282cc4e90fb1415e22680f8847f07e4067823ea0ab17e4829c3390db141462cd8d9ca09f166c34b4eaf8a063aba7fec23f1ffa1062826c4ed0d9d412e153806d1ce53a1e0628e868eb71dec3ad8218a0931d9c11f50478ada06a23b3c7450ecd09be0c8821905ca09ba822c25504dd410e2ee84ed0701410627686d0a07f0f7c1fb503d865a390a36bc32d0dad40ee2ea86cea06b02cc81a5039840a0d1412750378672407281ac0a9004540ce3de8828a0630d34817ce0d0d9d390e2fb8e42a05b116c201c4d9080540ae2ea83df0d9e1e0e3c183f4a0530f7c1fa50278eea1d02812c58d0399408e034824e9ae7075c6b95021838e407e0698248a03b17dc36c501b8c9e1b5a80cc0cf02e1405e11390158ada06b2809c445091940461ef8418a01f1d943bb500d90521ecc2844e439c861b62805ce8308313bb67768218a013126c28847b98f721052803c10502b540162228456889f113c27150038cae1b5a800c3330ca21b5a1dfc37b077d3ffe2c381cc9ffb1da43dd4ffb8f621cda3e4c7c910691e0e3c188289ff315bc0d44ff7904a3fd638786969fe70f9c2714ff1904e1ec41fb4fef844e3fb610485e29fd701140d34fe9838209227f3c2bf058216d27f2c56903513f8e037838a9fc315a47efc03f03553f762bf81809fb703c41314f9380d23e4a7ecc0670269200e4018efc9faf013403d477d8aea013c7ca8f5504aa0cbc11f87650ef93f5628086e49fa701ac796480d80d2203279cc53f1e711d263a481949f7701147dd4f978ac63e5a7e8c06d054e07427e7c0450ade0a240d64fcd8f8611ca70dce1b0e353f2e0498ea89f93009c7e3c04b00f53f160f08e569f870a040d64fc188fa11ec2714fbf84fe04627dec3f70f621f427ddc1ef0ad23ee613f81ac9f6f159c35485ac9f6b01bc7284ee98b0a3ba276ec579004e3b7274fc5631d3d17161f085c49f673d5c3ce871f00f53ec62bc804f1dbb08dc03d8edd03013ebe35c83cb0b693ba61e08ee89f5b161435c83c50b653eae35c85ae9f53164c0e74fa78dfa3e9639080a09f470c7c7164fa180c602227cfc1f1007e018c2c385691f3b07440e781ad1c3206aa7cdc2f504590e36032838c9f3300fc0d34f9780723d5a7cac57503b60602203c6fb0de60d6437444018802132c2034f93848e163473b480d848e2032228c45508a13d3602d8f4c9f231884787865b0fae1e627c7c50d1f1b1e043ef4f8b8c2635a27c4c20d0a9d3e1e29e85e29e3333ec6b0840b1ac23c646af83c900ca35943098f771ad13e16283817a9f0738e44104f818b023dfe2b285ae9efb0d0c1814f7b85061aac16a4f7980c2064a7bbc58b1ccd3dd614184569ee71efc3984f7189e611627b7c4f507f93db608780f8904700cc4114f1999f63c646b0840b1abd293e0918a4e9ed71ae42da4f6984ba03e27b2c0330ae6208c78a81bc9ea313e478ec45909b20ffa78cc06507153c4e1f180949e130bec15b4ec58e0e1d4a75bce5906e13a7e1f783729cf7018409a4e478aca16c270dce591ead381e700816c8f4b1e9477e482f8a4e35ba411c3ef1d891a8e2d386a30d5a18ac2a7481d814e008a40dce391d8d205e2c08e80901b16340e74803851a04da3fdc05d1e311fe635f8e068fe3062473d47ef87463d423f6c05d1e251f9e1b28f088fcb05fc74f46d18d7e3ada1c0c6bf0da1065e0bf8196832b05fc0ca437186c60dc21bbc36306ed06f61b28380830306040de46d78d821b5a3edc6bf1c351f6635f8e468d9b1afc36646cf8d7e1b3a36cc6c10db11e461d78f648eaf1e443ab47478f221d1a39dc7910e751cbe3c8872e8f7b1f9c3de47b38fce1f923c1c7e70f651c263c187088e3f1e0c38f47078fb61c1a393c7db0e4d1ec640187b08f57200c3d5476f902e1dba3c0c8230f011c1641187048f5f208c3d745bb905e16ea3dfc82f0f7d1dc641787708eff1fec3bf47d78ff62032391c81d0e451bf640d86fc8b771fe42dd45318fe214c23eac7ef0a611f4e3f68530898b1f6426247d18faa13123dfc7d109891ef63eb84c48f031f4c26244438f7e110a3bfc7bd08850b9e3c082e68efb1dfc17347058efa0b9a002c70500091bf637e80048e0f1c1c00247098e1200122a2c5450bc93bfe2c583889dfb017478e42b3874a0aca774c36b1df915763638ee8806315740184ea986da3aa2757c6c51d5d03e60a880f88c571b1c31546e18d8a1b82372c6c50dc91b9e36286e6839f06240e741cd831207321f3c36d07cd059e0a78166835b061c0d641a9830e06a20d5c1870355072e0c481ca8b8b1b242e24263831a098a0d3c187034d1d3e18c874e9d4301b47504ebd86863af2730c0711cc13b5e0118541039d124e222848a850f0a1c249458f83ce395a118c4890b1e0aac77f41bf8aea060476b81be845708ac17682309ecf163c7454f65806e0dd27b1c0651e5b162c7454e19868238621aec35d1e593d8603181e71e491d563c187549ebf0a7418142b58b120ad27aec5031d453b5e76b859e9eb70624154859103993c960c48f249def163c77b437586c615541ba4f599c4a0d2a7a6c3651e993d5e1b183749eab06040df42b58db619f20e9c06d0312)) (q (ReplayFast.packedGroup 6 0x1146059093034904f6042819f008e310438f8bdd03ba04f460f804518151c7e042819f187a011c620803f078e307c0ec8e79184904f60ee81db183e30947e281a4810b011c6208085027a2f74270c3b3186104f661883ab01ca30e2042c0471882067c440802517fa13840a784cf027a00fc01e80e51862307c6058c3907fe208c1f7879d0e16065408289a3010a280209ec0471882067c4408025187a2f7409e871f00f522062aa8c308e3f1c6c72c80251eae30c2240c1a1044d04f60a88051009e013461a8c2518221204153813c833f05440a98881004614e40a981511102008c1b58c35033e011c6208c31073203945ee80510aaa2ff401984cf09ba3d5c3ce871f00f607540ee8885183e3f0c22f488583aa07747dc8c1e9103067c618804718822ff417f82ef030e089c44083b301ca2f72440cc41030e307c0c48c2503b2053c07281f5110221ec41d809d086a22120cfc19f02a6054449d80230a76152417782ff030e089c74f4eb78a4e2a6e1af817a9277067c27084cf0a72151c1ff85e2808f067c2708151099e054c0238a9b004624ec1ff85470aca178a49dcbfd02a605440238a9b004630c4019836b186a151c2a5893b033e159417f82ef1fae30f41cb8eb7044e307c2f3856307d20dcc3c9860b1d9e03945ee82b318a21a942d781d503d21fec6124eb79d6e07bc2d74eb7899e137435784569d3f138426783ff0bcd2a6e0cf818705de0bfc11385490aca179249dc15102a63ca2023c19f0aca0bfc177804703aa3a7c5ee893b187a3adc54d908f0a7a179c11380451135423e54d85650b620f042f18c350b7a422606f904a989b0ec438d87191cb23b3c78f82b3189a1a6c6284a9b8aca2a6c21a85b0a097301c2098c489d9b104c6034eb79276011c0ea819f1d6e159426784dd0b5e315435484569d6f3a7c76680e69277011c0ea819f1d6e30e482583c5186a24ec2c08409189124ee2b2893b0b5d412e74f819f008e3adc0ea856501ce16c4766c2ff05ee054c2c085870496035275bc1d51f5d3a7e02381d51d3e30f41e7893b0b693a7e01e84cf09ba293624b8458810301441d8871b0e3239647678f1f1e2e31343138c50808f011c61e8c3117fa02045ee8a4d1872226c1d88025008a307c74f879d0e3e01ec0a1804f1822412c6124a4d9862011c61e808117ba0ec4012819f17fa0bfc1778a4d008a089c60f85631d6e1c6c72c837307d217a275bcc3d02a2135c26e8fc9180e050c7748c11026a39cc155848a949b011c61e808117ba226e0a28c0a81034284023cc3117fa0bfc17b80470b02161c2c28c49184a092c61a889b17ba03941e78c391d9a0fbc1ca80811499226e02e815307363b748444047986200940cf8bfd05fe0bbc023803d008a2f741138c1f1136312475b8c391faf24ec7d64eb7875a102474f8c350f3a0e3c38f8fd71821394661a84091871226e2b284e1099e16f472885e707960ffa023cc31004a067c5fe80471ca20e4c1e283cb079e30d461c8bdd00a20fbc03d8eb70e35011e605819f1892011c01f8bdd12763eb461c8409113630d27d6c565079616b2023c19f0aca011c1e7893b0b593946006800f0aca0bf426e86a38b7a16b435185b095370bfc17b81530b02161c2c28c49049630d42099088833f067c618493b8d66315244dc38f034b04fc608419f97fa311444d82ef05fe08b427084cf0ab60fcc2028a9b042a307c01f804517ba302c0cf81451879067e022803f17ba009426784dd033e06941b987930c1624ec0d4856f08bd24ee0228c0b007e2f740a881d5027e3044781813503c20a342408c251dfa30d20d2c39307660e6c7288c40833f00fc5ee819f034a24ec1d9839b18823eb461a493b833e0114605803f17ba0d8c012814f06e61e4c847893b149a280403b80992135423e0228c0b007e2f740a8814f027e30447818135057212c40bd4a9b899e13842028bfd188a0fcc44d82ef05fe08b454d8045212a302c140909714ed2a6e26784e1080a2ff462283f30ab6226c01282ef05fe08b460f908f17ba2a6c0234e519ca230d254dc3f30ab60ddc3ce870b006201e40eb8a9b184a412c608812302862a8c2568c3ca11f307c0a789b5004a00f46058105032f065c847874aa1431374267909f807a1162356c5670d5a16b284ec39307723f4c63b509b81fa1bf284ccc730762316284bc14f020a26d284ac4cf09ba117a849c2a71e0542462c381cea11f1e6c1bb508d82a60352844c0d5180d226e17782ff045a13842678c4517fa42242028c1f042a226c1f98c30a1132ff462282ef05fe08b42708151099e054c0c3908d0046101461881d506d60fcc2ad8033186a423c49e8373010e1e745ee871f2111423e1cc839b188207c45ee508d82a2054c0d581870a72008a845c32b069d226e0a8815311362274011508980a201ea843c12302d5421604e815ca1070dbc1b5848ca103108c273809d02ba3fec839507f8ad6115a83ec4e92061170e36485c309c541ee2759006a0f31b042758780a0ef11142568458a0eb0db41fe507389ce40fa838d0011d4a1432837c3db07a61614733506d9caa1432835ce550a1d41a67378510a0cf1364269848ea0cb05bc10ece6f0a19086e10e82db0435418e6da8ccd0736372a830cdf9206d417e17682e90386407a806c34504a3199428186e4849b) (ReplayFast.packedGroup 6 0x204628860b1d9e160c3fd85af184a0714036848d0d050dd662280491862060461a82fd0aca22141ba83fb008e15cc61e86a321110dd66228181186a0bf40248c310aca22141ba8c3d0ae700b4028807b0f3e313471e8c5086eb149421d42fd873630c20c0c18105fa30f41d88c3085fb06041c982fd00d6301c0248585188a1a8c624840d18723eb4257838883030bf4035836b004a3b6c612804f009222146228375187a0f143518c4903021d4c094871c86eb0bf403787e685fb0dac0128edb009231140a88153008e008c3818c3106ea0bf42b947e7828630422b9cc3d1276226a17ecc2505ee0bf474d838f078a314415b8c11052223d21bac565075a30e41fd85e2804b01246228c31004a0e6c1d683b1186a30e461e85851fad00960248c450ae6001c0238025009222146228c2506ea31247d880d9180d15e66178ecc8ae7161c0f4902289c303640234375800e011c2b285bd0bc602fc2f2404989c201246204225830e010c011419f881630220bfc3fb0186083c1128ecb183d01260248129110a30c444080d9180e012c7d94129805a30c2024c047025201a4612812902fe3b748508c41185a011c024888500f61c643058f950bf6011c02488850aea01ec38c860b1eaa0a3476782f700ce135c63c8c19191e1fb40de8c9908c61a9c3408eb70dcd05fe09480df188a16f4023812900ce01a476e8885033e42ac0bf8c771856305c3f69095192d05fe76e8129033e011c024888502fe1d4c7838c2d00f505fe4428edd0252067c8558c450b7a011c0338069212a05fc6148c1500b231ea0bfc0470252019c0348049110a05fc013807b0e323b3c0dfcc110fce31420cfd09d190a0e9c637417f98022fdc5fd8c03074e1fb2094cedd186a04a476e80470092001c4428c41074e06fc1ba802700f61c6c38c8e590e463b3c603804700da31142b680070116104c0cf8c190b7a163430381c30356083c0bf419f80921f9c2b981af033e31146328c691e8e31aa2b9cc450ada001c00b82fd09ba15541b983e903c206b414085730c5604f464c4573890e3c921bac3a7110a2fcc5fa871b1cb230b41ba8bfe837f30b41d38573008e0124442807b0e323b3c0de84630c1601d40398803184905fe0df80a082533b7402382ff05ee428461a85790492071c03681c318820d940238049110a280403d87191d9e15cc0de817f180a2fe4607808b025204b443e86fc82ff011c024888500f61c647678573037a0d9438d817f180e2ff4608808b02521c022bccedd0af2412c61a45799dba280477080470092221462285bd21423104618807b0aaa1c6c72c83730c0e0fa42998f2689c3138462041818af2060411b8c069dbb0bdc023806b05fe01c41248049110a31148468c49186230946038c4117fa0ecc76e4bf580f63f245fa50979cca1b3a7adc3551ca61b3a605c58b0c0d2216622803b9eb600ec84b81d518163f0c023806d1109302e62081dd183d00ee01d8bdc910b3d6c0ea8c111882077460f856d1f86011c0038885027e302a7adcf5b1d6e31527adcf5b03aa15947e18047000e06b41408fbb09ba133c22d5023a04631527e1c0431f853d6e01d8f5b1845408e2b289a29eb7161c2b281d513463152792c2ff05ee3d6c8118f249847309460f81d717b9307660e8c2b03ae308a60ec1db03ba30727e1c56d044a06aa02dc07f216900ee02d80070076011a74fc15102a63f0a381c15102a6151c2a4802280b71c0c07281d5216a018c02d8e9f00ca017c84d50b581c2011a84dcc392136301a02dcc4100b63092381c1d50ada1c0c0d650958b12181a381c27f0e064252859c563216300e4857c3931ead386e1c98e1aa15b038c0234edb82a2054c0c4807100453ade0a78eb69d97158c01c8edb1d95072e03682a7039542ae0698046a13b0e8484e4c8f9832050c64750a989e20c6436750a78616429675c90a39c060d3a850cc41074e30d251ac0cf1469426e206840b18f13ea60388fa8a13313c43675097984a076c6205093a00237ec75d508f8b061a942d74e9f802a005c2c08e9e8d47159400a801705fa13742c086a2a11b162c7914fc5818a039a7dfc66509152fd60a8814f005228047df8bf49f8714e429d80229e3716f478d4c2f85fe0bdc6174f8181ba09227bac5651c893ca60f285ae9d3f159417e84dd0b7a3e042a786af0d4a18aa73cceb106a930be125908c985b009c0168bfe97e342641d2839b18c12806015802717f11e7e028879f0565268e35a85ae8f231604301471f8d662fc20dfc3e90bc506962b685e2833f067c2c68589185d067e64c8591185904f62de8ede810b03941e8405b83b2307a02ac36b07ad011e02d80471882054409e813502660a3415382ab184a314402a87910e3e220434681bf033e013c3fa8bdd1cb2021202ac4dd092e135c245836b18a21a340a881530f22008c0c38c1f0aae07640df804f00aa2f7406e8c06827b016c608813d092e069449dc151029e133c26e8f75023104f609e805a8f230ebc618471f83b2076c60f803f17b904f6608813d007a06960a08c0a827b04f4608419f8ae21a342cf413d82862f72042c03d18621e44605405b808e31045fe819f010a04f461a8573034a2f7401f8c31183e0e640ec80e5184a30e47b08823212631443c98c111d9e016c23881bc834b07740ed8c1f184a))) (q (q (ReplayFast.packedGroup 6 0x43b627886c29c6b0c6427887331c0a38d2743c3391d0d43ae2e38228982b0cc460a50e98a661922873c81f0fb138d626e8e350d9d4076199901ca1cb1ccc0ad476f8e6a1dbc13650e38ede1d02870c5670c9139367268270a1bf20a438986c2a1bb190c2a7475f89e20c643af84dca1b70dbc22b5073a0e61e1286cc32d203930be2ff8c2ea1af0ce40b650d5867205ba08bc1171cd1434e27c840509b2117a868c53f0b5d433e7018eba8423084436550cd88163622865c0fb02cd43262f780c50499431e3968740a18b12b42228e68a18715ac2f245918b221a0a39cc7390db143064008618a17f140c3745027a04e0a4a6fed053067237f26fdcdfb1d7542f622284ad217713e422b50b98aca16bc85bc53d0bc942d6850806d049142ae27c9048a143093c124858d03a13a4e27c8e92a13b0c241a8509b8e8242563968148a11b256c4af8022a113191427d9088827301bc09c4c7383f231ca844c1152091421627685d5070142063a0872d028d41f641a87450cbd41ce6fc86d4a09b0cb41a85049895e3822811ce0d0e9d31ce2fd8c72842f1c4c41a41118222085a3afc73b2045086e39b875f04353f862c08fe09ae741246b28d731961412682481db03ba356a825ccb51aee075c6b75007863e09cc80350499946076465250438a82151c3014e138632384a77cc3391df2414a816c39919813eae19c8faa9f5b025c7d65025996a347c09f8d3e9d6f0c642788eb6a04720ac1c0500784420c0a801c06102653fa641085af1fc3160c3744fdd85f6089a607c4fb181d3f5e2d788210b061b8a766c5ef1d993f262cc861c97ef0ce45fb812d1df13ece19b901a9f6309dc1814fad8e2613727d5c205049238fc06285ef1bf605ba0e6d025039a1b8a7cac24f049216347c4c06303a13d962c086049ebb0e4c2cf4dfb9bf6414a63bc34518ed0a560908294986313ec6184f4789da0fc43674f35864e0d3a616c0fb18593b8607d8ee09e4f13e48164f2585f60a2a78fc30d0d993bde33c86e89dc3025c0ab4edd833208aa76dc6011d4531de30085ff18ed3b3632586e8845f025c1174ecb831a31e2743d0531d0e05ba75bc6cf1c6e1372756c6c904120c0a637c0c118dd3a9e0a882591c290a6e27883191d4e056a11cc23905ca0a6a753ce370e9d04463af87368217042c08880229d37380c0b44e5189f20ff2721c32b2146197a707ce0302dd33e62998f349933049c0a44c6585f60bb417f8c6496cf048c5b3462b84b618aa64bc045035522a645288a90a9d323e2eb8aa4990b13b42788a0c98f719947ae4c7984b2008a63bc31f1c2a38bc12d854e982313e4608845698e73ae419a904898df13f40b34c2d8c5a0a2a33bc677185931a61258069049d31967178f89060531461948c5080d301a40e84c61a04e0a5a62cc19903e931461938ad0989b14dc2998682980b30141454c3d863e30f23f8c06d0fe131268518eba98830f6c1e880651ccd30f61148c3584e60c0a618c11502cd30be300854e985b19c42a745c584121712615c4b908b930a6193875898331d3c07d862d08b9305e195816e982b04b40b64c1189b20ff2607c31f022a03040b34c098baa4132603c4b9022a1172602c2fb045d300e102822898031b04753479f89f61e7a5ffc30d20f92ff618a908097f70e7c7b2407d8aa601f2033c56100cd2fe621190728d870c4480345bb8d8616ea3bfc3690efd110e1b484428407060c10147fb862a1fea5fbc3332005137618c84dc97eb01747ee4bf387623c7a5f7c3172085293e1b58ef6946b0c347074a018eb23b2249dc36b1db523d60f88fe091030ce47008df91101226e81b8ea506a9220636a816d0c96046c247487d89ce200e217850e8ff713bc84247ed89de0d3c71290848fcf10ac72147d189d60c44252850d1caa41ea3cfcfc30ada06b43a9c11302cd1c7e28083430dc91c7618f814f016e386426681668d4704846f8468989d614322bcc42b0af11a06756816c8cbf048c0b64579893a14422b9c6c10a1e3a9c3ee85ef1c023bac062816e8a5f0d047f444dd89e205721fdc46719f10f2e331865e853315ac09e429785320b7c14b43759d0a05aa17ec2dd0fa108960278f94838b129c25284a1174106fe0a881530449067e23f8680830316f40bfc58b0c0501f62b886890b3d019e135819480b7019c06a4025804a2f7402d807d216a01940728081810231cc63783a918b102060408c61073a3172040c397072a320203ec05b110a42d426b84dd00ca01fc030807d091a293c608405b82fe016c03290b480bf02ec2f1405b82fe42d4072808100b6221417b806305fe017c1248c351872301c1cf807d14690206040802517de03940408c77004a2fbc64281812169016e02d817e8303017c0cf417f804a2f72040c081004a0f3c5ee41298b0e07a47d54081988a159401280810b0e16c42d681eb0e3d02066228565010200945ee8c35189215e461a8c4900be3b32040c5810d7216b2024c0170a5d00960248885188a060461a82fd004a30e409481c5189206fc023808102fd071601281811ca106fe0128c39030230d406c840b180d05fe028807b0e32102c7678c0700ce06fa040c5811e8e3152012cc45004a060461a82fd00a201242b28885029e054c6188375079605fc61e802d186a014426b84dd008e01ec3cf8719189a) (ReplayFast.packedGroup 6 0x3d5c72491f48fdf1b142a9807d0fde36446298c3f0d0e162462b8c4b0de6184c2918c3a8d0b0d7c3424ee583de310a306c6c906020be4362858b1fa609243064bed8a52320a3d2c7a51dc92f9e2fb8aec86e70fcc1b94be397c62fb463a839b18c52f8e5f38be3074a316a5f3c39707622f9a8fecc4b0c2630ea8fdc5550aa6319a8fcc01107cd47de2178fdb8baa425a13bc2771fb547d62ba859ea3e71a6c15242ad85f60ab28f8c5f918013ad61958eb498e7033c63951ef862e175c84b4c778d8a31da8abc4e922ad47b618e8e34a20b0cfc88245638242426c75d41978ac6065a70ac31f1c2a3ab430351eb80c23cea8f4d1e923d633228f2d1e51b9e36c41d48dd4a3d736c41d88dd4a3d347a466a839b1b8547a61cb83a5197d47968f28dc3072a37728f2c379073a47928f3c0b908013b962bf8ee4a3cb36ec1cb8dce8437064410d51e389f210128aed15d0dad47862798456899713642658456a3bf13cc22b91dd89a214aa8edc0e5039f0384200406380c6073a8ecc0bb045528c62ec8a30a3af10dc27a8f110a55280618385d71401475609083311c1d382627984ab1c11301618f81991809474e27885091ca61d3a8e8c7df21e31ccc70284dd2152025c8784f45a0fe178c3648f449db3384c76c816ca39f1b0c76c865ea05f0c342eb902f2139186e30d91cd90021f8a8e5c4a50a2147261a79151a2a21e328e3c3450dc547162c283889d4b3a9428851c3897216841e851c18672406a8dfc307069d402e067900aa37b126c28651a5a34a0ecc1d38d788353069c0d480070a660742603c645180d46661859198990b13a46424067806a019a83dc31120f51df617f80250b8e0bbc11641db83b61df22b9c3390ae53e463458f90a12f13a484b51b5861646d2130c15104c145b68c7916d237732ec1d58cd0a373129424e8aaca36f0c540ae5199862a466276bc1891dad46d67ac815ca36735ec656839b1b0546c671b9040a35f0cac32f4815865620528d6c7df0a1d46ae8b3850ea3530ce460051a7894a128c5d851a59afe0e6c6c34cb1996232a41cc8caaa2bb457441a51a38a223ac67588352a343191422f5193830e464a8cfc32d1801467627484e714b5466e27484eb140d466618c8a9698630c846184f6d88923db22aec25b0ab9465e1d98db28fdb0c543f65195861605728c7d18f1b7a0e6c6e85193831608a28c8d18f19760e64661518f874e0ecc6d6518d861a41328c5c11b092146262e38024a30f0ce483251859c06427238bc71702d5460e19488c6a303305448d517f816a008a7b6c2591ed945f62b68fde843b08740b5517b8502117a8bcc4e909d6139c508455d8c8215728bbc4a5093a128c5d1517588b20a2422b444f88a6113a8b9c2e90dd145c65a88c15172145be39987faa2db37246ec83a7199545ae1a186e8a2d30c2c184830d1379459e737816c9c1f08740b64c358656383a13cc27918693df636282571ef9459625284a314a5458e17d82ed051522b6184830d1159458627484e71711457e7008eba9c5f0c840a78c799c5e31e4181515d8f66143a8adce0d06a5337e66f82151ac5456619591578a1e39bc0b75155a14605ba8a9c32b20c945463d98510a29f129434a514d893a12945c750dd8a9615043414e879bf2380410283411d0d08d619a82348c7f18fc86e421b813a176410d87faa28b048c25083352289452e19a865ea1834304419511f83f208ea871c1911add0cce12a810521c61dc40eb8332a1c7095418881051d76438c1364771867204843b8509986321ccc70284dd2132025c88f51498942451e0919145a136197a3b8d0271d7508d670087710ef605a411a8292a28711144404e319c621b3a8a0c4f121be1f6a89fc303053a09225b3c12116cd44a61989128a27b15bc324513b89f61162158c6151b2503d615880f4a273140c3735137831a007c00a8135056d44d6281905c81eb03d43148262a26706445234c6f864631ba881c121220544c60ed8d768ea713ec19180bd0ea53bc67fc90471de23fac869433386660484840d08102d941f62eb907ca25f08dc6bb512d860e09c251ac5d7146944ae18686cea2531d043ba8294a24f0cc419c8b70a24b07e41878704a0fb18d4365429584aa0a52647c33920fa406a3aece051811099e70286cb04331d7438282670431066e0cd8bbf0bb22ad20cdc5d5191d02fe0cd80bea247089c2de81a4a2431994884511f8b8e08aa88ec0fb08bd32662508c988edf0c44082876f0d8506760ce85e1045502fe05f8226a23738d43c34241867a0c741205119867231226a5c1c1068238fa39cc32d0e7134966678d25027e352a130c6c704c20c0a88bc5430a92180a88ace011bf23a1a2d5c5ab222712e41ed5111860e4132887c313181144367ac86c2a21717dc2fd8b028c0b14cc3025109895e3c2a883c7851bf2406a5fac36517e93bde09181488c6f0d0c77b46318c6218dc2984ec58bf610625fac05d1d8a2fd2882c6ed0dc9440e19891018ee238041498169035e03141245095a12a1cd2877d0ef21d943fe11390f98ada43e2156c2ad049143f61028e2d0452010c87dc569035943e601f81ac8483081471a88310e7e3a1a11ec24105c208f287bc5af0ace117287ac5670b5e14fc32450f38ad208aa878c5c7080143be39d882b1c4d190e321863f185d)) (q (ReplayFast.packedGroup 6 0x384c3fd809701f622a422e864908ca3b742d7867e88cb150429c8017188232c4837445386de39a43bf872a882f18b414d4373806e001418c84f10042005c007801d06e610d48468c0910521c4c70980fb08ba191436188de86e700dc64a831909e21afc2a3853906d631c43af83df0bc630242ea881f1b9a376c23287be811f0dac1b78fbe806f3254278850f011e00dc00287df0e66381426e90a9012e171c1b0c4350801023e075808f0fbe04963998e0509ba0fcc854408f992a13c42874037992a13c4287883901d6325400284f10d7e0d843ee87df0fc2396c3e087331c0a1c3c70984dd0e9e42a401b83730abe114c60c87930f2e258c24b84ad0e4a18bc4ac80fd024a0284045808f082e10643df860f08da1a52075c51901d63254348800509e2114c3ef850f1a411cae27c90da8a3303ac64a8691000a0dac1b78dbb1b56146425c8db307a21a7c6dc846712e2122c281898d208617dc6db451981d6325400284f1235a114e25c8c1881d7325434884f10a32317464a86910a3203ac04b845309e2143c3ef87e91c0a1c5485485c7080236ec1af83531231114e64a869110261462075cc950d2214640028d810e56317c04b84350df6204c64a8a4d01d6258c3ef87e31c0a200460c91ef1c4e114c22a889d11a647b460288b9110e17ec7144c5f992a1a4428c84f118bb41ac26e4a4da396258a409c31923ed1cae64a84f10b8e399485440eb81d603ec70987330e761f7c41585110e9e125c31690da81d70dbc07588290f66293428840eb86de03ac3a746918d2214a428f8c628d2336ec62f8c5d194d146628c8c95000a0dac4c18d2107a60f4460c80750b2a1cac40986908dbb03ec7094519992a001428c86dd1a430c642788021002e003c00e84352056423236ec005095a325428c836b0a9636ec6d586dd1a4233fc2098db7056a36446dc4d2198ba317c010836d1fb211446a08d21027e037465c4d9186d636ac4b88021002e364236ec36b1b5625c401080170dba36e46c8c471026a350236ec5410a961b7433e45198a32149c6dd4c95800a36442158c95083e31c264acc950856220c256873f07d213c42a385410a72152c25a865310521c4c26e87fb0d86025c45488df12e2151c29c914b1182178c7d145cf899e13342e74653863230222e7cf35069e24041948e1911810dfe25a8982824b02642e786fd0fd604941bf865308f1364625a8c9498e3257c27c8c708d231a4407d8e13028e053439d811b094220ac4b8874f210618b426390da8d230dac1b7845d08b218b426386910d2e192c250848b12e1325620f836b07a20f4c2a08539192a32c604385ae992b10ac20f836b07a201dc20f85470a72008400b800f003a1d7c2f1908d192a175435a8dc6994f145c2908e1e92e7129424e897291070c643998e051e8e1372002c883128e13c4653850f000a1f7c60cc7331c0a30647094ca79106251c002841f08461d7c49e4837906e115a64ac3ef07da3ada641ce372151220e002807786de13cc03b883788b21dfe31680fb053501de1b791e0800b01dc00284f303721cfc0bc91af12250fae36285011c3d06e61b787331c0a384c3a780fb01d718b422f4077800a118c24b8c83127a13c435f89470a1a1f7c3998e051c2613743fd874f215203ec017809707d6026c44c85c707e6176c2e68781088210fc316883706c2008400b800f003a12f43618687119e18ec6028fa3100a220c76b80890fd601dc37e4005892e320c49e883709e21afc1b08021002e003c00e89410956251c28687df0e66381470984dd0ff61d3c85480fb005e025c1f5809b113218b42e383f30bb617343c0862301d61dfc3e980050d86233c6028fa311063b5c044807780ee06e46534c83992a107c2928c83128d32562788c7109ea251c8e8850c8a33148c28c8c62990714448e987df0c5a1ccc7028e1309ba42a407d809718eb171c8694c7186da41d41ff85c718cf025c75b4c6398d631b428a8e1e8ebf0db41b784f908ae39441ff862d0b8e025c3af4c5b86d60edc1d28daa9897136472842a185423d7a623c5bd0b82093a025c04b077201ea619ce890682424234cd1a51961156e18b85d709d21b3a152c6990ad60a921b9c55b06e518162de86050bc5201e4038a610b3a2ea2403c59b0b3229423f7c7df06a91d6618c875921511e4661b8c5308ce30fa3a8c05d0c423c5c403863a89bf149c26f46859e1a183203ec07d0d090696362860280fb1b2436287510f22310c140807d034a1854623475198960a0403e87510c2206943098c948ea315a436485e30c22311a342c28118750dce0198372834b1b240d2467f81ca0f5a26fc6b70d090a0662b86c506be14a437c41ed808a3ee203ec07d09be13341ff8fc307f907860f081ed18ea0e5464141ed87520e5c63841e198b6317c1ce8c6280fb078403e8c26833f1fd472c87ee80fb01f40f68bde80fb01f430587f30ea2396477281d5033e0a048fd8c330cfe319c3478c62986747d41dd83b318c50a063638281227a1aac63687ef8aaa19fa0cfc19f00fa1d4472c8ee523f630cc33fc3b31e4101f6772807d076630ca0cfc6c705021ac489e407d83aa3b942ba804f1eaa0a3436386c5186600b42aa8d91189e39242cf807d0d0e1a3c6298c3f0cfe067c3f78c369c9300b479f4d918aaa1b1c140913d0d0e) (ReplayFast.packedGroup 6 0xe546de442186d6108429083930a7215042d686b523d114868c783a507760ec46d7451f8a06138a24cc397074632f20cbc039032d10861c9854106d6108424c91910d22334224cc42119520dac1c98541072e0ebc3488cc4884332a421085470a720dac28f8521072e1264395895f0bc626242ea8cc68a431cac1c98521084210ea28fc5390a820e4c37f836b232233442d6854706de1cac22b84c70bc6334c34c851e8dff32a42a3853906d60e5c37f872b0bc6147c66346ff8a7215041c9836b19520e5c1d78cc50b5a0dbc22b84c70d331a9424546919f6e47a228fc9590baa25e2047c503011d10861b58be30a3e10843488397074a2f8426646918a3e10841b58be30d222f9426646918a3e10841b58be317e2133228fc36b17c6147c29084cd86da0dbc266452186d6148465d8cc3072a332a290c36b0a420e841d68dac8a430dac6d9839b1b91147e1b58bf117d5114e19891aa83c3156c41f408189ea41d203bc00500620156229836b06da0dbc02a80eb0a4e144c28e839518fa31fc271405588a60dac02a851f0102107c2948077072e31f202ac45306d6078420f852900aa0e5c63f451f86d60db41b78ca723ca133628f851509c5114e1b5836d06de1a4420f845323ca148428b81e10102138a229c5270a2614746368c6b1c3d00c6002836b08a6133401884210d321ab41d483b503e636ba356c42106d636ac1d781f31b951a660028421073a0e5c1d181f31b69108637f836b0d5900c6002842100621a641d5839506d636243898d868d331084002803107560e541d684cd06d6330c092c1f31ba100c621084cd08a600c4092800501c2114c1b591b286ef0ecc816412588a6133400285470a8214e41b5854b18e2049439d882b215241042e383f3115233a41cd8399045632740f88cec824b133427881550d86237c162817a80630754002836b0a221f7c3998e05024a384c26e874f215200bc2af83770f3a1c2c0188d611b0646cc1cc81f11b19108621084531af5108622980050a8e14e41b5836d0d321d7c6d783b9196e03842108ebf0bc510862298005080210823afc69906d600146d687131b611a6600283a10d3232fc06e840b1a091a66002839f07421a6465e80dd0816340a34cc005099a1a64389c5390726150435985ac8843008400b800f003a1084213908c8d330e7c1d08cbb03e636f2266c0050726005c007808908a600141b58699099a1ab62e78cb7073a32e22e7c3a9072e3302266c3930a8214e41b584cd199632e46678cc10732173a266c3930a8214e41b586ad072a0eac6618cc9099a3312356c3930a8214e41b58cbf197632dc1cf84cd19791a6622980050726150429c836b0d5a1a643ef86ff0a220eb41d083b91b6236b42668dae8dff0ec462d4699800a1ccc702869909ba42a404b85c7080201e444346ad800a01e44474699800a0e4c2a0853906d6220c0928c5b1b7636ac1d38db30b9f418c266c6b30b65114e22980e5000a0e4c2a0853906d616c434c445381ca133400283930a8e150429c801706da173c4c190ef11be038c3af862d0e9e20a438987ff12be13e422984050d5a179462c86ff0f051ffe2a385410a72152c1f487fb1152178c76e4783857639da3afc5470a8214e40108017001e152c00e875f211a1e0c41487131c261fec07d88a9063e06647928e228f07151c2a085390a9642a482085c71dba22a23afc36d06de13e422f840501f6171c392cc831c25173e266875f0b9e384c39d882b0e9e18b418c81550042005c007836f003a099408c845f09f21c923afc4cd020a173e16488de8a3346c43fd44cd800a0e4c21d84cd0fbe381485485c701c6133e1b691e2899b107c002846589461442227c7df0a210dfe7008eb886e713c43c190a88373200430b40eb8a4a149c289851d1916323470f4077990214a4648405597da324a002c00500aa12d403b4055806e06e44c680eb192a00140108017001e00741b984f9211a04943ff837f00aa003c010801d002e42344c685470a72039482185e30baa17dc6f0405580aa16542ea85f70c2d0dfe075800f0042007400b803709f242340928831099e13340dc898d000a12e41bf84ad200225c44808fb30a3223021b9c03703722634002846509720dfc2568c8f12e106e601b800506320dcc25c837f095a25c487788df089e131c0dc873f182a390c48082b9124d113e00b875f10521c4c26e8097008e001401b837309720dfc3af88290e26137404b88371c2603ec25686c506da387c22785ce906f0db43cbc4f9086a0ffa3afc00506da42a42e3875f086a39423afc0370632008400b800f003a1c96604908c8b9f003c010801d002e00dc84683190e4a173c39d882b1811173e075800f0042007400b8037211a04943ff878721de237c64a83190a8e150429c854b09ba1fec04b83f31152173c493833f0dd217bc2f18617180a166c4474725899e25c436290dd0a32230418c84f11c86249c19a91cf0572237a28cc4f10a8e150429c854b0e4a20a438987fb0d861462392c5470a8214e42a590410fb214664548e1911bd0dce01b836b06de306439f8465098e0dcc4b8848b210619e408d8901066205b2232c36f106d0dce231800f0042007400b803708a6423464a8005063213c42a385410a720dac2a5837307be178c60485d5104e20a43d8871307ee)))) (q (q (q (ReplayFast.packedGroup 6 0xdc0f183d50b5e1cac05d80d9049207942f18c028e57165418e822d0b8e14448e6861683c7037418e820503c500de18e8205068a1c4c04786c50a8214e42d6803718c603740f1c0e103c6092230dc5470a82181a2f5c5470a8217ac30380eb0e2610d44a38031092e142c3ef8e050c35036e10283030a8214e40108017001e152c116822901b609247ce81c10332098a30dc5470a72178c30d8691191a23ea30dc205063a038c11645eb81d61cac8218713011e1b1401884bd0a06387c27c843a806f215401b895083c7150429c8017001e011c073822703c63e72075c0eb0061126e30d8510889f01f4114436f889e17aa018c5470a82180c428836f093600143898125002e1a448568031086a251c3af80050e26023c43686c50fa221ca018c95100622152428c36f093604944288899086a215244cc8510936049403b843512a121462a385410c060d7c1b780050e26023c43685470a72178c428887310b217542528dea90a30014389836f128e126c20f807712d2214418e850f106e22c2428c07712d20014389836f0a8e14e42f189470936107c28787df0e661fec458849b0a8e1504071885090f3266403b887886df151c2a0860302e600141b786ff8e26023c37d436f800a1c4c047836b06de365c4b9850312b2122a24dc0050e26150429c836b2086023c62f81250936244c0b986fe8937410c09280050e2610ac24d808f0a721b142a38349192a21540a78e1f18b2059449e85e30df622646f1449b800a1c4c04781251296140c36f89410936377264ac12500ee2542638c42b239531ae1b684fd01820ffa62fc3d319620f425fec5d917f9219e27e886692b30014389808f06d6008400b836f12e6123433c813291f721cc42c88f3861a3022466c4eb18bd125647d91ae811f1254635808f10bf31c442f88f3061a0c4c46648f391e647dc4ac891890bf01dc274869110be316e2158c5a91e70db405c84fd080a0ffc2e3841f212d12566358021002e0af424a408f895e023a24ac13311e60dac1b785030cca1252649c4e923a923ce21588f318e324cc4bc8c7111f739bc2bc48f389d2143c3ee8e011d7623ec19588f298d70b1c6354c91a3de21ca635c02102e6003c08c8c91220a131c1b78c6b08b13246007802102321a9c34e845c91f73aec32f88fa991b13ac1858eb4991713a41868eb499131d743c3475f80ee1d7c42c830d23ed321e19188de918f3ae4420c84100ee231a641c07712f1318e1b58c6320c60e64640c3a71971318e1b58dab06ee372a62dc49d18b646ba4acc32b18c6256463ec49d0246383a638d1af12f1264e4c98c6d894a14324c9c30d1d6523a61958eb2906f45bc3ef47d180ee0c2c25287d10a1a23a43ef87e90e661c540ae8c6d012e20da436c86d00ee264a636c077061605744b48f35013a2424458834f1c32460a5f2c11517c931ae010800f06de0b1c35886a70232117c263910498c713a4273896898bf142c62ece5520f5316e737850a98b3053c27e8e1e97db13e422f4989866a473a4c1c4a523a925c62118918928f13ac2738858924f10941ef8ff091bf02dc71648c180f20532454d1af0246426a433c0b907fd1c4e43389270e262302433c71310ce251c2a385410a72152c183830911be240445449478e26219c0b9894692bf109481f49479306249c38988671312422c3c287871c023814604895f017220dc4a38125095e46bc4b84983924e1c4c433898311be26245f68c0912be306605c8c309307260c493871310ce151c2a085390a96422c3c38e05183222a405b898906da18d43ec8c090d9613944af85c708093066493898321161e1c702907d13112fc682a8bef906a1d1475c4bed9c1a422a5f5d08b1c1a2fba5f2c36f09f646825f1c4fd0172059a5f0c3071c8529361b7913a931b0d1471f4963861a390a480c0b7186123060b988669173441c826489d9c4a056a44ccdbb07e633ba2f5c85910e6151c29c800f003a030c2f5883f208217744148dc719e61ecc1f78510911f0c3479a444f80ee25a42a38539001e007406185eb116202743fd8ce719e61ccc1f6844e910f108c36848838b36453a428ce2d0c0d20e6091885e8fff015425a86fe8f3b079c0e847838236192c248475f80ee2142266c5011e9d07c60678d10810b07c40d64005800a1b1400b84cd000a14047a780850a8214e41b586eb0b5a16bc04383d289ef053c27b83ea800b1e74092875f0a8e1504301800512d2266421285f71912321c3c14005800a151c29c85e30a82180c0ba887910b217dc2ea8d9e8f3b04943af80810a72151c2f284f506da02ec1ff4783994e37923afc5470a721d7c21b85e28ebf005c3af84cda15a13323afc07d06020bc420f8179087208a4489895112a640f444c408586d61d7c04283d68ebf04944a8800502ea2152395c01721591bfe4a8807710a91ab6212893c8d3317542eb889c8d23214403b893288430cf476a41258dfe1ab434c812508420e4c34885410a721caa356c12508420e4c00b800f072e0ea437f86ad01111cae0f986b50b651c4e03b89888d331bfc1b591e48d230dac3488daf076a36aa348c3a3073a36d2092c1250dfe1a6421081f30d211c2e06e8d08824b0dac6d6869908421bfc6e483ab02491bfe07284208d3310841c98017001e0222348c6911b660e646ec4691873e) (ReplayFast.packedGroup 6 0x141e541bf800a06fa09ec00502790a66002829889bf0014736436f800a40d21b6c0051dcd0ad60028ede850300142a74023800a008a042c0851a1e102c6e9408588121034683403f807e0212112c4e906dd07ae274889a83b703bc7a941a5903e3b220cac30d18523c7a033c6a921c101862c381eb1f1100ae140802a80b301f4610402b86da310c0d2836d18ae47f46218c3b00560ed4030402b988601f46108c2703b230ec363802b0c1a30dc02c87a508c60ad426f879080b3310c61d802b00b21b1c362828d105a314c346806189be30fa02cc02b188601f46108557184e07642ba86c514a62ec42cf81f50fe6182c76780591ec630da02cc6c700ba06f477e84630cae0ad4629402b988601f46108557184e07642ba85ef0d0e1aac350859f189e314c3fa87f31d1e182c0338059181a304c077802b23d60184161813280571fdc78387f30c161fd47478c4300fa30842ab8c2703b21af45ef81f50056089452a804b0fca06540fc831703b5069627b858d0d92069227bc36d23fa310a01cc0391f210db61b68c5687e717ec2fb8afc87db17ec5f3436d8d8a1ad41af86f486d707cc2da4277888a12ac22b41e1867e42fa092c005015645fa058c00501622072047c0050ada04f203bc00b1e01015602a807719d60fb4672407787e20fcc6d940559bb633c41f78dbe80631e14845401788561442007c32d085617dc6004005802e001427b8713011e13ec362814f1c3e140c4b980310d3210ac28887df1c0a1f747008077001e247c48c865f05ae3024499400f802e001427b8713011e13ec362814f1c3e140c4b9842b0a221fa438a87dd1c02003c195816f235e031406788bd0a1240e44514031802e001427b8713011e01dc02a89130062252a002c07702f61ffc00240318d8a053c27b84fb1c3e1c4c28184a50062250428880db9cde46ba02ac0170d8a01dc09280550e2605ec047814f01b5005e00b827709561c4c03b8497095a05ec01885110fba37e481b836a8063107c01881e086d7005c13b807709561c4c25684971272254c19584270a221fa438a834f061a266213bc077024a0014389817b149a045413b893911da254c183869912da139c73c908a84ef01dc002817b0e26049400b836b12261a6448c897109ce09dc8d4436b8672293408a80050e2604941b5836d0f0a1f7428291bf119d141634c835509ce4444469436d9c0237e46f887830dad0be6274830d00433acc286401780ee003c00b86d1092e0084389817b0a0a053c27d8e1f06da0be418080c5019e093c45e4021896a01544a040178da2005c38984b7096a01544a58c8f12a5005e0108017026a01dc283817b0a0a053c27d8e1f0a822f9442f454180ee15041b5854b0dee19f463f8c1b08e2326a368c077000a1c4c0bd8a4d022a217a356c5010dc11a6621a8030880b0c2c826427780ee17dc49c407782e6101434c81790e2601dc28787dd1bf209dc43c90550ae6210203bc0770d3305e438984e909d605cc439407782e610140bc87130a1e1f74700833f011e003c43684a523aa1ab406286990a061ba433c80768d5b09dc0078eeb118d1a6638b9087190620e2348c3390cbe1274834461b894a233219bc33723e1179e67e912f1b49151e19e8e3e8a7302dc11344cf8242114a03bc84b00ee242213bc1790e2609dc20f85e709d6151c29c85e500ee22c483587fb236e25a404b84ce8bd718b434b45e782e620fc13b841f02f23244389451d8672197a28dc33f0dc50ff6275889a86db25e44be84e9230d09de13b84f904ee151c29c836d0bca0ff2227c0c5230d09de1af85470a72179c20282771bc510160bc842b0e250fae06c824e86df1c3436741e58602113a0f1c39f077232da0f0c423084e24f2040c0c520c900de65f851d199100767189052801f0074389842b001d00c61b68866803b003c20f9043003a13d4040918907d5007601884b5001e10a4356800f86de00dc8218031001e0db400e81e109ee079406184371edd07860f180370062125c38984050a221fa438a87df1c0a078434888b10a130cac84e440583c6410c284836f006e0db428d84fd0172101228dc14f0e261b1413b8de309f6387c28180e31862217a0f0c07703c114261b781e3006e410c01886df0a12146c37f45098d8a387c6228277002e0db4284436f806e0dba28ec39919ad0dbe2a385390bc9079636285010a3a151c29c85e506da387c20282771889078e0b99043006e1b1401885470a72005c1b681e303ca1bbc2f2836f1c3e311413b8509a15a0ff21b7c713092e13e41b7883f10b21b44439436f89f21394389849700ee22c44b488370a1109de34c88b10bb225a20f2c0370a8e14e42f281730062125c0f284f309f20dbc38941e583ca05e438941e5806e078c82186c51c3e05cc0188497002e0db48568e5106dd078e82185010e261b7c0b980370062125c1b7854720861404389808f0062140c25e80370a720db421a85e51ca1036e27d8e1f0a0612f201bc03703c6410c191814f0d8a151c2a0854b0c0e0d14102830301b602dc0b38c31044e037c1248e2d04ee07043cf40db8646053c2a3853909fa178c06d41e3806e0c8c2a385410c0e237c63585470a72178a075c0b702cd00de075817b0c360c741029043068a17ac0758713011e1b1401884970bde151c2a0853906d6)) (q (ReplayFast.packedGroup 6 0x20e4434884710ea0cb443188b910b5218e4238875065a218c437830d09fe12ac222834f11021e12423c8ad10b6218c280886f061a12ac222908b0f0a3804195879f1d76046c42388c38cf2123a456c96310dd224e3c28e011bf20a3a41cc86f10c60c341a987851bf212dc1958e430f3e216c08d84ff10723c2a431c86f10c621462748e7906a51ac672991bc898734fc1488da8805306240c380290c5a21440ba84c305920b0c35786b103ea021c45688c70656224c1a787871c0a230c4728904918f007c00a813310f223bc4878121094634ca456c87911a6248a261c0290a7615342618648914b139c63644c390a205d4014887905760a0c13e8be3098624a44778923122a1294090833109ce108c28544c3805209f4428828317c60aec0ba862d001a005400f801b115a130c452898517d64232261c32b069e1e143c38e011c0a130c461c4e91e3d22668a1878490a300a4428853b0a9a0aec161864890a321e4014862d1132230c8b488c7059221a44c788511205236e811834e918f21e4014853b0a9a231c32448c392522254426892f05920b0c18a84f1119623bc361810504aa393244cc0290c5a21e429d854d0d0e192415d8899109a24bc3a788ef1157457c40f4899a2d20cac1a787850f0e380470288991d76211a44cc62d0e9e130a428d0231e690b9e25086550d250a3e86a90c920a5084e1bf8810829b13fc255852a80530b9c014814d115621440ba8869131e13c435f83090656062400a801f030e44348458759236a23843c2821504260aec6ad877b0266240c1478d2890a30cac4bf898f1083175c5ff414d805221e40a68841059e05d41738893065600a40c5908b0f0a1e1c3c68e011c0a1ecc428816f018a14bc75c88c290a3061c46788db114a21447649041113202e44ad48cf894a2166274850c908305340bec32102f9053643c817b029a0aec17391691c86422c3c287871c021ccc2618ebb108e23dc41bce130d3f03ec70444c39d7624120a6c2e71126007c006811910f205ec0148e090986053442c44c38d3e233c454889e829b38242618105029a1a0e24b845c8987390c46a414d8312061c45484c3029a01d40fa86830e662102341ce090a8614ec3fd815712aa025c3c885ac89871cb43c4908a85cf00a443c800d002a007c173892302ea213426182bb119604640828e09123604d40918d128987005400f813311de048449484f3098603ec13b88ef123620dc8638c98898723bc49485430a9a3824341891b0caa34f2173c929094a24bc27491d50a1a23bc3ef82bb1c0a1f64465417d831a061c08a828a805321e416482c3082e23b444a88cb11de09544918331024205ec75d873f0e821d1439687750f8a0a4c18781d502fa13ec475891b18fa127426184bf02960524173912508ea00a407f81fb17e923b616488930586105c43c817b11ca390c47b84fb11d71114257845691cb0b2444988df9e6a1e1470086a291270c1c184889291a7236c47e832b060e3122467c8ab0942227a0b1c163060523268398404918f105c0bd48bd862e47da42fc3170bae217a43cc35710f122c639f8eba90f321e41af8c56914706240c38c4318420764613489d8db21844287489999c208546b5487986b60d7c0c5818d18aa0c0a439c1871add21b627890df2151217e218909690a325fc46d86351309210e2f19192907f39a40af8ebe882f105c0ba81791086007c006811910be041446584b710aa0c2c46a91af1c021e1441f88cb0cae3cd44644843882e05e40ba86eb10da210c428884c90db041446588eb10cf0c2c6fa441782ea05e400f800d0232105c42fc843109a12dc183885510b3390c42d4851860e12dc37585172116390c43a87852286216a20bc17502f2007c0068119082e214449784f11c2613cc3988e0110b21bac14d89350c5a0ce482491cf1235216625b8855106e246c32b865f067224d2428c32b0622005400f8851096e21544ba8135235e048c8e7873f1a2a13bc399849f12ca055c4a680970f212156279844508b1214619586e2909713cc25b852a882f232c47284f31c261cc470091af11aa105c82448418f0e422a41fc40511d520f6219852a9073192c33286d510e920de8c088ee905b0f7c7de481d862244323ffc82b0e2a46fa3f9c6eb02f51f9628191208fa3381c3c2469f9126041441e45cf8d3e16ba05ecc3506a502b627b8e9c811f0d04102824f029e0c8c181825d04be023c05680bd004514862129010827b093c09e8248893314848b685cf093232da321c2810c8616041e847a5a12a384a3cfd0a302d91e462798e5f096a136422c47838b1610e4745475f861a23a2331c6630c02471a395ce031d711c5e24e850c8cdf19d433782808d1312743444713861a40c2047c205049238b404782268dff0c2c44e84048def140c37046e3860e13c488646dfa13605b236bc37b1a851b463998e051c26387436646bda0163ae22c7c3072115088e750858f07a10886110822306051a6684786a5189919f68be84008cef049486946578cce1c7a035c06b0715190e2de858b050118fe186908a892713fc249450ba2ce142a306c6831efa19f2049c5bf01260f9a002c0051d95167e0028c788aeb0014717410b800a042a2abc0050c7d153e0028c2e8a9700143214541800a31da282c00518c913de00286768797) (ReplayFast.packedGroup 6 0x340564189801a19ba0c3c00d0c8505f60068676811f003404740b1801a02c2092c00d0249042e006810a828f00342ab4089801a153a02fc00d0a9500e600684f6806b00341e54029801a137a011c00d06dd007e0068280803700340114015844206aa006c03500520754431802903aa21e400f803905aa00340c5801b002a061c0c48d73006a03840238f7d0de9006e01481d510f200e416a85490a760c8418f81470bca225449785d7003500e600682bd082d007e00f8879006a1bec43c80350df200d4350800d0a92150c1a188c70a06181c374401f8052061c0c48d73001a062c1a08f80801b00d401481d510f20b4c35582cd001a1ad401c805f068e1bac0be817a803700a40c481871b32359c0ec8d74801b00a401a81d510f20b4c35a88a3059a00340c58015003615d4389801e80bf062412680290312061c06e8d728073253488b80350052075443c82d3059a00e43f9401f90f223bc01a802903aa0b4c35a8189002a007c0c38133024234a469581d91a6900d643c8034807300340c5801500361b141a28574806b00a40ea85430a7606240c58187006a00e402f82d505a609ec62a8c5710de412c14f82750b660f3c1e482a30921017e01c80350052003400f886f00be1abc35c811909f6401201cc035005207542a1853b0312062c00a801f0a9a061c733808905aa0b4c09a828304f60a3462a8d6f1aee21bc8258d891b4e34fc306857f0b6636a41c983cf1b0211c401c8d968113150c00a8e67005221bc01a802903aa150c29d8189030e1abc35286b90b6235bc6bb80891b12369c6d48d97072615fc146846700723602044c02903aa0b3402fc28304ca1a1c01481d5031200540c38d6f1aee21bc82586a51b4e158435c8f3b079236a46cb83930ea2362201ac02903aa06240068015030e347c6b7886f209600d402f86870d5e1a946d38da904d61584310863b10121e6c04483931e1e360202fc0290312061c825886f1aee35bc0ea85430a76005400f85b307260f3c1e48d811b2e36247cb805d0afe1e4c7678f4d037a3c5c69f84631e5e36a2014c8790052017c0bd402986a200a40c581870a71017e1a8802910f6210c02f81791071017e1a88029063e017a421c5490a760c8c060884290f70d44014818b030e21e47118227064620e60a38839125e105c49488ca90773af41694351907605d4448887910fe0cac44588d306a240bc43d483b90f221fc389c14702f50d4618681870e260d442e3878723264264191883a883310ac2fd80cf08324562426cebb1c0637b20f8c5fb03e120e641c884c92a317543ac45dd862e41042ee8eec929b15242a18606925343bc4944837868a20da4a5c4450956123a4a3c557128313ec26f9048927b0684002493984ba415a49ac4d309a23afc7708e68926713b41ef84c4924718d47fb88fa8fa30cac3e8909c923f05441b7877c9237127448cc42b11992456278891398ba0d52487c32b0f3d242e3c291be9213175475b4905861a428a1bbc30b0f0a1e1c70087331be205040ad422180fa0882179c3ab06ed0ab617982ac829b13cc0a644938956124a13bc4f304ed076e02081da9207159c8f9430185ea0c0232bc07d1f3d0bc6375865681270fe4049403f8ad200fa0f2c2f103c917162ef85c484330c3c10c48fd868244fa11cc32f047123ee187907c8a0b01f4803427980fa09e214ac33105290c06180850491ef109c23248ed8a0619bc37248e5867e1bb412848d389d2467427589a90a0e02e40b98c31149628ec19583070f3e390c08d812114be29044698a6711c31f9446ac6fb1d79234e274919d09d626a40b98a4b065602e46188a3b237e1e3e830878488330ca426084191ffa1eec16d878e918f062489b48b986fe1f72459c89f084122b61a28302913f03641134539864614e2449c8932115017e2a4853b0316061c113805f232521d627791b490e717ec6d2486f831221cc6bb81d91b39218e2a1853b1345215612a912c908f0a0c16748378a021b9a37fc30b09de056a36ec5f91df11a7e86090528a6318e43198530831b13a463e4147908e12ac0a3818d0c961a7c4234147908e14ec006801f0a9a218c36e8839108e063432584ff0a8614ec00a801f088a123c08d813305760a8c2d7832b05761b1418581890316061c1a787870f121ccc396885501f609d47098147183a224236ec839108e0c2c195834f0f0e1ccc36e899511b608bc70946dd9072211c185834f0f0a13fc8a1469f882e0af420b84ff002a13cc2228645209239cc247469d869e236c3c3862d0e6620da0c6c18d108e20e419584ff06161114247811b0f3d08be316869e831b211c41c830b031a105c15e86650d3a08bc6fa8994845f13c40c581870dba242c434832711661c4c8da831f0b8e08ba36ec6ff04f638220c6c84710720c2c0c6886f0cf2237c482418d908e20e429d800d003e1534431830b031a061c43a832b069e236c3c3862d0e661b74145487584f609f4704486f91922652431c64902323822423c83910c6211c278830b0656390c88688d4908f062c0c3886f09ba025c710884690df1cec41590a90b8e062c0c38df7108f0cac4234869a2b61f6a423c30b069e1e1c7028e43108d133637584cc90c720e44ba885b8616390a423c7db113d1bfe196830b031a061c27888db185a1bfa41cc86f061a))) (q (q (ReplayFast.packedGroup 6 0x37e486c42dd85ba135c2fb842b107d135e16e87c9006205cc49289870f1e18fa16ec7c90af200c426b87c705ba261a41fc83f10910b763e4885305ba135c2bc87c709ce265c4b38173126200c443d88d5120d21ee19390cf237e0d3c4738309181e22ba16ec7c902e6214c16e89370a1a1f7472d850323aa23c442bc6370bde2122429c5790f92215c48e832b05ba139c4ab80b91862214c46b485782e61f223e3c85700621f1c4b748578f8e00c44c5803102e62494186832b0f3e048446a88fe89af15e4018885709ae21e43e3896f11ca249243cc97711ca24c226bc87912ee0cac01889870856144426b87dd118a396c63d85ef06c921e6018887912de21ec08d87e490f70cac186879e90f313a416e427b828e0f8c13d436586ca0d9c20a4857932e00c43e3898a90a710ac8a891be90930d941b3842b08291f26438884900621f24432484980622194421c4e910e120fe3da85108f9700c427484ed12b91f2635f864e8f8f0d9c1b486bf09d21e043ef88588c9f0da41b38f8e8af3048c2bc42dd86d20d9c286864f0fba0b743df44d188561342358c4e90d621f62327c36906ce00841718f8e8af3193c1b2836908ea1f143f085788c9f00c443280310c9e0dca2d9c1b1052d0dce0b9892482ef396c20e403186e600c40bc891d0f9224dc0bb8911093e16cc3e387cb0f561d1c75d88f105e20ef4495466f86d20d94337437389560dca3d4c33509ad0dce0bc803112621ea448b8175109e20fc1b947a982f200c4424803102f21f2449b84f502ee244421b863b126224ac11784a70f520ef241fc179006205dc21489109073414c40ec40d21a91f26018817702f2244426ac36506ce10a426a47b99c2613c47b945579fc216b2018c03102ee155c0ba8853065621e4185834f127e1e1c4a7822f9c0a1ccc709822f0e9d155e1b184290aae1ee42948db3094e00c23dcc0310852155c25383631b85155e29285270aad0ef61b183650b3210a41de46f189fe252a2abc3631b7500c6018899102ea2024435403182ea12dc2ab84f30c7600c22abc4370aad00c60ba80311072265a018c17502ee1ee401886f110a51ee60bb86f1129d00c627880308de310a426842b59c76170c15a44d186ca0d9c268467789de2072018c30d06ce0da436080308cdf150c7e6464f8b663aac8d745fd884a10521b9c36306ce0dca26bc0cf09ad155e2ab85fd10e219bc32786c1132d19be280830b1c8625dc22287c28c9f13bc18586768bfb259c2abc64f0e250a6e14d862d1822132c2e38c671d7d153e31686cf0b8e304226bc36506ce3a140b744d189a2436226ad03709a317dc3dc44738e2210520bbc4390de211cc25a817709e614ac26884d30a02135427884ed0aad135642b817708e612d437884f30a5614044bd81230d7e210c195866e82ef215c0bb8121024623e423984b50de213cc295854f117617f426b84d50d7e0da41b384f106321efc39886c3126a235c4ab8e190ff622820bbc3390da61bc435f90d710861d1427888350f9211cc25a90d710ae1bc435f8339108613c427684e50a561344269887f0e8a20d480d8177107e21ec48b487f90ba20fc4ab487b97c2258460388d090af11cc0a6484386d20d9c262874702d91bc623986f112ee10e40a646f18dde265c2808473096a10e47a746ef8246190e2fb8ef888e7190c37789970d82210c4bb847313221bc44988be117ee239c15e89069087190c42181791261210e32186ef132e13fc25a885711321012377c6430dde1bac498899110f2210c4bb4879a35e12843a087c50b65210e321884310af05d44384843888a190c37789310a0212d418587c3a1161e14700832b0f3e3aec08d88c3120d1a76195869c8c8705e4321447386ca128423987c28c87190c421885702ea21dc18684b50a2e390c42e844510df2204431c7850c7d16ae04385aa90af210c424c175109d210e35f836906ce13c418c87bf0f021cc43c2881f0e7e384c36680fb0c5a0d7c42181232116382448e4843a1ae05b419589368c871afc1b483670c8613c418c803109e21bac37786bf1256210c3e1c36906ce12843c087c30b65210e27986ef09e21afc1b48367123a1efc3988e1301f641da321c6d3108605d432148438a0212d40ba832b061a390c3cf885d023604847858679109120f633c8f0a907321dc404c4f10e251ff62e38e4e8fe713d441e47c9a06e21da3c9d0bb10ad1d4635f836906ce1efc3c0881f10623c7c34586d48e270c3435f867786d20d9c018c7bf006119be0bc89368c9f13c427688568c87213c377887686e717541b9463b8a021bac295460d8caa0cc4096868088e711cc3e491c08bfb05d442e45b386d20d9409184748a9f10e41b3854f06d21afc3c084ed09e2139406783650a56134426985011d721d0c388841d0bfa155e4b5883f10ed153e39f8eb88a9b0c6c771421f843e09e22a5c4a5234515262a48dc50736375a2a4c3b3074e36c22a1c36706d21e02239c4bf0c9e11ca29dcf5902ad13de18c9096853713e414d874f01f620a47d68f1c89bf18743fe9052882f01940f983c91e750f2e02e83971e2e3c547cb436f808a43ea1a8c78d0f661e146fc832d09d222745ff41b98372209a1a3c6ed0a350a7e37586ac850315ac2df801e801b00344a3427b801a2502135c00d123d062e00688ec815b) (ReplayFast.packedGroup 6 0x20fe3628205115920260679152900708b4115804506d9098e29985370a6a098c76147d7826204bc00d467b8bc2177c00f46738fae006a024c67b0ce6012235dc2830d751ffe03e8fb08fd7418c1798c811b5516865908b9d20b22e7a2a4c5a10b4a007a01bc549006d17162e185c48faf0db4789444d803211347f947d5870a0f4a3e9c227045615947f647cba0f62cda3e3c433096a0f4a314c25d0035077e22481de8b2317ec29042af855e18a42c845458a6e15123e1c55b136d1ee638387568f6b13a42878e5320811cf639e8eb8847306c411e82390bde192c28d47a9886612d4608479f865a0c9c5b547938d8e3a5a3a8c7090061196e310865b0a631f5c3a84031806214c2318c0310c611c2601887088dfb00c437e475780621f523a8c0310fa51cee01887ea8e0f00c4383470180621c02395ce6707a91c4e25d863a8433381435f82191da11c36186832906961e1c35f85d703f2086450046e79ca6472a337c66f142d1a2618991f68d0713ac50c454f8a9e1b32338c6a316d119be3ec89d88cd327a43618b0e8cc30ae45604369894a13a41b4464f8b36187a315c7db1c1a42722a1c0c50841135e2fd80cf1d723a0c29044d5a2523aea262c4311f91112e1028d4b0a5e17bc062852086d31c343ec4367885647ba063c053018e03a63998e0501d10d9619a842b019e455a1a8c32b230a3ae2074c031063213c4709815d181203a40178fa683bf0434734411586a24632018c11503be13ac1b2864f0a1a1afc3ee87df1c021ccc01889310d863aec47382b9120d0d960ef83670d7e0da43da897709aa077c08a84eb06c90da624e81de86cf077c24e811506ce0da40ef84eb0f7a20a422586830c5a1d3c4bb84450a861f7c24b8e6909ad112e08a81df09d6150c3ef836706d2131439d84d501f6112c6f98689094a21e44c844d79006259a26ac1df09aa0454275836906ce265c35f8319089613143de85430c9e03ec39d88290fbe125c0ae874f0d9e143c04b8f470c5a171c20f8f2712d50bbe28182e905de1b9c2e1818a80630d2408a8155006205ea26ac1df022a13ac1b4836720f21fba202c64521790ef63348661003d077e01883bd124a04540ef898b080a1e146fc803103be1c4a1dec03103be262c360811506d20d9c26a895d09de0ef426287310e8e3aec36188ff0572237226ac03109aa25bc4c3803103be262c360811506d20d9c27884c50e8e147226ac03109f2077c4c584d701f641dc26a894489af00c40ef898b0d82261c225c11506d20d9c3dc43bd8062077c26b898a83bf00c40ef898685fb0d0c33886e885bb112c315427b8e563b4a0efc03103be2494404811483bf045427886bf00620da41b381df130223944b787810e7e305416088fe847f17ec19a823e83bf045427886bf00620da41b381df11fe1efc39882b90d8623720efc0310d7e045427881df12de128432a866e83bf045427886bf06d20d9c819803104f618b431a88dd022a0b7415c88ff09ba025c343831909e21b3c2e382fd0eae1f6c60488a712ba47647278edd217a063c45f888d128a201c03c81b103bd0bf635f811509e20d9c1b484c485bb00c413d862d022a0c6427887370e761eac41586cf0baa257485e8945094e0ef213dc11509e20c64366881f06ce0da435f87be822b0bf4018827b13020b7408a875086c71bec372411585fa00c41b1898b0a0621940a784fb0d8a111427182dd092e045433c906702361e4c492832b0f3e0c344c341158f260bf4018827b13020b74253894510ca13ec83b803105fa09ec4328115059d1d46250896e86c70bf4018898705fa00c413d89810f26249416e84a112de1114253894506721ea4432849706c61d4418687cb0f3e39a40a18115197e021c16a47a98da60bf4018886502e61be23c9c03105fa05cc43244d786d20d9c36087be86e70c8c075427b85fa00c44c383690d7e09ec4ae89330e2a1d1c4328ebb11fe05cc15e89250b1e237213dc37305fa00c443282dd092e05cc5f180b9124a0ba4176832111ba135c06788bf0f26262c13d896f093e251421a8f508f270cac8df91150f09135e01882fd10ca0dcc5f1832111ba05cc492832b02de3804485441d9d0610721b9c03105fa21941b9832b05fa00c426b895d10ca045446e82dd092e46fc5f0878512de38046fc8eb9117e09ec389d037131509ee22284fb029e1b1433287e50a0631ec245806f09c617fc300827a89af00c417e89870baa0bf4018898709da219408a88dd09a31ffc89543f589ae1e1217ec3f505ba129424e886b10ba0bf443b88e5109e1c4c43842fd87ea134416e849d10ba12944358793084621c426885d505f91e4e360844505ba125c1b483670f2618b43228871108a0c4c81986cc89a30fd4421436588560d943d485ef18f623121fac3f505ba1f1c2688997092e12744bb8879088a422428188e7060e1f0a268c3f509a1207621a87c989960ffa268c17309a224c23e3c2dd07ea1ed625289908e2713a438943f58f8e0fd416e436586aa1ed41b241958c6a06521fac4e90d7e0da41b387bf0f0a18fc35f84e90a861edc39f8173126e127475d891d11e2140c42b42fd86c60da41b383f50f62209c17e86ce8f8f13a435f836906ce1f1c7c6850e8f8f13a435f836906ce0ce43c088310e7e207436c478f885615e6752903689af)) (q (ReplayFast.packedGroup 6 0xdde1858377211502060b98080910703ec460449b8fba1f7c70087331d761b0c3fd8a7081e31b0c3fd8a7e810303c4040826111ca126c51384e710fa1f7c16387330d862d1224dc49b10fa1f7470082c11d7627ba24dc33d1106380488a8ebb040a0b0445242dd8c961b52078c08109ce0b7448380f10896289c4de8a230c6e1764252842f0bde126a44ec2bf135103c6273826101e2112a298c42f099d112e4f78983144503c618e8a270c6e21f42f787dd1cb6148406284211116071c1358023107e03c444e42dd8102241c16e853109ce112c25291d5114b2ff4545453189ce14c422584a50a1a1f7c39987fb057229fa225cbfd15710b76130844b063a139c298857b058a098410284e7114a12948ea892f0a1a290428184230fc61f842cd88010e1e453c34b864b0c5a3a8c16e85ef0112185c0d190ea914b10ac2678b728af72d0c4c18b1288970ae422584a5168614c662e887c88970a3427384630a1a1f743ef87e30fc2396c39988010e1e1b0c5a18b4511c60f7c211844b0c6e28ec2f7859b082a453c34b86170af614c2040c08104c2204c45288831c023aec16088bd135d2296472833d040a0b1c452868913c1229688a88838fba21f23aec12106621732040c26112562514040894d094a10bc3ae4081914a1f84387831d0fbe38d410284a50a060cf427391d501020ae4162835f133a220c3724081894a22943ef8e0520b21f7470086c5010125164a786c509ce0c74102842b0a1e1f743ef8e011c6a17543448ebb004a277419d89ec925709842738945094a252c3ee87df1c0a24ac329894c9257381482c831d1c6a24aa4a2c945129f204c45e89ba929b129427388cf23aa1f7c702904120b226bc15c89ac9257081419e911512560ae44f0408189ce3aec60485d513a60b5c012808111f9252e2178510928f44548734945863a0cf443e82050fba1f7c71a911514490cbe19781b1223d1d6e0c8875a9283048436f493f89462d6a438c6c314ed15de323845c84c309842bb8871127e2bd421588e515e2472c3ee87df1c0238144a08ebb159925064728af115e6416415c8abe927f2174260842b0bf61af23cdc79b0ead21c65f88871113524d68e590610fb924a655f86c3138d09862178260922f12944dd48f19caa21f2130c2610aee23c4273850f0fbe38143ee8e01122e05cc75d893515a9245e160857684c323c4273850f0fba38044948261092e139c28787dd122e140c31b8679127317bc49bce5b1c020f7c20a83790916124421e811b0f7e0b8c0b64917894a245a494c8f109ce143c3ef8e050fba38042bb892902e624c627389311d7624d632989c2925315dc4788173057224a2130c4a504c124a6273850f0fbe381449a8929139d24d63298689138124ce786918a9263475456a492fa3aa2dd2495d1d513e124a64668ac6924b3cb4245491fa3aa28f2451c4e7114623343298ac683a7074c245491789ce143c3ee8df9122e135c8298b069107192c44149178bf6226c583481d978e23bc5e247ff86120c3455340c1864603022a6c4f9103900562b6801486ef13ac1bb4271862209c2142c2850ffd0cee19d854c92230c246fa490b840a14ba46dc30b11b5061e2de818691df13a44c946738ce63ae2476c4a506560be232dc30d061628422edc4a500411746275830b004117360828ed88aef10ac23185d111de242c43889110656143c3ee87df0fd2380470287151d7646fc48b919f22ba15dc476868721122b1c45a8abf22563c7c2e685db0cb523b62e888ef121621c448889170656143c3f48715237e23b48c68ac691db143c3f48715065624048c68b0511da29ba48ec5d52255245e438850f0fd21c5431f8b08922321c428787e90e2a205431f89ce921723bc2e88ad915c6241e273889a91df10642e888ef09ce2fc45c546a3913a02c22e8c5d10656241c438850f0fba1fa470087150d4646fc485863f15aa0af4563490b8c7e141c46a8ad4920f10642e8d1610ba22b6428787dd1c023aec5658ebd15c2141c37d8689057a2af247fd1610a1e1f74700865d0fbe381475d88f996a24104541465d9d762d222e8d16111dd06660cc90988b97025c61845318c4217442e585310cb923c627388ef9172143a0ccc19905a523b618488e7894a47223aec51106321d743ef48dd86123b4a46bc55b178d23462568f0a90f7161424541dd83ba35ba060cc6f018221ea44ac2050392225415048cb89461294574436d86da089a463c5bd1ec90a2e2b5828a918b079461e45b7867e062a130cebb15a502fe10280bf040a16dc0e1808904c202ba047c421038e023a45fc4a5178522ee13c82268a3f1b1428f48af8aca43ca456c4c71e21210e79188428c6f140c31b48a7a3aa2d92451c8a31399210e42186069147273c3ec89c083a7074c24648a1845a21e42f1489d825e24e244ccd771b3a07646b748958d8e19ec0f24891840a0c7480b8e4e911b14cc7c3488b867a081418e8e4f10f2311c2f1474d82a21d3243fcfef045521ee11381ed10f308b42b6822690ef1e4c33d487189d2139c579427184aa0414138486b807a17b2432c3bb075e32e2144d0bb051239a242ec8b906a9215e098812f015d214e0c486f6909f043c73448498c8e42ea422c445091601bc785477fa17a1dfc86246739c02218a057c673015e006a421c2090459) (ReplayFast.packedGroup 6 0x3c450c425d885e240412e842f1f0a05cc2988573058e139c24e850d0fbe381439987dd1c0231f484382d7018a222c04b815d2076112a2b9c6610a630204298442f84ba0204217857309ce12748ea89548ae7139c2118572885f097421781730c36139c24e850d0fbe1ccc3ee8e0118fa475484382d7018a222c04b815d23ee27ba30dc08102e6139c43e87dd0fbe38043998ebb0cd110be0b9825d09ce0204217849d0a1a1f84396861a8cc3139c24e850d0fbe38143ee8e0104c224c230dc49d04c2475431489c3020a2aea217c87d0fba380475c842e84bb09744808f850572097634489450102097430d84e7093a14343ef8e050e66228a30dc4e711e21e7a12ec6890102186c19b84e7093a14343ee8e01040a0c741a19087018a092444581c7004609ac12e883e8c370b04273887d0fbe1ccc7028661084619bc3e5861b167119be160866f14311a26040884102e6241c273868904c22af2344c4e704c21a24570492f81f618a2483cadb117322e443e484181022102451c95720f6443c4fe484189ce210448382c11145241e24e850d0fc21cb41308629157a04144e248a38846139c24e850d04c21f7c70288a2908321f427387dd0fbe3804399879f0582108c33084a51d7221023e5c4e7102619ba3cfc9f70d862c62330c7cb142d0cde19b89070cc2139c040892f1272316c55883090f3e31245b5492f866e241c33084e7010224e44978c5b09ce2ac4184832b0bb60af45e8492f8102198448384e718b62cec195892e9273139c62d893892b7036c2864939816e0cac4978c31167524be46691be920f1984273800e919b1e343d9887c910f2c748878b9a90c7048c0a545478392151a330c081066e241c0b98b9309ce31f416b91f7173d18a624e8ef68ae7133c5a5442f9d762b3a19bc507066e05ec2738081085e15cc63e82d723ee289a2b9c4e7085e127428687df1c0a15cc329892e8ae7139c217849d0a1a1f7c70286530e661b0c431442f943621f43ef8e050ca62f4a19bc0810a0e05ec19b84e7093a14343ef87dd1cb637e42178886866f139c314842f10fa0cdc3ef89c91c0a15cc3e18a188c5314c4330887d0fba1f7c7438733058218a2330c4e7085e21f419b87df0e661b0c33048878d820f7c2fb86d5082a11b43c0486385722d12298c4e70a622da440989e890832b0446689c8903b18b417347b580fe039a32ec9bb110e288a314c4e70d861fec8dc8aad14f241c415c8a868a9727bc3da89ae889f0ce463e4261866a31f2040c54b12d209840408c7b088a13ec257805f08ad020640e826112d2152c22780810cba18a45548309127118a60408969089e152c40e8841211218a2420c08112d2113c130881d0a961974195834f0f0a380448889608cbb0cac32e8bc710822aa232ec2bd10c619748884939865631245b2486396661a8c431481d84c225a42278081103922fe0908642903b081405b8323045a171c45f832b17fe21345b1462986120c1c53b454b8102113c314895b04c2141c4b5881d12721ffc2a588df16c125ae196896b061a23bc6248b6092d72f0c8498b628a9710ac2a548e9865625aa314c44f12d2020447487ff08560204314844e91d3098445fc14f0e3a01f470c89448cbb1a8c3c2462991d222fa227c2610102256c22789690c52197470087dd22c20d52314c62912dd113e4ad8081170e113c54789651711113e4b480b70646256c0408b87094a113c5a481210662475427290cb0dbd113e4ad808104c2141c46a88f922c2113c5c5488fa2c247545a443779cf2223a010c30b09d60cac1bb802092e30c2418589b492df2e241b38a8e92db38142ad496b8856239a40ecb8b065620724b4cf8512b702044ad896702e623948bc83550fba380475d82c116c9259e0b99179113525964678e530ab5256e0b9842b010209848bc850f0fba1f7c7008ebb12b6279c5b0861b161a0c6c4b28a8506ce2d8a4b2ce3516c5256e399895b057238148bc896513ae1f6450849659c0a186c59987db23da29da4add1790572256a4b0cebb15092576586907b13cd256e50786c3166121c643889b4917f143c28884e9117d25664ac87b517fa27ba4accfdb1515255e4ea8653163d25565a886891615254e80e8a82929f1ccc3f7494d810e039a4a5c5ef0c6d24e637d91350bfe178c0bd48c194ce47bc51945e3864602dc71685e30fd30c8c10280b710f11c7610285388c530af44a241138682053c1918205016e14e471688f90c520882086c113021a168606880d30035020643e87e90e2a0d4c2d0842f010223fc38e88c10b4202041308323040a02dc71688790fba380475d8df90bc616f463d903716a51c7675880810b422304273871c8b4321f475885a083830704784852e8c531d4c06880d30c511686460808104c21684483887d0fba19b427384af211210ac4a2892b173e140c49c8c7a928b0c8c10280b70ea614e47168879202a178c2de8d4a92571ed43448a728b43230404082610a0e1bec75e887d0fbe381448385a091f30d040a78323040a02dc643879310f204f238ec7dd0fbe24ac7008e0518623aec05b88f88b430d040a78b9f0b42410454c8205050b1c7414285388d470d0427d8e011bf2445414782ed0416071c01486a302cd24ae3ee87df1c02381475d8b51169e1f6458548c181023e12452c63f13dd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92a04ec30f09de0274172876e84231afc3c287870ef638141084311862207e43ed81910bae3bb23a3cd61208e100238ccf230a663912133c3130d7e099a369c2550362305409690268da312e4340c6811d7d1a261958e950f0a1e1c700816f018e05b2340c3e10802430c2a646718ea6215c3f2405382da05bc064805301d1086610c87868cd319a4337c66f10ca108a337c3a9076a0edc65e4669a376332a330c32302f51976037813481ab002406a42db810601fc00d41c585b607145e4420985ea08240c54659800e0462318c1250801188e21a8d608a3f111428f461b96062dc40d88a648c330d7c8714271820a3aec26a85630e7e1a2c3b682708abf12fc23a42fd886a253217dc20d1c810b6e24f84a11751096e79c82fc84030c0c12282b683ff1664214861e83830d040e041b59e620ada09ec2fb04b604f20d9c191147d05c62fc8da481db17ec21283df0baa13b435f83350a423ff43db87bb05b607fc10087af1c0a1e043a3876912be40a48428171047a00cc2af862301da06cc0da87b88b23164473e910e8bb7403c2d945d9819e16421f8c5f30be218c20c2c59b07e1060e0c181850ef517462fb801c8b9717e400e4573826e34aa2a5c1371a7d14c688d863e8a130c643684327864e0e22088ce630499027604e81110ff5126e27785d9013a1fec7fd895e888300e4374442f89de46521f8c61907e238a217bc26b000e081417b826b1276407a211cdb51bb20ec4666432780d6162c786824c855f0f6c2c283d281ab001c06a428b90fe0bec145429f823619e437841e58dd640320c6c665053d03c608d86f081d70abc36140db866e036c078808103ca0c9c1908423093a223c195818d23aa312445484e50ffe03ec075418d831a2d8a211cbb916ba2e0c1bbc32b061a3122193c32722f2079406d80f10e2e1f74700849d235e223a193d17903ca036c078808117722d741bb8b8283cb0794163833683cb036c0788081064e10bc2208127093a079425f84e908462f0a220cb6309d20792217cbb916ba2edc2748982864f05cc07880db22f2126c040832703cb1c5c3ee8e01093a10bc0f2888f061a1102193cb5d14162edc5c184a5064e174224dd179010203c406d849b093a47548bc87170fbe38143998b6313ce2d84854826109ba171c56680971c9e2594542449b96ba260c5db446d884612fc8ea433788da036c04080f1066e127424d817317c2223a24dcb0d19262cca19bcbb916ba2cb41898121121e0cda236c0db01e202048bc846d093a1c5c3ef873323aa2572236cbb916ba282c3ae8b2c85c713a489540db85c60af423680f10102126c24e80db12de112c8d740db85c6240406d449b97722e0c4768bb6889738043ee801685c7036c078808102e6142424d808101e2036c28481730e2e1f74700842f0e2e1f7c70287dd1c02036c07891af05c62514225450982e62ee45c18b2d09cf13a41958e79237d126e274916117c22cca236c17301b5112e2ad8a8e81b7036c7c2442fa35e2e22171d1af04c22b620f2d1af170d036e15c9179010203c406d87170fbe38143998c7d04c20b5c49481e50d86057459980970ab61b3c3fe887083cb03c417182c1141d036e8bc8a0b12260ae4596408f885e03c40408bbb011e2e2c24e8bc701b62162047c08101e210bc5dd808f093a2f1c27488a6811f0204078842f17762f1c27487170fbe381446b8aa9063a13a438b87df1c0a1f74700849d0246197c130821d05ae2bd406286cf0b8e38d40f2808f142510be0788081085e13a43778bb8885f113c07880811772259c08a8b8288470cc432a8680866f05cc5c142e394221ac44eb42af820a4252085c10b02cd03c6466808101e20abc2738c5b09ce21f43ef8e05123a142455742af85c60abc07883370102139c62d80b70646139c43e87dd0fbe380470288b9085e178c71685ff0b8e44ac33886c50686199c47c80d3084510be48e8afa855f03c404082af09ce316c18484e7085e110619585da885f22f45e742af855e03c404091b909ce256c55788ed15590abe15780f109ce316a211cea3098e081419180b70e3a03440b380450e9a006a157c2e301e20cdc04084e7119a0c8c0a783490d8a141c37d8423085e08142f1883f0bfe263415791c688473a542118bce885f2bec19588ef15f1108e252880885c703c41a48f8484bb305454140f185c603c412e8f85010210bc24e84e70a1a1f7c3d7844108460b5c63e44418bb2172c5fc4423a3ee2a5a171c0f104ba0b8c0b984e7093a14343ee8e0118fa305416b82b908462562171c25d010205cc43e87df0e66381417187fb20822862171c9b710262aba078c44b04ba03c40b985e909ce127428687e10e5a1f8c40087df1c0a1ebc3ee8e5b1c020cdc36980810a0e10ac1ef892b18fa048c84391d511fe2a5c49682e3019a03242ec8f8f20522fe421f844100661c1c37e880f0e32126c34386671b42196423685f30829126e2ec86fb110e37ac32784bd02960e4c7e3444b810209740788173085f2a4445e8b9081e3141c0bd825d010210bc2738c7d05ae12748ea80f108460b044ac40f1810210bc2738c7d05ae127428687e310021f7c399844b084603c432e91f7137a1764327889c81e3139c40980f0885f139c43e87df0e66381421786530f85112e273850d0936108c8ea854a885f) (ReplayFast.packedGroup 6 0x273a369c6e720b11ac6274891b0d62204a340c4350d011af624e88628bb30f7435e45c389aa2d422b1c0dd1e31109e1608123093a118c4f788cf0ac60cc426a874101f6192c3e28347084e017c6158a068abf11242e1450b8bb23a0c3b444cb866a1b4a25cc9bd13be06444d44427884e0dec2af850a81e71e5c25c83e1028e132a05ac0f3016a04622d5c4350b55204e13089cc8c4b246c2278be113fd062e89a85ff031511be42e8ae288871b6c24744118822033406487bf0e1211bc31284428cdf130435e44818942204a226c4970cdd091e0598480817f0cdc561408184ca0202052c247017d028e0a8844c8003029400080a2909f337c6ca48419172143241cc30f03224112395c7310e6646b47008df910711a666398ae082570334095821c8cfb217419b464791362c822dbc61d1d9a1a5223fc343056d11b66988d8b08d2360a22fc55b172110c64a98a9885ff395c75083d6851f2e445cd846d16a1097612e8a90850b1b5486b828f0c9624ca13fcd3f1b2e11ac6d4413d82f60d04102814f050904a636283451d4e0c7c05d81290efa20fa094c31f040a02ec0558481045a21e409e801a802b141c1328081002a036c438831f040a0cf405d877d1175045e51189ef08da2862039c2db0fa9005606d8c190a0e05ec163801501b500de224884e802b23b428384f9183205ec16280150b6a00dc24b917722ca045c222917503ba3e8444c403791da141c00a8037097a365a01bc265010223b42838c1902f60b1400a85b505720cf401b80dd01c2039433e8f95041a01cc44c88d31b2610c448f407381c23e2429985e5108100de2228265010223b42838c1902f60b1400a85b505720cf427c80732272140c2ff86e50b6e191c424845f08fe09fc01b81dd147a466c8ea407391da01cc06f842b1b2501ce00a88ed0a0e30640bd82c5057213e421584450b6a099404085110fbe3814039846105fe001c09481dd035615bc13f880a85ff11842da81d10a6604a40ee8c9722f504a62da8037111d01ce28887dd1bf2093445a85ef20a6230200ac2650102141c60c817b05720b140558435119604dc7b682db002a125c15783db0b5e159c2b28c10802b23b46cb8265010223b42838c1902f60cf446580ab057204dc7b682db0e5602d406c8097086a0b14039869907aa398c12488b505fe2274466801511de18b407d916280e709940408507183205ec15c833d119604dc7b680ab05b61cac09280d9012e10d4445807307aa04a42b385651ca2215c07d88ef11ae13a443e868291df13ac83681588e5710d475f840101ce0f842f2856501a614cc39547b5886a1ed2270c0d309c123b62838c19153502ae10580d107c602ac04a413d81a604f246bc50d0fba1f7c700873302b2233c8ea8367135d233e50c8c1513dd233644e88d30a1a1f743ef8e011c0a1d3c52f8c151481180e6f78602919742f414190c4802b416c00a46999fae1a647d78565115a1b9245ec4b9217522e687287de802b13e4139827f002a312c22f44038992100a0eecd9d03ba32d245accb522623672454c24d0492160418048a79b26433467e48a38aba007a2d1c5a30b52007a445ce631116093244ec9a906ce266a447ca5513421f6c515410f895a431408b810f0035222e1248e3b1c72162c1804481840a0c7c2404117888a045a040c081066e21fe24e875690fb05cc4f7846d144521c6480817a90cb0c845f1460788622dfa040c33710e202040b9868310b91716275885c880b07346bb408190e20cdc2e283650eae2fbc0409055094a10145ed45c5810205cc43280bb0efa02042818335088a13e42e28607092e033c43e4607888a140c42481890c0e078243ec44b02dd219604088e5066a111427c886510fa033c274816f20ca1cfc24b8509122d21f643280cf066a05bc4b6873e90cb21742758c731379074e73081d28d0713a4341469f8bf21a7a2e5c5d7062e172a076c0cf01d91d5e2258eb88ce302ec0734337866e19c43ab88651582127456384e923aa0b0455d4865866e1d5c33888e5159207ac56343378eae2b14252833707d219c445a88651582048c56384e9119e259410e87df0e6605cc4e08e1309ba0334064887e90cb1d5c56283370ce22b1c46787df0e6638140b989c11c261d3c07d862d09f2202a338c757157a0cac3388ac118fa13a456346718eae219455e86711592045456346718eae0cdc01089c106562b1c274830d205e24146248a6902de2aec062867090cb1d5c55e832b158a23bc56347578eae0b1c438475790e21d5c06d8173139a21f446588650efe2c1243ec173139a13ac8ea82b915a51d5e06d84a50eae13a446791d50fbe21f415c80bb1c0a1ccc0b989c31c261d3c854888781f618b463a487d894a13a48ea82b910f921fe07e81030dfa3e923abc4a502e6273c27591d505722b522cbc5970ead11b609184a508d921f656a896514d521c606d8c191f092196252849d15f108f629f90e8837706ec11e485789b22fb2420c0e50801204e093865508ed181e303858b0915203e275894e9013162442147ff886a0a6a3e5c4a317491016251849d176610145e947c389d213ac4ef47bb9c0a153a3dbc0fb18dd1ebe32290aa8f3f083c6d1904721c51e0628184af18f61994300884500191da619a901884230954187878704221db4822474d8602)) (q (ReplayFast.packedGroup 6 0xbb60408c7117a108960b9833706260da4040808f06c6089425180b905da09841b38a8c85db020404780b903d60d942e3842b212d089619b836906260d8c2748081011e07ac28682250fba1f7c2e38df91c0a1b3431680b908560bb41bf836523de10c21bfc4fd07e223ac22f8a9085db0cdc274844f05d90d8e040808f03d602e41b182250b8e175c54a8365864638b219bc33705da22fc5a84337866e0bb4040808f09fa07ac1b280b907e209845bf860708310d96040808f17362e440ef860712690d8e040808f094a128c8a681df16f90cde1b282ed82e60bb4040833716a610ac27484ce866f0204176808f09fa07ac05c83f115320da442f8b9d04c22e02176c08102e62e7a0f5c36303d60d8c176833706fe13ac395907a86ff0dfc17689ce86ff0bb41b1833701b60d941bf81df084e0c1c2c7878d0e721ecc04088f707d9109e06d817306ca0dfc0ef8ad708561066251857886ff05cc19b808115b60c1c1f9873886cb10ac348436385da020419b83630dce27421b1c2ed01020cdc06d817315c62f842c78afd0f1a1ecc0ef842b08ca2bb218ac37f0e610bb61b285c517e20bb40408a2685db2fc40b9841905d9077e05c843503bd0bb604085fb08de10ac3374117a3aa2c2a04cc7d7091d020600a811701020bb4428802113bd020608b80990102036c0528ef505da0cac24a842b11ce0c54645811701b6003459c4315898a2d0a176c1170132020458f84e901b610ac1b3835514e61f7c05d87331c0a02944ea84f70e9e221c709428f823e03340b540818102045c20c83368103045c04c8081163e13a433e421d9d2612bc1f08c0b1e65045e10e811684bb21a4344421d84ba139c10e40a5868a13f405c832306e61d4c38e82051c5a043480a8249014a40e210ec0db01720974183821d001a0a3c19588df2116455420c842b16d21e3406282ed0f6623e428882610f950a3e5f0825c82c30584181425d843a036c12e800d8cca140c0a786c5088a3a4c257848b07c20f8c422800d0052162c8b98be284c310d4368425d84c20264147825d06ce2a4212ec31309d21c5c3ee87df0fc23804702872d0d9a18b42ad821d013209741618a290c521af407d807918562a32147c2610626036c05c809906460a3c1b2842b15b638cc84b428f89d2036c38b87e10e5a13f4497837284c3087406d80b904ca02645c8849d0eae10ac57085110fba1f84700872d22e2421c16180c5149623e454b86bd032201e43a3843516fd077e3cb83e303bd087618a828f0626045c10e82610656036c05c831309d20d3c268878d0b8e1ecc287841f0801098627480db0132141c46a8b4f1d7604848ea873f08a6125c702841f0a9d087618a828f0626045c10e875f09d2036c42c850f092e107c84587bb0f0d08762748099171e4534091826123aa087456f8b4f018a23e41b38a94862b0da4147c099051e2e6c183850717c2237c18a8bce83bf431425681df05b61f54014428f86c60a3a1f8c373021a23e21b1c30711d10bb65f08afa851f129414785030132141c3ab8ae1068a23542e1864b06c50a3e04c8b91125a129408b80db051e109c21590090fba1f8c3f08e0110021cb438790870c52031406480cd01f603fc083870917c60fc4176852f1495109e04c8123094a045c06d8ae1066a1b7c07d8c6f0d322a5a18ac8d516e5045e7c280998d62036c0b98099063a02ec0948117006a0c543e1857b0fde38d44ee898313a500d605d8117040a0c7411685df10f204a419f86ed059600d43728891098e134c00383ff01be428218ac0990d62036c05d8205063a08b42e3831509d20c4c7ad43158d62036c0b980990dce02ec08b877d063a0cfc36282050606094c21589ef1446472c88187dc822f0cfc40786010a8d026600a81730132239408b87c3084e12e438b83150fbe25b44d644b9802a0d9c53c431581b6045c0b98015084e0c643e183150e2d109e08b8173002a1f0c04c88e508562ce4091845305822c4a08bc099022e13a448a8355013205cc3ee87df1c0238142ad8ebb058226ba08bc8e502e61ac43738427143102662158117002a05cc3e18099098a472c3ef8e050ab612e44d644c5802a0d9c53e44b98632036c8e583158fbe1ccc70284dd02b61b3c366812b812e221a04cc0db022e00540b987c313be2d0c53f8315094a472c42091d50fc603ec589880101322ce431b90c50bde1314594409982e6277c3e191cb0fbe1ccc8db80990fc21c3c3f18801094a47545898315108203f408188e302561bf440284b9057e28ea25cc4a50c9e166c2e9914f0d2e188431e4117885605cc08b84e90a1e31743114117822e140c0b9833f0dce288c25291cb0fba1f8c3f08e0110021c3c75d89ef0b6e0afc44e411782e6045c341850f0fbe1ccc83d887114310fc6827859b07e2187208bc0db002a05cc24e891b0a221f843968623022e0afc35e889d00f212e2311c6d323de26ea25cc4b9140e3bc431145b78b3616da407c205063a393c3be88768d630204358833702e61f0c42e46b182e61ac4407881310c623941b289c890c7204c407817310c521c61b48a1690c713a421586d310ba2732409c915101f1ac40b986e71432273c0b988e5144612943ab46e7901e41ea358c17312361b9c27486b1093a09848ea82c113851ac637381730d611b9e48d817310fe) (ReplayFast.packedGroup 6 0xe24446858b0b0a353c6a8860f1a9906ee6e48fe31a8d06ce0148b7f092e127c01e8b9082af003c5cb815715c21a6426b8a97171210dc3384157801e2e5c0ba89fd00522dfc214815717220c9c1bd849f024606cc6e48d43086e04dc5c4890b09362a5a0d9c00f172e2e440148b7f06f610a40acc5250a4e373a0abc00f172e12ac01e4099801e2e5c2fd8ae10a4e06ea024c679013100f60078b9702ea27f40148b7f09e6111413b84590c5a03ec112814d007a025c07080db0b2a1aa45cd84a700922e2427781591fea1cd2024c00f172e09dc112814d00522dfc01e80e101b61aa42b38ec7012e13cc222845901f605d44fe84ff017646640ab87311c02220475d8b9f0c6e2d4201ec00f172e08940a684f3088a116427f802916fe09a41ff840107c60f8483f80490366123c2498fb51ce6036c01e87d684d3003c5c48b9709e6111422c827702ea27f427f802909ae126c5708a970efa3d141158e2d008a3f3c143905f20263d9c3784225801e2e5c13b844509e605d44fe84ff086e038c06f85291712135c24d8ae1152e08143be8f4504560284716856f1cd6092417782b4836706240d94049801e2e5c27f884503120ef40248b9f1736424c5a841bb801e2e5c2f785f7106e2e7a0a4c6751db500a60078b9702ea00a408d81490c862e7a0a4c00f172e052421c8029023606ec5a8812f026219e431b84930bde0de41c18225171218c40928f230f2e02ac1ee82db01ce031420e816a844b003c0a48b9703762d4433c849307060de431b85ef06861b142588029023613fc4fe84ef084a0f7c24d84d7126e0dd454b8ae10e62031417b86c3055a385458f41bb801e2e5c0a484b1087200a40a689fd051a3aec3a187110376080c5c4842507be126c26b8521082a2a5c57080c506f240e436d8492840743140778e7320061f520ddc00f172e0524258843909fe3aec3a087750e7e1ccc1468029023627f42f785fb15c23a8c325848909aa0a5c58f81af131a2a5c3fd8b89006e400c1e94029801e2e5c0a484b1087213fc222814d13fa404c46883850c9606cc33c802916a2170c0908ebb163e1cfc3a087330eea0a5c0d781bb0bf62b844c68a970ff62e24055810e8377352421288cb171106ce5cf86f50bee19b477c812116a105260078b97096a003c5cb8b91036610e427987131736052407d81bb001e2e442508b9709e62d448b8860d0e8210f4387881d08b506ee0078b9702ea27f40a48105163e03ec5c881b3087213cc3898b9b0942048c280834303760aec525859b1a9a07ae7f090f68377003c5cb814901f62e440d9843909e61c4c5cd84a1024606ec03a808700fe052c52581350e5e166c07b88190bd6116a0ddc4f308b20f4c224865c8293003c5c881b3172e10e42798713173612840ba89fd024606ec25f81490e5238043e0908708ea102c1bc8d471a463de41e941bb801e2e5c21c84f30e262e6c25081230dbe0b5c84a815a83671bbc5cf41958602093a0a3c6c70d92007a084c4bb08721332080c3451fa9032e2b48f2881430ba47cd408d89e20c3435f8815236a236c3ac87850f0e18cc31c85c90baa1d840c187331c26040408482690ef6023405087210dfa080c39d80cb0bea06ea08bc32b214d036e334844d01b6108c1d68dbc81b70ee48cb4081801e2a4c8998b1a8053140c2214021801e02fc57f8aef15a22c042768194802b003c00a40178bae1754547401583662a22007c015001e0ff400b400f8042005c27580290fde005c00781eb01021ccc70284dd0ab642a404b87fd150100a6040800f1689008600b84eb001e02040108646802f005c00787c30102226c4f0400f8dce00a42518117062613a406d8497002e07ac171814708560d9c0079097136608944f94147862613a40a380da85c713a406d80170102051c50442258b8e023a0a3c355086a1eec3ef411781b6005c0408a27093a12942518a191446281c27c90bd086a045c0a38def0b8e0ce43f341178706470a014c78f0052246400b808113e2112c75d41159bf23804360833921aa435c82986d503061042047c0bb1c9d00a63c7891901b6005c0408a2709f213a4189802914360da42868a250fbe1f84702872d05861b344d5862d217a41244418a0880530c4c2748081002e036c0f587170fbe3814367855b0b8e26fc05d8e4f0c49005e040808f002a005c112849d0946045c171811509d20cb4014902f05d9045659c81df165100a60f58081011e005400b8117044a127425182e3017202ac27e8373021a00a43da811516510bb653c81df14e90b8e59d81df1655089608b822512220b8c1128117002e005408a8a7e85c70894040808f017207ac055801709fa00541b9871d07e21d4c1b2810d005240542e381c305c6093427485ef1bf62c4a112c11706560892171c117002e005428687df1c0a0b8c8ea8b12844b045c00b801501020be45a2411782e6005c00a8081011e08940b98017002a2c7c27481eb0a1a1f7c70281170ab629ca08bc1730102023c27e83f1022d089624e84a31632077c58a4017844a0c1c84587851bf24364112830721161e343d9832b22aa0314487811b11be2f84040808f03d60bb419b81df06c624fc00b4363895e077c1a0866d1e6e3c340da433781020d542748bd285db02040478225060e422c3c687b317c20bb40ef91a7002d))) (q (q (ReplayFast.packedGroup 6 0x2a0d3c2c1057e002c15c81a7001613c418c821b057219b425c846f0e52174210dc35f013a0aa412781730cce0afc00582b90552069c37e84e11f3219d444c41a78dfa09bc20a417d8e5212e208ac5d70899002e00582bf0831002e0b985c30572125404e81d5022a0aa4127845f1ff2411c7f581a70016001c0be821b0b89093e04e833d063a08142108e3f01b216247278879101e121a08ac09d0552045422f831d03bb081445941158572186424a409d82f2045404e81730b8502760bc811505720afc160809d08be081438b826b063a106419e835f0e560b8c7d5873b049e3baa04ec419092a083c0c8809d0b8a3bc430c41b98bde06e20e4cd990c22366a08ac51b0e5e0ae415f84f103921b3408a85c723b63bc40ee411589e20c643678725103e041408180fd022a11ba366c1550d9a066c4364675857e0b047f390f5079e1ffc22e819b0ce907761608155057e1bf437981dd1fce35bc32e90ef08de1b44647877f0949138645a8fe52095093e1ad84e118ae0a820e4c2b905821bcc15f8341040a0c7438b826b0e6a1cec127824b01b207241508879028d1cee1a08f831c721cec0e4814705411cee12480dd11691cd62188375128e0d8a28dc35f0a3519b608290ef0cda113228dc72f02aa0afc16082b90a361cac37e8735093a45042264735a1de12e42eb90511eea368a397c17905820d7c0b9837f05720e1415f8369068209bc20a8205063a1c5c135872b07fa3eac4a3889519091cae102831d06821c5c13587930d8a146c47e808901b221e2394c5d709291c7638e8a3114b51c762eb85d514591c5e1a090208e2743bc22646fd8832109c1b4914108611b3624a84b90d9a0e120dac34103691bbe267832b06a621343c2852f1c0237e48d7816d206e13a408d88e105c51b9e37381411a3a0e8c68c46e79a5e0e8c69a46d59a7e365c0a08d1e8ca306ec11286510ab50ca608d91088433175c36a8339070a0ca40fc821911b91b7e37c86d78c4218246d2428b863e08ac14582268dab13c418686cf0e4a20ac08287151d2a02fa369c0bb06c11b4625c86cd8a3212b20dcc1b921511b262e391d88d8f13140ba89fa8d8346bc50540c78bf2415477c8dfd018e20c235ec4ef0baa0c642e846b19aae335c09f8d268bc3178477746998a4e377a341c30d0d05142e18085d306ee163a220c34308810bce03b8f0483c7142c3f582f303c51a5e09189f68d23175449386528d1317dc5834683991218fa285c7eb0a160eb41ca8cc48a1732f41d08dae87cb2ddc2858ad6812b081c054809507ca228233ec4f30a020634332863b108a1e0c249467581f61c92338c785088a12ac440466f8c8a3822336c5d70e490ac66d182b11b3919a62508922882b10543348179136119a633489bf07eb0fd41a946698cda19a44db466da2d2390a334c415065626f431f87851c023aec0b6829f135d09be1bf826f0709197622681910939085e10b90368c8f14cc85b46039d02180a31ec0cf017d18e627584bd001e1b5c0dd42eb863e0c0c2cf893d01660baa319c5d50e4918c62ea835485d70bac7ee46298bae113a312cbf107f9188e75c8300814b04a405241c5817e2f84180400f801e0712310c00f2215186e007861a8c3b003c403460d801e2d9a303c00f224d066e007819a8c03003c62845f5801e39722f5c00f14d9174e0078b008b93003c5ea45c5801e2efa2e1c00f143d16de0078bbc8953003c254458f801e2b422bdc00f13d515e60078b108adf003c5af455b801e2d5a2a7c00f1699151e0078b6c8a5f003c5b74521801e2dc2288c00f1555143e0078ba08a1b003c50a4507801e2ed227bc00f171913ae0078bc889d3003c5e544e7801e2f32268c00f1241133e0078b96899b003c5c244c7801e2dea262c00f172912ee00788d88973003c53d44ad801e2cba252c00f1669128e0078b1a893b003c59e4495801e2cfa237c00f168111960078a8888bf003c55a4453801e2a92227c00f152511360078ab28897003c4444443801e2972218c00f147110ae0078a36884f003c5174423801e28fa20ec00f148d10660078a62882b003c4dc4411801e27e21fec00f14410fc60078a0487db003c43043bd801e28321c2c00f13b50dfe0078a1c86eb003c5324369801e269a1b3c00f14b10d960078a5086c7003c5304355801e2bba19cc00f13950cde0078af68603003c56e42f9801e2bfa17bc00f17550bbe0078b9885db003c5e042e3801e2f6215ac00f17ad0a1e0078b0284d3003c55b4225801e2eb20ffc00f128506ee0078ba88367003c5924159801e2b9a078c339045e20c439f86d502da192c0784157801e055c0ac89e282af06cc0ab89f08367003c4f7844513d612ac00789eb09fe21ba0acc17913d5055e0ab89ef0ce6270a0abc157069205ec19589af213a1e143c3878b1c02381440091af13d207944f689ef0bae410476889e70c5a42f40ff89e482af0d240bd89ef114a1e143c38e011c0a46bc47989e913ce079409482ce81330cac09091191d760b64813403d840a448c7164029801e2e5c01e802909562e42014c00f172e00f4292812308c600a45bf837b0852055c7f183890b1602646a44157801e00a45bf8429007a05645cb403d801e00a45bf8b97007a2e441bd84290366048c0dd843701be03941128157198601e452542259fc6) (ReplayFast.packedGroup 6 0x4c616381b2801f002c051812105ee030c08f814921de06cc0988f03001e0b140b18f0506ca16d445a4131858a18742da8d56801f04dc25e800f1aa9002e08f814905ee13c40ff800b02b20cd41248225034e3af428791cf0261069e08f814903fe0bdc00581590492089437680c321de04c615c81b2823f05d40458173098d045e2228f44817b022c5bb85d516fd022e0988149022e022c098814915d622dc046c63f00a70cac31580528117022c0468175029221a408f80bd011a0c2472181a711be028a0d3cebd1749047e04580bd0a02023418485271c862e9422288df121e028c07ac11b118502f619581d301160474046909d0f0a380427f8309095611140b688df017a046c05180c5091a123c1a08f0d034d02360e9808d15422ecc045817502920cac0e980f50dc62caa07ac08b02ea0bac0a4408d811605d40468787102a0522046c1490616022c0468a9f03862ca446f8be10146243c14f8ba4811b03d4195808c81eb03d40e1830b011608bc08f41d390ce074c045413182ea022e17b830d044611140458225048619e428186371d7a0d2437d87e5095e04c4492424381460ddc17b408b85ee0c3404582239c86143a045c08b05ee2fc40ac830d065a0d3c3c28e011bf212bc142408b85ee0c3488c80a3065a07fc061808b069e05243c286a317e205620ddc4c31aed030e0dd80c302f22df2061c9490656088c0a480c317622ebc12e80f50dc62ba40e18b26844705d40dd40c3975e06ec0788ba317ee030a08fce43164504765d3811d0292047c42d8b80823f05e4112411d82ea0892045c30d065a0d3c3c28df920a6380460b890f0f0e38143998e1321521d3c26e85590c5e00bc464811f023a022c32685b90f71084625b845c83cf13248ee41d382ea052650383f1029205e44f941658c96149c372414982ca0522061c0c3014505961f884ff02ca282470b8671211505961f88377014614040a486790c6e12ac24988451e5905264b18a0281eb18fc434889700a70cac3c287871c02014a061c0c30c7e1e1470091af02ea280a061c0c30f0e18fa061c32b0dc618ac015830d0e66137404b8e43153a2c8c3be8e190ce62b92051c0a3168e2d64186855b02ea2794061869d16a9030e0518b4712c62d62051c1790ab5026607a8ea107b603d475080c31e1a0a9c03680a31e8606bc08d80990c96052477d8b5a8293318475d4099823604cc07b848b09fe08942ad86071d761d043ba82970526194412a81b3058e026426340f5854e079c78182231e09028e7a182a700da140c07a81490f3a028a07ac50300da074c07b813281873c3424c40a381ea0a9c0368f43068a058c3628f031ce604cc00c815101ee028c121859f0aea09f4704817a81471b141a28ea70032140c061817b10ca15d4073820d02ca028a061c0e702ea030c27a845882c7140c153833f058a1fc40a48fd081eb3d0c0b18503054e0cfc3f886c500da0d7c1ad905d0dca09142ff80f503120c0c7818e9e82c73d0c15382cf0a061b140368e750266054407b81d3068a079463d817b1f2609140b180e6838b0cac01082f906262f8419b908b0f0a38046fc816d02361f9414386210db100861328687085e13840e2833711aa138418086010b1e43bc19c86350d0e0c4c1328f3500421e1c3b6821110aa1edc2f5442f885e05cc14383130602188439c44e182e610be8778338861f1c4c25c42e58c62174a16cc6db0aba0222124c4f10b96031a0e1c31f0d8a091c1a28129040a3a9c2d08e6b049202542ff803d05ca178c38b806d05b2070c4f78a11084a04840718d30838704a41a282470d8a3a9c2d08e6b0bfe178c102831f012a0b9438b81c302f20b6418789f5109a279a187c6bf02520d1412386c51d4e1684735831f0386140401e80971f9613b42ea8425004a20b421e84f309c50b6612386c5068a3a9c2d08129063e39ac01e809705b213c43488129038605e410286c5068a0c7c1238ea70b42025417287171cd600f404b82d905d62d2426e915f0e610bae18f853085b3070c0bc82470d8a0d1475385a1040a04a418f809505ca1c5c014832b06160b646248b6285b3070c0bc8029068a091c3628ea70b4204a418f8e6b007a025c277842f0e6e1ec41a28205048e1b1475385a102520c7c735803d012e10944af85c70452068c2a080e31871070e12386c5068a3a9c2d08205049204a418f809505ca1c5c735803d012e06bc0e182530ade242429742538662048475d873f0e821ccc3ba84dd0526171416c84ef02b9070e12386c5068a3a9c2d08205049204a418f809505ca1c5c0e18e6b007a025c2ff85e3077a170c1b4857b09da1754198888512be20fc3d6825302424402172c26b05d50a560bd81f906720cf42bd812103f607f417282e103ee0fb40c8830f0b8644043b5883904da0a543bc87451d750a5607f810704aa048414a82930afa06dc3a8432f8af606c419c42fb861a0c5c2274015802a15e216ec3310ef607dc881426f867e140c75786e50bde192c2ed832e849f13e4266421b82f2002a0d3c24905f6093204ec4b9208212b2005c1730436069c00582b9013a0ff423781050e4a171c2ea808f05d90276127883105ba0272127c1a7063a081419e871704d61e4c005809d0572381412783850626443c1de808f0b8e19ec365866b0c6a0dfa127c31d1c6a)) (q (ReplayFast.packedGroup 6 0x2a0b2c3990015058e1cb800a82c30e54005415d8776002a0adc3b9001505661da800a829f1664005414b8cf61b4a024c503009104c600688d4823f03942b140cb8b0e032a084c2650f3d02761a08200811b085c876401380261962006c11f0019017e1d4800a801b0424472800d18f60274098808d0946104408284af00be111439284570baa093a046c32b02120274098808d0cca140c8df87851c020cac194816c811b12ec046838482933aec2bc4131801a04c463d85ff0a0619942578f0b108a382c3c04131801a04c4257814f18f617fc1a285030cca1b1402f8f0b088a1e0427d82ad0416058422d4131801a31ec2ff80d10f01027647286ee801b003447284cf0212125419585d3099e0c1c852400d801a04240948673001b0274084850311ca199436283010946003431b8301095e2114135821d019e1644266400d821223942a784a3019e1d742c8800c813b239404e8301089e07e419a81090946133c2eb812d84ce1d8c11f409d826204b404e884d058614ba098c5d3021204a2096c10911ca1bbc09681310602113c2518081062207e42ee800d882200342664131821204a404ec32b11ca0bec1a687871c0a042409884b9013a003410c413191ca0bec1a687871c0a23cc38686e3082a0034229412d88621074215870d084d04a60e280be824f1d9c3b44109a11223940bd86650dd612cc33786bb021206342c081e505923cf208fc4b30cf903a635c80e88233160c2e7410b9b1e07246c786130c2a367a081c6af06d503f6011836c81ab164c2c3801c816702cc74880d481b7036c1ed800a81d710b400540e9879e0daa066c1370c1a34d2064c1370c1a34da05ec0c908bd01a61bd800a807710c43ae8422806b0334074800791ca07540b9803b070a129427883190246001c16081370af20cc475d8ed90e7e1d0c3a080fb0e661d943d5877502ba025c01a81030c7a08e405f4035894a048c0ea84b90bae31cc24d8d2b1a6e02fc2568647208e0984694800b064e391c0eb81d908521b9c1df400780762394252812302e6075473180350972175c63980bf0436198c09b81d100d234bc69b8013000e33d4209837b0a8a046469c800b053230aa01ac1af067e05cc1c282c1039a15e401a8253012e02f201dc8e503aa0cfc0b986c501d6086c331860d026e03f423081d11f1201a4009800702160c7401a8e6b1122038c01d90fd003900ee01d8263090d042e0ea81a91a5200540c8875d082903f647280eb043618340ea817302060c4c0ea86bf01fa15ec1988255082a175c14a875a8207108401a80d9017903f627890ed0eba173439882df1c021dbc0b58543002903ae47281d5067e05cc160860d026e0734075858f0eba0ce2075cd2b065e0cd42e640e9819a05cc24e837f09e203a410d8ebd05f2262427540e9819a12740b9837f0eba151a066c1d5067e05cc18d82c705720dfc2a38331024203340e182f9039a06c46128d2b026e3abc28185ef0dca192c2d987730eee1ccc3b284dd0476025c0fb88ba819b0b1c15c854702420cc40b9837f063213c42268115019a126c0b68ed90b6e1cfc07d87331c0a13e426e8381012e18b44058547024204dc42b8797064e18e2066c5470242075419f82f9039a06c41378572819331cc2e940c38eba11ba05ec205067a0c74727821b007a223463440a389c2174a04dc65d06c501e603c800a81170f6424c800a805f01bc7bb401d87aa078c005400f8642042a005c08b023e052400584c7003a2e045bf800f16f200bc75e80a3045e22c2017c08b0016131c00e8b81001e2de4255867d018611145bf8501023e0524877822f162a1cfc01788491d723aec56b80a305b219e4751402f8116002c5bf84c7003a2e040078b79095619f406184f3023e05248778b15088a2ddc05e91750a323adc3928a8d012e03ec145400f8116002c00783e902460f94045800b003a2e04263802f05e2030c0078b7f023e052424d90ef151a070c58a402f8146002c0458c150e7e38140078b7f023e052418c802f01860cc4842862d025a3b6407d8211098d00be05186550942022c005811f02922dfc278812701d62c543d280fd0206003c18c801d1702243460a873f0e821ccc39687750f8a1fec0ae814b08f22a3404d805103861c0456b871b0b6601ea007c08b00162ddc263801d17021404007873f0e821c3c01780c30dd610dc425402f8016022c08f814916fe0c6439984f102ba025c0ad80fb1c0a42a42e3874f0c5a12848768b15098e13d400e8b810fb62a346028a430b361a54325865501461c7c29484030a4e1422007c1230116002c5bb80cd0016022c5bb800f018612845bf84c7003a2e04280890d023e0524877914b0cbe421c1478b1515ae0b8419280c902522a343ed85d7103e209c75b8725100200bc07e870702ca1f0423c847708260df4205840f087e185c2dd8596819b022c005800f0186131c5bf801d1702047c0a490ef162a10dc8a58ad702522a342eb8eb70e4a025c07d8f50801f022c0058463001e131a00ec00b01162dfc08f814909e20c64005808b121a40dc6ff85f7106203340648ef9003a175c074411d820a4522007cc150a3a028c178811c801705e41af800b01460cc409082f7023e052400782252126030c2e68130801f002c0518331023e052417b84f1067e003c128850f239e) (ReplayFast.packedGroup 6 0x1c143ba81fd03f60a4c2be803105960da2018c255032220e40db826d0062041c07f8708825b001c6398414800f03b42bd800706fe0c742e1909307fa0cfc0968339040a070c1c282550c6a07e488181a4825b03b412e857b000e0dfc2e186bf025a0e1412a83130c6a08d43b5881f208a1f64365818f0d923212096c00706fe03b42bd909307fa0b14119833f01da0da4197835f0809001e16380ed0af6001c19c812d07fa3aec3a2883520a904b60038339070a03b42bd82cb001a0da4265850c800f170c09683fd0dda0b2c0038368825b03b42bd833104ba0cf41c282551d761d043ba8293035e3eaa076c0ed04360ce2076c23d01da04b420a40ed8b860afc1b483ed042603b41de4213842608f615c838484270c7415f83690466170c132862505820dfc31a823d0426413a11ec37f0176125c25081e30a9a143411e88430c6d07e62e385d5045a02ec1de412d83f2170c2eb8335025903a612e82630c1a048413380fb020a15e407485210d7a15bc86287af0a8e07942fb814f09bd03a6090860d0236097413381050af204fc07d817b001a151c1af82c50daa32d421180e920a1099e090825d04c61834133857921de151c046800d0a41099e39285d708ca171c2ea856f0176384c3988e011f463ae42c74263824214ba12ec1210af5082e6c08d89031a32d2048c08b0a52024410581c5039237a2118cccf031a373a108c0691a89082e6648dcf1bae14940ae8dd4836b32bc0c68d7c833f08046ce4145832200b209cd1bf06960c3424a411f8286365a06ac0d508d611c468340d587f633da051ccbf02c63322048ccd519ae06cc66440599a1607dc67f4057856a11bc31a82e28043008417c404d80d2106a025c2f9014602fa020c041238a078c0208051009a3c347da8ee900961a9402b8bdf17ba1614745801100b21214279843a80b30f9c29a8e3c80af1a9422290bb0ace38f2025cca51942327c65986f10522012c2a380cf036a0be2028c051195a017c654405183a6002c6bd404d8016050c7da8d2c808301040e281631951012e35a8cb4808332ac0058d78805b012c6b1811f194600b40058d5c805b00b4343811f1946012c6b181450286345c69480411abe01346b6868d0d160acc6b28d6f1ad61e9c750835f05061d546ad884705aa0a340ea8efc809b010408f804b07ae047c651804b1ac6051468b804d1ad60a0c481404d809a01046af802d01aa012c6b1811f1946050c6948ea11ab615fc0de87a11cb22fcc6ae40418096358c08f8ca3028634a40a28d1701de01046b68489055604e2020c11f1946307c02c804b1ac601340a28d17028634a4037804119ba009c01686870d1a1a2c6b28d6f1ad60f041af82831aba358416a83ef03aa08443ca807a809b00b408f8ca30096358c026804f00a234a46ad8d5f1d4235943468262805b047c651802d1a52012c0a18d62805b024401680571abd02460168d5f033e35947508d5b0afe047c65180510096358c6ae8231001500b60258d63023e328c6ae800b033e359402c8c1f00de0f046b081451a2e010466e83ef00590106077804103b6006c048825d026500b608f8ca30096358c6ae800b033e35941e0806f20de047c651804b1ac63574005802d08c6082a0cfc11f1946012c6b18d5d04ce09bc0cf8ec084df047c651804b1ac605742ca81d505fe35ca133c595023e012c6518d6302ba0f5c2b88263872235b202bc46300ae04da118c1bd04ea1e8a08fc267010e012c6b1811f04ce098c1e48d650d1e35ac6b7868d1ada08c469481411a2e1a1c7a542639abe03946b0840b01ba33ea105c26f0415047e08f80e51ac2099c0258d6301ba038467d8cdd0816357c131879904eb1f3c105411f88c6047a137c7cd0421015e0258d6308ce11a402b8d6c84cf09f40258d6300be357206ac04b0942358a02bc2ab1a51012e142804b087235bc35b8f40809720bc0258d5d04ea35946b080570fea396441180d919b9015e13a8d651aba155406a826704dd012e06a8d5d050a015c6af83c7194600b413a8d650aaa358467d8e1b0095099e14282751aca1a1c3538f5d0ae235b206ac28500ae357c1e38ca304ea35940ea8d7301aa3ea42308fd11a520a3c073821b02f6057c133428f9ac220347c5405784ea0de400e811f04ea0de400e8285010e09d41bc801d08c635746b08d65051e33ec02b8bfb01c23372147c46304ea359406b8cdd17f601746ad880d081235a2142c2751aca0a1465181ff1ab90a1607282751aca35840eb8d5c84fb03946b04275905e35bc359826f9e8235ba133c13f1a2d098e1c68d5d1046359212ec2a304e9094e37d8d6e847f114c0ba8971082a08fc3c384531c862a8c1178aa6847f205420a4127824e08fa11bcd2b1a7208dc67a4251861614ea127c10506d109161b183752126108a121c4c11d8908ee0f282010c3d08e64158715103e38041198e950c45089617d85d7089e088e7218510843b0c6418b8414843300e4451421781d6053c6ec40a185ea43fc050407b872601ea108c39306e1082e1c984a8837b0e4c0de400b8762002a100c59d001507fe1d9800a83ef0ebc00541e58852002a0f1c4a7001507661d6800a83af0eac00541d3876e002a0e6c49f001507261d3800a838b0e9400541b38746002a0d8c3a1001506a61cf800a834f0e74005418d8736)))) (q (q (q (ReplayFast.packedGroup 6 0x3b401882bd1fc900c6018804f0002078c11981718d6a368a018c031009e03b40bd85650bd2191c2f280b907c21e5c2d840ed800200d40768171036a1ad40efcf1b1de506d60008171006a0af40188131009e05ec05b822b21f60dbc35a8077204905c601880ed0dbd00e62ca85c7118e05c4480803882e30c0434f82ee81db00c40bd8035068200ec0c688171c7d013e00082c3006900e637786f9025205c402b400180621bec01a817b000200e407680b9009e04c436f404f8df6338c0bf804103de094c08382151b46191c2f285ad07c21e5a01cc001006a00c4027813102fe00e4083c45f020e113a0bfc6fb0dde42e41128da2807300c401a804f02621bec2ca804102fe17fc04482bb0072097c23f811b0fa200a425184c50cd213da0bfc34104960834056404f806a0d040008031009e01040bf81b50c8e3dd42a2874c836b1bbc2eb86fb1b4505fe37782fb04d2224c227404f80621bbc000817b0df642e410b8da305aa21942eb8fbb2096109a000c03102f62404018817b016e0c8c10781550df600d41468d77196a338c02782d5004e07540f782530fa60fa400087210e4e182c3a5852d1ea900d601881b50df608fc01881b502f61bec01a82610a06077c0768d77196a02e402782cf05a6338c132886503aa07bc013884704a605fc03d8da70ac21d220efc323016e22bc1048539045a077c2ef8f1b10a5077e0f781de836b00c40c54035806200d40c5c261001a1ad411f403b831a02944c687e9090d00d637d8261006a062c02082d2806b1bec11f403182e600c4127821b01d2190c01a826305c500d6018824f043605cc00380e90c8600d401d852081870c6435f8255036a43b201dc2c7018500d610d86870dda00d4163803a849f00c41608031049e098e00686ed047d093e1af86d68493112c124842a80770b2c01d424984920dd2122c26304630b8c36e85d283bb171c2e080251ef905be11884ac81bf09b42e4403186be0d5c0b781d5209615a47eb86d703aa15a42d7853f104222a471f80df01b242e42008030837304040ea8d771b4a17e430d416f86ae0d7c0b782c5057209147eb85650ad208cc6d1416f82e6001c137835b06be1654127823d04360b4402081ef03ba099c2eb87db1d6e207c04b8e0102de0314073824d083e06e20b7c16f02d6181c0c5860c849f001c1378c731d72099c39f87332132384c0f7824f086109be2e48419057e0b14136c52f04e21252133c42708be0b14187423d88560b2c1628020846b1ad437d418b868a062a119c4190baa175c1b391d9084d078e35a904a83bf22347bf410d89f639ac086837283830cac1a787851c02390c60b80cf066d04fe75d823480af099c14386ef061a0cac130834f0f0a380460b80c500ae23e40bd405786561bbc1868057069e1e1c702823d02f6306409f823280af098413382870dde0aec186826d065611bc1a7890f1c861b8c3c287870f12046c27380071c0238143878c17047a03140ef82c303820ad402b864b03c61a4a136c32b121603148aa42678ce61bba130c26105de17dc130825d1df20bba130c6ef061a37d437782ef06ee148212ec1210a9d08fe306854a847b09a482082ec846b1194820856e84673bc401642318b8a43bc2db4055909e015411942178df203b20e9c1d3034e017c65b41c58b6a010471e4115834a04520bfc1c50b6a01041a28e3d02fe1b820e2c557008216d20dac2dd0e610636643817a8203163c17c9093050d02c6215858f017e0ccc14340a7814e017c0fb8d8c814f35ec0ac8d7e8043174c01080be8017002c6e1810119a901ce0538073016105fe2c08cf90b59057e1838313099d04fe1348375032211ba08ac2311b75028e08a85c88017028c0e2800b1b6104060c68dd480a301446d98cb9038a36aa028c051001606346e440519982058c665404183e6085c2d480411af6014461c8d8b195a30ec11a838f1a6204fc68d8455047a07cc2d4804100a2085c6c58d7b0ace32b411a838f1a6204fc68d85650a6610040af91c51d16004c162827702f5010608081f30b5201040bf85a70ace14cc7458d970a521bec162817300261172080c5670b52169c29a8533036a47147458a4f08fa040467c823f0a46101a11fc5350b4e16a42b381b50a663a2c0808cf9149e471437b8525041718846d24101a38a11f423d8a4f1dd207a4080824d0876206c1a286e50df60b140b9801317d906d629281f30b52169c7a0820a82ff01040da8d848203148c126817f149e040211ec5350a6601446c58cad031a360c8e28e8b23f23f0211accad031a360a119c23f151d085e2d481e4842704845a541fd915642a20fdc0eb029e1a6410b41f9817209820dbc1e51bca0fcc2fd80690d12373c0a791c51bbd06960d28161036232fa0d2ccc903b236c200bc0170051063e69a8d3102b234ca096cbf105c5041e4b1851081ff04c42e9914b09d103b62f480318336368a003c17b01da15ec2e18007082a0874018837f0242041c40f85d701fd041e1988e0681ff0cc482086cb0d9e0ef431684e5097e3aec3a087c50902143422290bd03c644744a0403180620b1c1c24031806203b42bd8255025a0ce419e85c3000e087420a86bf06fe0b7440f88fa806303b42bd8255025a0ce4198833d0b86001c10e84150d7e0fb409084d51d760b7439f87410ed6) (ReplayFast.packedGroup 6 0x8fa004c00902f62404007400985720b1c00480050062016c09b8033001e02ec004861d0f6a043a019c00106be3672018c2b902e603a473f4009800a003c18f8009002200640a9820701fa01f4018833b02e604cc01986090c4203a469c40338062004400c800f063e002407e8153040e0cfc13c40318062003c103831f015208b42e38e2302a6001437786df1efa142c11c90a90182001a018c00f040e0c7c0548879045a388c0a980190022001424380310dbe3df4285813305a6003430685fb1a7100c6007831f0022002400c80fd02a6081c0548879045a121c0028279067e0d641054005801e0c7c00280ab01a20252002c031058a003c0e18031058e1bcc0b9821b01d20cf4102800501a642d469f4005801e00c419e821b048e081418f826b000a42844628221113d00c600781c3027a0982007c0310066003c0038039009e00c401c80350436003c003803b2152207c700803f21de3aec21182c50af100e601a8031043600cc0078007007617240fe8546806700d4018821b04c6003c07480070076181c0b6873f0e8a381441a90a9206e0b8a018c17b001f00c400781730051003e0b9803b006a00c4000800f0bd200e42668345084a00cc098800d0a06097437d84c500821b946ac8de3029e120c244867e806700c401d800f00721334019841d0bd200ec6d180c905861bea019c03b09da00c41ef842505f6302441387b107ee40a401988010d7e20a43de84d10476193c3fc8e4b098a17cc2f8800d09ee10fc3cd90ae801f00c401a8057001e1be400684f7024607e4193806900c6107416181371a5d018e01884f7006a0004100832700d2361a007c0b909fa00d40558031089e00ec0008063083a0424251800f01a61ed40cf406380ae00c401a82c304c20974331800d03f204dc27b83890421015e05c84fd006a02ac018844f00021bec2629051083a01040a782fd018a034c6ff800f05de128c47d881f1c023aec843854f026213da020c6fb0002367201dc031007605cc3148028807700d40188007007600a410d80e90c860b8c02080a3009f00fc1374041801a17d411f403b8bae001c01a8031089e086c232819b1d761cfc702874f0c5a03a41988ed901f6171c39984dd012e434a01cc5e90df2368a01ac03b00720be401a823d007f00041af9050806b00ec01a803100520c0437d85d71b461c64439403b806a00c401d83010dbe003427b8123024d00ee01a80390ba6175c2e98173058e001c43680be807331cc01ac5eb0062113c22f84d71d72114c39f81730e66381400384dd21521d3c0958e12806300c41a480350262041c1848031069200d4098817b065642743e88787024638142748c090a0e02e461884a5146a13ac1618ef1009d00d601a80390c1a1f4201cc03500620d24006817b059e0c24195834d0f0a380401c8ebb0a5d00e6184832b069a1e1c70287851c02306409f4035909a1192018c3490dde0bec6fa8056805b184c6d24001805a07a4000402d805a00c41608031005a05cc16380010b0e074403680610062004c35a9024806300b41af80010b0e3dfc2d780cb005a00c418e88af0452081406c8fff0572008467c81f0806300042c385af1efe00546d1819b086a364c3088da5101a229c71c84611d7a398a016c0010b0e08d47e88031005a0af435286b908c2124411f402d8062099400082350dde161c0658f7f005a368c6c085d50bae065a018c0010b0e3f4411a82d50d7200d40188063196a047c69f403585aa1ae400082cd0552161c7e882351fca34fc6cb827f0286013c36a8cb5082e3cda018c0310002161c723818c80630b3400081c704d6081416a85870b4a051c33082a0802b16d402085ac800300e404d8039006a005400080e1115e037401881730842001c163835f211e00fc1158f1b068e179c0584039806a0b0401d8035002a000407080dd02f623e401c822b057a00fa01dc0350002038400a82c1057a05ec01d803f046a077c1154035802a000407088af01ba00c441085af0a7a00d40408f410159020612686f30dbe179c15c8020806b005400080e1115e00c42d785830a7a0374410824d0b6a0f3c06b80350de6020206bc24d0c1a04dc6998237066e128417c409b80620984169800d046a08fa00ac00103e60052040c5e7020100d642981e10df5005601a8001002a16d485c83cd079201fc1e7809b026e39cc16980810de60cfc28181ea817b03841b0409b800200542da83cf07920f3485c803505a60204379809b033634dc0b980e881370b4c19f88ad1fd2159c60840819b46066c1b080d7114d00d6000801511ea00d40f985b521720f341e483cf01021bec0bd8da323ce066a040c21b057200b404d8081009e124433c86f30dad02060918073894234ca027c4430a22051425240358236000400a8035006205fc098811b006a16d40bf90b9042e05ec1e683cf025e01cc1b0403584360ae40b98021000e02f419a81270b9a12e200ac015006307cc00040158d6a000447a802d0d4a00d401886af0d720b04163801508ba21ac0dd403582e600c60c5817b000200c40278171006a003437782fb0bae09a46fa844e806b00c415e8001009e23d401680350101013e27e80b90aca191c2f285b10b7e0f341ff4035800223d4016813b02e205f41198191044500c60cd85e902e1000601a8001009e)) (q (ReplayFast.packedGroup 6 0x1b4031801d000a471401a801d000a018c004806d0062017c8e280d300de00ac07085c707f200942288d250d62035c0eb8cbe803b01540708005003901e6002804d809a03440b081d71b0d017e004805f000a364a02fc06900c616d4004806d00be067c00780eb0cb6390c52b405f80d2018c2da8023000a125c02f8a49017e291202fc02300d2018c2da800900da01e407582011706048c66b82f31aad016603280d280ab01a403185b4809b00140678d8c8097375c0ad8cc8807704844f44017804600a400b8724806b3bfc08540158096013401d8005002a03741c68034809b00ec00280db009a015402f815901ba340a02ac04d000a036c01d80dd00b1013600280db00761c2c00280db0076037468681d71a0100ee00a800500760304032804d009610347968de703ae370201dc03b0029013602580051b15012e0258015800a036c0288585002a1ad435780808097012c002838d0185012e00280a680770014081836b0d6a020201acd011a0e05846844011806639a484f80ef0035002e0708054800b01340038035000a002c74691c501162114222869b0195002e072803b000e01340054005800a003c0728035000e015c071804b009a3c340638eff0d0a3cb4222801101723aa400984e322ea00943be8c2303ea1c72063c03b000e012c02680d901be009444680c70711037e6d180d99b3a183c6d24005809a001c0728004814b00542c38581049a02940db40d780ea34940ad86b081a702541c540d19af635fc0d48d78819f360c0b28d7a816702cc07e40c1819e0302028c05103a601440688cbb02c2330a068c051036207646d6405584560152067c0d102b2033a068c0d1034e017c6d740d19b6a058c6e540cf818206cc0fb8daa819b00cc0a98e2a818f01ec06340cb80f600540e2887a8193111405c40c780ae045a061c0c3034e017c6bc40c39b06058c6bd40c1818236cc6d681a91b7903060608dc902ca3762060c16103ae3742000c7a9000102fe0fd800081733dc400040b78cde0002058c7f3000102b60f380008157178400040a981e20002052c6ad0001028e1178000813f18ec000409b8de2000204ac14d000102463c88000811f0bc4000408d89260002045c277000102068ef800080fb475c000407b89fe0002036c4ab000101a625b800080c712d4000405b8962000202bc4f30001013e2808000809b10e4000404b886e0002020c433000100fe3758000807b14ac000403b8a52000201cc517000100d628a8000806713d400040318a260002013cf490221008e0bc80008043000427a85810c05003e0ba80008013149c00040078a4a0002002c0010116107c04840038f8e00060018173000e000c004821b067a0004002800f00421254171852f1f5609540d787708043000c004821b067a0004002800f048211bc0618520801300040028021050e174c05f8009011a001a010c021000204b2010c00302e6001c0008005001e083c010800302e6001c18a90ec804312ec063846e801305cc001c00104c2003c0bd81130dbe00060008009001a000c1608005005212545f084e88003003c0018009058205ec05b8323001a00840af8023066a009c27b914b09f61cfc0b38e0501f6302426681230002451c84081cd00ea10d4889402780060024160802102be09ea011c00f00060024160817b016e0c8c1a18005004e008c0944027801e000c00482c102f602dc19183430602008e08680a500790086004800d00060b0400284a312c61292004c003000a0024003817b0436012c01083350046009c252914b0e7e1d0c70287110ca600c4878841f086a18f42fd804c804f008c27890ef239e13aa011c005092a172408e84e88043008400186370a0600240bd821b000a33e412d864880430024001817b043618dc33c8503001e0c7400280210026009c85e88d1025e33e401184871005009e01080fb001205ec01385c9029e00ca013c00902f6001c01a872480430024001817b04360014025800700423ae4067873f0e861ccc38886c309ae090c01890c503c90086004800302f6086c002804b000e125401a873d215100260b980030262003c05b832302aa001427d811302ce008407d8009065604e43c28e0101fe0c340e040098d8e451427b4003800a000c1678005000600240b9800701be009c01ac005000e003c2e385d5006202ec047877f09f21df4025851f0bf607942ec4031800a05ba013d0a90e4a207c0828e010291002609b860d1cfd000e131800d001204dc3068687000208fc06686b70d561a8469d8d3d0aa615c40bd8d330002000c0ae818f01ca3282001c00f016e336c0aa81d5041e021c7ae8ca10fea1fdc01387231e0e027c001807a80130b34002c00f120205ec15c8173006200141228035000e0024002873f0e8a381441a865306aa41541764035800a00c4122817301d2001c01a8009001e00e40128eb70e4a025c07d828b06ae0d7c2828d58807300240028eb905c900d60188005058a05cc003811b046209240048001058e0ae40e5835f037222d430280e5056100c61af803500620ae409b8503067e0014007831f000244e437285890906122404580e1108500d601882b9026e140c002833f001e0c7c071835f22722024372400980120b1400480350576098201ac00f01760024711819d05760b2400786fb0412) (ReplayFast.packedGroup 6 0x26003800500a9000e37a80948003004c01180290002001c03187fe8003001c004805b004e013c362800f0026008c01480030002171c0128033000a022c222851f0ad603341ee85bf0126062404d8845011a080c087801106f218dc4ea80e70bde3b240628177103d0026013800f0026008c00d89fb0052000c00085c7004a001c00289f7004200240188811103e0b9c3658ec913c60c1402089d51efa077405d80ab006e086410382db055d00c6009800f0046006c4fd8029004200244fb84a10d2e000c00085c71c021f0432f816b05ae1b2c412872d005611d421e8e111cd100ae1bc840b001500860108027801e004c011801b13f600cc003800513fe1bd4647803113ed006e0018013004600a400085c70066003c0028069013e27fc830881f1d922754322801a800718b4001801b80d2004c011800f000e42ec2d584470036267a001c62d0026008c00780010b8e00940198007000a27ec031803521761f24045803909b6038402489f70d2e000c03780728043001c02780630161004e009801fa35e38043c2835280270084009832b003e002401c8007004600dc01586450c821bd4362802700fe020c06e80e1015e1a02013c001000a001c2b581870b8e009415780510502052c749802700b100ae019800f000a11743e4808b01f6025c1288a18803f004c0028007006a0a0c04040138002003c003800500c600ac01c804b002600ec0458445054a123c08d8e730bda04bc0ed8083008a039c34080c501660c1400f404b8056001c0318005012239a422e80e1088e019c06d403b800e018c0078005002641bc015800700c6008c04380e11ef61532015c00700c600cc0078005005600c4040801320dd0086010832b0002171c019800f000e0014031829b007627648df87871c0a3b44316845d217602d43e4403b800e018c19580010b8e003c002807b00da032404584450c5a0a94768848f103e046c2f681db1c0205a40418fc48043001c031800505360cac00085c7001e18fc3c287871c023814768862d02da42ec045803b088e006c15d89a48003001c0318005000e0d8407080db055e01f462580331bde003c0008e690d523a642d186410c4e076c009809b20dd00567e88d428017001c002806b07a201ac0028d8b000e01d401586b5010e00140058d610ad20464410802305a6007437a400b801601d400a800500420f2c6bd40218042005402e80070afe06f43d08e59000a012c8598db880970174003857f037a1e8472c8087000a423c2a890b11af50086035800508da118c003807f032639ec07b80b88017002c0028d708017001c03a802b0d6a021c03c807f00d6012c03280051ec2018404c829d0cae161c8488f7f0436008437a86c5003a02741ae808900160504698400b800a002a044c0051a3501d6026806b80960014004802b199d0196003800502a6054416d8be8809b0014028404b80ea0014028802d80c6001a00ac0051b05001e00a8009000d00ae0028d9301ba33f4866800707860f240438023005a01941e483c30562162c7338181001a20ea003c02b000e019400280d2805700540348005000e01ac02680dd038a0292003c015000e012c0448595005602541c44089809602240ff815b1b7502262ca802b0b16333c3098cd88097012c66781a50096022466b404b809602846ef404b809602860448114809707640254089812a4712040c063015a39a2038c6bd164101b603d805b0161012602b812507f23caa01ec0a30f0d007e845832b1d35006e00d80bc803b013c8b5401b803a006c001401d83aa0014053801b003e00741e8401f83aa007c7b58014803f07540368005079e00cc0708ebf09a600f41f085490802007c26c80230bca1bd47f082e905ea028414482268087048c1094041843a45a40144021800a010401080dd049a01842c38341032901062b281ce80430224010401b817a006c020858b003a07543cb84d307c214cc058835f009213640214049807e110416940438dea1aac45e401d83aa0072020c0bd00360754021804101e601241e3805b1e92039a024c79707c6134c26c804103aa036c0588c4106be1bd416980830091010e2c2879706c20f842a48f7e803702f400d80e1017e02f400d80e10082036a00dc0bd078a16141c6801b008200cc0ea8043003e37bc2e085bd0b5e02040388fa918660faa040c38d03c5010e2b385650001006e0ea80bd01860104040853307060e1c0f680430b8e3f0c442879709b20f8c00d80db1fbe0b6c87c825901f20304282401b83aa14cc1c18387008607b4034864703aa3f0c3cb83e309b2171c442802305aa0b4c0d0850505463da400d404383da01041b08e511896010c0df83e3035a06ac00d8273043e03e4060c2a3026d02060ea80bd00820304061801f0ada0d8404083c7017f016c73180be818300cc06040c3808200cc2c28569003e03061f08def1f863afa05fc009116902f60ea80a7803a0052040c0e101b501461e98050805b364c0168d9c80f314dc86840778aee0b62036c565017901ae002809480bf01dc09a87030abd0166557835115f5015602b80630079012e65f815b1b8900d60318080806301ec02d803c805700c4025802b0362335a018cddf1b9e0724667402b8352012a00ec063003a015403c401d803a0024002806d00c601ac02c80e6803b))) (q (q (ReplayFast.packedGroup 4 0x374026401d800a002c6a38137072200bc00e401b87be008200bc0250036013c00880010046001c5c1805b001a2e1c01490ef162e0024051873f1d723aec56c8b49038618dc00b80fb00ed009600883df004600a4010c3190d7e13bc003805700c63024319881f01f639c43df401b80220084012801a805717dc81b8dff07be1094419802b08e5009e1ef85fc804b0044000802300521bd40548b8b0c6603ec08280b700e100860088005012a006e000802317062e4c35e80288027008c006808f007e010c2a540118022004c008801b0616422c3c28e0100421114003805b00f60cac0008ebb02da03d45b140218616422c3c38733000e004402d86ff01f6032200dc01b0022008c001c0050005006e008830b21161e1c0518011001a0c2c00d80011bea2f1a00dc30b21161e1c399832b001a219c33b86ff168a03ec05b4013861600f4845401180220c2c7218867065600045dd895117a50046195830b21161e1400886bf0306014a008c30b21161e2c40087870e66000472180110686023c027832b179e2ee43f688750cee1bfc5578097167203ec18f82bb0efa095c1458ead14be068c22085ef030900461858007000a015c031809f1c86422c3c28e0100223aec5b440118616422c3c380011c860cac011862b0dc6254455181991659) (ReplayFast.packedGroup 3 0x3c0048017003e286200bc009002b0014000800f0c7e1e143c38e011c0a23cc36040119296009a004c3530f0a3804003805b009e0cac002800f1d7605b40ab811b107900160028001002e048c0088023004a190c5c540058022008c0148001000e001402b8063013e006c5c3801708c6001c03181230942002409b8d328013005c23180010246001c03184a1003a00440118029009e0024877801b162e0d0c12b80210db6006415b8d5305761634731880d01aa102c00a4019809e001c0318057002e118c3628001005e01fc0708e7b00be011c00c84491fe500be00b8463005e0132010c01d009e1ba46998391010a)) (q (ReplayFast.packedGroup 2 0x27dc2508023000a0004001800f0d2e27d4212801c8013003c0018005004600044fa802909ae10944e2800b03860de420a9041103e380472d8ebb004e252c0ab4003800a000400780030012003400b83f50d06284a001c0030013005400b4003804600240014017800a003c0048001142200ac5134009800a) (q (ReplayFast.packedGroup 1 0x1c4ea8029221e207c7008e5b0012109475d800b13c60de40084009800a003c0118003005a0032003c00700c600240078003000a008c006c01313f6) (ReplayFast.packedGroup 0 0x14000800f0046000c4fa8007005627fa003c0050002003c011800313ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28112 : (runProg 6 (evenMask 217) (s28112,get4 s28112 0) p28112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h28 h39 h56 h64 h72 h76 h79 h80 h88 h92 h98 h103 h106 h120 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s28112 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u29 Z1057 29),Z5148,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1973 u98 98),Z6078,(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z2831⟩,⟨⟨(R u72 Z179 72),Z4274,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u92 Z1348 92),Z5442,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2224,Z6602,Z2224,Z2224⟩,Z3048⟩,⟨⟨Z465,Z4496,Z465,Z465⟩,⟨(R u93 Z1497 93),(R Z5579 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),(R Z7130 u98 98),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4699,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1789,Z5716,Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,Z5186,Z1128,Z1128⟩,⟨(R u39 Z2031 39),(R (R Z6356 u24 24) u88 88),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z270 u8 8),Z4347,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u92 Z1391 92),Z5472,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u12 Z2252 12),(R (R Z6767 u24 24) u88 88),(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u92 Z3085 92)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4533,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1532 93),Z5607,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2477 80),(R Z7249 u98 98),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3372⟩,⟨⟨Z926,Z5078,Z926,Z926⟩,⟨Z1825,Z5774,Z1825,Z1825⟩,⟨Z2662,(R (R Z7680 u24 24) u88 88),Z2662,Z2662⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4136,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1173 u24 24),(R Z5361 u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z2096 45),(R (R Z6470 u24 24) u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u106 Z2982 106)⟩,⟨⟨Z293,Z4404,Z293,Z293⟩,⟨(R u92 Z1446 92),Z5515,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2299 45),Z6848,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u12 Z569 12),Z4568,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1590 93),Z5646,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),(R Z7354 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3463⟩,⟨⟨Z967,Z5102,Z967,Z967⟩,⟨Z1850,Z5810,Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R Z7750 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4169,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1299 93),Z5409,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 (R Z2188 u98 98) 106),(R Z6542 u98 98),(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,Z3028⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4458,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1474 29),(R Z5540 u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),(R (R Z6979 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3258⟩,⟨⟨(R u80 Z709 80),Z4611,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1659,Z5677,Z1659,Z1659⟩,⟨(R u49 Z2531 49),(R (R Z7504 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3536⟩,⟨⟨(R u92 Z1017 92),Z5126,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u109 Z1905 109),(R Z5990 u98 98),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,Z7808,Z2779,Z2779⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),Z5156,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1983 39),Z6146,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨(R Z191 u76 76),Z4293,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1353,Z5449,Z1353,Z1353⟩,⟨Z2235,Z6616,Z2235,Z2235⟩,Z3054⟩,⟨⟨Z476,(R Z4508 u126 126),Z476,Z476⟩,⟨(R u29 Z1502 29),(R Z5586 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7145,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4704 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1812 u103 103),(R Z5723 u126 126),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2612 113),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1143 u88 88),Z5316,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6414,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u72 Z276 72),Z4352,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u92 Z1395 92),Z5480,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2263 u42 42),(R (R (R Z6819 u24 24) u88 88) u98 98),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3089⟩,⟨⟨(R u15 Z525 15),Z4542,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1555 29),(R Z5615 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2481 80),(R (R Z7308 u24 24) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3432⟩,⟨⟨Z931,(R Z5086 u126 126),Z931,Z931⟩,⟨Z1829,Z5780,Z1829,Z1829⟩,⟨Z2670,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2670,Z2670⟩,Z3653⟩⟩,⟨⟨⟨Z88,Z4143,Z88,Z88⟩,⟨(R Z1195 u88 88),Z5370,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6478 u24 24) u88 88),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R Z2994 u126 126)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4422,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u92 Z1454 92),Z5520,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u109 Z2314 109),(R Z6855 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4577,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1606,Z5654,Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z7373,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩,⟨⟨Z980,Z5109,Z980,Z980⟩,⟨Z1854,Z5854,Z1854,Z1854⟩,⟨(R u56 Z2736 56),Z7769,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4178,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1317,Z5418,Z1317,Z1317⟩,⟨Z2198,(R Z6562 u98 98),Z2198,Z2198⟩,Z3033⟩,⟨⟨(R u1 Z408 1),(R Z4464 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1484 93),Z5548,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),Z7001,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3263⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4616 u126 126),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5696 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3543⟩,⟨⟨(R u92 Z1024 92),Z5132,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1924,Z5998,Z1924,Z1924⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7822 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,(R Z5163 u126 126),Z1102,Z1102⟩,⟨(R u39 Z1993 39),(R (R Z6246 u24 24) u88 88),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u56 Z2843 56)⟩,⟨⟨(R u65 Z226 65),(R Z4306 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1380,Z5458,Z1380,Z1380⟩,⟨Z2239,(R Z6650 u64 64),Z2239,Z2239⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z502,Z4515,Z502,Z502⟩,⟨(R u29 Z1506 29),Z5593,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7169 u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3335⟩,⟨⟨Z894,(R Z4723 u126 126),Z894,Z894⟩,⟨(R Z1817 u103 103),(R Z5741 u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z7663 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1147 u88 88),(R Z5325 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2047 56),(R (R (R Z6454 u24 24) u88 88) u98 98),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2950⟩,⟨⟨(R u72 Z284 72),(R Z4364 u126 126),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1402,Z5498,Z1402,Z1402⟩,⟨Z2273,(R (R Z6823 u24 24) u88 88),Z2273,Z2273⟩,(R u92 Z3094 92)⟩,⟨⟨Z558,(R Z4547 u126 126),Z558,Z558⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5622,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2505 49),(R (R Z7335 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3451⟩,⟨⟨Z941,Z5091,Z941,Z941⟩,⟨Z1833,Z5787,Z1833,Z1833⟩,⟨(R Z2677 u120 120),(R (R Z7740 u64 64) u98 98),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4148,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),Z5377,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2166 106),(R (R Z6486 u24 24) u88 88),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3006⟩,⟨⟨(R u72 Z329 72),Z4435,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u92 (R Z1463 u76 76) 92),Z5527,(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R u109 Z2318 109),Z6863,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3183⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4584 u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5661 u126 126),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2522,Z7379,Z2522,Z2522⟩,Z3500⟩,⟨⟨Z986,Z5114,Z986,Z986⟩,⟨(R Z1865 u98 98),Z5861,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u56 Z2746 56),Z7776,(R u56 Z2746 56),(R u56 Z2746 56)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4183 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1330 u28 28),Z5431,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2209,Z6572,Z2209,Z2209⟩,Z3038⟩,⟨⟨(R u65 Z440 65),Z4471,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1488 93),Z5556,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2339 45),Z7017,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3309⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4676,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R Z1734 u42 42),Z5701,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2577 49),(R (R Z7570 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3572⟩,⟨⟨Z1031,Z5137,Z1031,Z1031⟩,⟨Z1940,(R Z6026 u64 64),Z1940,Z1940⟩,(R u56 (R u39 Z2790 39) 56),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1117 u24 24),(R Z5181 u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6278,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z255,Z4332,Z255,Z255⟩,⟨(R Z1385 u28 28),Z5463,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2247,Z6694,Z2247,Z2247⟩,Z3079⟩,⟨⟨(R Z506 u76 76),Z4520,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1510 29),Z5602,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2472,(R (R Z7229 u24 24) u88 88),Z2472,Z2472⟩,Z3351⟩,⟨⟨Z920,(R Z4732 u126 126),Z920,Z920⟩,⟨Z1821,Z5746,Z1821,Z1821⟩,⟨(R u56 Z2645 56),(R (R Z7673 u24 24) u88 88),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3938,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1169 u24 24),Z5347,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u72 Z2074 72),(R (R Z6462 u24 24) u88 88),(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z2964⟩,⟨⟨(R u72 Z288 72),Z4388,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u92 Z1440 92),(R Z5506 u126 126),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u106 Z2282 106),(R Z6840 u98 98),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u92 Z3098 92)⟩,⟨⟨(R Z562 u76 76),Z4552,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5641 u126 126),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2509 113),(R (R Z7339 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3456⟩,⟨⟨Z946,Z5097,Z946,Z946⟩,⟨Z1837,(R Z5805 u126 126),Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R Z7746 u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4156,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),Z5385,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 (R Z2184 u98 98) 106),(R Z6534 u98 98),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,Z3021⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4449,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1469 29),Z5533,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),(R Z6880 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4600,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u92 Z1639 92),(R Z5670 u126 126),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u49 Z2527 49),(R Z7391 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3517⟩,⟨⟨Z993,Z5121,Z993,Z993⟩,⟨Z1869,(R Z5868 u126 126),Z1869,Z1869⟩,⟨(R u56 Z2750 56),Z7797,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3741⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4188,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u92 Z1344 92),Z5437,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2214 u47 47),Z6586,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3044⟩,⟨⟨Z455,Z4491,Z455,Z455⟩,⟨(R u93 Z1492 93),Z5574,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7061,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4688 u126 126),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1765,Z5711,Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R (R (R Z7643 u24 24) u88 88) u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3578⟩,⟨⟨(R u29 Z1044 29),Z5143,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1960,Z6046,Z1960,Z1960⟩,(R u56 Z2796 56),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1065,Z5151,Z1065,Z1065⟩,⟨Z1974,Z6094,Z1974,Z1974⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R u72 Z180 72),Z4276,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u92 Z1349 92),Z5443,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2225,Z6604,Z2225,Z2225⟩,Z3049⟩,⟨⟨(R u12 Z470 12),Z4502,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1499 93),Z5580,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),(R Z7131 u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4700,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1799,Z5719,Z1799,Z1799⟩,⟨(R u113 Z2603 113),(R (R Z7652 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1139,(R Z5190 u126 126),Z1139,Z1139⟩,⟨(R u39 Z2032 39),Z6378,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u49 Z2901 49)⟩,⟨⟨(R Z271 u8 8),Z4348,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u92 Z1392 92),Z5475,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u12 Z2260 12),(R (R Z6794 u24 24) u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3086⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4534,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1534 93),Z5611,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2478,Z7265,Z2478,Z2478⟩,Z3373⟩,⟨⟨Z927,Z5079,Z927,Z927⟩,⟨Z1826,Z5776,Z1826,Z1826⟩,⟨Z2664,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2664,Z2664⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4138,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1186,Z5363,Z1186,Z1186⟩,⟨(R Z2107 u42 42),(R (R Z6472 u24 24) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u106 Z2986 106)⟩,⟨⟨Z298,(R Z4414 u126 126),Z298,Z298⟩,⟨(R u92 Z1448 92),Z5516,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2300 45),Z6849,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u12 Z574 12),Z4569,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1592 93),(R Z5650 u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2514 113),Z7363,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3464⟩,⟨⟨Z968,Z5103,Z968,Z968⟩,⟨Z1851,(R Z5814 u126 126),Z1851,Z1851⟩,⟨(R u113 Z2719 113),(R (R Z7753 u64 64) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4170,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,(R Z5410 u126 126),Z1304,Z1304⟩,⟨Z2189,(R Z6544 u98 98),Z2189,Z2189⟩,Z3030⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4461 u126 126),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1476 29),Z5541,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3259⟩,⟨⟨(R u80 Z711 80),Z4612,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5678 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z7505 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3538⟩,⟨⟨Z1018,Z5127,Z1018,Z1018⟩,⟨(R u109 Z1906 109),(R Z5992 u98 98),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7811 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z5159,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1984 39),(R (R Z6186 u24 24) u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨(R u1 Z195 1),Z4294,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1358,(R Z5452 u126 126),Z1358,Z1358⟩,⟨Z2236,(R Z6626 u64 64),Z2236,Z2236⟩,Z3055⟩,⟨⟨Z491,Z4510,Z491,Z491⟩,⟨(R u29 Z1503 29),Z5587,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2457 u16 16) u47 47),Z7146,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4707,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1813 u103 103),Z5724,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z7660 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1144 u88 88),Z5317,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6426,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,Z2942⟩,⟨⟨(R u72 Z277 72),Z4358,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u92 Z1396 92),Z5494,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u106 Z2269 106),(R (R Z6820 u24 24) u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u92 Z3091 92)⟩,⟨⟨(R u15 Z530 15),Z4543,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5616,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2482,(R (R Z7320 u24 24) u88 88),Z2482,Z2482⟩,Z3433⟩,⟨⟨Z932,Z5087,Z932,Z932⟩,⟨Z1830,(R Z5781 u126 126),Z1830,Z1830⟩,⟨Z2674,(R Z7733 u98 98),Z2674,Z2674⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4144,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1196 u88 88),(R Z5371 u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z6480 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2999⟩,⟨⟨(R u15 Z317 15),Z4426,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u92 Z1457 92),Z5521,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 Z2315 109),Z6856,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4580,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5657,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2518 113),(R Z7376 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3495⟩,⟨⟨Z983,Z5110,Z983,Z983⟩,⟨Z1861,(R Z5855 u126 126),Z1861,Z1861⟩,⟨(R u56 Z2737 56),Z7770,(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4179,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1327,Z5419,Z1327,Z1327⟩,⟨Z2199,(R (R Z6566 u64 64) u98 98),Z2199,Z2199⟩,Z3034⟩,⟨⟨(R u1 Z415 1),Z4466,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1485 93),(R Z5549 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z7009,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3296⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4619,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5697,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3563⟩,⟨⟨Z1025,Z5133,Z1025,Z1025⟩,⟨Z1934,Z6002,Z1934,Z1934⟩,⟨(R Z2785 u126 126),(R Z7826 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,Z5164,Z1105,Z1105⟩,⟨(R u39 Z1996 39),(R (R Z6248 u24 24) u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u56 Z2846 56)⟩,⟨⟨(R u65 Z227 65),Z4318,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1381 u28 28),Z5459,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2240,(R Z6652 u64 64),Z2240,Z2240⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u106 Z503 106),Z4516,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1507 29),(R Z5596 u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2468 80),(R (R Z7176 u24 24) u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3337⟩,⟨⟨Z906,(R Z4724 u126 126),Z906,Z906⟩,⟨Z1818,Z5742,Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,Z5326,Z1148,Z1148⟩,⟨Z2067,(R (R (R Z6456 u24 24) u88 88) u98 98),Z2067,Z2067⟩,Z2953⟩,⟨⟨(R u72 Z285 72),Z4366,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1404,Z5500,Z1404,Z1404⟩,⟨Z2274,(R (R Z6827 u24 24) u88 88),Z2274,Z2274⟩,Z3095⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4548 u126 126),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1566 29),(R Z5623 u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R (R Z7336 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3452⟩,⟨⟨Z942,Z5092,Z942,Z942⟩,⟨Z1834,(R Z5788 u126 126),Z1834,Z1834⟩,⟨Z2678,(R Z7741 u98 98),Z2678,Z2678⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4151,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1254,Z5379,Z1254,Z1254⟩,⟨(R u106 Z2174 106),(R (R Z6488 u24 24) u88 88),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3007⟩,⟨⟨(R u72 Z332 72),Z4436,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u92 (R Z1464 u76 76) 92),Z5529,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u109 Z2319 109),Z6864,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3211⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4588,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5662,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2524 49),Z7381,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3505⟩,⟨⟨Z988,Z5115,Z988,Z988⟩,⟨(R Z1866 u98 98),(R Z5862 u126 126),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u56 Z2747 56),Z7778,(R u56 Z2747 56),(R u56 Z2747 56)⟩,Z3735⟩⟩,⟨⟨⟨Z139,(R Z4184 u126 126),Z139,Z139⟩,⟨(R u92 Z1335 92),Z5432,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R Z2210 u47 47),Z6574,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3041⟩,⟨⟨(R u65 Z441 65),Z4472,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1489 93),(R Z5557 u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7030 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R (R Z3311 u120 120) u126 126)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4684,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1735,(R Z5705 u126 126),Z1735,Z1735⟩,⟨(R u49 Z2578 49),(R (R Z7572 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3574⟩,⟨⟨(R u92 Z1035 92),Z5138,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1943,Z6030,Z1943,Z1943⟩,(R u56 (R u39 Z2793 39) 56),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1118 u24 24),Z5182,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z6292 u64 64),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z256,Z4334,Z256,Z256⟩,⟨Z1386,Z5464,Z1386,Z1386⟩,⟨Z2248,(R Z6712 u64 64),Z2248,Z2248⟩,Z3080⟩,⟨⟨Z512,Z4530,Z512,Z512⟩,⟨(R u93 Z1527 93),Z5603,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,(R (R Z7230 u24 24) u88 88),Z2473,Z2473⟩,Z3352⟩,⟨⟨Z921,Z5073,Z921,Z921⟩,⟨Z1822,(R Z5750 u126 126),Z1822,Z1822⟩,⟨(R u56 Z2646 56),(R (R Z7674 u24 24) u88 88),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4126,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1170 u24 24),(R Z5350 u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6464 u24 24) u88 88),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R Z2970 u42 42)⟩,⟨⟨(R u72 Z289 72),Z4399,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u92 Z1441 92),Z5509,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2285,(R Z6841 u98 98),Z2285,Z2285⟩,Z3099⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4553,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1580 93),Z5642,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),(R (R Z7340 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3458⟩,⟨⟨Z955,Z5099,Z955,Z955⟩,⟨Z1838,Z5806,Z1838,Z1838⟩,⟨Z2705,(R (R Z7747 u64 64) u98 98),Z2705,Z2705⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4166,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),(R Z5388 u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2185 106),(R Z6536 u98 98),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3023⟩,⟨⟨(R u72 Z383 72),Z4450,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1470 29),Z5536,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),(R (R Z6920 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3242⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4602,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5671,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u49 Z2528 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3527⟩,⟨⟨Z999,Z5122,Z999,Z999⟩,⟨(R Z1870 u98 98),(R Z5872 u126 126),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2751,Z7798,Z2751,Z2751⟩,Z3756⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4254,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u92 Z1345 92),Z5438,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2217,Z6594,Z2217,Z2217⟩,Z3045⟩,⟨⟨Z459,Z4492,Z459,Z459⟩,⟨(R u93 Z1493 93),(R Z5575 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z7083 u24 24) u88 88),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,(R (R Z3316 u120 120) u126 126)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4691,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u39 Z1770 39),Z5712,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2589 49),(R (R (R Z7644 u24 24) u88 88) u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3589⟩,⟨⟨(R u29 Z1050 29),Z5145,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1966,Z6050,Z1966,Z1966⟩,(R u56 (R u39 Z2797 39) 56),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3842,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z5152,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1975 u98 98),Z6114,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R Z2835 u120 120)⟩,⟨⟨Z183,Z4278,Z183,Z183⟩,⟨Z1350,Z5445,Z1350,Z1350⟩,⟨Z2229,Z6606,Z2229,Z2229⟩,Z3050⟩,⟨⟨(R u12 Z471 12),(R Z4506 u126 126),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1500,(R Z5584 u126 126),Z1500,Z1500⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z7136 u64 64) u98 98),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3323⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4702 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1800,Z5720,Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3614⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨Z1140,Z5191,Z1140,Z1140⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z6402 u24 24) u88 88),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u49 Z2907 49)⟩,⟨⟨(R Z273 u8 8),Z4350,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u92 Z1393 92),Z5476,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u12 Z2261 12),(R (R Z6806 u24 24) u88 88),(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R u92 Z3087 92)⟩,⟨⟨(R u12 Z521 12),Z4535,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1553,Z5612,Z1553,Z1553⟩,⟨(R u80 Z2479 80),(R Z7271 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3375⟩,⟨⟨Z929,Z5082,Z929,Z929⟩,⟨Z1827,(R Z5777 u126 126),Z1827,Z1827⟩,⟨Z2668,(R (R (R Z7684 u24 24) u64 64) u88 88),Z2668,Z2668⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4139,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1187,Z5364,Z1187,Z1187⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6474 u24 24) u88 88),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u106 Z2988 106)⟩,⟨⟨Z300,(R Z4415 u126 126),Z300,Z300⟩,⟨(R u92 Z1450 92),Z5518,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6850,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u12 Z580 12),Z4571,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1594 93),(R Z5652 u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),(R Z7369 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩,⟨⟨Z970,Z5104,Z970,Z970⟩,⟨Z1852,Z5815,Z1852,Z1852⟩,⟨Z2731,(R (R Z7758 u64 64) u98 98),Z2731,Z2731⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4171,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,Z5411,Z1307,Z1307⟩,⟨Z2191,(R Z6554 u98 98),Z2191,Z2191⟩,Z3031⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4462 u126 126),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1477 29),Z5545,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R Z6994 u98 98),Z2329,Z2329⟩,Z3260⟩,⟨⟨(R u80 Z712 80),(R Z4614 u126 126),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5679,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3540⟩,⟨⟨Z1019,Z5128,Z1019,Z1019⟩,⟨(R u109 Z1917 109),Z5994,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7814 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3855,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),Z5160,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1987 39),(R (R Z6188 u24 24) u88 88),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R Z2839 u103 103)⟩,⟨⟨(R u1 Z200 1),Z4295,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1360,Z5454,Z1360,Z1360⟩,⟨Z2237,(R Z6628 u64 64),Z2237,Z2237⟩,Z3060⟩,⟨⟨(R u106 Z492 106),Z4513,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1504 29),Z5589,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7152,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3331⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4708,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1814 u103 103),Z5738,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1145 u88 88),Z5318,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2042 56),Z6434,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2946⟩,⟨⟨Z281,(R Z4362 u126 126),Z281,Z281⟩,⟨Z1400,Z5496,Z1400,Z1400⟩,⟨(R u106 Z2270 106),(R (R Z6821 u24 24) u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3092⟩,⟨⟨(R u15 Z531 15),(R Z4545 u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1557 29),Z5619,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z7333 u24 24) u88 88) u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3434⟩,⟨⟨Z933,Z5089,Z933,Z933⟩,⟨Z1831,Z5782,Z1831,Z1831⟩,⟨(R Z2675 u120 120),(R Z7734 u98 98),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4146,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1197 u88 88),Z5373,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z6482 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3004⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4428,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u92 (R Z1460 u76 76) 92),Z5523,(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨(R u109 Z2316 109),Z6857,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4582 u126 126),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5658,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),Z7377,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3496⟩,⟨⟨Z984,Z5112,Z984,Z984⟩,⟨Z1863,Z5856,Z1863,Z1863⟩,⟨Z2742,Z7771,Z2742,Z2742⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4180,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1328 u28 28),Z5426,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2203,(R (R Z6568 u64 64) u98 98),Z2203,Z2203⟩,Z3035⟩,⟨⟨(R u1 Z421 1),Z4468,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1486 93),Z5550,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),Z7010,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3297⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4620,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5699,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3564⟩,⟨⟨(R u92 Z1029 92),Z5135,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1936,Z6004,Z1936,Z1936⟩,(R (R Z2786 u120 120) u126 126),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z5178,Z1114,Z1114⟩,⟨(R (R u39 Z1998 39) u47 47),Z6258,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u56 Z2852 56)⟩,⟨⟨Z244,Z4326,Z244,Z244⟩,⟨(R Z1383 u28 28),Z5461,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2241,Z6656,Z2241,Z2241⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u106 Z504 106),Z4518,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1508 29),Z5598,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2470 80),Z7181,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3339⟩,⟨⟨Z907,(R Z4730 u126 126),Z907,Z907⟩,⟨Z1819,Z5744,Z1819,Z1819⟩,⟨Z2628,(R (R Z7668 u24 24) u88 88),Z2628,Z2628⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1160,Z5330,Z1160,Z1160⟩,⟨(R u72 Z2069 72),(R (R Z6458 u24 24) u88 88),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z2959⟩,⟨⟨(R u72 Z286 72),Z4369,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1406,(R Z5501 u126 126),Z1406,Z1406⟩,⟨(R u106 Z2279 106),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u92 Z3096 92)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4550,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5638,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2507 113),(R (R Z7337 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3454⟩,⟨⟨Z943,Z5093,Z943,Z943⟩,⟨Z1835,Z5802,Z1835,Z1835⟩,⟨(R Z2679 u120 120),(R Z7742 u98 98),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4152,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),(R Z5380 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2175 106),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3009⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4446,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u92 (R Z1465 u76 76) 92),(R Z5530 u126 126),(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,⟨(R u109 Z2320 109),(R Z6868 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z671,Z4598,Z671,Z671⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5666,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),(R Z7382 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3506⟩,⟨⟨Z989,Z5116,Z989,Z989⟩,⟨(R Z1867 u98 98),(R Z5866 u126 126),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u56 Z2748 56),(R Z7781 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3738⟩⟩,⟨⟨⟨Z141,Z4186,Z141,Z141⟩,⟨(R u92 Z1336 92),Z5433,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2211 u47 47),Z6576,(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3042⟩,⟨⟨(R u65 Z446 65),Z4474,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1490 93),Z5558,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),(R (R Z7056 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3312 u120 120) u126 126)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4686 u126 126),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1736 u42 42),(R Z5707 u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2579 49),(R (R Z7573 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3575⟩,⟨⟨(R Z1038 u88 88),Z5139,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1945,Z6034,Z1945,Z1945⟩,(R u56 Z2794 56),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1121 u24 24),Z5184,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R u39 Z2003 39) u47 47),Z6350,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z267,Z4336,Z267,Z267⟩,⟨(R u92 Z1388 92),Z5467,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u12 Z2249 12),Z6723,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u92 Z3082 92)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4531,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1528 93),Z5605,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2474 80),(R (R Z7232 u24 24) u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3357⟩,⟨⟨Z922,Z5076,Z922,Z922⟩,⟨Z1823,Z5751,Z1823,Z1823⟩,⟨(R u56 Z2647 56),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1171 u24 24),Z5353,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2083,(R (R Z6466 u24 24) u88 88),Z2083,Z2083⟩,(R Z2971 u42 42)⟩,⟨⟨Z290,Z4400,Z290,Z290⟩,⟨(R u92 Z1443 92),Z5510,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R Z2293 u76 76),(R Z6842 u98 98),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3105⟩,⟨⟨(R Z564 u79 79),Z4556,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1581 93),Z5644,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩,⟨⟨Z959,(R Z5100 u126 126),Z959,Z959⟩,⟨Z1839,Z5808,Z1839,Z1839⟩,⟨(R u113 Z2708 113),(R Z7748 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4167,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),Z5403,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z6538 u98 98),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,Z3025⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4451,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1472 29),Z5537,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),(R (R Z6947 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3243⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4603,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u92 Z1645 92),Z5674,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u49 Z2529 49),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3528⟩,⟨⟨Z1005,Z5124,Z1005,Z1005⟩,⟨Z1871,(R (R Z5982 u24 24) u88 88),Z1871,Z1871⟩,⟨Z2754,(R Z7802 u64 64),Z2754,Z2754⟩,Z3758⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4265,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u92 Z1346 92),Z5440,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2220,(R Z6598 u64 64),Z2220,Z2220⟩,Z3046⟩,⟨⟨(R u12 Z460 12),Z4494,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1494 93),Z5576,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3317⟩,⟨⟨Z830,Z4692,Z830,Z830⟩,⟨(R u39 Z1782 39),Z5714,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2590 49),(R (R (R Z7645 u24 24) u88 88) u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3591⟩,⟨⟨(R u29 Z1051 29),(R Z5146 u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1971 u98 98),(R (R Z6054 u24 24) u88 88),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u39 Z2807 39),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3843,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),(R Z5155 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1976 u98 98),(R (R Z6122 u24 24) u88 88),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u72 Z186 72),Z4280,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1352,Z5448,Z1352,Z1352⟩,⟨Z2232,Z6614,Z2232,Z2232⟩,Z3052⟩,⟨⟨(R u12 Z473 12),(R Z4507 u126 126),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1501 29),Z5585,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z7138,Z2435,Z2435⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4703 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1801,Z5722,Z1801,Z1801⟩,⟨(R u113 Z2605 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1142 u88 88),(R Z5192 u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z2035 39),(R (R Z6404 u24 24) u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z275 72),Z4351,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u92 Z1394 92),(R Z5479 u126 126),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u12 Z2262 12),(R Z6808 u98 98),(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R u92 Z3088 92)⟩,⟨⟨(R u12 Z522 12),Z4536,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1554 29),Z5614,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2480 80),(R Z7282 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3378⟩,⟨⟨Z930,Z5083,Z930,Z930⟩,⟨Z1828,Z5778,Z1828,Z1828⟩,⟨Z2669,(R (R (R Z7686 u24 24) u64 64) u88 88),Z2669,Z2669⟩,Z3651⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4142,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1193,Z5368,Z1193,Z1193⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6476 u24 24) u88 88),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u15 Z314 15),(R Z4416 u126 126),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u92 Z1452 92),(R Z5519 u126 126),(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u109 Z2313 109),Z6851,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4572,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R Z1604 u79 79),Z5653,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2516 113),Z7370,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3467⟩,⟨⟨Z979,Z5106,Z979,Z979⟩,⟨Z1853,(R Z5816 u126 126),Z1853,Z1853⟩,⟨Z2734,(R (R Z7762 u64 64) u98 98),Z2734,Z2734⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4172,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1316,(R Z5417 u126 126),Z1316,Z1316⟩,⟨Z2197,(R Z6560 u98 98),Z2197,Z2197⟩,Z3032⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4463 u126 126),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5546,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2331 45),(R (R Z7000 u64 64) u98 98),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3261⟩,⟨⟨Z722,(R Z4615 u126 126),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5693,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3542⟩,⟨⟨(R u92 Z1023 92),Z5129,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R Z1920 u103 103),Z5996,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2783 u120 120),Z7819,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3856,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z5162,Z1095,Z1095⟩,⟨(R u39 Z1990 39),Z6238,(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u56 Z2841 56)⟩,⟨⟨(R u1 Z201 1),Z4296,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1374,Z5455,Z1374,Z1374⟩,⟨Z2238,Z6638,Z2238,Z2238⟩,Z3066⟩,⟨⟨(R u106 Z495 106),Z4514,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1505 29),Z5592,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7154,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3333⟩,⟨⟨Z883,(R Z4722 u126 126),Z883,Z883⟩,⟨Z1815,Z5740,Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R (R Z7662 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1146,Z5322,Z1146,Z1146⟩,⟨(R u56 Z2044 56),Z6442,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2947⟩,⟨⟨Z283,(R Z4363 u126 126),Z283,Z283⟩,⟨Z1401,(R Z5497 u126 126),Z1401,Z1401⟩,⟨(R u106 Z2271 106),(R (R Z6822 u24 24) u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u92 Z3093 92)⟩,⟨⟨Z554,(R Z4546 u126 126),Z554,Z554⟩,⟨(R u29 Z1564 29),Z5620,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2498 49),(R (R Z7334 u24 24) u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3439⟩,⟨⟨Z936,Z5090,Z936,Z936⟩,⟨Z1832,(R Z5786 u126 126),Z1832,Z1832⟩,⟨(R Z2676 u120 120),(R Z7735 u98 98),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4147,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),Z5376,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2165 106),(R (R Z6484 u24 24) u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3005⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4432,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u92 (R Z1462 u76 76) 92),Z5526,(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,⟨(R u109 Z2317 109),(R Z6862 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4583 u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5660,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2521 113),Z7378,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3498⟩,⟨⟨Z985,(R Z5113 u126 126),Z985,Z985⟩,⟨Z1864,(R Z5860 u126 126),Z1864,Z1864⟩,⟨Z2743,(R Z7775 u64 64),Z2743,Z2743⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4182 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1329 u28 28),(R Z5429 u126 126),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2205,Z6570,Z2205,Z2205⟩,Z3037⟩,⟨⟨(R u65 Z434 65),Z4470,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1487 93),Z5554,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),(R Z7015 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3300⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4675,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5700 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3566⟩,⟨⟨(R u92 Z1030 92),(R Z5136 u126 126),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1937,Z6006,Z1937,Z1937⟩,Z2787,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1116 u24 24),Z5180,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6270,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z247,Z4329,Z247,Z247⟩,⟨(R Z1384 u28 28),(R Z5462 u126 126),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2242,Z6666,Z2242,Z2242⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u106 Z505 106),Z4519,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1509 29),Z5599,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2471 80),(R (R Z7203 u24 24) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3341⟩,⟨⟨Z908,(R Z4731 u126 126),Z908,Z908⟩,⟨Z1820,(R Z5745 u126 126),Z1820,Z1820⟩,⟨(R u56 Z2639 56),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u56 Z2639 56),(R u56 Z2639 56)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3934,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1167,Z5335,Z1167,Z1167⟩,⟨(R u72 Z2071 72),(R (R Z6460 u24 24) u88 88),(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z2961⟩,⟨⟨(R u72 Z287 72),Z4381,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1412,Z5502,Z1412,Z1412⟩,⟨(R u106 Z2280 106),(R Z6839 u98 98),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u92 Z3097 92)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4551,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1568 29),Z5640,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),(R (R Z7338 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3455⟩,⟨⟨Z944,Z5096,Z944,Z944⟩,⟨Z1836,Z5804,Z1836,Z1836⟩,⟨(R Z2680 u120 120),(R Z7744 u98 98),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4155,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),Z5384,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 (R Z2183 u98 98) 106),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,Z3018⟩,⟨⟨(R u72 Z380 72),Z4447,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1468 29),Z5532,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),(R Z6873 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4599,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5667,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u49 Z2526 49),(R Z7387 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3515⟩,⟨⟨Z992,Z5118,Z992,Z992⟩,⟨(R Z1868 u98 98),Z5867,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u56 Z2749 56),(R Z7786 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4187,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1341,Z5434,Z1341,Z1341⟩,⟨(R Z2212 u47 47),Z6578,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3043⟩,⟨⟨(R u65 Z447 65),Z4490,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1491 93),Z5572,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z7059,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3313 u126 126)⟩,⟨⟨(R u80 Z819 80),(R Z4687 u126 126),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1737 u42 42),Z5708,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2586 49),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3577⟩,⟨⟨Z1042,Z5142,Z1042,Z1042⟩,⟨Z1948,Z6038,Z1948,Z1948⟩,(R u56 (R u39 Z2795 39) 56),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,(R Z5185 u126 126),Z1127,Z1127⟩,⟨Z2030,(R (R Z6354 u24 24) u88 88),Z2030,Z2030⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨(R Z268 u8 8),Z4346,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u92 Z1390 92),(R Z5471 u126 126),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u12 Z2251 12),(R (R Z6736 u24 24) u88 88),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3083⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4532,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1531 93),(R Z5606 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2476 80),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3359⟩,⟨⟨Z923,Z5077,Z923,Z923⟩,⟨Z1824,(R Z5752 u126 126),Z1824,Z1824⟩,⟨Z2652,(R (R Z7678 u24 24) u88 88),Z2652,Z2652⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4132,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1172 u24 24),Z5358,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z2095 45),(R (R Z6468 u24 24) u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u106 Z2975 106)⟩,⟨⟨Z292,Z4403,Z292,Z292⟩,⟨(R u92 Z1444 92),Z5512,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2298 45),(R (R Z6847 u64 64) u98 98),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u12 Z567 12),Z4567,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1583 93),(R Z5645 u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩,⟨⟨Z960,Z5101,Z960,Z960⟩,⟨Z1843,(R Z5809 u126 126),Z1843,Z1843⟩,⟨(R u113 Z2713 113),(R Z7749 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4168,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),(R Z5406 u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6540 u98 98),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,Z3026⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4452,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1473 29),Z5539,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),(R (R Z6975 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3245⟩,⟨⟨(R u80 Z708 80),Z4604,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5675,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u49 Z2530 49),(R (R Z7503 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3531⟩,⟨⟨(R Z1013 u28 28),(R Z5125 u126 126),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5984 u24 24) u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2770,(R Z7807 u64 64),Z2770,Z2770⟩,Z3759⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4270,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u92 Z1347 92),(R Z5441 u126 126),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2223,(R Z6600 u64 64),Z2223,Z2223⟩,Z3047⟩,⟨⟨(R u12 Z462 12),Z4495,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1496 93),Z5578,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),(R Z7129 u98 98),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4698,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u39 Z1783 39),(R Z5715 u126 126),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2591 49),(R (R (R Z7646 u24 24) u88 88) u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3594⟩,⟨⟨(R u29 Z1056 29),Z5147,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1972 u98 98),(R Z6062 u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2828,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28112 ok28112)
