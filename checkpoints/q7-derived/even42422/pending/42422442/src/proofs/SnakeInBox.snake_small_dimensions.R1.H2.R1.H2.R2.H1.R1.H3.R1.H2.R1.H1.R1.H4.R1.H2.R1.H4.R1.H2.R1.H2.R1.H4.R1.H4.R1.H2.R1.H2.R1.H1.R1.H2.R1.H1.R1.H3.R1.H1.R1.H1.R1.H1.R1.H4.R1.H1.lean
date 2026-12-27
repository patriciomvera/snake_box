import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s28266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597504) (lf 57349) (lf 57349)) (node (lf 15772000427) (lf 8855256905078282829868) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 7969732104954111623176) (lf 13758980235) (lf 13758980235)) (node (lf 1080995317913796782) (lf 8560262118987189125158) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13490004103) (lf 95667175669776) (lf 13490004103) (lf 13490004103)) (node (lf 62126769446929) (lf 900819986804178998) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038939215151126) (lf 9529720846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815065) (lf 9003056044246666379320) (lf 7986815065) (lf 7986815065))) (node (node (lf 10035244958226898321416) (lf 11543363628) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4362543159) (lf 1107970730014720014) (lf 4362543159) (lf 4362543159)) (node (lf 6376054815) (lf 7969876227838769135638) (lf 6376054815) (lf 6376054815)) (lf 3440927)) (node (node (lf 86441664369572614550798350) (lf 131955623329876) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11806208975238779502624) (lf 17181138992) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16040911015) (lf 6789149506826970382372) (lf 16040911015) (lf 16040911015)) (lf 3440993))) (node (node (node (lf 1335435) (lf 15033172035) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 7379508373079091216430) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 140746615554056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507124990184) (lf 1098979471933243440) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9887797121270329483268) (lf 9297870661063897497616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 64324987297813) (lf 1080980466318344256) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272277) (lf 7969885230639977381902) (lf 15101272277) (lf 15101272277)) (node (lf 1711436585663037532) (lf 118760544075846) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12013707411) (lf 138550143057966) (lf 12013707411) (lf 12013707411)) (node (lf 417835) (lf 108862053597216) (lf 417835) (lf 417835)) (node (lf 140752589668572) (lf 1044925280483049504) (lf 140752589668572) (lf 140752589668572)) (lf 3391797)) (node (node (lf 1351843) (lf 6715398556030482104350) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 972885282054144068) (lf 117111747322053) (lf 117111747322053)) (node (lf 131957033566408) (lf 140748494602276) (lf 131957033566408) (lf 131957033566408)) (lf 3375473))) (node (node (node (lf 10000375941) (lf 783720904101576748) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169894) (lf 1008901980485697582) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 7305550241306580729868) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 14496235568) (lf 8389566549) (lf 8389566549))) (node (node (lf 43431850270727) (lf 819734301314039824) (lf 43431850270727) (lf 43431850270727)) (node (lf 9002857884217955877012) (lf 698134917183275016) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 140747420860436) (lf 2056413) (lf 2056413)) (node (lf 210014640521278) (lf 1153056757825585222) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10256777031044682629126) (lf 12214517814) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056347) (lf 90170355744804) (lf 2056347) (lf 2056347)) (node (lf 1925283) (lf 891813885987192864) (lf 1925283) (lf 1925283)) (lf 3178821)) (node (node (lf 88859811120685952352403462) (lf 9297978755151535980574) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 16846225512) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 110016824881924623630434348) (lf 130852890460196) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3506557))) (node (node (node (lf 9597689991) (lf 116559171977280) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688749) (lf 900818886755680308) (lf 62125695688749) (lf 62125695688749)) (node (lf 134705007206549) (lf 9395634188) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023543) (lf 140753461166128) (lf 2023543) (lf 2023543))) (node (node (lf 711647915559436422) (lf 100066161770526) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015777091751) (lf 10403020812) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820749) (lf 7305649325995941199894) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 135256305746036) (lf 3383707) (lf 3383707))) (node (node (lf 14563844233) (lf 123158724870216) (lf 14563844233) (lf 14563844233)) (node (lf 4362592287) (lf 16845684774) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 140750776483872) (lf 15906676901) (lf 15906676901)) (lf 3457359)) (node (node (lf 7046897703) (lf 9298113863140357341214) (lf 7046897703) (lf 7046897703)) (node (lf 128107668906183) (lf 76974940848136) (lf 128107668906183) (lf 128107668906183)) (node (lf 9298240007368016167116) (lf 1044926379994775590) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 1080953530431176720)))) (node (node (node (node (lf 286739) (lf 13691543628) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 1008900880973955116) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153092) (lf 747672308155727880) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1974385) (lf 8707908129171172032550) (lf 1974385) (lf 1974385))) (node (node (lf 13490069641) (lf 109960827043856) (lf 13490069641) (lf 13490069641)) (node (lf 92487031301390908245950482) (lf 8855446061760190873654) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777753) (lf 738668407435853838) (lf 1777753) (lf 1777753)) (node (lf 7852597305) (lf 108864805060676) (lf 7852597305) (lf 7852597305))) (node (node (lf 79724190736521) (lf 131952938975276) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543157) (lf 747682760361295894) (lf 4362543157) (lf 4362543157)) (node (lf 15101321375) (lf 9002902903167637831702) (lf 15101321375) (lf 15101321375)) (lf 3326245)) (node (node (lf 999886538786652302) (lf 16912449622) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 12349300792) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 8560036937906308562980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539297))) (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (node (lf 1062952877763674276) (lf 819750795464851502) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879339946054) (lf 107761266884616) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1990771) (lf 13153894448) (lf 1990771) (lf 1990771))) (node (node (lf 95117487743109) (lf 7822194185559232315408) (lf 95117487743109) (lf 95117487743109)) (node (lf 103916265447589) (lf 9298113886230101524552) (lf 103916265447589) (lf 103916265447589)) (node (lf 778333) (lf 135249460641806) (lf 778333) (lf 778333)) (node (lf 141304224719085) (lf 134153707094086) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1243039678052057092) (lf 112162266251316) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1548459) (lf 118757658394656) (lf 1548459) (lf 1548459)) (node (lf 843811) (lf 1044926379994693664) (lf 843811) (lf 843811)) (lf 3506487)) (node (node (lf 1351717) (lf 7822203200455068467230) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1130538759554515012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906726091) (lf 9076626836764408348708) (lf 15906726091) (lf 15906726091)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 94568939438124) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943849737030778894) (lf 9298167915131978907694) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972369477) (lf 7969669056758351577100) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 16375513136) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43432789794827) (lf 79170072215568) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339772698647) (lf 747682759421771784) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 127553281785876) (lf 2056415) (lf 2056415)) (node (lf 17249042672) (lf 134154915053656) (lf 17249042672) (lf 17249042672))) (node (node (lf 12282159251) (lf 13422362688) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 11007123492) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 140749836845088) (lf 1876069) (lf 1876069)) (lf 3162439)) (node (node (lf 819750800901554310) (lf 86867190480926) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 16846274670) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057873069) (lf 8560262117887677497380) (lf 132507057873069) (lf 132507057873069)) (lf 3408255))) (node (node (node (lf 10134610055) (lf 131952334995520) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622097) (lf 1080962874132250676) (lf 35737416622097) (lf 35737416622097)) (node (lf 9003002018649834406036) (lf 1107962482066325516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974903) (lf 7969885253729721565240) (lf 974903) (lf 974903))) (node (node (lf 783713206178758790) (lf 10603839518) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669463) (lf 85221680873486) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305037) (lf 9076536757075279380502) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 9076843038133824847960) (lf 3195149) (lf 3195149))) (node (node (lf 118757323341960) (lf 116561923440716) (lf 118757323341960) (lf 118757323341960)) (node (lf 516151) (lf 1062940781927301158) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 15972810784) (lf 7047274567) (lf 7047274567)) (lf 3375445)) (node (node (lf 7046832165) (lf 9298167906335885885470) (lf 7046832165) (lf 7046832165)) (node (lf 119310502109321) (lf 738665108095631368) (lf 119310502109321) (lf 119310502109321)) (node (lf 9298240007367613317292) (lf 140748628820006) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 13087522846)))) (node (node (node (node (lf 1204357) (lf 1597518) (lf 1204357) (lf 1204357)) (node (lf 59926403964965) (lf 8855355984270085161004) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 8560036922513145774088) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722695729) (lf 1153049059096592422) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476770955) (lf 9664380944) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 112155958018112) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 9529851918) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693418338862825528) (lf 129755526299716) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 9731948684) (lf 11677466670) (lf 9731948684) (lf 9731948684)) (node (lf 12416630964) (lf 1071941933532561430) (lf 12416630964) (lf 12416630964)) (node (lf 12986944728738600517664) (lf 9076770944255903072278) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457321)) (node (node (lf 35736342749201) (lf 6420241643651337650206) (lf 35736342749201) (lf 35736342749201)) (node (lf 1630403) (lf 1071957876786708536) (lf 1630403) (lf 1630403)) (node (lf 860233) (lf 1153012775078117412) (lf 860233) (lf 860233)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 107212987432990) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763625100) (lf 95663283503150) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920488879339913230) (lf 129751499767816) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662547) (lf 140750642249776) (lf 16443662547) (lf 16443662547))) (node (node (lf 774698310208405636) (lf 7379481334988652527632) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025317) (lf 116554004594766) (lf 134702591025317) (lf 134702591025317)) (node (lf 778323) (lf 1153052356020912142) (lf 778323) (lf 778323)) (node (lf 139104664527037) (lf 9002983994349209714758) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 117110136283283) (lf 123157382692916) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564843) (lf 138004682096672) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 108856349163552) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 125906229502117) (lf 810734798640676894) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 972886381565771846) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 108862657576996) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539321))) (node (node (node (lf 1543577607) (lf 98966985769012) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260774) (lf 8264961099116549947444) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 140746883858444) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 1071975465952673840) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 81605370723237347941498886) (lf 1134986279256588304) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93696104730989123407855654) (lf 10402988040) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728667) (lf 828744798566613014) (lf 1728667) (lf 1728667)) (node (lf 141304157569248) (lf 134155988795496) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 100615985488007) (lf 704576) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107757) (lf 140748495478820) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 1044942872669356064) (lf 7852564549) (lf 7852564549)) (lf 3293511)) (node (node (lf 3288653861) (lf 918821191174160414) (lf 3288653861) (lf 3288653861)) (node (lf 57729259986953) (lf 16510050422) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057823949) (lf 8707908128071660404772) (lf 132507057823949) (lf 132507057823949)) (lf 3539327))) (node (node (node (lf 13355901063) (lf 13086933070) (lf 13355901063) (lf 13355901063)) (node (lf 3288702993) (lf 1135006070466068532) (lf 3288702993) (lf 3288702993)) (node (lf 65426915254343) (lf 8707754992490189996044) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577872102) (lf 130854232637496) (lf 16577872102) (lf 16577872102))) (node (node (lf 26939175854093) (lf 131951999451166) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651925142) (lf 828747553117241358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353229) (lf 10066722838) (lf 16980353229) (lf 16980353229)) (node (lf 3178773) (lf 9076870068527682142312) (lf 3178773) (lf 3178773))) (node (node (lf 118759605043336) (lf 138552156323916) (lf 118759605043336) (lf 118759605043336)) (node (lf 12819292335) (lf 101165472088112) (lf 12819292335) (lf 12819292335)) (node (lf 7986798631) (lf 1044953867785797664) (lf 7986798631) (lf 7986798631)) (lf 3424599)) (node (node (lf 3825606665) (lf 783720898934194220) (lf 3825606665) (lf 3825606665)) (node (lf 972888033719779464) (lf 9127067656) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856700463) (lf 9076626837863919976486) (lf 62129856700463) (lf 62129856700463)) (lf 13087653934)))) (node (node (node (node (lf 1204359) (lf 1335382) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 1080958476085805100) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464516) (lf 9127198728) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192107241) (lf 12348489776) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7453250302387237781643) (lf 6346391609265000529936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 123151745400896) (lf 1482805) (lf 1482805)) (node (lf 6510288981) (lf 1098956382188994574) (lf 6510288981) (lf 6510288981)) (node (lf 2072827) (lf 17181474884) (lf 2072827) (lf 2072827))) (node (node (lf 1543675923) (lf 116559910174766) (lf 1543675923) (lf 1543675923)) (node (lf 499739) (lf 137999849668640) (lf 499739) (lf 499739)) (node (lf 141302345490649) (lf 747687700647411744) (lf 141302345490649) (lf 141302345490649)) (lf 3522863)) (node (node (lf 1297071879269629968) (lf 7822194193255813709854) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 46734412161093) (lf 891820488761327684) (lf 46734412161093) (lf 46734412161093)) (node (lf 131957033582820) (lf 972867685371478052) (lf 131957033582820) (lf 131957033582820)) (lf 3309933))) (node (node (node (lf 9463472261) (lf 107212987613214) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060943) (lf 900815588757667886) (lf 61026184060943) (lf 61026184060943)) (node (lf 7718232147) (lf 17180983304) (lf 7718232147) (lf 7718232147)) (node (lf 9224480056519836713138) (lf 1062958370958917680) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918828891447050372) (lf 810727102059282448) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 1080980466318360660) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765570287955020955674) (lf 1098959680723746836) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445872513899808129212) (lf 1153049061244076102) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 954862087049461892) (lf 109963377180726) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466523) (lf 17181138976) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 129749620228128) (lf 1990887) (lf 1990887)) (lf 3473729)) (node (node (lf 1026919682161262724) (lf 819741997895434270) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 1107994370387132486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722466349) (lf 9076689887159191650340) (lf 62129722466349) (lf 62129722466349)) (lf 3391869))) (node (node (node (lf 4764852231) (lf 100066497577014) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 954862082686713908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530437) (lf 9002749775282748817420) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041812513980596) (lf 1071984262045827120) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 96216999387271) (lf 9298113855443775946768) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730988573316399126) (lf 698136016963354636) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810525) (lf 1098960780235374614) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 134156257230956) (lf 3416479) (lf 3416479))) (node (node (lf 12416376969) (lf 112163608428616) (lf 12416376969) (lf 12416376969)) (node (lf 138551150149804) (lf 1130504672680280102) (lf 138551150149804) (lf 138551150149804)) (node (lf 15638241477) (lf 972886377069330464) (lf 15638241477) (lf 15638241477)) (lf 3391821)) (node (node (lf 3825606695) (lf 1008893184392675358) (lf 3825606695) (lf 3825606695)) (node (lf 57730333745161) (lf 1044953871208480856) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057627309) (lf 1153049058962374692) (lf 132507057627309) (lf 132507057627309)) (lf 878288798419763216))) (node (node (node (lf 4899086345) (lf 1135023667417153620) (lf 4899086345) (lf 4899086345)) (node (lf 62125695672337) (lf 954863182198341686) (lf 62125695672337) (lf 62125695672337)) (node (lf 47834326425623) (lf 135249326424076) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577773750) (lf 8560262128882793775160) (lf 16577773750) (lf 16577773750))) (node (node (lf 18143082815497) (lf 100067101294636) (lf 18143082815497) (lf 18143082815497)) (node (lf 1515577) (lf 972862741193359374) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 1107967979624464406) (lf 794719) (lf 794719)) (lf 3211543)) (node (node (lf 1269899) (lf 16107044942) (lf 1269899) (lf 1269899)) (node (lf 35738221944865) (lf 2056240) (lf 35738221944865) (lf 35738221944865)) (node (lf 15638257863) (lf 140753058463776) (lf 15638257863) (lf 15638257863)) (lf 3490139)) (node (node (lf 10920940896786848202760) (lf 8264952087519248678956) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1663051) (lf 6125057697579801018376) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 7969885243834116915238) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 13087719478))))) (node (node (node (node (node (lf 90117) (lf 13423108168) (lf 90117) (lf 90117)) (node (lf 11745452171) (lf 94563235004460) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 8560027915313891016712) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131957436268718) (lf 8781623047872106397734) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9731907717) (lf 98965710602256) (lf 9731907717) (lf 9731907717)) (node (lf 91882494649641645491191824) (lf 8265060179407863906358) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511405016791359471638) (lf 1062927584633028622) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986815033) (lf 9076843020541638803512) (lf 7986815033) (lf 7986815033))) (node (node (lf 10035244966473436872716) (lf 116559775957036) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 4362543159) (lf 10403086356) (lf 4362543159) (lf 4362543159)) (node (lf 778319) (lf 108861718052886) (lf 778319) (lf 778319)) (lf 3473695)) (node (node (lf 86441664369572064459407374) (lf 138552693194836) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806208975238511067168) (lf 1130511270958104632) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16577781959) (lf 7305658340891777351716) (lf 16577781959) (lf 16577781959)) (lf 3473761))) (node (node (node (lf 1597579) (lf 15033983072) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 810743596210094126) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097415308) (lf 101164197019656) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140753663541484) (lf 1107986671322202160) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 95117487743115) (lf 6420241635954756255760) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593337380) (lf 1135023662652096576) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564368585) (lf 118756785979406) (lf 14564368585) (lf 14564368585)) (node (lf 1711436585663037500) (lf 127556637229126) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14161207443) (lf 100067638165556) (lf 14161207443) (lf 14161207443)) (node (lf 11584834534455200006170) (lf 138001997414432) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 140752589668568) (lf 1062939679260966944) (lf 140752589668568) (lf 140752589668568)) (lf 3424565)) (node (node (lf 1368227) (lf 783713200876404766) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 1130522266879852612) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449976939) (lf 101166076067876) (lf 7449976939) (lf 7449976939)) (lf 3457393))) (node (node (node (lf 11074117765) (lf 94568939257900) (lf 11074117765) (lf 11074117765)) (node (lf 91277957880799342247591950) (lf 1080959575597367342) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16309182611) (lf 78074720927756) (lf 16309182611) (lf 16309182611)) (node (lf 8389566517) (lf 15570108464) (lf 8389566517) (lf 8389566517))) (node (node (lf 25840603766799) (lf 7822239221555506102288) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424645268) (lf 85221278220296) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810587) (lf 101165002326036) (lf 1810587) (lf 1810587)) (node (lf 210014103650366) (lf 127557845188696) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10256777044238822162438) (lf 123157516910646) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227824150015983770) (lf 1130504672546062372) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990851) (lf 12348489760) (lf 1990851) (lf 1990851)) (lf 3195205)) (node (node (lf 100617059360903) (lf 900806791725056030) (lf 100617059360903) (lf 100617059360903)) (node (lf 126457193447558) (lf 15838961772) (lf 126457193447558) (lf 126457193447558)) (node (lf 110016824881924623227781164) (lf 134151425392676) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3539325))) (node (node (node (lf 10134560903) (lf 116561319460928) (lf 10134560903) (lf 10134560903)) (node (lf 4362477615) (lf 7822320306140008218676) (lf 4362477615) (lf 4362477615)) (node (lf 134704470204565) (lf 972854491231944716) (lf 134704470204565) (lf 134704470204565)) (node (lf 974963) (lf 140753998102576) (lf 974963) (lf 974963))) (node (node (lf 783705509597364358) (lf 10603724830) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802505339063) (lf 16845471756) (lf 135802505339063) (lf 135802505339063)) (node (lf 8389369941) (lf 90170020102166) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 17181868148) (lf 3178761) (lf 3178761))) (node (node (lf 14564139157) (lf 131954818023496) (lf 14564139157) (lf 14564139157)) (node (lf 532543) (lf 972868789379727398) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 14496235552) (lf 16443547845) (lf 16443547845)) (lf 3539279)) (node (node (lf 7046750217) (lf 1080950779504410654) (lf 7046750217) (lf 7046750217)) (node (lf 119310502125705) (lf 78074452492296) (lf 119310502125705) (lf 119310502125705)) (node (lf 8855504637150434525356) (lf 1071947978161651750) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1135014318145765392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13690830915) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 1080958476085624876) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249052438445024641036) (lf 6789149491433807593480) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129856946281) (lf 8781695105466144456742) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 900799099506311300) (lf 112159850332176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12282405043) (lf 109956934729792) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 90169483231246) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852466233) (lf 7969885260326791331908) (lf 7852466233) (lf 7852466233))) (node (node (lf 79724123619464) (lf 138550008840236) (lf 79724123619464) (lf 79724123619464)) (node (lf 466997) (lf 891797948437413910) (lf 466997) (lf 466997)) (node (lf 1843297) (lf 127553416003606) (lf 1843297) (lf 1843297)) (lf 3260711)) (node (node (lf 999903581552459926) (lf 131956428636256) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 16845832248) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 8781397866791225835556) (lf 1908841) (lf 1908841)) (lf 3162467))) (node (node (node (lf 1409359877) (lf 16912449603) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 918829986595995694) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322848423038629232654) (lf 108860778528776) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986913395) (lf 972885277557686320) (lf 7986913395) (lf 7986913395))) (node (node (lf 112709673787525) (lf 8855211853688846254096) (lf 112709673787525) (lf 112709673787525)) (node (lf 103916265447573) (lf 8855446071655795523656) (lf 103916265447573) (lf 103916265447573)) (node (lf 761939) (lf 8560262105793049591822) (lf 761939) (lf 761939)) (node (lf 141304224719069) (lf 135253218738246) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182981059645083369476) (lf 12080234548) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548443) (lf 127553751547936) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 140748628738080) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035)) (node (node (lf 3557138469) (lf 783713202352799774) (lf 3557138469) (lf 3557138469)) (node (lf 8412634141899923931268) (lf 13288128539) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726059) (lf 1153022670682914852) (lf 15906726059) (lf 15906726059)) (lf 3424633))) (node (node (node (lf 13221798021) (lf 1080958479508570156) (lf 13221798021) (lf 13221798021)) (node (lf 96218744414351) (lf 7379517383576880857140) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610181) (lf 9076473701182937939980) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576181) (lf 16509747248) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 43432789794823) (lf 954842291477413904) (lf 43432789794823) (lf 43432789794823)) (node (lf 65424767508503) (lf 85221278351368) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826971) (lf 134150351650836) (lf 1826971) (lf 1826971)) (node (lf 17249042656) (lf 135254426697816) (lf 17249042656) (lf 17249042656))) (node (node (lf 10671546503) (lf 13690830912) (lf 10671546503) (lf 10671546503)) (node (lf 8389140541) (lf 1044925283906158628) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 891820483057057824) (lf 7852630117) (lf 7852630117)) (lf 3211591)) (node (node (lf 1035927981531652258) (lf 1008893184392560670) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 16375832692) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639757) (lf 9002983975657512042532) (lf 139104127639757) (lf 139104127639757)) (lf 3441023))) (node (node (node (lf 11208351879) (lf 138549404860480) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446959) (lf 954862082821095476) (lf 62126769446959) (lf 62126769446959)) (node (lf 9002984002601856041108) (lf 107761535320076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986667575) (lf 9002902921859335503928) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 116558836432926) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 137998239006734) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 7969741119849947774998) (lf 16980386013) (lf 16980386013)) (node (lf 3244303) (lf 9076870059731589120088) (lf 3244303) (lf 3244303))) (node (node (lf 118759605059732) (lf 13690912844) (lf 118759605059732) (lf 118759605059732)) (node (lf 4228243487) (lf 1071947981182058534) (lf 4228243487) (lf 4228243487)) (node (lf 7986864231) (lf 16375513120) (lf 7986864231) (lf 7986864231)) (lf 3391829)) (node (node (lf 3825508361) (lf 783720897457799212) (lf 3825508361) (lf 3825508361)) (node (lf 128106595131529) (lf 747672307484590088) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 8560118003799113007142) (lf 1957999) (lf 1957999)) (lf 11544059948)))) (node (node (node (node (lf 1335429) (lf 14228414548) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 1008900880974069804) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 9002758780282980319240) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657386792662171696) (lf 1153052357631524902) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 13624254603) (lf 123154966773776) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 1008918473160097856) (lf 16308953267) (lf 16308953267)) (node (lf 6510288983) (lf 972855590743572494) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862694456) (lf 130855037943876) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 9731948680) (lf 109962840309806) (lf 9731948680) (lf 9731948680)) (node (lf 516157) (lf 1107970730551590934) (lf 516157) (lf 516157)) (node (lf 1585320401457348640) (lf 9076843001849941131286) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3457325)) (node (node (lf 53328528793617) (lf 774706001621647390) (lf 53328528793617) (lf 53328528793617)) (node (lf 1663171) (lf 1130537659237564472) (lf 1663171) (lf 1663171)) (node (lf 132506789404873) (lf 828752495148138532) (lf 132506789404873) (lf 132506789404873)) (lf 3342691))) (node (node (node (lf 4630618117) (lf 89620801503262) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 1008901980485582894) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 130851011411976) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662515) (lf 13288128560) (lf 16443662515) (lf 16443662515))) (node (node (lf 918813498284261508) (lf 783705505234534416) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025301) (lf 1135023662652096590) (lf 134702591025301) (lf 134702591025301)) (node (lf 778315) (lf 81367081943060) (lf 778315) (lf 778315)) (node (lf 9445872513900345131228) (lf 9076770970644182138950) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12147925125) (lf 131953475846196) (lf 12147925125) (lf 12147925125)) (node (lf 1564827) (lf 134150821412896) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 393248) (lf 1876163) (lf 1876163)) (lf 3375425)) (node (node (lf 810742502000967812) (lf 7822230222052832739358) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47834058006599) (lf 1130522267014070342) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 7969885242734605287460) (lf 1941613) (lf 1941613)) (lf 3187075))) (node (node (node (lf 2617319431) (lf 100066497396790) (lf 2617319431) (lf 2617319431)) (node (lf 1071952929991475342) (lf 8855256909476329340980) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632900) (lf 738667307924226060) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 1108004263508508720) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87420906365067) (lf 954842291477528592) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407855638) (lf 16845438984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 891795194289324054) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 135255500439656) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 15033172032) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058221) (lf 91269867372582) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 1098986069003108384) (lf 6778560549) (lf 6778560549)) (lf 3342663)) (node (node (lf 3825524773) (lf 8265060166213724373022) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745221) (lf 16846340214) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057823917) (lf 8781695104366632828964) (lf 132507057823917) (lf 132507057823917)) (lf 116561319460899))) (node (node (node (lf 13356032135) (lf 123156241842254) (lf 13356032135) (lf 13356032135)) (node (lf 7583703085) (lf 900819985864589366) (lf 7583703085) (lf 7583703085)) (node (lf 48934106488855) (lf 118756651761676) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928259766) (lf 134152767569976) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 18143082831881) (lf 138549069316126) (lf 18143082831881) (lf 18143082831881)) (node (lf 9076626847213796245654) (lf 891797947900542990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 972859988790083606) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 9076897090125446414440) (lf 3195157) (lf 3195157))) (node (node (lf 253979) (lf 14227767374) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 138001057775664) (lf 12819292319) (lf 12819292319)) (node (lf 6912794663) (lf 1071975465952673824) (lf 6912794663) (lf 6912794663)) (lf 3490135)) (node (node (lf 7046897713) (lf 8264925065921484406828) (lf 7046897713) (lf 7046897713)) (node (lf 1044945627757707400) (lf 1044909887320227848) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960527) (lf 1153022670817132582) (lf 7449960527) (lf 7449960527)) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 704579) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 8855446056262632734764) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 990904631520952460) (lf 972852292208689160) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141303419363565) (lf 972878680487821360) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1155085) (lf 6420178585559972954128) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 131948912164928) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385289) (lf 1107963581577953294) (lf 5973385289) (lf 5973385289)) (node (lf 2056435) (lf 9002983993249698086980) (lf 2056435) (lf 2056435))) (node (node (lf 3422740499) (lf 11677646894) (lf 3422740499) (lf 3422740499)) (node (lf 516147) (lf 10402267168) (lf 516147) (lf 516147)) (node (lf 141302345474265) (lf 90163174998048) (lf 141302345474265) (lf 141302345474265)) (lf 3309873)) (node (node (lf 303139) (lf 774706003098042398) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 1130512371275055172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461640) (lf 1044925280483147812) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342701))) (node (node (node (lf 10000343173) (lf 1008913529518686238) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810471) (lf 8265060175009817395246) (lf 61026049810471) (lf 61026049810471)) (node (lf 5839151123) (lf 9076842994153359736840) (lf 5839151123) (lf 5839151123)) (node (lf 2007157) (lf 1071965570347876400) (lf 2007157) (lf 2007157))) (node (node (lf 918828891648401540) (lf 810727102998806544) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857885867424759972) (lf 8855446078252865290324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827037) (lf 90169885884436) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 9076870049835984470086) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237015) (lf 112162400469046) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 17181925408) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 130849266073632) (lf 1892547) (lf 1892547)) (lf 3506497)) (node (node (lf 8412526040113556504708) (lf 7527091324072197799966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457260597442) (lf 140754334302278) (lf 126457260597442) (lf 126457260597442)) (node (lf 59930162339885) (lf 118758262374436) (lf 59930162339885) (lf 59930162339885)) (lf 3416479))) (node (node (node (lf 2617434119) (lf 112161125400640) (lf 2617434119) (lf 2617434119)) (node (lf 3288719405) (lf 98961818386484) (lf 3288719405) (lf 3288719405)) (node (lf 134704470319301) (lf 747674507178983436) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513849524) (lf 1108013059601662000) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 96217938927759) (lf 94568603549726) (lf 96217938927759) (lf 96217938927759)) (node (lf 101717107957927) (lf 85221546655756) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 1107967979624333334) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 135255768875116) (lf 3449251) (lf 3449251))) (node (node (lf 14563860617) (lf 13422411848) (lf 14563860617) (lf 14563860617)) (node (lf 1564735) (lf 882796796832153638) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 1044943972181000224) (lf 15638241445) (lf 15638241445)) (lf 3457357)) (node (node (lf 3288653833) (lf 1080950779504345118) (lf 3288653833) (lf 3288653833)) (node (lf 12101532535098123517960) (lf 1130538760896692312) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 139104127590605) (lf 828753594659766310) (lf 139104127590605) (lf 139104127590605)) (lf 774708755769425936))) (node (node (node (lf 9740205138888510980100) (lf 138551552344150) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362477585) (lf 100061330014262) (lf 4362477585) (lf 4362477585)) (node (lf 65426781003799) (lf 1153052355886694412) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913385) (lf 9002983986652628320312) (lf 7986913385) (lf 7986913385))) (node (node (lf 26939175837705) (lf 11543248940) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737953558581) (lf 1130531059349127182) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338079) (lf 140747555078166) (lf 6510338079) (lf 6510338079)) (lf 3277079)) (node (node (lf 1302559) (lf 16912449614) (lf 1302559) (lf 1302559)) (node (lf 35737953509409) (lf 127553751547952) (lf 35737953509409) (lf 35737953509409)) (node (lf 15638257831) (lf 140753461166112) (lf 15638257831) (lf 15638257831)) (lf 3318163)) (node (node (lf 3154485291) (lf 9297969755648862617644) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 738665108900970504) (lf 5302231115) (lf 5302231115)) (node (lf 132507192090799) (lf 118758396592166) (lf 132507192090799) (lf 132507192090799)) (lf 524323))))) (node (node (node (node (node (lf 155653) (lf 13422362691) (lf 155653) (lf 155653)) (node (lf 15772016811) (lf 954857684640202796) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 9002749773083725561864) (lf 1679437) (lf 1679437)) (node (lf 131957436235950) (lf 9076770953051996094502) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 110510650499205) (lf 100065222246416) (lf 110510650499205) (lf 110510650499205)) (node (lf 1466419) (lf 100061330128950) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 1071934784021987342) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986683961) (lf 9076897063737167347768) (lf 7986683961) (lf 7986683961))) (node (node (lf 10035244966473436872712) (lf 11543429164) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 466999) (lf 16845537300) (lf 466999) (lf 466999)) (node (lf 6375989279) (lf 7969885235038023893014) (lf 6375989279) (lf 6375989279)) (lf 3490079)) (node (node (lf 105014031999119) (lf 15033172054) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806208974138999439392) (lf 891813891691561016) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16577781927) (lf 91270471270436) (lf 16577781927) (lf 16577781927)) (lf 3490145))) (node (node (node (lf 1335443) (lf 16107462768) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 819750793988456494) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556295) (lf 8560117987306438590472) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753663541480) (lf 140749836845104) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 112709673787531) (lf 6715389541134645952528) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740197) (lf 123151745466432) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272265) (lf 127552879132686) (lf 15101272265) (lf 15101272265)) (node (lf 1711436585662906428) (lf 129755660517446) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 7748434236364146507923) (lf 12080119860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 1269792) (lf 1564861) (lf 1564861)) (node (lf 140752589652184) (lf 91262686642208) (lf 140752589652184) (lf 140752589652184)) (lf 3359031)) (node (node (lf 1400995) (lf 7527055295275178770462) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 1044942876092203076) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449960523) (lf 8560118002699601379364) (lf 7449960523) (lf 7449960523)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 918841537910636588) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169870) (lf 1080959575597432878) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1089987672217763986) (lf 8559928838321111941132) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 7852564533) (lf 15838576688) (lf 7852564533) (lf 7852564533))) (node (node (lf 43432789811215) (lf 9297978747454954586128) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 738675560167014408) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 107762072190996) (lf 1827027) (lf 1827027)) (node (lf 1720439936224313406) (lf 129756868477016) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10256777044239291965446) (lf 131953610063926) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548349) (lf 891802896575283236) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 972878680487821344) (lf 1990819) (lf 1990819)) (lf 3260741)) (node (node (lf 127005875364007) (lf 918821190502973470) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 16846258284) (lf 1646665) (lf 1646665)) (node (lf 139104396091627) (lf 135250937036836) (lf 139104396091627) (lf 139104396091627)) (lf 3359103))) (node (node (node (lf 11208302727) (lf 10939449408) (lf 11208302727) (lf 11208302727)) (node (lf 3288719377) (lf 8855337974269622157364) (lf 3288719377) (lf 3288719377)) (node (lf 9003002018649834406084) (lf 1044912086343614476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986896983) (lf 107764488110136) (lf 7986896983) (lf 7986896983))) (node (node (lf 783713206245908618) (lf 109961766567966) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101717107859607) (lf 1062934733606715404) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 7969732112650693017622) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 17181884534) (lf 3211529) (lf 3211529))) (node (node (lf 14564139145) (lf 138551887888456) (lf 14564139145) (lf 14564139145)) (node (lf 4228309039) (lf 1044926383417786406) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 15570108448) (lf 16443547813) (lf 16443547813)) (lf 3195219)) (node (node (lf 3825606693) (lf 1134993975838162974) (lf 3825606693) (lf 3825606693)) (node (lf 128106595147913) (lf 9002650693891923230728) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298240007368015970476) (lf 1098969576328527910) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 10940039198)))) (node (node (node (node (lf 1106053) (lf 1335374) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 8855337969871575646252) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124504285601153036) (lf 91268592222216) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856946225) (lf 9003056034351061729318) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1006739467) (lf 9664315408) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 112155421147200) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 7969741115451901263886) (lf 48934106603593) (lf 48934106603593)) (node (lf 7047159865) (lf 118760409858116) (lf 7047159865) (lf 7047159865))) (node (node (lf 79724123619464) (lf 98967723868206) (lf 79724123619464) (lf 79724123619464)) (node (lf 532537) (lf 972862741730230294) (lf 532537) (lf 532537)) (node (lf 53332555800609) (lf 135249997512726) (lf 53332555800609) (lf 53332555800609)) (lf 3326247)) (node (node (lf 999903581552459918) (lf 138553498501216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 1130522266074546232) (lf 680003) (lf 680003)) (node (lf 7584161865) (lf 9002758795676143108132) (lf 7584161865) (lf 7584161865)) (lf 3195235))) (node (node (node (lf 2483101701) (lf 16913031292) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674252) (lf 95662746632238) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322920480632667160590) (lf 118756383326216) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7986896979) (lf 1044942872669356080) (lf 7986896979) (lf 7986896979))) (node (node (lf 112711552868493) (lf 9297933711458680799248) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702859493557) (lf 8855446073854818779212) (lf 134702859493557) (lf 134702859493557)) (node (lf 761931) (lf 8781623034677966864398) (lf 761931) (lf 761931)) (node (lf 141304224719037) (lf 17181491270) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12147925139) (lf 116560312827956) (lf 12147925139) (lf 12147925139)) (node (lf 2056381) (lf 138004279394336) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 101158828245024) (lf 1892581) (lf 1892581)) (lf 3391803)) (node (node (lf 88255274414894044026257412) (lf 8855220868584682405918) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 13288824902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943819) (lf 107763145932836) (lf 16040943819) (lf 16040943819)) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 95668450885678) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403384938639) (lf 819754093462863924) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 76969035431948) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706483601589) (lf 2097200) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 43433863667727) (lf 1008885487811166224) (lf 43433863667727) (lf 43433863667727)) (node (lf 30239992635415) (lf 137997836484616) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728715) (lf 135249863294996) (lf 1728715) (lf 1728715)) (node (lf 141304157569248) (lf 129757942218856) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 12282224791) (lf 639040) (lf 12282224791) (lf 12282224791)) (node (lf 4094074925) (lf 1130531060825522212) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 13153894432) (lf 7315693637) (lf 7315693637)) (lf 3227975)) (node (node (lf 1035923583015338118) (lf 1080950779504230430) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 16846323828) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127639725) (lf 9076770951952484466724) (lf 139104127639725) (lf 139104127639725)) (lf 3473791))) (node (node (node (lf 13355835527) (lf 138551552344128) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688721) (lf 8855392017465150701620) (lf 62125695688721) (lf 62125695688721)) (node (lf 9003002017000365523092) (lf 108861046964236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798679) (lf 118759604551736) (lf 7986798679) (lf 7986798679))) (node (node (lf 9346855575561) (lf 10603905054) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 747682759824424974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804045) (lf 8560036930209727168534) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 9076897081329353392216) (lf 3457297) (lf 3457297))) (node (node (lf 972878684649324680) (lf 123158993305676) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 516143) (lf 1107976778201088038) (lf 516143) (lf 516143)) (node (lf 7449927751) (lf 16509747232) (lf 7449927751) (lf 7449927751)) (lf 3424597)) (node (node (lf 7046897701) (lf 7379481350381815316524) (lf 7046897701) (lf 7046897701)) (node (lf 128107668906121) (lf 74770012176392) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584211023) (lf 8781478932684030279718) (lf 7584211023) (lf 7584211023)) (lf 13087637548)))) (node (node (node (node (lf 1597573) (lf 14227767363) (lf 1597573) (lf 1597573)) (node (lf 59926672416805) (lf 1080958476085739564) (lf 59926672416805) (lf 59926672416805)) (node (lf 121509793800333) (lf 1153012773199069192) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792662138928) (lf 1153055656166457382) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 11476787339) (lf 131951059927056) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 116553870327872) (lf 16308920467) (lf 16308920467)) (node (lf 5973401673) (lf 1062927584633159694) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338057388088) (lf 134153572876356) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 9731932296) (lf 112161863598126) (lf 9731932296) (lf 9731932296)) (node (lf 499763) (lf 90170355646496) (lf 499763) (lf 499763)) (node (lf 1585320401457315872) (lf 1153049058022850582) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359023)) (node (node (lf 53330676293663) (lf 7379472335485979164702) (lf 53330676293663) (lf 53330676293663)) (node (lf 1728707) (lf 1130538758749208632) (lf 1728707) (lf 1728707)) (node (lf 132506789388489) (lf 891802890870849572) (lf 132506789388489) (lf 132506789388489)) (lf 3178861))) (node (node (node (lf 4630683653) (lf 86866653634590) (lf 4630683653) (lf 4630683653)) (node (lf 26941189316623) (lf 1080959575597252654) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 134149546344456) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 972886377069330480) (lf 16577880275) (lf 16577880275))) (node (node (lf 7527046280383705464964) (lf 783705505771405328) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702859460773) (lf 131948912230478) (lf 134702859460773) (lf 134702859460773)) (node (lf 778267) (lf 882786895388737556) (lf 778267) (lf 778267)) (node (lf 9445872513900345131196) (lf 8781695123058330501190) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14295408773) (lf 138550545711156) (lf 14295408773) (lf 14295408773)) (node (lf 2056383) (lf 138005084799008) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 118753161773088) (lf 1876131) (lf 1876131)) (lf 3408193)) (node (node (lf 1026919682631049378) (lf 8264952079822667284510) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98530627489893313900199942) (lf 1044943975603830854) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930637) (lf 8560181053094384680996) (lf 68727060930637) (lf 68727060930637)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 107214598045750) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260750) (lf 918833285130879028) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762089264516544363790356) (lf 7305649320498383061004) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134705544077493) (lf 140751984590896) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 96216999387275) (lf 1080943082922950672) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104703966975552176150) (lf 1130531058946473992) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1663131) (lf 10066591766) (lf 1663131) (lf 1663131)) (node (lf 3195139) (lf 17181769832) (lf 3195139) (lf 3195139))) (node (node (lf 10134659209) (lf 16107044928) (lf 10134659209) (lf 10134659209)) (node (lf 16980091061) (lf 137999849750566) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 140750642249760) (lf 15906709733) (lf 15906709733)) (lf 3457353)) (node (node (lf 2617548809) (lf 9298077834343338311710) (lf 2617548809) (lf 2617548809)) (node (lf 48933166948361) (lf 2097307) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104396091597) (lf 9003056033251550101540) (lf 139104396091597) (lf 139104396091597)) (lf 10939924496))) (node (node (node (lf 7305658333200028598407) (lf 116554004594755) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416605713) (lf 918834384642506806) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426915254295) (lf 127552744914956) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577872054) (lf 135252279214136) (lf 16577872054) (lf 16577872054))) (node (node (lf 26939175854089) (lf 95669054717996) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651826838) (lf 10403037198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338135) (lf 1044917583901753366) (lf 6510338135) (lf 6510338135)) (node (lf 3277077) (lf 1153056760107286632) (lf 3277077) (lf 3277077))) (node (node (lf 1302683) (lf 704590) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 108862053597232) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 1098997064119549984) (lf 16040927463) (lf 16040927463)) (lf 3359067)) (node (node (lf 7046832137) (lf 8855220876281263800364) (lf 7046832137) (lf 7046832137)) (node (lf 1044953874296258696) (lf 1098953083653980168) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449927759) (lf 107763280150566) (lf 7449927759) (lf 7449927759)) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 1597526) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 9298167914032467279916) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 1044909887320358920) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419363561) (lf 1044936275599491120) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 42334217707533) (lf 6715326490739862650896) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 116554004594752) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 140747018207246) (lf 6510288969) (lf 6510288969)) (node (lf 2056427) (lf 9076770969544670511172) (lf 2056427) (lf 2056427))) (node (node (lf 5570224147) (lf 123156980039726) (lf 5570224147) (lf 5570224147)) (node (lf 516139) (lf 101165472088096) (lf 516139) (lf 516139)) (node (lf 123709958095064) (lf 828752495148040224) (lf 123709958095064) (lf 123709958095064)) (lf 3195187)) (node (node (lf 319523) (lf 8264916051025648255006) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 13154607172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108541542600) (lf 1098968476816900132) (lf 128108541542600) (lf 128108541542600)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 1080950779504255006) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 954858784151945262) (lf 61026049777679) (lf 61026049777679)) (node (lf 102158438002440724053245970) (lf 1153055654153191432) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389566579) (lf 1107994367903711280) (lf 8389566579) (lf 8389566579))) (node (node (lf 1171471) (lf 7822230214356251344912) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1080987063388209238) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810643) (lf 828743699055116308) (lf 1810643) (lf 1810643)) (node (lf 210014640652382) (lf 1153052359779008582) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 47832447049751) (lf 12214452278) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 747687708499165220) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 134148203610144) (lf 1892515) (lf 1892515)) (lf 3522881)) (node (node (lf 1368103) (lf 819741999371829278) (lf 1368103) (lf 1368103)) (node (lf 109964519030918) (lf 16846094424) (lf 109964519030918) (lf 109964519030918)) (node (lf 68726792233005) (lf 127554355527716) (lf 68726792233005) (lf 68726792233005)) (lf 3441021))) (node (node (node (lf 4764917767) (lf 10939383872) (lf 4764917767) (lf 4764917767)) (node (lf 35737416622125) (lf 1008905279020466228) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771141) (lf 828739301008605196) (lf 134704738771141) (lf 134704738771141)) (node (lf 1103514964915290292) (lf 140753058463792) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 96217938911371) (lf 95668115193886) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107957911) (lf 738675560435449868) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321741) (lf 140747554947094) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 135255903092846) (lf 3482023) (lf 3482023))) (node (node (lf 14564139159) (lf 116561655005256) (lf 14564139159) (lf 14564139159)) (node (lf 4362592311) (lf 891803996086911014) (lf 4362592311) (lf 4362592311)) (node (lf 16443613413) (lf 1098987168514752544) (lf 16443613413) (lf 16443613413)) (lf 3490125)) (node (node (lf 7046832167) (lf 954849988193189918) (lf 7046832167) (lf 7046832167)) (node (lf 128106595147973) (lf 1108016360619688046) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590573) (lf 11140464678) (lf 139104127590573) (lf 139104127590573)) (lf 89619861864464))) (node (node (node (lf 9731907719) (lf 86871082516496) (lf 9731907719) (lf 9731907719)) (node (lf 7583834161) (lf 1008906378532094006) (lf 7583834161) (lf 7583834161)) (node (lf 65426780905495) (lf 82472901722126) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913369) (lf 9076770962947600744504) (lf 7986913369) (lf 7986913369))) (node (node (lf 26940249612301) (lf 109962706092076) (lf 26940249612301) (lf 26940249612301)) (node (lf 3825655861) (lf 1071941932995690510) (lf 3825655861) (lf 3825655861)) (node (lf 6376054863) (lf 101165136543766) (lf 6376054863) (lf 6376054863)) (lf 3326231)) (node (node (lf 18144022421519) (lf 14227783764) (lf 18144022421519) (lf 18144022421519)) (node (lf 11806208975238779568176) (lf 138004279394352) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577847527) (lf 140753863868448) (lf 16577847527) (lf 16577847527)) (lf 3375457)) (node (node (lf 11745468587) (lf 819749694476828716) (lf 11745468587) (lf 11745468587)) (node (lf 99740291179273090748661770) (lf 6789140484234552836104) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058031) (lf 127554489745446) (lf 132507192058031) (lf 132507192058031)) (lf 1335360))))) (node (node (node (node (node (lf 155659) (lf 13423370312) (lf 155659) (lf 155659)) (node (lf 8633859947400709554314) (lf 94563771875372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 1153011673687425032) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 1153040263003439142) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13490004101) (lf 9664200720) (lf 13490004101) (lf 13490004101)) (node (lf 3691421747) (lf 8265096208204882935862) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038389123694614) (lf 1098956382188863502) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852597337) (lf 1153056756886061112) (lf 7852597337) (lf 7852597337))) (node (node (lf 10035244966473436856328) (lf 123156845821996) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 4362543157) (lf 137998775877654) (lf 4362543157) (lf 4362543157)) (node (lf 778271) (lf 8560181045397803286550) (lf 778271) (lf 778271)) (lf 3211553)) (node (node (lf 855771350710796430) (lf 16107044950) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 1130512370469748792) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 7969741127546529169444) (lf 15503777959) (lf 15503777959)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 16107044931) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 819750794927980590) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197523471) (lf 1153022668803866632) (lf 61028197523471) (lf 61028197523471)) (node (lf 140753663525096) (lf 891820483057057840) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 112711552835723) (lf 774698305040252944) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025331) (lf 131948912230464) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159866671304) (lf 134149948997646) (lf 123159866671304) (lf 123159866671304)) (node (lf 1711436585126035516) (lf 130855172161606) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1220629) (lf 109963242962996) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 2056224) (lf 1548467) (lf 1548467)) (node (lf 876645) (lf 828753594659684384) (lf 876645) (lf 876645)) (lf 3424567)) (node (node (lf 1466531) (lf 783713201815928862) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 1130537660042870852) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040960235) (lf 9002839860469435924516) (lf 16040960235) (lf 16040960235)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 94568939372588) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122137102) (lf 8855446057362144362542) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 675616913140924428) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 15972810800) (lf 7852433461) (lf 7852433461))) (node (node (lf 43433863553039) (lf 918813493921579024) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772796951) (lf 1130493675550572552) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827019) (lf 108861583835156) (lf 1827019) (lf 1827019)) (node (lf 141304224686305) (lf 130856380121176) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10671546515) (lf 138550679928886) (lf 10671546515) (lf 10671546515)) (node (lf 4362575925) (lf 1130512369127571492) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 1044936275599491104) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293509)) (node (node (lf 127005338427527) (lf 86866653610014) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933166964805) (lf 15973179502) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507057873101) (lf 17181212708) (lf 132507057873101) (lf 132507057873101)) (lf 3383707))) (node (node (node (lf 13355786375) (lf 13086933056) (lf 13355786375) (lf 13355786375)) (node (lf 7583703087) (lf 9298059832039456702516) (lf 7583703087) (lf 7583703087)) (node (lf 8117540287063797563540) (lf 1098955282677366796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974935) (lf 108863999754296) (lf 974935) (lf 974935))) (node (node (lf 783713206245908614) (lf 112160789856286) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802102669479) (lf 698140415144149006) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 8560027923010472411158) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 9003056061838852423768) (lf 3326217) (lf 3326217))) (node (node (lf 101165137297544) (lf 13690847308) (lf 101165137297544) (lf 101165137297544)) (node (lf 4228309023) (lf 1130531060959739942) (lf 4228309023) (lf 4228309023)) (node (lf 15369543845) (lf 15838576672) (lf 15369543845) (lf 15369543845)) (lf 3293523)) (node (node (lf 3288637449) (lf 8855446048566051340318) (lf 3288637449) (lf 3288637449)) (node (lf 128107668906181) (lf 82472499068936) (lf 128107668906181) (lf 128107668906181)) (node (lf 9298226494919463764140) (lf 1107976775717486630) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 10603749406)))) (node (node (node (node (lf 1138821) (lf 639043) (lf 1138821) (lf 1138821)) (node (lf 59926672416811) (lf 8265060173910305767468) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939107644646129676) (lf 7969741112153366380552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856913457) (lf 9076843010646034153510) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9597722763) (lf 116557896908816) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 954875276826345536) (lf 16308936883) (lf 16308936883)) (node (lf 5973401685) (lf 1153012773601722382) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338862825560) (lf 127556503011396) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 79724123619464) (lf 100067235512366) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416639157) (lf 1130531059885998102) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457348696) (lf 8560262110191096102934) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375401)) (node (node (lf 8191210140077751713934) (lf 138554572243056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 1130531062167699512) (lf 1614019) (lf 1614019)) (node (lf 925801) (lf 9076545771971115532324) (lf 925801) (lf 925801)) (lf 3228003))) (node (node (node (lf 4630585349) (lf 89620801388574) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 954858784151830574) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879339945998) (lf 127552476479496) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577896691) (lf 1071964470836232240) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835717) (lf 783705504295010320) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973625493) (lf 9298167931624653324364) (lf 101716973625493) (lf 101716973625493)) (node (lf 761883) (lf 1153049057485979662) (lf 761883) (lf 761883)) (node (lf 141304224653533) (lf 8560262136579375169606) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14295408787) (lf 12080300084) (lf 14295408787) (lf 14295408787)) (node (lf 1564851) (lf 130852286480416) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 107756703318048) (lf 1925349) (lf 1925349)) (lf 3522875)) (node (node (lf 99517413499013) (lf 9297942726354516951070) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 16845946950) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772246187) (lf 8560172045895129923620) (lf 15772246187) (lf 15772246187)) (lf 3473785))) (node (node (node (lf 1105927) (lf 1080959579020197934) (lf 1105927) (lf 1105927)) (node (lf 855780147877691534) (lf 819754093999734836) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610133) (lf 9395503116) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461525) (lf 1044953867785797680) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 81604190059559036492267526) (lf 1080943082922835984) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 65424633159703) (lf 1130504670667014152) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 82466593570838) (lf 2056403) (lf 2056403)) (node (lf 17248944352) (lf 130857453863016) (lf 17248944352) (lf 17248944352))) (node (node (lf 12282159239) (lf 14227767360) (lf 12282159239) (lf 12282159239)) (node (lf 8389107765) (lf 1062939682415673380) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 972885277557686304) (lf 7315693605) (lf 7315693605)) (lf 3260743)) (node (node (lf 1035927981061849222) (lf 1134993975837982750) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 16509747227) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104396091621) (lf 1153040262869221412) (lf 139104396091621) (lf 139104396091621)) (lf 3506559))) (node (node (node (lf 11208417415) (lf 1135017070347386952) (lf 11208417415) (lf 11208417415)) (node (lf 4362477613) (lf 1080962874132316212) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834291348) (lf 7969885229540465754124) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986667575) (lf 127555697705016) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143082831885) (lf 123155906297886) (lf 18143082831885) (lf 18143082831885)) (node (lf 9076653869361651925158) (lf 85221681004558) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353237) (lf 891795194289455126) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 1153056759033544792) (lf 3522833) (lf 3522833))) (node (node (lf 118759605059720) (lf 131955086458956) (lf 118759605059720) (lf 118759605059720)) (node (lf 516127) (lf 140748629696550) (lf 516127) (lf 516127)) (node (lf 7986798663) (lf 2097184) (lf 7986798663) (lf 7986798663)) (lf 3359063)) (node (node (lf 7046733833) (lf 7822203208151649861676) (lf 7046733833) (lf 7046733833)) (node (lf 1044953874296258756) (lf 828737101985218568) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584210991) (lf 9002839861568947552294) (lf 7584210991) (lf 7584210991)) (lf 11678277678)))) (node (node (node (node (lf 1138823) (lf 14228676692) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 8855392013067104190508) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 828737101985349640) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792527921200) (lf 882806686598234160) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 13624270987) (lf 138548129792016) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 5772001344) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287332425) (lf 1071934784022118414) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693417238545760312) (lf 135253084520516) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1204243) (lf 11677581358) (lf 1204243) (lf 1204243)) (node (lf 499755) (lf 91269867290656) (lf 499755) (lf 499755)) (node (lf 1585320401323098144) (lf 9076897045045469675542) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3457327)) (node (node (lf 53330676293649) (lf 7527046288075924013086) (lf 53330676293649) (lf 53330676293649)) (node (lf 1613893) (lf 140754334187576) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461640) (lf 11006246948) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3244397))) (node (node (node (lf 4630814725) (lf 107212987547678) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060967) (lf 7822320302841473335342) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839167571) (lf 135249057988616) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 1044943972181000240) (lf 16577880243) (lf 16577880243))) (node (node (lf 918828891648401546) (lf 8855220860888101011472) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322458773) (lf 1135030259721961550) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 972858889278324756) (lf 680011) (lf 680011)) (node (lf 9445872513900345000124) (lf 9076843028238220197958) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14295670933) (lf 12214337590) (lf 14295670933) (lf 14295670933)) (node (lf 1466539) (lf 135250333057056) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 127550328537120) (lf 1925351) (lf 1925351)) (lf 3440961)) (node (node (lf 1026915284114751620) (lf 9297969747952281223198) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 1071965573368102982) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930605) (lf 8707755005684329529380) (lf 68727060930605) (lf 68727060930605)) (lf 3375485))) (node (node (node (lf 1543626759) (lf 900819991971561526) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664227982) (lf 98961281515572) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 90169349013516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513980628) (lf 1062977062656868400) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 87420906365063) (lf 1134986279256702992) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104730989123407757334) (lf 140747891343368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956932425629850) (lf 972859988789952534) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 130857722298476) (lf 3350935) (lf 3350935))) (node (node (lf 14563860629) (lf 16912449600) (lf 14563860629) (lf 14563860629)) (node (lf 16980091053) (lf 828753601303609382) (lf 16980091053) (lf 16980091053)) (node (lf 16443580645) (lf 13288128544) (lf 16443580645) (lf 16443580645)) (lf 3293515)) (node (node (lf 7046750245) (lf 86867190595614) (lf 7046750245) (lf 7046750245)) (node (lf 57729259970569) (lf 2097403) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091565) (lf 9076843009546522525732) (lf 139104396091565) (lf 139104396091565)) (lf 13087408144))) (node (node (node (lf 1122313) (lf 116561319477332) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 100060793143350) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426781003847) (lf 129751768203276) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805928259766) (lf 17181376568) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 26940249612303) (lf 98967589650476) (lf 26940249612303) (lf 26940249612303)) (node (lf 9076653868811560468630) (lf 16845488142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338127) (lf 1071939182068629526) (lf 6510338127) (lf 6510338127)) (node (lf 3162391) (lf 1153056760509939822) (lf 3162391) (lf 3162391))) (node (node (lf 1269907) (lf 15033172046) (lf 1269907) (lf 1269907)) (node (lf 105015575691422) (lf 1269808) (lf 105015575691422) (lf 105015575691422)) (node (lf 16577798375) (lf 140751984590880) (lf 16577798375) (lf 16577798375)) (lf 3391835)) (node (node (lf 7046897673) (lf 810742495222071340) (lf 7046897673) (lf 7046897673)) (node (lf 1044953874296242312) (lf 140746615422984) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449731119) (lf 108862791794726) (lf 7449731119) (lf 7449731119)) (lf 12215148598)))) (node (node (node (node (lf 1204363) (lf 15033720928) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 810743594733699118) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464460) (lf 1098953083654111240) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303419347177) (lf 1062950674377408560) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9887797121270329483274) (lf 711647910256951312) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 64325255864341) (lf 1008922871206674496) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709622493385) (lf 108861181181966) (lf 123709622493385) (lf 123709622493385)) (node (lf 2072701) (lf 1153056757691367492) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 131953073193006) (lf 10134659219) (lf 10134659219)) (node (lf 516123) (lf 107762541953056) (lf 516123) (lf 516123)) (node (lf 1153045214564942040) (lf 11006148640) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375413)) (node (node (lf 417827) (lf 8855211861385427648542) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 16845930564) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131957033582792) (lf 1107975676205858852) (lf 131957033582792) (lf 131957033582792)) (lf 3309935))) (node (node (node (lf 13221568645) (lf 1135014319085289502) (lf 13221568645) (lf 13221568645)) (node (lf 91276186993368266130636814) (lf 95663283617838) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309199059) (lf 639588115048153100) (lf 16309199059) (lf 16309199059)) (node (lf 7852679221) (lf 140750776483888) (lf 7852679221) (lf 7852679221))) (node (node (lf 17043571204107) (lf 9297969740255699828752) (lf 17043571204107) (lf 17043571204107)) (node (lf 9002839869819446395028) (lf 9298240000213807661152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810635) (lf 9932505108) (lf 1810635) (lf 1810635)) (node (lf 210014640652350) (lf 9076897071433748742214) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10256632915856606773254) (lf 116560447045686) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056363) (lf 1130494776941264932) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 17180262432) (lf 1990891) (lf 1990891)) (lf 3547567)) (node (node (lf 3691372583) (lf 8264961087021922041886) (lf 3691372583) (lf 3691372583)) (node (lf 1035937878814244998) (lf 15570526312) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 110016382146554406048989228) (lf 129753378816036) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3473789))) (node (node (node (lf 4765048839) (lf 13086867520) (lf 4765048839) (lf 4765048839)) (node (lf 26941189365777) (lf 1135006070465888308) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311307415701) (lf 891789696731316236) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041811574325428) (lf 140753326932016) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 96217938911367) (lf 98966650126366) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669491) (lf 85221546786828) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389402717) (lf 738672805482364950) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 17181818990) (lf 3547567) (lf 3547567))) (node (node (lf 12416360585) (lf 13422477384) (lf 12416360585) (lf 12416360585)) (node (lf 4362592303) (lf 11141341222) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 1107994367903711264) (lf 15906676933) (lf 15906676933)) (lf 3359055)) (node (node (lf 3825524745) (lf 8265096195010743402526) (lf 3825524745) (lf 3825524745)) (node (lf 110514274869385) (lf 630578717843881992) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127393965) (lf 972868784883105830) (lf 139104127393965) (lf 139104127393965)) (lf 107212047908880))) (node (node (node (lf 110510650499207) (lf 94567664025616) (lf 110510650499207) (lf 110510650499207)) (node (lf 7583703057) (lf 1080963973643763766) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215151174) (lf 738668406630514702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913337) (lf 1153040264211398712) (lf 7986913337) (lf 7986913337))) (node (node (lf 26940249612297) (lf 112161729380396) (lf 26940249612297) (lf 26940249612297)) (node (lf 3825655861) (lf 1130534357884059662) (lf 3825655861) (lf 3825655861)) (node (lf 778327) (lf 107762206408726) (lf 778327) (lf 778327)) (lf 3359007)) (node (node (lf 86441664369572614550798358) (lf 123159530176596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11806208975238779568160) (lf 130852286480432) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 747687701318516772) (lf 16040911047) (lf 16040911047)) (lf 3408225)) (node (node (lf 11611234443) (lf 819749695953223724) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 90169080578056) (lf 15772262603) (lf 15772262603)) (node (lf 131957436268774) (lf 134151559610406) (lf 131957436268774) (lf 131957436268774)) (lf 548928))))))
set_option maxRecDepth 524288 in
private def p28266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40861c79020a06740b42cc5031a0221782817c62f0d52195a816c61f1b8d40ae11b8d968cf30e1c017839d201e113433c8dc3056632ea33cc02f073a403c2238dc30aae19e2814c6ad0cb11aae2bc83c288c31184355865687c315e41c883e1077d409e0be8d1ea04b18bc33850218092408280ec52b0c3a4072811c37b1a3d00a6014802f005632ec6d6845f071e1564810c3e70759407e6e0861d1b8d40762d18dc0a03705940af8dbb197611cc08c9004a033131c20c50178a7e180280ac53f0c0d404e68f80ff1b2d404629f8656a01f0e1c2a8844b073940367cb8c8aa01701cc7b95009a0063fec0a150078ac611747e34f1d871e3c72802c389077205047fdcffb0e9d400e2b7847d07710f062c182f580ce0f02179c2f3065e0bd205ac039021202d2800c5570b393ffe3d386ea9ffb0e441dd4ffb8f3a1bea161c06d077d0afe1618327057d3d7e0398f5e9ff327ec52f835113ed27ee1a58347069227ea690cff91ff634840f58d469ff707bc0fb8d1c9ff32fcc5f781ed17d13fde0d080430365197e1b084fb1f55196e273849f0a3917a632f85310cb517962f4852f0bc93fd62758ff38d8e1482389c7a50e252a8e321864715453fc636485228377159c0dd4fef811e02c27f6c62f0ac619627f5c4eb0d910b7e17182df06853fa61b882ec9fcf3f9c7688ec30d1639ba7f3cfe71d921a247364fe78d1a1a1c7394fd99fb2310c07e8c90816b023c05a4fe58d321b2a33cc62f0cb919d633a85390cf1182e7228e470c16390a7f1ce491c861a1c7204525871e139c27483ae8a47149425d85228e5f1f44191873f0e5d3f861698fdf8f961c9e3d687269fbb14b43004fdb8a1214727ecc0f701de31827ebc08f01653f560bc80b2887f10fc31c4f97811e03827cacf951f2d3f4e0d281ff004d3f4633d8bca9ddb15d42ff43b787120eda73eceed0d121a1c73e4eed9d0a1a347764fcf8712017c1dc4e7985160d0a46cc67f0cfa39e245fc1a30b02151a091c123088922f646c88bf0c8222f246cc6430c8e23623e2c7c50f8e1da27e6cbcd1f9719ec5e94fc988a61ef43b6c7ad0ed93f1e1c783e9007e0eb27e2c5470d3618d426b4fc38aea16623dcc35f06f91b663dc86d90efe14423d5c7bd0d261b6e36d87aa9f830d2c3514fbf870e0e6a7dec7b30e913eee7dd8fbd1a5207446904fbd83d2077468c4fbb9a3634dc0eb8d249f7303e407f8c608c631a6c3184b37966e2ca43408b2a8c6318c426b4fb7989e03c46404fb58ca61ada05dc3fb09ba102a05bc0b7001e02ea78fc3731e3d3eae7d585109f6705cc1b580cd03013e1e1af8f869f63199c35e4faf86a216f43534fad8a263eae1c08fa98f0a1e1c39d418b82ea062a7d3c4811f4b1dc438046b989e21ae276fc5ed1dbd3e8e34c86b70d7218bc2ae85469f43068401e8565056206e27cfc04907513e762898f9b8d863e66781877c9f2f393c70e86851cb53e567ca8e1b0d06394a7cac68d0d02388a7c9c559074d0b960d182e5039d3e462bd81ce9f1f155c2cc4f8d8b0618bc17486769f170a4c1a14f8989da107a7c3c34b07013e167c28e6d1cde1a0473a4f859f0a3b0c3428ed29f0b1a343418eca95ff0e3c0d0804b004d2bf657f8afd09ad3e0e2b3804b07553e063bd87469eff18bc33b47098af23de236bc6d70e1102660bc80989efb02744844f7b87220ef27bcc391077d3dce1c88f729ee3007c0a946ff9ee21bfa7bbc5eb04a93c6636e87028ec33c643b04f758b4e17fa7b9c587077d3dc63e3877c9edf04bc09a80269edb07f412a4f6b89da119a1e1c39107853da67ae85128ebf0e442c383c28e8b1f1c3af46f58e8a1e7437a47978f4e1e5a7b3c62f0cad3d96274841a9ec713ac1aa8f618d321ae27afc587039d1dbe3e3876e8dbb1b743b04f5d9e1e1dfa3b9c7870ee51dc636d87708e531dcc3c387289eb705d40bc80e09eb3190c1a786a48f43163c0d58d9a8c271e84309471f8f8a1f1c38f4f5783fa09427aac5770b2d168629686728b3f167c29685a09ea7163c7a54f518a7214fc2ff4f4f8a5a14bc2ff4f4d8a063c427a5c5ed1e8e185630a87a18f8a1f1c3d046e18dc21f1436147a38dba1e8a7a4cf030f6d3d1e28185ed0d793d160d281a706853d067a0837e9e8707f41164f41870a1b0a77fc5ed1dfd3cfe34c83570bbe1aea79ec58f0c293cee030808b001e038279cc35d1e453cde793837e82071b7437681029e6b3c9c1be47218f761c82799c393072a135a798c071077d3cbe1458f2a9e5b0d2c4b24f2b83fa0d4c1a14f298612190c1be86a31e4f3c3c39a4f2586a608b2791c28705a53c8609b81709e3f05d40a6818a9e3b158c1d646058d820e1418946038c0614dc30240e7818a3c1a072c0e5002e039a39ec7d106fa1b7e36f873c8e331b7c38c4f1b8bde19a435f478b8a061b0a369c6d30f1614aa78cc7a50f993c5e36182451e2b1f3438bc7a50e2d3c4e28386c29e2317b436147158f8e1c5208fc11f004d06360ba818c9e1f1eec3dc4f0d82e60a041b0838103023c2e3998f098f8e1bfa783c50502e617b41b786c303023c163e787058f0e1c12781c7c70f893c061a982289dff0d8c28186c31dfb0e041c2c7c50f8e1cca1c1c4f70a250c4e1c2831307053bee0b984fb06c205fa77cc26b0be2185228bc3ff0831145628b84a90a29) (ReplayFast.packedGroup 6 0x38a371c68d1b751b5627c8f9c8adf368c00281f31b2d14a60d182e70b0a072a17ac1a305e911be3dd876a876f0e241db43b5876a36ea235c6310246135a230c0730ebd117e80b8670873b0e1c1ce43e185d60f8214fc29f1b2d0f86002868907c110562ae902e87770eec00243e19efe370a1dac3b500090eee3408dc4876f11cc1dc43b58d1a368a1cdc06d07850bd62c29034853f0a7c5ff42c98b0a19c214fc1f500090a0e08c8142828b01c41f0407b87223cc2018c4ed08d1001e1c882f4800b00146de80070af20e441e283ba805305946dd40079b6200146de8007006236ec1e783c700522ffc6d68d852066067402f85730aea15dc0ac815f1b8237146718cbb08e2046416781430df61e74385902b038100c60b2803080ab085c2a684070b7d00c66cb8dbd17fe00c42bd81db1b0900c65ff8dbd000a0f141e58030809f007c0744031a01e36b2005c5590015001e003839a805300146de83cf078e2ffc81e8dac800f36f42bd8da3000a0f140038dbd0af600141e290408017117c81040098f8e1cac19140079b8a40042304005801200140338bff00e640ea002c0091b6200c400280651b0a0184031804f1916338c2b99027203500166de8009000a361402a8bfe800b00c4027801b00de01ac6458ce30af62ffc6d8800b0e9210546718bff1916002c6dd857b1a3e044c00282c5039608cc80f8006800b338c6458d1f02fa2d240028dc505ce072c44e8375030d002e01481631a3e32ec079811900f6002c23e8dc505ce19d2018c03100ca0e6a0a0c7310df9032614f84510255014e2b68427076d002e37187b30dee1b9c39887530dca1ed436a8389077205041da85290192002a018cda320722ffa004cdbd00a62ffc1df8dbd00a62ffc004814501d605640b2828301160fac018428380a62ffc6de8009028a05640b2803f006300c46d6414588de0fb40a28da31b761c6c81b41459b4611bc1f690371a3e368c6718db11b7615ec0d181cd04660a0c075814508d50a0e16282c9050511be0758d1f011600e4235cc5701fa365a004c05317fe36f400483bf872215e41f283be85cb068c7af42839b0a073e0d18f90825311ac25e846e801336f40298bff050636c400483ed07d636b40ac80319b76014c5ff8db119c604a42b98473071201741dc874b0f6a1bcc0af8cbb023200d401841299b6236ec671847300ba36f40298bff071236140d1857b039e057c16282e71976371408c9008819f155c30e8fc280631134094400780b20e24239817d077240143a680070f4e1bac0674009911200240ac8ce2801300246c2857300be0b9462b838902ca057c0418dbb197611cc08c803107721d2c3da86f30252111c227844d1b8636b42ab83ad871e0eb2172c1091a3e322c0be901a8013167c1c481a30af60b940e7859d2002338c16282e70a9215546e1805d1b8a36fc315856f08fa400c3a5874f0f6a1e743c686fb0286002480e8dc68507368c14185490e8e0fb41f58dbb1b5a15348068dbe81a303447ff874ca01b1a146e38dc50c3e1d423a3c59d0af60e6a141cda30506338c81f8747206d270e2ab87518aee16623a3c3ed1b761c6e0d1857b201a073a230c67f1b850a0e141839b9b0a270c6d142839b6201743a88c571b460e240d1857b207a073c6d682c505060fb46dd8473205a32ec0448dbb0af6347c6cb837b1b5a315c34586851b8637146e385570c5e11842cc861f1b7e108c20388c6850740f46d680330af6068c0e682330712167c2ce86090aaa36fc203839b0e8e1dec38d8d97042e408c14147519b461d4481bcd85138707646cb47519b46068c2bd81cf13860fb46dd875119c6403617590368ea336c44e183ed1b7615ec0d181cd0466073c1628da301120516239805d07121a2c6e18dc70aae1664304861f0c3a36fc6e0856d0b460ee43a8874f0ef61e743cf86fb0bf20514213817b2019270e2bd81a3039a073c1b880391b462d24045859d0212155c6cb8d1f1916370c1bd89c319c60bac33f8dc4938704ec0be8187138540fe0ad903f1b76371434585772002370a820c59d0a6219c281fc15b0d0a36ea80fc56d203d40f62bd903387d6403a816c035089a04641ce81430e82404e3d986f680a7404c0294411871e011420845bf8b4616fa3a4c5990b3e15641f847438a7614f4013441581e6347a208c41707550f7620a841109ad014e6de8053207615240d1857b039e16642ce82c50e86371481c8da305ca338c1ee8dad0a9a40b46df43dd87ce0f746dd80051b611d0e2bd903e8c6718cc1a1405380a636f2002c56f0009014e02990330af640ea33cc7b50f1a14aa08bc1a3039d014e81d8749207a014c6e290411b5a36ec2bc8dbf0346073c81b82c51b460b946718475022d014e8208dad005e36ec8218d8500a6077c6d186790e861ed4372807aa08715e481fc1a3207e073a820c57907ba403e2ac859c822f01441c3802f00f61b9437187b50f661d0c37b900f07360e740a18dc3080e111c226811718ae32ec02082b3027140fe17390391b4540f61f087499b6240e46d187492077361402ac1db1b2d001602a838908e600141dc474980aa0e240d1857b05ca073c67182c505ce3714801847d000b1d243a787b30f3a1b8c37d807b000a050a81cc1f11b2d40ce2aa9032a06f1a146e2503585ce073a7bac6191ee9)) (q (ReplayFast.packedGroup 6 0x25240ca8960a10f1edc7ac50858a0a03340c150838ac206e2840c6470d2541fe0df82d0a0fb0a1c33481bf05a21c9c3e5902aa0f7199c3348a80a0f319a42448692a0ef01f4074507587f610ba839c78d083d41c609b82bca0df01ac0134a638c82190c531506d8bae3d82835c7c10e9a143a834c669208640aa833c5d920cb02b4116506389c63d62309c6130d853c6678c842ea0c3142478f503b8cde0a1c81d502186ea408282fc4930a2941761b786c120b73c140c050598b063ff282bc76108514156281905387f64122828c5b30819413e2fb86c2a09b1f24825cf0f1eb141263618761085d411e27186410d4941167a486a4a0871a4c820c6db0f9540fe3a587ce8dcf1b9c3e7503b8e5e1b12759c4951d6540e61d98484a06f140c1d9866f091a10dc23f50358cde1b02817c50320570da4813c6690d81408e2628464a043036c3ae47198e321d8a80fc6db0f791dce3b987cea03b1d2c3e0501b8aca06d2655ccab1ae205f468750178806135a807c46908ca01243b5500d86de060c36090098276198417850058ab606d2801c0711ef53ffe2ad8ffb807a06da08fc069023d0a5e09082969f6b023c08a404f80d2013c0a94fb380da1c2a513c451144d18de03586369f63010c0db4f9f8e660e027bac5671ee93d7e0238f5e9f3b00340dc4f93839a1bdc08b4f91808a0ea27c6c56700960eba7c1c53f0a5e19727bac04b07591de602487789ebf156c15781b89ea301c438443ff87fe0f8a79fc28b05e13ce62bc82c29e6315ec2ce4f2f8b0e07320d6c29903593c3601e808a9df715940dc4dcd85160dc41784dc78a5a06da6e2c3531e85370e056841c9b7300f40328db89b83156c0db4dbf89ce36f62338dbb898a14726dcc57b0ab636c608b81cd03721bdc0db4dad8ace06e26d4c3310459368e2b381b68f7700f40d947b580ce0f9404543bf80ce0efa211c03f07d6022a20ec41d097e108a3acc5d90c4118de1268758876f1ed423987ba81a3110c31b812480bb01741db40598a221b8c3bf405380b2014c11c80d09b2f0a2c15c4d858b0a073268fc2050a8d33a60be847d13ad118e23183ae99c314dc2f047878f0e33823b2c765204a369a672c149004d338e2ba8f74997715542cc4c8b89d60eea62bc55f075d15fe2bf83c297ff18d43754b4989ce119a5a3c4e9083104c60988124968b18bc3754a278aa20e7246cc03f117715641d3489d898e14823e3c5770b391eee23e8dcc8f6b33942388ce88f6715dc82047ad947e04f451347a780ca022a3d2c57720491e762bb90328f2722ec18488c88f230a44092475b8eb636946c081dd1b251e3e274841b0f1b131c28e478788e611d46dc478584ee3bfa3bdc50903111de62318f1c8ecb1d946d486811b491dde20080988eeb2d145a384d68b2f15542cb476b8abe0e9a3b2c6850ec91d9e30e859e8ecb1a346eb475f9ea21baa3aec50903191d6e3ad8d9b03b236223adc1e103e635fa3acc581039911ae799846a8cbf065432f475783223c3222fc57d08bd015630680548eab19ec46c47538d323ed23a7c4ff1f6106060b98180835b066c0d6439f870e0e7a39fc2fb1e71060e0b9818282ff05cc0bf41c1833a0702377c73f0ddd1b9e3c386e68e9b1e1c3c2474b8f0e1d7235dc77b0d750ff63bd83fc8e931e943ad47478f4a1d52388c7a50e211bb63d286ec8e471eb439146e38f761b8a191c7bb06451cc63dd875889731f1c25c47258f8e1c9221ec7b508790a263da82888dd31ed4374452b8f2614aa396c7910a551c763c7852a89731dd425c46e78ef212e2371c777097110f63b2843c8d771d9c21e43fd8eae0ff2191c72d06450a2638e82888d7315fc7fe405380b2014a161c391058506ee0d081ba887f1a6c21f4123872a048a35bc6990d711ad62828fb28d670e3c7cf4639871e3e4a092c177024916c634d8638840f069410341cd834607320e5c1a30395100e1c98402888b065477d41b9834206e20dac1a1036906de0d081b68393068c0e443a9871e0ea21d7c38f075d0f8e34e85b087c31a6435b43bd8d321ad21ddc6990d650a5e0d3829687730e5422241b3834206ca0c4c1750311063e0ba818e830f05d40c343ab8d321aea1d3c38f07550a7e1c783a68463160c03d405f871e3e0a014c4f11e7d00160028db10052017c6c28231053e05641dc8da2876b051c0134005853e08c40318391000a36ec1f183bc800b08c4002868d0d021a1c6d18dc51f1a370a118c29f0dce0194671823100ba36c42c38f79000a0eec6d1829f19c608c402e8db107c61b8a118c3bb076908ae115832904610eee1f0829f077636ec373806519c601743988db087c30a7c1dd83e11b751cc62c383e31ef10eee14f86e70ade0eea373cd850dce0012395c06707851c6e1f186fd80ce3dea1dac3b5053e0f8601480050dfa0f82386c0670e1715fc7bc46fd87c6019c7b946fb87c60f061c883c087730ee400244118abe104237bc3711e5d00a614f8005005236ec34686811b4637142b783e18dce3612014c3e1005115be03282f48ad31cc438643e182c20a7a1dcc6831b8a16141f042e98802107a141c2db068500a60028db1197615bc01486811b8a19d400283cd0ad20e2416282e919c611cc1418ffb07711bce2a2853d0ce100a614f80290add1bae2be86708dcf07746cb46e5812e) (ReplayFast.packedGroup 6 0xc3487c4dcb86920d844ad909912c609dc1bc90c50fa1339633390ce8ecb25241b08dcb2122141c3b287b71e0642323b2c94912ca23f41a48803100e411c4ae84a109ce14742638ff11c3616cc2de89590832107c1d280a50eca43bc09b807d19ca05aa3b2c8fd12ca16f44ac83a50b66257c33386c10fa21b7c1a4892703760c2432190e506fa383412e82150b16188448985fd0ec9386e823895d09421a8c353863b0c86386a848c8fd1272409c4a4893906060d241b08c3d8fa21b7c137837c93f727ec14c82f911ca0b6c1b78507129223f461e83490cd209bc84850f784e63d2a4fdc8e505b627ec87b84eb12920be46e590fb0d8e1754291852107761284263841f083202ac78e50f792920d8417c817321ee43ee47e892712c60d3413b90f986c20df43998f031e9a256a87bc4eb0d8e148c29084a109e6257c4ac895b12ba1b9e333843707f6138437386c0a1eb09dc3b649fb93f62522848c37d211f0e1436049fb85b627ec472836106220b1417c8c3d11fa25941378f2906fa16f439989591e0613a484884a1211d372e6e589489553190c3238aa8a1e7137c7ac50f18076022a870c50706de19bc87050ef89423c82876c06b0391386e70d89268c2f163c13986169e270dbc78950eb8ac206da38cc2450e3210ba874c4e50d4d1e8613987a08e5f19a4143872f0d81439e781837912b543964af89650c86199c871c69320821b02870c13d0d8a437e78281829eef02f47bb50dd80de072286dc561036908fe0df823e881b1034259850ea1b3136c24c850ea1af19cc72d50d589ca3eba869c3fb0819434624786410d25433e21b848f09011db61b186138bda140c30944578eda115a866c1c31fd1432e2e985c98b92151a864c0830229431e1b1908b89fe422a860c66721730d8c36050b7860e1ee216dc2db11c942ae3b98480a1533c0c84dc4f920550b6e16d8948a12f1404781906d86de422a788c35720d93856274851c8f8702a470a46499e060de6282836f1e210b6e16d908906f21f0c32489270c86426c4b24b45860e09f41be4649a11218ec1a9864920da2d1485489649c371364271895d026e36ec2344649a1121f0c4b1827d0c760c3470d8b450c9225725a2c30d06a604dc15e8285051642aa3e1c63b06c205cc250895f12ba140421b864112ca00a44ac84e10cce1b043e486e307f6256a1bcd08906c20b6c84b892706a62d1424484a112be25743e1837906f642e4836896509c61a9485b87bc8f870d4c860906d12ca3cb427186a50f86431636f90c3861a0df2860c30d217142ee2f786c29c2b028c0134b4585b60d8484481911112425c493830d2176256c1a98b4520da3cb470a4b45968a258a70ac35320da259470a895d09c61a943db8f03211e1b0c81584c1098617dc49c86f7122542ee282895aa16b0a2c15e50978322422485a83091112256c282834706c242ec1ab906d212d2d16739895f0cce17b473a8b451ce142fe05685df20e542f6263841ea17725944ae83471c2942d684482db21760d5c85a50bb861242e483690b4a173258c2cf827d0b1e387285bc6db0cce1a4a85ac309088e0a642f48e72a1370c1c1a3909aa167106c858c55f075942ae8558938a03f3cd435242dba11225240c882db21620c5480f84d909ce257485984eb12c942ce32086a521271edc78190278a0e40aa80fc287124e222418a82f921260a1c4938353062a0d9c80f896312b61414813501fa0da259485984890942257c4ae866b0c82138c349901f0d4942ce1b3908f0a3a1f2c3e884c50cd21c9c36d86df12be0df409e82d703ba1a54348848f0c7611a44ae509386a60d9c17c813702c6057c4ae895b0a0a409c4b1906d211e42944b287c912b213943209092a04f09f41be87331e06409a858c2db05f242aa857c37d215b3c9c35350ab86ce141c334902b0f961c9c169813d12bd42a6320895ca14f17b43094fdf9fbe1b02852c0ad022910261fd8408a0db13ac83650a38ac60e9a84ac06b04a90b6e4a482db1b9706444444c3d92720c3c49347238c86139435242dba1120b6c4a4835706a60d1417c836112ca249c32187230b1e258c70a895d0bd2424483187b70f863c0c36f837d03d207d46e5851b02ca30f26e5c58b06ae25941a989270c86141c36186c10bd61a0431082231b95385627384a1211e14743e484c71e1e1a9435184e50b662564056841e8e472594493864305f21c8c4ae84a11c1b139c847895f0f961b6c33386908e472594493864305f2418c3de86db0d2e1926247895e85b7422417c90950982130c26c84e709d625241b08f2d127225744b2830f124e17a432486a50f7a1f0c39186df06fa098c48981fd06e20d0c14282db054609440f481d11c1a1d9c70a5095a11242544a450a18882049284fc1d51bc1425617c836112720c3c4938347213e424484a84a103fa244c131837d0e663c0c847509f868e0d8484d848909422574323906d12c6163c13e909d8d2e0df43d8c6df0f6141b6363906ca1370d844ad8505212e42663638522a12f258c13e837d0e663c0c7885095924e0d1c4b286432122128484a896304fa3ca42d985b5045a02b44ac5095a0ce256484784e52089424e78786a4a1232594493864305f2257483187b70f7a3c0c36d908f09121a4c333895ea11f1474279908d92be422e33386c0a113))) (q (q (ReplayFast.packedGroup 6 0x18641278ac1134e2c5c5ae8b6317422d6a579cbad01152b6e573816515b605dc0bc8af307dd2b6e56d816515ce05dc0bc817504ae0214579caff16f52b9e0ac816502ea0204030806500ce2b9c56d825702ca0564040806100ca019c573800d02be130c268808516f642c47d0846895cf0cf4199833902ea155467187c704b20bdc56089a7162e2db45768b5d16d6109c67449a7934e2bcc5dc8bb7176208f416784751451269e26584d5098613440ba89a717ba2cbc57e82cf08fa05f44de49a782ea1eb457c8b0108e60b3c51485f715091eb611e84270f5a269a560c33d066609645868ae716122c2c5888b1308e208f45604a3d88a228f256ec22515b92eb601c8052811b05dc0bc808c974b16647ea85d901612dee5a58b7b22222d4a5d0c3c704ad2e6619e832b02f202cc05b804304512e0601c808a960705dc0bc8b0296df0abc2344ae1894a3ff2439cb6f022221cc195833d045a1fb45e18ae116ee085c43f4b6f80a60184035911a95bf141c0c04ad9801a03a2458c06b01d1161e0ba8adf02ea161a439c8b115b221ca5b2cb8103b62dba5abcb7f03b62daa574cf0b06fd21ce19e833300a601ac128806102ea217608a80e4906720cc42e819510e522d60398f2e8e271c4c39c48b195b20cf419980530fda09544588065021e2ddc45a888109aa132c26184d102ea098c44f80cd0bee2bf245ac8b304c62322458d11b067a2b6419982550fda014c26584c300ce01f40b280810a3a2ba430f8b8116d222c445988b507662eb256ccad90222186c30c87ed00a6132c261852115d22b44595d10916ed2ba60ba8065110e2b6c56fc87d032a224a56dcb1b1656077458b4ad98c32014c035806115a22b645a981f516c92b660ed81e316f52b0e0f88b569583109c51f47ed8fda014c5608adf01f203bc565806115dd2b0607f80fd01ee2b040308ad88fdb014c58d8adb01e203ec57480611585161e84688cc810b161c04283c907a62ec22c3cb99174a0f345d04085810a2ed2046c5330a6a009a042c3c717b1014e3f6805317aa02342c38b77010a07cc5c482f51f423f445e84085973a2dda029c085011a161c0d18b7702ee05e45df80530722009c01e8b9d83d20012029c085177e2f1c046858703462f2c5ce8ae116ee05e40ba8bad0792014c57a80e1164a022412b4add807a2b72572c0890b39021619e83330b0e15ec04681cd04aa130c0d18177099605e40ba80e115ca02141f680270a3a32ea889c61f0b3132ee0ba87e9104620040ca8b2495cb161c2bd8ae4962b2c540f28b1c979705dc0bc838f007e009a581c1a1007a009a2c3cb5f011a2ddc0bb84c309a205e40ee81d103b22efc0028b8903422bfc01e8f5f1f42009c5ce8b03179611b42288816811b2ddc19e833302f205d42c38ad1175a444c65d8bc7011a09445af80e9046e043c57a84271165023688b8bbf0af632ec19e8333039a023412a4cbb8fda445c5eacce3177d161e88b8bbf0fda161c30f8bd48b0f446c2c38cbb0fd9446e568911996ee076c5af48cf8af61662130d1191156229c13088ce9157097413588aaa233228c88c88b68c930e0c324877ca23309dc457511796ee07d456851158a7e179a889c0fb15c1023608a8f5a80a70234078842700a522fe2d388bea223075c5a042e785ce19ca887c1af044d4436819874382ee05e43a1510b847a2d4a564cac90b312b963f685550b392b2630f8b808fdb2ddc5e1832b067a08b43f68ac915ca2b42564cac915c144260fa8bbe9593079c10b832b067a08b40bb8179000a2bfc56451078946119a564c4c309aa108456451058f323e047df4ae589aa130c01f803d08422b94564cac911fd422627d90c4969f15ec0e64ae5969e42245724b4f8426085c5a74b6996d208e411a8b6a96d3135426584c309a22bb411b8afc8fdb1fb45bb4add82ee05e45b4484583a200123f6c84506560cf4116817702f21fb410a821715ba2da60db81a10a66009a3f6c32b067a08b43f64b3d86c20dfa564d10715c11fb60bb81790fd61fb40134ac5958a07440f38ac8958b2cf40ed8ac496972d2c0f481dd16792d2e5a581d116c921160bb817915ca211401381a1169e084c195833d045a1faa422c32b067a08b44228b69220a07445a751058a6606da422c17702f2068c0138533108a2b9488281b7169d441610987ec908b441426184d5071e108410a884515c20e3c883c407173944162999105042e1fb2882c1b715b9422610a8adc8ea713bc1aa87528ba3065c84445c78b8e17442a3510384060952880c4dd21a517162e785c50a8d43fe32586510a8d43f627c909b1f321442877c1fb018e43ba87dc5390a5a1972355c3f70d560fc287cc373029a061a877c25f06da17dc78b415186e605440c350e58baa108286fc193018a060437f85148ddf1bbc3c450cf84e201e408350c58302424637f8510a11b221c844c19311c541b67478c2f07963a8a7d7c5a908050b6e1b790de84af239416d908884a7095c198825293f713748358fae8ecb140483642db93f6239416d8764a10310dc25c4e1b8bda3bda706c6c12082386a6e5c5b90ed91d960b9894911fa0d843b284eb1b961224250895d12be140421b8e0d12c61b1c4ad86670d821f243e586db1c36249c1aa8f610baa25641fd84e10dc5386e18490809c1b252447e82770692) (ReplayFast.packedGroup 6 0x188286fc503209143360308065049d17062e08952a17f053c866506f84f609945194f1b86ca3c6a610cc211bd207546d042a586a60a948374bfb97f6075c60450bd86a606bc7e843bd86a619442ee83bca17707c40fa81db1bd542ae2fb8c84a14f199c35d4d1f86de141c68f8f12a12b0f24615508d85160bb2837c21f068541767818aca96770db459d4ad5959a2b3c0f98ad4959b2b345b981f716f9413e2c2806b039940d61dc84d69a3314041b78acb027a347a5f4cbe903d6077c68c4be997d6074c5f45031a06207840ef8bf2a06334a40fb8beaa03b0db484550099be630540f58d90967717dc2818b3b1e2a1b127eac72705a93f4601c82269f6f095412785811f4f019408b4285850a0b027bbcc2116a237a22e9c3751e5506c62e981b0967717dc06382468d7f0d2c35245c39fca2cea2e0c27b061a0d8c18987331e06422c4c245278b86149c2e0423b84761afa7b9c137057d3d6e2ec822a82072cbc06281029a5b0c3469646b78baa1ada797c503209d3ca602284669cfb164434a4de380c201a40b44da38766125471a4d7d86c22cba58dcb1b0fa1347e782817e99d32b44804817e99c712f4266842096ef069c5bb4cbb9e263ddc56f4bdd817a095259ccb3916761bda5ecc4bb21790b2e1658b1a876b052c1da470380c2022a081c1030e052f560a390a097a30ecc2154bcb8c7616cc351432182e205ac031808a84770c8411d82d0978f0dac0c04bbf9e1e1a9a5dcc177051a3caa5c4c0df17112ede0df8de2963b435480e8b1c976b06bc7eb4bb18cae0af259bc4ed166d2eb67858380974b0e8420e4ba1857e2bbc0944b1d89ca16f458e4b91837e0c046ed4b8981ba009a5c2c12d004d2dfe2db8a0e96f713944b64b77851a009a586c4ed07422c342324b75826e2ca212cc20304b12dc602283f696db3d1468f834296d7010c6e04b6980d6045a5b2cfb71a652d8e147834296bf0e3c1c883ee96bb14c42d04b5b8316063403480e296af01141d746358c6a151a5a9c6571af91cae1fb872b07dd2d4603281c896830c841204b3787421062103c095040d2cbe062850503012cae0d7822a96530e84251812896430a941a14b1f84d23e1a58ec09d21a52c6e36f837e962f1b7c1c04b1586e60d0a1f1c20107c52c4e09e8b118a0205fa586c4cd08312c2e2da90e883630d4c0d88b0983fa08a22fdc5fb0bfa151a581c4f721bd2c0627590be95ff0db485d48ab84d222aa57ec50321dd2be627890e48d77141c82e443d871a1aea144c38d0879067e0cf828887fb0e2c1fe4ad18a0e2b42565c36915952b062858ac0944f00d45134af58ab606e2579c34b1e512bc673e867b0d061a0473d44638ac6118a577c04b1b4523661f588d88377012c0dd4aed89ba144a573c5090942147a56ec4f9214d2b5e02f8411044d2b461b786c0959713fc81a42cb8a0e3c24781817f05961b02564c4f90a212b1627d8493027a120422284ab21212b0e7d3817e934f0c04189487384d61ee242ec51110773e643604833895612a41b1866721561b023bacfa90a251d0e0a6837305d91c261288255011e41ba30cc34b208d17262ec822c8637177c35b42d79fca2f5a16ac2d706360b52294c561044606da231c04908c502160bb8179010913462ae903085eb2c7c59483c7164102160d08043004d01d67b486a680e72f0c038c07116560214568407199c60214568807100e62dfc0f88b9080e70214294859715a201c402985c900e6134403582f5084e01d2268cb7503e22e1217acaf103e22bba03ac5290b2e014c0428ad100e2172403587ed021e2232038c071010a2b4467182f5223101c603a80850a52165c568805300de01c40348ce316ae18642688b7503b62d7230ccaef03b62bb2268c05300d20ccc037833d049e1fb421384d116d2442a268c10b116501d6294859700a6021419e833302ea13442bc857b0aea01d4128885c8b9317245618b528b93076c0ef8b7089a314a42cb8053001a37042aa81b9003a021456883330672134417885c90b32187c5b245c9867a0ccc03581cb19c60952268c1a10aaa0ce426882b10b6217242cc45978086165a294c08509aa15ec294859b15ad14a604284d50a5215ec5a8859b8aaa444a294c57b0aaa079c56442f5867a0ccc294909505e913565628b5316820754565408589aa01940428b5f171207645bb45978ac208940db45878ce20bc226ac053007202343a18add0b2e05dc26584c302f205d43ba802703462dec2c3808b0b36269c30f86190a421c2441984d515ea109c5e3458787da161a3bac59702ea0e443ba87d70112095c26a881d0766204226ac08509aa2e123bac17515e5161e0bb84cb098605e40ba80890a3a161c560881f004e2b6c41d45978b2e2c5c03280851636014c56e8b148b2f021458e81d91635135626a84cb098613445ba805303ca2b743ba408582ea0594573859703460bd45e5887315f23dcc0428257166d2be60d182f502ca05dc0bc81750112021c0138b370fae2bce3f48adb83222002560c1750ba2161a439c33d066605d42aa857b039a1664671859d10e602247cb82548b2f165c1df8ae70b2e0e445818b7a8b2f2b9c2cb8f5b134f0424029459795ce2b6c2cb8089010e1d0c2aa8179174a014a2cbc55502b2059419e8333067205d43e382f715e6020c3a1910d0b2e)) (q (ReplayFast.packedGroup 6 0xfd256ac3630da92b3656a8acca3e3071433851ef89be225a220c4df12c904c62208130a3db137444541e397da34dc0f18d24887f0a3c21f4c2587ae3a3258ac17516292e3e2eb913495ab2b540f881f5171d30266128c08a3430694114464da34209ec32651eb86961c928f4cf750839479e24e8958a3cb127448950eda1da361479f51e3842a084c63b501188862ec2359c05f053e1acc2b182be8bcf157480885e69fbf15641d642d986d23f7c16c51e18cd634428efc4dd09b625a28eec6691281476e249849913b946ce1aa90ff0755217627c885ca17732448d98d32983736646ef81d51835309685d8c2503ba07cc6054c25a17630440ec8c24a22b13c420c4c0f851a303a81ac5312229303e19d828f206930068ed8c0f03a230028edc1e703b6361a8ecc46708d219541d351d7a27e02e28eac49d1515474e055802682630a3409851d18ac23fea8e7d1cb032a47362498950a397124c47651ab86c20e0215bc05f056d0abe15791aaa39334cc07a8bf09133137c26e89708c9b226413791a0887f193421f51c795de0ade23382b708c947164a481971111470e1a982bca383193423451bf832a1f928dec4df09b6260a5c2c041170946ee7508ec307a230b28dcc94b032a239a8dbc55f053d2d5e2af8b56a34f0a34160519f861a467a4c8c991234d46d61a4834b121503b66408c4f01da2fc2848c0671e19369627d909102fd366e04e88e6964300f438142a985522c820f5c1eb236a36940eb81ef1b3546d60f581f703c2366a6d2cbfd03c636020f5cda5236a074c0f58d9aa36b37ac0ea8c249b4b36946c481df180546ce62780fb17e1307619b83290581302660e8ddb1bc207dc6044c1da36630740f08c16a367078c0ef8e1ca363124c24c8a9ca35f0a340968124a35b01a4035908c915f1744443819510f9228e45188aea357017c1588128a337019c08948afa33627ac13888ae9c0708e411a8e02914709ec451423d847a39428d4c5390a5a195a44fc595075d226e44d827b2351226e44d8263113d46a613289a2a34f268c12d89929e6f18641a58f36a34b13ec1b091a38a261bfc0c051a1932609c444f519f860a26e24c8c26304de2642862c4fb06c243125d8d10b1761228e131826f114546762c58620915b0d241a588aca337099412d88a699773c0c78481fd06e232ea8ccc019001a04e28cbc501027a060a8cac3630e7a422a120c25b03f609028c9caef21b63fdc20e51918c760f828c7cf490d4d462e2b286589f731a2476a4c919f722f8407e8c1898cb003c6484c5b801e003407046359e6618d426b4bdf98b62f7c0f18c64955f140c0638aaea0ff254c8c5898a968306fc1828b4120fd46360e48b5100de059a8a5c17311dd421e8a587c8896b12d4843518b850239328c4c953032223ba8c3c73d1595414e28185ed20a546161a582fb20c63c9c3dc5183a0821a52121cf150485460609e9158a0fb199c7a542fd85fa0db483e512386d2448a123c371048d405611e8de89f8b0d2c35344b5869e08ee781823b096a40aa5bfc5831f892abe2fb9074955b14e480a4a1b94362abc50e85b9157d286e50d85b516fd286e5568a1a86370d5c18d517f86ae0d0a8bec309062545ee335848f0d2545e61d2804c94bb0d5c2ef9145005129468bc8a5114b945e618482ff14f90a8e14382a29e830d8c7a05177888616c28bac3750a7a15042ff9126a2e70a0477f5171803e0044059516f9e123c0c65d516d868e459a891c4ff2245412625684a9209108ee143823aa2d700e4059516985220bc211dc6690475459e1b1915ca2cb17541dd51638e664586781908a8c7f18fc322852aa2bf15e42a34455886e1152528c30314a14576184837ea2b71224094515986d219bc7f08acaa06343e40a690310e85455e0e1824ea2ab0a441a1515380862bd28a8c14921410c7601e81b8848f3c247818ce9066e32ea121c247063a090a8a7cf49211545362ab85990a7219628a5c72105452da62bd8b68a2930d741bf4cbb86de32ea589c3671625451e2968658a04f41348134dad809636b28a2c22d0452450e0218efaa28343a4367513f8086010415c513d86c63d3210dc349043544ee81791398cd2410a302c35d0cd2140c30251378a0e0dbc0bf513586aa194c27783aa95bf0dbc56f51338cd23d2a898c4ed08421334236512fa24a00f415c512d8a72166212cc53b0afa09640134aad8b7a2ab2108c2110d4544ae2ad8557057d073e03281ce9ed70e847b55129818a1aea734c3b31cd1449e0d281a304a1416e789836f0a0e416a892c2b9221606da891c66f0d8944861258fe8a23f13b41d08464a23b445c037824e96c71a6c5b1511b8082010c15f51198cd2250a88bc255049e160408b4c91801a038a31ecc19192203b4630462f8c7a1b4a2d0c62f0b42195a889c77308fd44461a483809f63442c7d882b899d3141c1b78ce8a21b1edc8234ce99e123c0c674510b8572159415e4b1585162c52884c351208d32563e786c49913325410c8c88a1df0dbc59750e989e217541d5472586c60e0211dc3651e061c9411d8008848b0db42f78244a13f19ac21b848f027a1202827c1ed1bc140c682782f09b37302c5fc81ed1821351e8188bef1a4e078c6a34ac38a022b0a6bfc6cf1ec12fee5fd8d9b213e30725fdcbfb03c607bc6bf50e58b26) (ReplayFast.packedGroup 6 0x2f242b685a30ace151c2bb857b17a62d840198ae316f2094411b81db03b22b4c5c58afb1f423d7c57b8bcd160a11b42138a3c806706742a6838900661d047de86d30cca3f3a2b3c0151b822f145838bc90b4615b45cf854d0b920e240c7833f065a130434c84cf045a2c3c5c58f5f22862c142368bcd08a2289c43c87d30acd2c3e5bc801d067e0cd40f881d915a62d8457d8255169d2c1e583861d17ad2c1e34e8eec95f700f40848fd695d7186c116489b8d3a1a6444d85e0806700cc7df489b8c3e2f5a317d11716a1109621284b885cf1a6c2c282e68acf18bc3a0418f878a063c2b3805f161e2b4c1e58b9e8acf159c0c785c9245e15ec5698b6103b62de22e4c4d30982106c2cb84188ad3134c260856915de106a2b4c33f065a17222b3cbc10ace063c56983d1175d063e0c78dad007a2bd42b3852b97b62f020c7c52b00fa159c44d8bdb17520cd419f852b00c2019412784c900c6063c00e869b065a1a6419d856902ca05842ad82bd0cae12847f28ba317762c645758afb160d226e5bc852b00ca2d840308af7161e14ac917807d072e0cd419f806100ca093c03182351662109c5e485750ad2078444d4b31916609ec5164b0f8ace2eba57dc3350992063c34e869b06760684596855b0a8e15dc2ba82f70f5a2cc244dc32d0676226c0b281611706401c15e489b8ace0f1426084cf17362e1c7ba8fa116dd15a619a833f049e13240c78afb16fa2c3c596817d113514ae01e85670ad20e3c299853b03720f14196833b17522f6c2959001178115a6196833b172648fc2b48dac97270f1401e808b1726007c2b3832d067606845d4816102ca2e9c3e18fb103652e9e01e83c50ace134c19f808b17262ea40b2815b066a026406a8ba721da2de45c581d916c12e4e01e833b099e06840138b93247f0f1401e808b0ace0cfc1968ba915de017c833859f177a2ebc1e68bc097532e7c5de83c7175d2e9e19f832d036606e42b0822c9727056c0b081248ad3401c2954567a48a15a45d3922f0ace1a0c33d8b9323162f322b3c4c907220684260869d09a60d042b38b7f17a52e9e34d8ba7247e2ea25d3c6830cf62e0c8c58ba68ad349141eb83c50dfa2b4a295c16102ca0af20e0c19d0c560b3c2958569038149165e0915f8342156c8af52438d360b22920c69b247f160c338523d8cf63b6a8c5c69b0d320ac48c542db8a0e0b6a8afc69d0d360e448af523b8d122f3291ac5670d361a6491d4b938d3219ec91a8b9308ba46a2902d2051ee93efe2038fbea477117432b52398cce28a25c6c6990d912e1e5c683cd170d2e8e457918911252e565ca8ba297b72ebc1e48b9e97672f4c3418b8a97472f6c5c64b9b97360f241e68ba297372ecc1e98b9aa46f14747f252358d061a045c652338d3619c2918c52d0ce148be34e869b03420e3c2b38546972b1a343408b9497b71a0c5ed4f0d80ca3c3264ac50706da1ad42fb87051929488e1b184df244548b624c84db159148ae2f786d4a4530d8427d8faca44f062c12b5149860645228a1c2b12285402680481df03a6301a882c1d31bd13f3e2b98fce9a4f101c019910500a934760028e7319870a846614bef9a3a349c0ea8beea11f0d8c27f908f23d52e069008b80907713e441d522584ee4442911c34b159221743bf87891e1e1b7c35f867f06fd41c6145830f20e11eae3d586bea15b0d2c13b85b7215a4442910c7a30f05487e13b837ca3df3ea428a51ed8cce3b2a017c02f110d149e2c78ed28637464c293402f911a00bc44a91ef23da487c18d887f04ee393290fc88d005e39c628586ce987b15e47fe402f89b6223c8f791ed0baa44d4441802f10fe0d344438363061230f484588908f3314547d491668a4f06ac002402f805e124c448402fa3de47b444384db111e175489a8883061200a431d802f0a4e220490f8ae68a4f0d5c2ea8b08805f136c44791ef23da175489a8883110e0c2401482090c12137c26e9221005e17dc44081fd14b900be76b8ec71ce2149c22e8fa10f323a4c6198f810a9a00bc1cf5221a3de47b4443836309b6223c2ea913511060c24014863b095217ac361921f8f961b6c349921d8cce22422e5c30923290ffe2e583fea3f347e482f515d868e457290dc50b232f1b3c18d517789ea124c288509f80d62d3a81dc36f03053e761b6885c8397072c0e4852d1f3906d60d981b5001a14b408b502d8a02427a5b2cfd916c93cbe1b3919697ab04bc5ea4b7b89be2dea573c36d1e5d0cf62738ae6852b0a548bb432b867a01cc2d9832b045900b60168004a01b141c8064709a24e1c227cdc36920751cbe1b4872e9c1b0e1c8164ac58cd62b1203ac4df00e9380e1b18e0c983707a40e88dfc9803300460d4c9389f23e6c2884c8d85761de415c423d847a32346568237192508f6701823d1bbd486687e8946a42f0d443525215864a0bc2909d0d511f5484656589b8a37f46fc3fe4bbf86962efa907c1490249483600b800d0171482e33882f2a41330640ea8ddca40f205c320882ca40b117415e4be1986e03cc6544bc781862f1a078c63d01ea03c45f0520386ee0d0a900c017001a02c25abc41716ad47268e48c80a3ff0d541d5483b9076144a8fec4f9217147ee27c83631f5947e67d48312a3ef07440f38c0ca34306848d04bb586a608a45da822ca3eb098c8ca51f38946)))) (q (q (q (ReplayFast.packedGroup 6 0xe3c5134015802a0e4c41184a100390e4e1c98015071e2004911882d103a20e41ca87f48727124c40e42f586e605341878f3e802b00544118817071e1994564877d1e0619ec40090c1103900561c78bbd002a0e4c17a886e8723199c701438f90020e3c1c88823032e1f5a1c8c801071e2c1400e84a120c20e4c244881d0ff2481c27f8b8a871f0e3c29d83910a86201c4088671103a20fe1d986671d550e3e4008391071e022440e8363107e0fcc333908b0b160c348c14d3381b643e2693cf9920bd33ce333842589fe10dc26d850f0efa3c0c3b786c10d7a11fc18f842499b70d2c32f4cd78926143a669c4f915fd32e61b6922a993b327480a8e60996f126487e4cb589f2144a5cdc53321351d6e3ad8b9b03ca07a40e88dea97372e6c0e9904e98a73e6486c466589321992608c0e104a5301626f8bfd9eb2124c83541ed83da00125f7c1e500092fa610c82131c89092e125828297b70db42fb80c721bd2ef6252801c977703148534bb3800a47dc9044baf83ce07440f48c109753002c1134ba79b02364c0ed8bfc9737376c0eb8e1c972739dc1bd8e4c97170c0c834483f891220fa5c3ce431c520f247194b839b4237640ee8d9096ff09c40d58c5296fb02f482d456581b615925b9d18f1e252dc61b0922496df3a6475683c91da92d7e005833f065a08a2585c34b16152d6626f834b24512d561459124902f136c40b4b5387a230a2599c3b308512cc618486430cc21eaa596c26f22212c9e7d4837e964b02240894b238a1e412c3bf483789ee13ec41b4b09801636c256dc373029a3cfa1cac137072921ee2258cb690ef175c584486d9e4e2cf2433c7b10d2d20e61b1883890c7410c85c485f86aa0af21cac38f072a194c277846c90ab19043f14839868e458c8b348318d9e41fa3f4cd9d1b1a076c60247e38696407a3efc34f1e6a418a3eccbe917dd1a363bf8f0f20c51a1e7818f468a673e64287401d8a66148c363801d002a20b2011c30d23e900763438391071e14cc1f88523003a008c2738b230d8e162c830868d103a0d8c186866721161f2c36d92070d211a3642f886d10c6219c42a85030c82123c182906880471fa456d80890fad007629986870a461b1c1c8838f07e23f6c346887b0fc6007441c883106960c348ca827b01121f6200ec5330a461b1c7ed868d10f60074011887701c22c1442f87df10ce03143338ca890ef1a1c41fc391071e21da3f1c86d107e064404487e290f7005443d87f18cce35b21c9c4eb0d320e4c1ca87f08a672c8c299853b0b311fc60ba87f096472d7c3434b1986de184a587c56d19ad2c1e143918095f707a40e88e0085c30b8471a46878d0e201a43cce391b2a086462f4687960e0f143438afb10f12c1e34383d3078e0f1429d8533072216747514b058fae06443f4487987220e3c74483cd1d1d1fc628484d68fa707646fd468787223a841e2853b0a6616741c78e8d07923b0a2b2c3750319005634f82f50aca1f4c58285330a860054343849f0cae481c59a4015802a21e458247d385ea148c40385330a86127c9038b52802b35bc17a88070d3e0bd42b28b270fa61a1c2998391002a0e3c1f883ef1ffe06e4408880106960d8c186837f0e663c0c573902f0fe21bdc3fc47d38d0e0e441c787d3160a0fbc30e8d68960b0bd440347d38722355c3e982f5144e001440385530722007400a838f00460fc41f7861f1a66359c6938c4f1022109c64081091f2e3f6c27480b28acb201c26585330a86196c903865716650bd61c8838f0fa62c142b28a2705e92c161c88b2307922c145964565960e0e4c1ca85650a32146c26b456587222c142b24b078fa60e446b083c7144e35da582c3c515f714ec299859c95ef0f5c84a4aab84d63e1a51ecf0315cd289e5928b270d0e35ba44dc375031521e629d8533071e1664395487781120fc2438c2671e791f4e1c78d4c8d1b14ec2a186708d0f146c28c8f328cf713dc27a88708ccb124c43b439f88a20e7a2f1c03916e10b86729847d19e50a0e17082828bc314b429b85e28b930f142aa8f548b6f194c838457586a216dc26f86a68adb15b466984751abd15b6239847119b5112e2b68cb5089632e22b6c44f089a354a2b4c467214611a22b3c05f015a2bba2b2cd631aca0f346ab44cf89ce14720f6c1ed03d2133a0f6c4cf03da3862267ce6f03ca390a0cec5a71fba17820c7c58f0b222aaa019c0370739002e0058bbd006648bc6d6819d17160ac45e686870cfa063a0cec6850d1a063e5e985771781002e005819d1781002e0c780331b5a0cb419d83e7001648120cec18f171648ec91a8032831f00cc9178dad0562063c2c28fcd006648bc0c7857b1781063e019922f15de063c19f832d09920cd45bc8b61099e2f042ba83e704a2017c2cf856920ce029c0b281db033a2fc2267c4cf00662f4c6d682b10cf62f32267c033245e15dc5bc8b6103ba2f020f0c4cf16aa07845b9454d87be1bf2267c1dd03e62d621a0c4c9098248da0cecb5b04ad00ce0198baf22be2f040ce8033175e457c5e083910d3a134c1a084c9098206842b28b7f23162eca0cecbcd0cf649045e9403380662f040ce8bcd16f207d40f981dd15a62e2c5b0856f1f9506765bc81f503e62b4c7d08b8a806717242ad889b0ab62e7c2e4818f0d3a0cfc34d83350982133c0d08bc5160e) (ReplayFast.packedGroup 6 0x2064335867710260d2c0d381a1004a207c26f849304461eac3f9863b026e0b041a987eb100709bc8ca467789c6190424787aa804b0bbc3fb88190cd614f42a286770a6a006c01284a110da054c3f2813d100604dc32c87f3177a345a436c4a109ce3f6a401c7f7103219ac00d802502f604f45bb81531a2205a424a808910052026849861885df0bbc40c474389be06541a5830910da3d62177c8290346069c17787e50e8641840a68373061e207c17b87f309be124c59842ef90520d2c29a854506c20bbc18786590fe62ef45b6881f1012453c3524809905214f429a854509c613944098809094231641d086710b3a200c33385911de52db60ca84df1886115e7ae917685df0d844148b6d02760bbc40f819509be124c6d242ef86c220a429e85350346006c2a281a105de19643f98309177a37bc6d384571026128473d83c31cd611c43388e8488af0c240e887de85df20a429a854503420bbc409865709c610dc30c8641091e0afc3de812708ad0bbe29e81a30a8a069c0d0813705720c941774c59899e139c8114c4389be1afa60bc49914c5304e78790f297a7137c288484b834606941ba8bd2908713e436147b186fe1ec434a47e19086212c3ed82770fc1210e3ee886904f2210a603c1a3034236848828e2497e7137c90b4b4d8bee0334870433f8bd6327411c8237191d02d60d181a1067e02d45a64beb8342068c3ad8be38a7a14d42cc4bd797ae086410b8d9c97af316410a8c66973b301c0ed8d908fd31fa45ce8de503aa307a5e9c0db049d2f260d181a1179236725c1c1a303422e0a5e6c1a30342374470481d11cad2f266ea81dd1b190bbe33882ee978f2e9c5e2cc1703aa376a5b0cb610fd52f066ee81d71c8503860708b64977b190c4144bad8bbe0d5c8d04b9fa37e207a5cec1e703a2304a5cac0e101d92e361c287b89717142400d80210ef6062c1ba80e2971303ac5bb87e4970b13a4839484b84ea0a044254b798fd60274404478784fa3bfa1dbc3b70f0e36ca5bbc7fd03221f525b6c53d034615149054b678fd61ff413a8c4c96c32d8469182131a712d8610c82171a352d3e3f280c5101918f619282ec8847053433882f68737068c69281a11a36068c7dd8013003607545f6815902ca022c3da8423199e34d41e2815f1a6234bc02d84731966154c70640fb8af20e6a078c63d01e22f8c07d8c42820b04143778512968b095489388369687005c00680b295d304f417f866b06ce3c8a0bfcae902fd2b3600b800d15992cfe145830f05792cd61d98eb2960b0d841348bad178d1d761ba875c87ff13f41d98430840b08141ff41c7838e094a571c37501b6061a2e5c3470b952b4e12e87b8959f026c8284acd8a120ed406b8188958f43bc37f8382956b122c6794aa989ea298a36cc4f909b61b64831456183fa3db41278f430ac2089a533c35507c1169e78486b48447190c18487aa843f087c1118342889b021c0408026802b023c020801485cf2bbc8e8841c858f15f47b085a705cd00ce2a9844d0065067e0368f7a8237046c163819f0df2050a531c4db0a2129162748520944f05240a788168b5301145ab83af023f158c1d540938b52024c2014015802a047a4d3c015236522fe00a8b76908b00545c243b5802a0ed241bc01517111f0e00a8b6c8e1300543844795802a432a2fdc0150bf5171e00a8f6e8b8b00542e24547802a171a295c01521fd0d0600a87c2866b00547e942e7802a3e8a164c0150a8d009e00a802683c3356c6ae86891a81015602a834103c214ac03282e700aa0b2419a833b02b618ba173c2e70a570d042c5805515990b9e5eb805505920d04005832d09920cd419d82e71fca058415c84a102b6489c41b42e78b16402c295803f171a3f94173824d0c42128485842e7866a0cec173815b24860bc2369c03f075118be6c282f10391152651e87b6859315241a080550d360b245ca45879e922b422a4c34100aa0782260c5e91fda119a1a0c05506822de40f8c00b03e22b3c0f28ac683e3002c0f381f116850d065eb8bc10982056c1a044c1898215ec42244c180aa0cd434d833b0b0e3e9c422433f801607a40ee8b3e85cf019419f83350c5d015602a8b78816b07a40e88b6680ab02d402a8bc0816b002c5ce4055802a2f5c005869d067e1a6c1968845034615ec2a3859f0b3640042ac861d045222fc5bc8b9f002a130426984190d361a740d185470a920b9c5e28bcd17a618ac5e4800b000a066c1c385a30ad61b4c3ca805515c6079c05a8ad2917f2de4422857b17ae167c19f861d066a09545a7806500160cb42cd82290226228a437c86f0bee17b4522486f947e17bc55a484596f22d840058844906f1a642f48b35105b2aa45318a66904700541b881fd05161bdc5dc8179065644fc01391ad22ad207619b832905711fe63fc8906902f005405291d28ac300542b088be810b0054042805285bb05c416e816890233b1463984071d19201e8dc896c9003241c2dc898a83c7078c4008bf303b634a2400c1f503ba2faa3fcc8db032a23ea3fac30704de0c4a3ebc31506fd1e665738f050d690e3e1a38798803b0c3c6e64015900200744118015106e0e3c3eb90b90f9e1d3440e8515003a124c41147d78cce207233dc30d0ccb09ec189454384fa269a29dc47d1ab10e561a38b44872709d4888401d803a)) (q (ReplayFast.packedGroup 6 0x1c629e85450342075c66f82cf0ce601c20d3c1a30a7a15146f08e4f19ea02d416790d6816b215c24a88588163006c18780b08167068c0d08bfb1bce37840b286811bbd02c6429853d03461514339866900e202c472d81d71bcd02c603881a303a207a47074071834606846cf8dd703ba363a00dc1a10346006c019874100e209cc434825b109a02cc5a580b504e208241e2884b105e21440d585350a8a0c441b88f450fe640a45e48be9016221aa059c0330c3a0c441b891268037006c3fe40b1816200ca012cb37099a3daa00dc1a10346006c5fd8be300ba0c44019802501631b1c2118b9e80bb068c0d08d1b1a4a07545f6401b804a00cc18882c500361b1c2118b9f0fb60e6a00dc31102b2068c0d3801b0de60bda019c0330a7a14d4300403387da017405980b10a820f140198c068a8314f429a85410b3a02241f647db8a7a14d40d181a1011216747dd474184de01c21f6c1a303420fb4610457389e245921f6c1a307da07440f38c1487db068c0d08b9c878b1f7413787da8067057c019405d8346068402e83c507da07640f28d9087db068c0d08dab03a237ca1e2c2f900ba14f429a80710a8209bc138825b0b16167443587dd109a0d44425882f0fc22b443e487cb1e1e1b6c82390d50d22218442d863b16ea2fa202ecc070066068c0d0815f184100ce66081a30342308460385411bd2368429e85350b3a40cc1e283ed07ca38c472a8e3f006615cc3a08fbd00ba056467d4c03868e47ea591c4df093a13dc5914bf986da3c5a5f5c5bd1db52fa6321885097a319ac6b64bcd8942133a5e2c3630fba0dbc1b6882f109621325dec5091fe928f651e8732884714f40d18545034e0dcc211442f8be203342178ac4976f40246f98dab03aa309a5d7c30d10a92eb630c87b7174f3c0c8634b8ba08a1d9210cc1a303422e9c10c8bc4808f2bbc0238128971313c41d54b8386c63d3413e873c96fb06bc45f44d18d5213425bcc5570aaa0eea5bbc2b11df52db6479906311d52d9e05183410b8e45425b0c17706820caa5adcdad08392d3e0b080d10ce115861b881fd049e070c34c83570ac20d040bb91548ac30d5c34c837103fa0cac7c5856096832fa4630421f8016087a593c4f92181174e0ba85d2873f00d41cf45b786aa16da2adc5072075104e0058db88127104c049431d8ab60c7258bc365168109662c2825895f713fc7cd43398672303a562c195234921de0ca90c48c0b0c0c30242a580160a92432c4fd17a1213e04e90ce9093065456242a980160aa22e8c5d1231116c614985b0908f12741c74841a0be1d8e84b877c8e330d841c9442f86be12a4256842f0e321d8c18b8b1690532c9c28845a78b4e1df240fc29102923fa23f5c3570bbe4192038c7eb103202cc1ab8071103d02ce1ab80b2904b02b47ad481f834a069c00d880c867f0cfc65882351c25206601287fc901b1a648bf47f789423fc2081c10300491fce0d181a504a2093c2f58b7c8fdf17dc6bd47e586921faa3eac4a51fb51d5e2528522803714f429a801b0c0316642a0c1a3170607d60fa8de903ae39720fac1d103d2384200dc1a103462fac5f18fbb03ea068c0d08bfb02ca040c04485410a7a068c3ea801b109618043f787f3176e1fda00dc53d00361d5a3eac1650206022429e801b06e61d5e12b8f79101a368c40c41f5903e2fac19281030a7a14d42a2859903ea212c1b987d50ce620943ab41f5834614f429a8599103e2fac19285410fca14f429a8599020615140d0867303ea076c0e881dd1bae300c0ac816519ce3724167847510b107d60d081a31f7614f400d88251b1207d45fc808902ca095c6c383cd1ef2360a412c1a3034e06840f48baf1c1e057c0ac8165058233b457d86a908ea46845e682151091207e5f585410a7a14d40d1859906221f961b886010faa1d5c0f487f31c151f562a0853d0c0206840e881dd1ba62d6c11b827d109d1d5e2a0853d0c02068c0d08d8b1b122d6c3078263109d08660d181a1174e07440f38c0a820702c43ea40e186064652059c5d7234102c607080eb0d3206940d38219016202cc414810302ea0dd41a183450ffa209477f880c82071ff440f80e1043202c441287e509f6040c4238841169e1d5a423c09b034a06845b68b7890831ff41a48bad0fd5040e07580e1043202c405987fd0fca0d84081880c9053038410c80b10a8214f430087f30d9e35ea40fc0e1103d086640f81970ff902c607580130342008410c822f016220a45bc8b66905308640d0822f01d6004c01080b10baa313c0d08b60845f0d5c43b421981d6004c01088290432203406387ee843308bc075801b004208645bc80e3187d086611780eb0a8214f400d81a1004217540718c8318fe30fc10c8607108242ac423422f834a06841ab85d7045d1f8633388648167004c0108b7701661f823d8c58d0f612d6e43485ef10992cc6284852081c32d6c3638b3109d603ac00d80210a4214240704b77834a06843f08b6d86ae089a5adcb5b17121f94412880d169e3c1a5adcb3101d61a640d281a702ea2e2c5ad8343030a2d925adc0eb0a120084192917516b52cc60758013004220a605880b3975a02ca409c58d22651fce3f785ef10491eae2758fda85df42a4399407180e24682012c82905de1fdc1a58819004a452482e8732804b20a417787f70606) (ReplayFast.packedGroup 6 0x3bea295cfa9159109a64a8889104d22fa413d852b120909a64a88363178a26f444883570bae2fa465a8ad50efa17ac7848269045e07f47a180431fae09541ba8ae484d32fa4605826909f2144c8fd877d0f12308478186df23fa0c4c33091dd05f22b6a605cbe9181d2f164488c0b154a2f1444885c1181722446058c15832e2542605c987137a22444a88281182a302c4824c15a32e3052610c347125d30565f4884b12e9303e48d88ed01862b12605c3491dfe25d2603c6cf1add2fa626e896a97c71e2436f917c97bb17c483a4bbf8cd229ea5dccbbf17712f4e0c888ec97a309ec13f8aa697932f740c04b9b89f22e6a4dec9bd112209ec4a84bc5832e2612134c95104d2246a5dfc27504f22a9a5dcca07050228625cfcfd50f9526f64de898896db129470a49bd92a226f44488b9f06c625d44768503018a06445b68180973f0d2c8308363128225d41818b9d8e7a40ba5b6cf0b23d5102e1cc840a94d7190c3208a6a937b26144a88891032e47ac0cb89bc8e3b1c742df4a298a8a28a229ec91b0a7a25d25b3c66924712d861a884f910ad2d2e4b5809d12092d0605e875c87b70e5c1ed478b95ca3c143c58974965f3c0c89e8974963f44f44eb4ae591da2cbc4ba4a3d824a009a3cbca3d163d1c763cb871c870f2b9c4ba41c1870e070231fc3870c7d1c761c3871c8e5b0e1c3964679870e19e2566c66915092abe05e813b0ef52aae2c68694815f0dd40ba85d906a607f40d88dc516c62d7c057810317722d12395c3ef0b061caa521c281105d289e26e89db84ea14aa4dec4df0e761d341c189749043208455749ad84f63e7a4d3c2470ef921d633489bc90d70a2c81841a186ea1d740c58147034118ce0c2863290d317dc82a4861a08e3d2484d485f89f20fec35a80cd0bee3c6242dc36304d63bf457f485986c60d24573825d1df906ce26f81b28847108c5554857a08e3d7460b485384d60d7c7d648518bee2b52426c60d15a9212e2f68ad4885f09ac21748459e1220f6399877d0f6e0dfc5e9868b188506ce7b490d4808f06cc80d8046906f0d2c8158385229120d63be8aec905f108c8f5482b8b1a3be240dc563053d1e5625187948cfb165431344578cfa1a921c3c38708ae124c40d4827811e05a46f18039004d208636e87cd15cd115e22b881a902b035c06980268fff0dd40d0818682a3035c0a84457902a1ffa1c4c4df08ae3d621c3c38710410b560df82d4870f1ffc1c383630712206a411c0b5004e0e9423348198ca600a240bcbbf0f9120160228f1c8f573ff47bd852d001a0e9a1c4c49507111afe27586be870f0e1c40246bf8d8e147a1c6c2c5101d0e2e14f91b70ac60eea1c3c7ff0d7e0e1c1c6882b0f5620d41c5909910790e2e1b1838a8f570e1c1c687ab105520561b18388901f19d45e8438d8ffe0d8c244881b07130e341c4880e8fcf199c889908a870f1ffc1c683890fce122424f8363070e21d4407c667211613fc88943878ffe12241c3438b9e9a1d841c547e7901e139c7ed87e6901f1ffc40d8815091e0e1a405c3031e6d1f9637187e48ed31da422947e78d7e1f9a1c5c50307120e2c2f684288ffb05f421947f38bda437a35fc4a50a461afc363850707120e2c407882706f217b482b47e58f92422a3f0c34b16791f7678487050e661f3c59e868521711afe3ff85070d7d1bfe25c910c8d7f20ac37f84a50d7e136427284e30a3a13143ee87e10b663f043db8f030eca206a3f0c4c7102a2cdc40547dd8c76202c88f88148d7f05cc1c6838b09721b8c3db87c90d7e19f456847db817a044a3cac08902d91bfe37f881a8e83100405a4387870e0e3432084e31f921862379c6f309511bfe280838d0712199c23f86f38ee21f2c3b240c78de6031c06189da8de7290c06289ac8dab18ec90b4681849e228a31ac27d062518ce0fe8327052208a47a18043004d18565b688de8c030a2c42f45fb8dfe417a29ec53d095a2f6a254c4ab0952199c23f45c78bee437a2e2c4eb0755166e8f18b408ac3074c0f28ddc8a8f0d2490f454589be413484d454186c60d2c91184df06fe1a14345904523f914f61b685f70da914d626e8cb48a570d248fd44d584fa3892226c2030131108e39d874d09f2137c28943ed8c2a3d32009c0130ac10f160098b66876b004c5b04015802600521cdc01315990d06009844c859f004c51342c780260b1a164c0131045096600988168433004c4d341d5802618d20d3c0131089069600983b48347004c12c41a1802620da0c2c0130f29040e00985fa816b004c2e340b380261712058c0130a8d01c6009852a80bb004c1a0403380260b22013c013004d008631983e080370fec43240138ffa0c3400d81a30342004c3ad853d0a6a2b9410c40138026006e08187fc8027068c0d0853d0a6a006c038859d011213540d280330b363c045f1830f002615140108113022a02e440c86990d8e0d548748f450ce60acc0588169030a2e7c02e8d6d0e821f82058c7fd0a7a14d400d80710b3a122401081a1034a00cc2cd8f01002602245f1811501720be440c835521d218ec0758bc50b161d043f2909c80e3068c0d080b10e822fec0388089020501c60d081a301621d045fd815902ca006c18781a700e236640eb8dde80e3006c18781a1034602c43a08bfb02ca02d40ac81a70a7a151403886730165))) (q (q (ReplayFast.packedGroup 6 0x452219c47908653796906808f01d11bfe21b86fe97f302f400d4aaf835e009a439c3991d311b9e13790c2862f05cc37342d383f609742838bf8848b0c0c78d87d10dbe1f3438b87cb0e4e19a44398317062a091455782d28f8b13f48404455a1161f1422a440b89c20fec2054de189c21f926efc5ef07f6377a5fcc5f7019a2fe267ac347061233d2166c2cd0ab52cce27e83fb1665377e06690de95ab1f3438b87cb0e4e2b5267accf50fa1377627384688faf017411541bd8a0e0d8433483030d7642e405e87cb0fa2094c39386df037a1f5c16840b38c9602ca6edd1b70c72189a3f2c4370fc908ee11d873296372c6c85c4455891e1152610c357184117761ab85dd0aae0eaa6ecce8f1d860f5461742c39ef20b0c8cd4c21a26a30826eac1fd22892b6e0fe837115b5374e1fb857907e1374630185ef1cc11f8636f87e09b9f141c41b4dcd89be3f126e5c5ed0cce1af2561c3670cd62b0a130c203004d097e12f82609b730d4c58a4db39fee00126d8d21312ad2ea61018d828ba70d4c0fe8ba90ba536ae19b83290579369e425892a8c2f185c3c14da38cde21726d0c95508ef11dc4a64d9f8a662b2a23bc3fb0bda3d1c7a6842908ee0c7c37149a1959626826cec0db223a2b8a6c9c5eb0d7936462998d8f959640744874d8d8cea1fc24d0d01d134120f680e83868a83199c7ce445786960d8c27c92230a8220f439a8f031e1e115c8fe4d8b85de45226c4c05d0aa1361e3088eda9b0b0d8c9124d8386e239e263fc5fd18fd360606a80d9004d35f61a588f29af723dc5b889329abf0d2446d49a7934e144230bc7a30c2d21c6910887084830d940df82408e970de481f9100881b13743a6874b0819330689c909a990712742874ac789ee22ca35ec4f90a661af2455c09d11b507666fe81d91cdd087e15d85b300e6087a434c4f715d908e67638e410472328a217c0491981064e0c98ac687770db443441c186d20eea064c195085d00d601a80c880b7016c0e0425f84be03ac4554aa989162aa23c2c3490f0918d6186863495cb0d1c64147ed832235f22a8c35715c90e7e2a8839e8ae303ac3f6417f86c205fa212c48b084907062b881c0968b0dd45a24b0583222c12164c3530591354e0ca8b589a7b02f45fc4d39971e24a2697c3570bae0eaa694c0cd211134962da8fc49a47137448a477589ba239a1bfc77506fd346e26e894a9a230d7c12e911099f744f448f485189ba214221ec43d0e590e16181909b070a2b4e1a48ad299eb1b7c43948d580ba0442459c36d0bee14cc361426d91aa17bc459425f84be28d413c89ea84bf09b412f8a0a99e717bc54d48ab850222ac13a89f499db3a9c76783c91d25330e8da8c831ff132e64408799111900ee01e803a993b2bc4773403b8076207485e4c1b9caa381c0e88dce8d5f1abc0024bc189ba32e256bc05f15ae08a219fc33f19392e6627b9074866b0cd411346af98362f0214ec29d19851a0e34186891dc1173635785cd202d1fb603987ed0b662e62319c293038a18ca4f0c64713c1339e25d901899c30cdc09283348fa739043e98e6c99bf0fd41f885591f8533063b58779075532d601f803b08cd321e4908f59121903d66438d3d01ea2fd2647c52d19c121ee0fe90cd011600f47e8460f90f635d42288d4e8c17182c6478ecd0c1e3b5a647c60d0c223b3a641c34f12ad2f461ec83d3185129e65e88d788b4f169c1c14a7394f229d41cc8a7298ff164c3124c6784c62202629c4991305301e2858c06843313c410c4c51893225ca627c49d0932257261fc49d12c9309e1848363105130868a283aa982b3c2c8ae4c0fa2ba24aa605c4df12ad2f4e26d894e97a30f246b04bc589ba479a5dcc03f0ed52d0633f8ee495472d040538026875f0fd41f88559075d297e1b0915c8b5b13ec8d144038b5a025c2014a599546297c3208a5896a70c34131831285970d8c3be82cb0f112d2e14582f696832d040134af7a0da2bdc5a98e888ddf36b477d8464820f1454377810696830cd43bb4b318f121b7c8ae4b178bba1972572c5d71e852b6e148880c95ab19a458b45498a92418a409c36b019a21a23c5cc5315cd1c260df8242877719a47f0909a848717dc1218ae684d322441dd826917a62542134c9bd04d213ac2848ff304d22244830878b0a122ee43848b6d130e250440989748e132ee43848987120a25d46e5896a8e131c2454b478b84d214244de88911e2241843c58987128225d4140835d15aa2db4409c81312bd2b564c3896b07f620843f98b4112351e2e8308f110a122a9c53d8a970e122db4545858d0cd22f447a54709954e418453d8a9107f60da43f98bdb017a1d7451846058206188a29ec5eb0e110eee4de82690a7a18143c584eb1e22175436383bb1122148c29084c717b2106490090071f2e47223c5c9bd04d213ac29e86c7166118161348891137a14f47888b4b016e1b1c628453d930e2544448853d06c625d42f6878a8a7b25444488269050225d4302853c90cf126c32386968e83126c323858d10cd14f6830894084d326144488c150a7a2f141348951112209ec1b189bd0baa2414888873b0e9a48b44be8515091212744af8025974a2cdc01292010e8114f65e289bd04d217544a8889106ae00a429e822f1e86010c13d8b771a592b26014822f06ae17547a18043015e) (ReplayFast.packedGroup 6 0x398605e8b249caf382c3658ee4977f199c5df4e53a3622f4c726c4f911662e6c53b4e3f835e38fa248c4910a1d38c65738e309c7f221c71f84f90a16254480e87cf0e9a393470590d9129d39364a8901d0f9e1d3424984f912ae137c2874e3f929620844a64afd95fa2532718ccd312f12f4627b8c82835f06bc4868bd10a161b3c0d7892b1266180c76f4e07860638fa5e8c1af17a224ac70385f7125224bc249866709ba1af2703c92b0e4223dc2fb825d03f60e141de89228a83124c2a04861815a17648f48824835f06bc4308d2310d6243c729891a90c321ac487891709ee142c84d87cf0e9a21844908e0b21b22462430d09b0f9e1d343e48f0f09ee137c1a588611886373448c863b0b662ccc8f2850e835f2f4428581af0d9e21ac176c6750c060bb43c5c6030cea47744378ef685db199c77b85f70bde25e20d7c86b1c0e13e47268e5706a638c42eb8b8f035e0bb405181a71a5e18ec72f8cc1127a1e2c49f4cc18606330272fc493093225f2718c6750a161b2c44c8e5f128224f42498e309cbf19a41318e629caf23fc48288f91cab1374729c4931735393627c8385128224ec80e849309ba14ca703c4f91c4a394c1aa85d521d2381c89a863b1c9a40742498ab70f9e0c0c3a690d9127d394e71291b500463936482897504ba07ec1c285f7077a2502722cd8f070d389605683530bb206ba5e8cbd1110209a40cb8e2520bd38fe33586769c73137c49a4bd197a209a4249888d005e38c633385f70d7938963be8e1d9e062c9a709c49304d12f46134819706be2f4482f4afb89e2177c57d4e1180723fba705c3550ca645043a94d61a2ee2f468b0877c96ef0d2c0114b5b88fa3582595c4df08ad038613180e095b319bc41d4a478e9a2aa251ecacb11f11c762d1871c8e4302b42ec8b5b10490a8e1b5908484230a1c1a6873504221c84151482389da208a4ecc2cf1afe0962108c7330e6a002478782108cf317cc2fa8678937f020c0af8a3c936b3fdc5554803829245a23f2c37119d11bfe27186fe8b030c646164331802200340a9431997a2376210fcc2f23760f34615407f801e2b62025c357015a177c7a18029104a419c19b833103fe370c0258b771b5a087c08a81111eea01fc07442ed81522caa159c62f05d9087e1ab8653043e44d2158c69900261bdc06c83b4840309f41318a46833b200c1ab819d0bae0acc014882520ce08046e18319171e01c41588f750b261d642c0808918110c660ce8803056620942eb8dc300963bec01442b392a6200c18c8a1311de200c0ce89b50632284c8a58b8f0a0e0d8c3f2896c845b05bc1598168835f08ac11681af066207fc0d2818b030e131406b8def19c126d6401819d063208bc0d48d8914a2284c70584ef12a606744018d2f0c7638444df89d9136a140c38f4e11928624c4283819d100634bc31d871f868e19a4151871f2171382e4018319142606746c48a51045e06a44a988ef12620d1c283894312fe19a41438647210e42e26c4c01301b236241da8ada829f053c705431992a60c644b64e0b829201726efc36f1bbd37a6037816e98433c6c1338de8864713bc61042cd811204520cec803232e06720d3c1a5097a12ec0c58189065e035c40a81a7024909261b781fb0bee033419182cd049138262fb87609007200c4a94e07851643e40a68151061e034c6f78de1a25e059a6e8cf15048128761a681fb14391c4e27787129b3b483405c80b51e51365606a91028c7b0c9c31e4d7f852204bc850423b869a08ec56947138baa09643894d3d84ba4652085cff70f76042a692c089094605c25b9c49520712cce2518b0c95f70d546bf4aab8376436c2104a49892a2aaa3d8c4950f611c4e20e841f074a100401345db861a465210cc5db0431086e0fd8d110e26086a39ec73d15cd0c660ce8803149224c448e8b8f12fe25dc28183fb06be26146f08319004521ae187837310d52b568168fa51e5d1d86891876116652af6277863b1a5d2ade33390432039292648e8309068e098c52487b89513109c6ca4803920e0d24186880313091f964bf84e1130a1f941fd897694931ccc7818ae712ed29060448c36943b17dc57d4a1b816a05a24f3cdef02cd205e1b99030823705cc781800915a2198c08d48018b22219a2f2c26b0d9a37421decf1f21f213cc69e419d92da254c1de86cd100206742f28abf13ce13946998a13157a2a2450d8817159517962f28a1313d213946928e070f6d284e0fe8d9c8bcb179450d8a1d09ca34943db8f03227a397c13b8a12943b287413b876d156d06764c583bd0d9a292427285b51a4a1edc781913d148209ac394819d1cbd29267058a4890030ef44c5898d09ca16d41a58b730bda25da1dec9531316200456a830d077913568c083151c1d0ef6367836304fa13542c78e5d1c12250c1888669077a1d447314e09802602f4829897695ab1b3c13e880106ae3824708891d128617bc56a8f1a9c2309f44778f1f09763d842d9876d12ed383e1b19186900320044c54e0d817a414a705c6030e5138261b1891d1bbe25da703cf03227a2762400c801120e43d44bb47298bde09ac73042d58cd60c1409e902d0e520b52701d0fb1f1d367669983751b39380603e802697bb03345ee4dfd8dbe37ce18485469bdf04b409980269bd7190c1a78b8a9bd317bc56a4de59bca)) (q (ReplayFast.packedGroup 6 0x144a106c9470aea25120b6ce710ea5046e3be877f1e063c3c08290d513762b2c4e8410593822b2c4f240718fb21df202bc4f91e2a015c0388999182e1df4781899b164e264a038c0571206136c1b78d611209015e78a80571df2476c78a88e304de1d1a02bc7e5069213ec08283550d32015c24484990fba362c222893f02760c3c0a9816c80af1f941b0834900ae362c49f828b061e0dc467487330dcd015e37887e506c20d2427d81050532136c531865f10ee20a46d2877d0efe02f417c80570e6201c416582471276358408d820d041e440465b416d836605b2378c7e506c21bc44c092250e663c0c593897c8fcb1f944a7480f8c9225323f2c4db23620dbc42e90fd1b4a198449b813b00391f66145830f0fc91bc626d84990eed041608291bd0de2115c47d46f19216041678a86f102091d1e27c83631abd1bc637891bd0fb20d4427d874710ae253a3a3c3510e8d1f664ab877786921d1e137865e8e0319244bd46f1a37a314c22b91b0820b23cc5b088ea805700ac082869906aa06cc75c452b910e0d8459643db8932240a0d9c28b061e14aa082c9a5020905fe26f890a820b05fc082802b1e2a04dc03b8c0b11c613ec4ab85110efe1e0c787874711f60d440d992170d4e252c31d85b316522e044a491310b220f6a0bfc10502fe255a295c153225d05fe0bf84fb237a14443bf8f0f020a14aa15dc2bb0016054a295c8fb242e077e320894e82ff0414099cf1511c504ae3658e7e820f09bc43f41059c2604140178107061a04ca083cf150c9a0c342958312820b041c27c8104820f0d84581827b1cf504160158f150c9a3bf4288877f0f123c3c36f831305f2467c4798dcd188616cc31d828b217e01dc78a8107020a026c05e806f0eee37bc15f803d15de009c671920e80df22ac6cd8996805701bc78a8269092609a418782f902fe00ac09587d9126d04ae02881df23f1014658987010ee22122015c137088e09a418782990c9a34d46598bed02ba00ac667811900a204ac3789013101e04fa0bfc4f5115205fc5e985110efa3c24589893682ff05fc0ef83130e76291c49f48a98c9a3be428887890dbe0c4c47148a59c3a1cca3ecc367027a2b0c2558da482ff0d8427a8b13027a3c246d2817f0e66136c1a486651151077e13d826f114904ce27d85110f121b7c1b088290cca22b2037cf150a16077c0b78171025a04cc3ec86cb0d320d540a9806e8fb3077c7098d768f870b9408b857b07e9054e14590bf03ee37ba037c1531a8e01bc3ec41df83be301a325c137226a194c0b382bf066243aa300ce6708fa39d20efceb90a16170c78a828b217e077c1aa81f71bde18046cb910b0c96040c1b880850f86071460841f782f22ea20efc50b0d962fdc6a489a7026e128c0ef81f71a5635e40e2912b0b39269e2448f15237a142c3658d3f134e19326a3cd211a8e01bc0a981170022371a78acf151e2e0986571814b028e34cc06d83750106098278bcf1501b6044a347c5910d1d3c5675c86f58516053417a830f073f42fc7f481c51e3e43e426280dd1bde059c09287ff007a409415f4035873e1bd401a46058c0a2a82782cd6d19aa11f46ab49a789f6269a6e9cd19127d2c3639d874d22ed080e6e983f70b32155c2aa8b0c8133080c06a8401014a0262297c9891626251a10cc52d0a5e0862453c273114d3ae66c68268816316240584e9d87ea0fdc1728aef180134060c3818b1fde2f6263fcbd9008a339a33ec375223a061a328cef51d7211f468a46058bda2a522fecc7f016219f4302426184c2445a0e3c5fd038d081674e847d1a0101c61aa85d521d219443258103040a094c310857b00e13b5e0fe8353221d1dde10187769c0304f48f045fb8bf62c4a4d0c77d1e0626826e8c4db0a8132de49e8c5121f92d4e4b48cb712752ac6089811100fa0962421c36d1ba2210a2d3c0831c01005600a816e809726bc0d7804b12a223b40ca84dd0b4e25d2025c04b12d528be42888e8908b1e644b347178f121b7c5a9404b945e3b5c4d781af12a2012c0ca836b09f626241a588450d6a25d2025c50b04d2382c02581951e2a3c143cc8ab0847f07ec12d823e849305cc57387c90f9a1f3c38b870504913c5626d879912e53c2e06689009e0b13ec43b8511019a1e2436f8d1112013c06605836b211203344a64eff815a0b344304efd89be23ca6afcd5f1f553be626d88ea9def137c4c44eed8f322532773c951032a23b276fcac711d13b5e4c389af1dae28ba558c49915613b5e4a880c912e93ace595898e9d0b354c4bd4e7b951625ea73cc4db130128be0d788ec90a70d2c42948718be221c24d7c9a3121926a616585128ec71d8c8bb49a5892626f24d1c1af134a268c26f84571221268e0d789a3134b23740ca8910934706bc4d189210a1626946918e0b1cd526964d283611ac2246a4d2c50b1462425c3be9177155213745178e0b1455268e4d189af13560d8c6b0850b09ba136c4d28e0b135139ae26d89189cc7142c57d4e579f5218d2561c13d1585394e29987649c9b13746b04cdb91ea09dc48f4a8b89be336a0d7ca8b035e244229cc539228d38fe03e80d702252a2e54581af12491f666e087d8951706bc5458e3e9a37124c8ea4cf38bee33ca545c86b0cea25347298bbf0a16395c68d886b1c9a124c57387cf0e9a2a445e883bb1516) (ReplayFast.packedGroup 6 0x10944a64011802201c40d7810d129e255c4a68549122104360088071035e043408d81bb12e6240c2fb81fb04ba0ef20ddc1bb03f6097409683bd0bee25d20ddc90b0a922402096c25d0b95046e4908919175a246a086c01100e206bc086811b15ce25cc4bd8901127a09748c2411b8fa204b436f8903023624fa096c7c90fa23c3c36f90631216251c08dc2fb15a504360d789211232418c3db8f030259004603881af0012046c78f8151029a0dcc26284c7002217545ec911504b20e5c0dd8291024a397c818810d02c623ec488825b024f06ac6cc410d9cbe049c27c81af06c608641318363068e0dcc81882f902c60df46cc8733021a1b8210cc91908aa246a008c4f90022253c4a6891112a2122c459401181b61f4436f8363068e00440b6c30706f9046e038811b11f6253449b89110bee210a08dc07106c6046a096d09b121d046e08d812b84c609bc47a411b835e0d1c08d890f127a0c1c39e411b835e0d1c17d82ef06f9043608685f703562402086c1ab11e9036e7188cfb122d00461318cda8013002400880db005e065c26e894b0236002400880db005e065c086411b8012004406d802f032e2f4a06dc0090022137414c80db023606bc8dc411b97d2143426e894b23722b8c09d883281b70a6408d81af0012004426d84df01b604ac086c50b021904ae5e9801081b7142c0ca80da82370024008807109b6137c28580db032a2f4c086ce0b1815036e4798e0b11d501c61308ae301b6052c0a382590219004614c8011035e0b04015c0db04c2044a008c00900e20a6400891cf1dbe268a008c2c100560264008811b05160c3c85f8def02d60524099411b802200ac00480710582142c3fc813300320a3409691cf11da04ac17c821904ae164408d826f02d9086604482cd0f863a745b58c00825705c4897919f06aa04aa08dd1cf049a23b2008c02b00e20b042858011061e057408d8133235e04c42668443094e17f436582190baa040c88a83e70c41046e24484f9023509360b68349232905b64dc866723062b2a008c2c100560264008828b06e242fc068cdef0266200c0a4881f01a247c2008c02b00e20b04285813300220a3409688ed0cea467c89283550d9605b208dc50f0efa3c0c478811b06c606ce7a688e882db199c743402b801201c416084f90a161fe401582f9061e05b41268257093a06ca126c0890226045406c80d50f8602e40218bb28367164428787810f121b6c36f8695036619a44dc41b386c608320b6c48911da046c1a4826f1c1e238208dcb9b137100ae00480710582142c3fc802b239e13e408d828b217e093402a816d03660d5447941b382a606cc0b8424d811205c4220811282370024038802b239e14ba015c009237201c4160850b0ff2122427c811b051600ac478824d094e05b42db88f2849b02242518115022603548eb80b906aa446c02186cb0bce2edc1268622823713e4244850b00121fe416080710662129c287811b0ca644d47b991d10c950cc60448113022a036406a89e7066248347b880b88a5f467c736444181aa37ba1b5c197129d0b060048299115e06bc37a8e1304d20024142c4f51b3e06f210dc18b18fe3402106c3490dcd06f649b8197110906a65cf8aca82ff2b2c49f416d93f646e2099c0991562036412c90c9004d01c6285817b00121fe40ca807112ae0d4409487c90f9e3c3c3a68db1208e2fcc8dc894f0c762dd412b8bd1129904a63b2895080e300240ca817b00e216dc49b91cf173501c6004819509f646c4729819512a1014624984fb1ca500ae2dc86170a1d002614c802b035e01c40048efd00a101c609484dd00e2002414c802b035e142c70588e682530a64015804b09260a6401581af001201c42db804b09ea26842884009853200ac02584930252137c00482990056268c605817f1a221ccc78486b512f504a614c802b009613d428887890dbe268c1b59089019a00244808d111e01002614c8071226a16cc2db865306aa00ac4d1836b02e604dc0258575025207ec688825d0692086c399800903520a12094c5fb11f101c614c802b009606bc03889a31ba223aa038c2990056268c03884db17a6240c68887331e121ad44b94071853200ac0258e5f13460dac27a90890a2203343c486df00e234444a64071853200ac72f89a306d63c2c8444057827a2212028c2990056012c2a089a2805700ac02b8f1500a2236c1a480711dfa115c47940718b6e362c4704051826600ae038805100560c3c1378d2c805701c4028802b16560d246c58946805701c402883490056015c27d81370a160d543298753226a382c30d8129091205b426e8be90bf624ea094c361174204a417c8aef167a30741608733065e3c245e4416d86920d8427d826f1f550146038802b00ae01440bf8457121501463a991350b6e186c0de88f88057015c015813700e20d8402885b7061e46d40b68b2d0e663c24222813b003a1e54330820d09be3bdc220898f061a1ec2106c05700a20c3c015813700e20d842db816d165a1ccc784844502761e5439a8f0f0eee122461f86d5174105b60bf8909120a2c3431a405180e20d840b68051165a1ccc39a8f091e1e14bc10684df215a2c4c4c3405180a201c20b6c16d00ad014647c8051120901c602b85750b6e302c038917712a101c60388575926e17ec4a8420f89f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102410b816c83f7000446d827717c506ee0008ef902ff0d1c27c8c2682030004004810d02fe0404004831b11f5040624485150f121b7c52f84890a2a1e2436f8001020105fe0048001021a24942448001027e05061b084fb0a2a1e2436f877d001224b447b84db0692344441482cb135e0be41238922827f002446f40c181821452086c01b0a160c6c3fc41018fea236a069c59111c903063be8f03002101360ca8ef911d222cc46e401b924a065446f4011929a25541bc88e2800301341348001009a034c43f4001809a030405b84f50022111c0bd80090202043400d81bb058a053441c894b0ff6137404e85350926199c6b0877d0efe1e0c35e831f0e621bb44a683fb21a602ec2f985f5097216ec21c843b0cf21cb437c8f81109e25241ce84a3000204fc624401b809a030408684f50022065c0a0894b0926255c26e82850a1e13bc0a68f1f21f21df46bf84c5017a1d141b5894d00361ffc4a481350746441a086c10d110d05060cb894b163a2532080c8831252249410c8a26818303040bf80d3801223dc13688fa818305fc27a804d001207ec6028011009a034c0bf800903f613d40bd810103760b1441c89570ff61754249866720be00943be878112923c0c3a2876f0db61d3c4a683b316e617cc2fa847f096e10ec43280c1027e050431f868e837720e469382908203004402680d302fe13b40cb81bb0baa124c3338025238a086c0a68f1f21f235fc26284c7017a0dac3ff8135074a1084236809b007218ec0b382f90d261ebc13880790dda040210dc493050a0a443e5877109520ecc4a641fb924a08641b188a5072505fe0bf804d005e13d400481fb11722ff446841fb809a04320bfc009009a034c0bf81c0804b128c012417f8baa01340178493050a05341b9821a821b00bc27a836302fd034e0fd80d3009a02dc27a8011021a25e44b784dd1efa124c5cd850f18e625143be84a321f21d145fc8962821b08dc47f89010926199c26e810c846f09e411b809d18c108de13c8967046b199c7a941fb809a051a0e0c8831072221a0dec89510fe22343c2888681a7034c6034147805e2254446812d8926372a069c0d300220134004850b04321b3c33381bd029a3c7c87c8d7f098a04b406f80dd0ffe208c1d28147094647140cf8ee50b922dba0c3ccf11c8211cc7194147874a339a069c04d058a363400480d30c7608643378acb05fe124c82140d3809a0b146c680110012034c0d7812d84be172c1b540d389da0dd4069818b030e131406f80dd016a2ca4018846d09120e947f78703192200bc5cd40d38276052c10c404d809a04b4069894121f234cc05e890512ea07ec48d412d825a034c026802b126e43e44a680bd11f607ec488412d809a0d8c27a8147035e04b426e817f892614cc845412d91fe04b448a414786c613d4571813b0926422c419853281a7034c004814712a2098448d414795c624bc09d814a81a700ac02680d3058a051c4a5414b85fe0a1c0e040d3809a00241ae866f15961f2c3e687270dba034c0d7828705f60b440a588f5068e383c11b823512022e6447f414b95961f4436f82c50582051e26e84930499034e3378ae302761cfc72a8928809b0044004804d035e034c0a3814b145215141de8a848297004400480d3028e01340d7814b02a30bbc80e414b869e13d426f817f0f921f3c787874d0d4e1a942d9863b1666124448940d389da3c7c87c8151029a131c06989d91afe26d401380b5010645e20a3c14713120044004804d028e24840d784f505fa251a0a3c147029625444a08261870a24120a5c0110cea002402681af02962efc49b894d11f62f3c50e414b80220984004804d035e052c1a383091a7a23e20a5c14b002109860048011009a142c36782ec828f0024008804d028e24440048011009a243c48d814b8926330471f863b0e2643a41938bd4828f0024008804d028e28c40088009009a051c28586750c061b3c5168a350cce386a0a3c1af1236336c2e5404d89da1594571826101321094263814b028e06940ab8259074a2aac0264331868e0cc2212c56515c60264262814b028e208a1decae705df304c3e4426d832e20e208dc26d0bee17b445b40718c8e046a008c071129e01c44be8009125a004441c417f9c8a363c48d407180e209a426d82ef00e20044004883902fe23da148cacb126d05fe4ed888280e301c40bf8919120600444b98859129d05fe03880111a6624fc1c6897c80e300ac26d801109f201c44a8891b120a21644ba4011802205fc148436b910e23ec57e891082ff0044134817f05df2ad44a6417f8022065c4488ab511190046177801123be25f40bf897286630bec707417f892613e4459850f12321df46998f0302fd0bbe00891df00560bbc87c80bd066225ac48d83bb12e90cc678f84f300e107ee0fd85f707760ef412e894a80e3122c03842ef8022477c015849909f22e6c49e88b3121d0b061a68915129624ec12e82fb0f710046004801109b6240c160836b005d0b0626d892d09b625cc5e984db06c60bbc49f82c112f90bbe25690f91a6602f42e38e6a858312bc14382fb143a4564735813b15c504362f686bc80230044086829186d6223a126c4f51b210436008810d04d108664418197124906ee4ab8197112d046e17f917a821b122c27c80718a1e1df4781866723fa) (ReplayFast.packedGroup 6 0xa644d140a18d32173204fc5ed07d9008634d802080070004509817b015a0c6c34f80eb0412142c3668603074a25540cc894d12221c1c2f886e918f60284001809e874b0c6c00082ff14260d3c26f86430d4a0e763db83819e06036a18dc0010a160c6c00d8381100e252c4b78a13122a0e4e66983858002284c67a8914870300041a68957032a23cc509836b9242263c4ab850b0bc90d3690d8000863f1df478180db15fe244200dc2ff00350c6e000829905fe46e47318957032a23ca17fca13035d0bde04484a307420bbe1f880fb07ed080e04484a30742080a168c59b00090b2e1d986f285133fdc3dd8114802b00540b842238112379459241e9925a161c82341b383d2079c617416d8cce124c111411d8b4a17e41fe879e8203425c39940cb8d1a2aa2060c75105ed000608080cb000204740608c5b1fde253444388e30512064c1b78bd318162c0c2ea8ba51a350476080894d020205b44a5800111c60dbc06580bd07f6437c2f985f509ba16b447d8009124a06ac08e80891b66045208ec30b11c60dbc27d81730ff6095c68d8bd10b221df43c08f091e0612e436d855b15a2422c08e869710ce198c322843c82db04040b6410b829235fa080c1010196042c0ca84fb017a0d840c08f090efa1ccc00481b310d2303a0d9c00922ba24a2085c10b0365083e46e83bb11d1042e00088db0012237c137810a8297052c5cd813b0912286c8ed410b8b963b9a080c0cb041e040427d80bd06c2060478487330012042c8ae88f6821713ec1b081811e121ccc5964101841e06ca065c1010002032c0858289910e238c4a6894b09ba064a085c0cb02020004457800902160a241658967144e2402165c7ed03263c2426e873322da24a2144c88d10fe222c43487890dbe14aa085c87d11b61dd44ed41018002032c08088af110e238c4a680c51901040600080cb115e002427c810110fe236c47b890106c20d1c87787dd1605040627c81010002032c457800902160a2413a87190e761c143a687ed12562d644bd85d505960094423895a859725cc6288a628513032c00088af001206f60e082688217000443e836313b60e4c77c8efd0e7617543a6802502161452080c001019622bc08081bd11c62554086c0e71299040600080cb115e06f40868101037a1c64399873b1e123c0c3a684450a2a47f40a1c47504d1043647888e90f0a236a080c90901ce2402065c2cb05de0b4408684f90202252c4a6836f09ba05cc223886907f61df42d6883b09723c2478180cb0c5a44dc23d811d05121be484d814285df0b4400091b909ba0434592825711c625345e8877d1e061d9477342ed9dda2442168c10d02d90b2e000810d11c50b064738a2f11b90a16422891484f326bc3cc892a84c3065427c88e904ae1dd446e849d11650436592810c83f7226422b8970821b0434130827903f60a145e2838e850b07ec0ddc4fb0376144a0fdc36109f6002447b892903f60d2426e830d105109e600087750002002446f810b02fd09860ca8001021a2c9447287750a161fe4474836317a21e24123c6df041907ee24e8926828307ec4d7410d964a0024000810d036621044af81b3093a0e3c00488f7093a050428a42379072249a0d9c0010012091c46f410b893a2392060c2370366042c0008261018109b626e880e84c3255427d894d002219242f687cd095a347c36e842908e62542060c10b046e000406042378a1600043fc810b0366255410791b9129a0dbc2dc827315b906ce0858236827f1d0c4c7410b821604fc24989868217042c0d9800911ee2404126c3470f0d06ce09f81b30216124c5b887331e060de44ba41b3800223c408583630002236c13b800911be0d1c1c087331e0606ca0fdc839123504fe085800903f60934484813f12650936126851506c21e2436f8394827f04fc28a424d801247bc6bd41fb821607ea123c83911d907ee00080090a2a237c0fd88f08217065400088f10012006c28587f911d20d8c7a68dfd0fa10406080894f093204044a78101049a042c11b84fb17a614444a5877d02e6091c4a6424d820205b6004816c846f0004471410b820246c411b8101021624445e9894d09f622ca11bc0010202238a085c20f000204045e98b2504ae238c4a784970215083e0048001021905b647d831b1249049e008894d0f9e1d3410c41018202049c0b6836109f6240c26d820f07b61442107c009166223da0b6c16d041e136c41c897c841f083c0b681bb86c22cc20b6c009125a13ec60b814186c21e2436f8b2c827f1e2436f87f4824f0404093800123b5049e0dd8001027d0406000819523b60004080819511d63be40b64101800206548ed80090002006c28587f90202464c137812682030504080894b23be08dc00088e3129a122427d85110efa05cc4a7824787f61f144a84237828204048ef84890002238c27d894f02162444244821b91662532085c4fb000246e4004801b0a161fe459282570a1e1df43bf8f030e623c4c2f58253073206ac085894d2016102c20485b3042e2a2464441418202477c244821b046e13ec1b085110f121b7c8ae8489028108de10d8101000204fc8ef848902fd086e08091df091200040ca816d11d5086627b850e82db13e42878001164a095c0ca83632372002400d850b0ff223a43c486df0efe1cc41a683990816)) (q (ReplayFast.packedGroup 6 0x284c06488e680970044000804d01120454056896709ee012c47391b90509012e0448115014602a40568b2505fe035c0d2812912d2252c1c8896a8023004405d84dd11c601444a84011817613740268b25017a004402580010a162b1416b817b23962e6a025c2990002000c0268089022a02a459280bd017600446c080d909ba028c04d8ac511d20fec0a5836321be23842f58d890216476c03a401189f213741b1820f032a21dc0c084931e12012c399915d002102ee0268001164a284c05e80bb024d04a62518a1a824f25341dd8910817700040268089022a028c05481a5164a035c50984f909ba06ec28784891436397a03ac87711e6237c1848f590c861ef43e086db081a1a5c2d9919c809b000c000813f0176013403a895b11ca095c4ac836f10d213743be883b197641ea03ac001000604fc05d804d00ea239c4a580c983fa06540fd8d890192049a03ac001000604fc05d8075129a238c26e8bd10efa3c0c0944075809a137427c800100ea23a424e8b9b032a143c10d893c80eb137400081fd09f2000c03a85511b12032404d8c4f0a1e1dfc398840b173624fa03ac49d00e9086e65d877c80eb137427c850f0efa01540008b9b00ea05ec0ca8cbb244648620bdc8e111be036e18782c880eb137459180748193175c191404d809a24548f3896711ce0db456385f7019a4122026c21b01b6137427c80c9189e05ec02680110582014402540c9849a1374131800300020984008804b171e124c0648ede84c313741308c02849b26bc46e91e5032a0e3a05dc001000604fc27c82ff142602ec489895b12b20eec17e80bd21f224e205dc001000604fc05d894b0002284c10dc91109ba13e468d821a8177000450982ff09f20d1c05d84dd190606ee1b1877d1e0620f4845891a82f7137427c8c4f0a1e1e043c486db0dbe05ec1a38263216d05ee48c8309100104fe2ec8825074a3bfc056801b1f1238940888115080241da06dc91312b6239412b885f12b103260ca82850192245c1318e84819306544098869135e24843c483070fc102ee48a894b12ce2b9c1318307171901d6572895711e60d8c0ca830706fd006e2ec8825074a02b46e240118002006c17f827911bd000e008807511c6255400180bb05da00040fe87eb04da252a05dcc0b101d01d60088001142624444aa80031782334c4a587cf069a1d344a68c0b0705004605d801100ea23c409f801100ea23c405d800300020d5c0dd84dd12de02b42ef8f43123e0d844bc8c150d6901d603a80110002284c48f80030a161b344bc86030fdd01d60088003069a25bc0008a13123e21444bc4011800602ec00880c9049a01d2064c003017600440dd83470002036c26e84fb0a16465c06440db800207f43f584dd09f6259c0fe87eb068e3c1c2f680bd1e82004c17d893a80eb01d44bd40c990b62452008c0030022032426f836b0192137400180bb00220d3447383931a45032600180110192212c16c891681930324001801109f20c7c57640c98006212c1a68966802300040fe8a1300221dd43f58efc8023000450980108177032400180bb06c23acc499800101b625bc0bd89af10be25e20bdc0010562251468c898681b70d4c05685df10323d0c0bd8e79009625e42498d288193000c05d80db019213ec576877f1e1e2c2c26e87008193036c00180bb019224d413e8d5280eb0d2c26f84fb105e213403a40c981b6000c05d8287135e012c13580c912f6124c54542d9884625ea143c003000207f41a981fb015a3d0c19582270b66002c6c1828709be25ec13e876c850f13ec425897b127a0d2c4d440db800602ec06d8287178226ba143c0030176036c00084dd158a02f4009800309f62bb43c486df09ba19242a1893c81b7000406d8929050e26bc0648966850f0004158893b1a3225aa093d1df16a5036e1ab84fb015a177c7a189af019224ac40c89731cae305a05dc00105fe23c446f80bb009605ec27a80db1dfa214c47940db817605ec02584f50002036c473871715d9036e40c88eb182e21c447440bb817623cc13e882e817700040fe87eb0eea004642588e88007036c14388e306de05cc00191b912aa13e426e80010022253409387c907f6414c6ef87310dc602f448881fd0222026c05d874b089216cc2da894f0646255a143c0db032a000c8dc88f109f223a489e87cf0e9a13748e7850e81b7000c06d894b0002284c4888955129a17c427b83fb09ba0bfc57383bb11661f3405e86dd21f210a449b895108e611c414381bf05b1036e001800114260bfc27c831b12f2247c4b783fb01b617dc1dd84dd0f961f3405e88b30e4e1b7487c8429128a261c23984710e7d0c6e0008a1300060c6c1c0839d16150e060008a1305fe0e1406d431b8002284c1b1850b06361b3c1c0878b12ea383487c438189ba13e466b800114260e043be43dba0a6245a18fc4f9063d000e202831b0006137c1ed8127000202b41668d1a87b7142c202831b0d3e1b34001819511e223a41b18f4d0f923c3c1ed86030e5223721edc34b09be1a9c2d98001015a37147ac801a8007101400141a98cde06a21c8c48f0721054e187815284770c2411d4365838618ca023d1c7008d086626e8218847f0d9411f43bd89fe339218cc48906310e963909192841302a476b41999a6621aa0bbc17715b5012e14c804a82f7) (ReplayFast.packedGroup 6 0x219a127c00106120d8c1ab819d09d6199c27f883921160e443e586db1302292412b84a501122c0408981150b520bba119c001033a13ac8308a130faa098413689870466261c2c6830906c6093c7a682858f961b6c433897c84db0c241b1866709fe172c84583910f961b6c4c08a4904d628da130c00110da0672127c363150a02fc51f423386c62a0405f8a38843723dc122824f00020674119821b20c24084130826c846700040ce84eb0942133c7ed8523098a131c13c8233120909e61d08b370d521192119c36321161f2c36d88390cce0c2411982571492267a127c001048a0674275824f20421f548308363061209b4333908b0b961f2c36d827904d629244f64279942a28445068a011c1227d2136c363143227fc05f89f084c313fc2e58391142e09ac4f7424f848a0d8c10d824f1336267c333908b06121f2c36d826114922652127c21b049e0986000819d094213ac28e84c50112044c08a808f1b39093e48282338612199c41c876504ae1f2c48486db1491086e119899b09fe086a119c50704650916000819d1e223fd484c84f309420912126c5d50ae6339c4028bd8848b23dc119c9030722241210dc99b0722266210cca59117a0644108c211136619044db42118c862782079cc1f193203cc07a41dd83ba32745788e810d0a3bca0eec63b0eaa2bc4774868b1d0506be7a687d10dbe151a0d0c581063230946ec41978002282413888cc82db37fc76881dd1c91054607f80f717c9051e1f18032825b36ec018411d8a120682081c48f0d2d037e28081730dfd037618580d78cce0dbc87140cb869e0df43f184af042102fe135824480b30004418405189ca37aa025c001223100be0c888388023199c5f08d6c80130a5c9014003953200060048011032e000c00088910a162e8c02881fd06ea00bc4418059110a2b2c3e7874d111a051c24980af0432222a017c0090022065c001804b112e00bc0b6889080970024008819700060144446850b174600044488147164e124c56487cf0096222a028c0090022065c001889100a206bc06580bf00a206bc0048011032e000c000889109ea225c440839109260c244478abd156d032e0a88880817f01440d780090022065c00188911102225413585ca80a3002400188ae8023000c05f869f000226f427a84df0012142c06588870ba2035c00880af17fa2492008c003017e032c443800901ae253400081fd0a1617441ba8ac10d3e26f426f894b07f60144492835303622d8c02c8103052209543e480dd01be2ed43988acf0021014605f80030d3e01444de40d7817e000c34f89bd09ea137c44380090a16035c2e840cb800602fc34f89bd09be032c4aa40d797fa06ba05fc957049a03ac00080bf0012142c2e88269239a035c4888551159208bc0fe91711296010c5a2866709ba364a06bd1cd049a13e44a68bdb095a22ca05fc957049a03ac4aa800104d202fc065c12d129902fe26e921b129502ee679824e802307f41a985d316fa089a004c0cb0012035c0fe801106ea09b402cc353162a053418782f524864232008c01100b209841c688e08023004426f827880b3032c00480d70a16170c06d40118196002413080d70176004447988e302fe2e3c1b18ef9017d0046065800901ae182413080030466346400884050bb22d7c06d8947110a206402c8dd28023032c130836f00120a640088d608177032c130800901ae142c05d88f311c605fc57d83630eea047205dc0cb0012035c28582611a3202ec57d86cd1672251a05dc2611a32086c05d893a8437032c13084f50012035c1b8828b061e05fc674883512e105fe34c81770435032e00180cb050a0984492836302fe38e46b0417f819624941b182610002035c6b084db002205fc4964285850a032c441893314862492142c0cb126a032c49289330002486c49484dd1b4d032e065849304c1032e00180cb04c220e41c489568197032c136c6750fe209820bfc35709de09b2065c00106ae032c27780d702fe09b6136921a82ff098441c800104c213e44a584dd0a6a1df43bf8f030e8a0a1c6d040cb819646f40bf894f0db2255a065c2611072035c065824d00021014119894f069a1824564805911c5032e8ef817f050a26f44a780cb12ad0a16130883923be13e4288877d1e060984565893723be13e42888261050a1df47818001050f035c1b881fd02ee154411780430a7a1d3a142d1df09f214443bf877d0e8a3c0c4aa8477129509e63b1826084db175c6ea8d2e81af035c130c00304d1093e51a85ed145909360018886832717dc474411d95b2238205fd1db1b46238202cc36f09f605cc26d848b086e064c42e90891926016433680bf0239086e1a9830f03ee054c1458d97217e2aba107c4790dc5014626f805083f722340668880838715ec17941bb8cce47720d2cca918fa11f464f4195a1f640020c0c327242905ee47d81ab1249052e0278b24828312dc21441278bbe370a087c0ad0bbe0d5c7a140d781ae349c80e40d78282244205dc36f1c9901d61b881fd0112042c03a80ba819307f41b88013101a035406c80b505b902ee087824f0386017203ac0d90112128c0858d8107461aaa028c4f517f901362778469085e1192025c74d0431004626e88991a72477a001c011000201340448115015a012c4a58001000601340448115015a))) (q (q (ReplayFast.packedGroup 6 0x148c2508903074623e481687710f9628f21d1c30f061a39da1cfc7ed12010cee1b788fd0283240448286670281045e7d38de9022d0ae659b84c70cb5002e19d800b05710e7669d8c9702fa33da1cdc30d01950bd6145881705ea05341cf43938ab2157c3134391a35240021c7c287037e0caa1c4d011235d0e1e1a590ae870b01f40e6438387d600fc1d643818d3247fc89a846a84031a641aa8b1506e614240ba84eb0a7e14dc2d585af0ce247fc89a84d708d60ee45a58019039900060008200833b00040ce418f8002063a1bfc00114a10db600085c086d700048374365800227ca1a7c001157d0d360008a828657000453e43278002277a18fc001150d0c6e0008a9e863300044c2431780022a92184c00111dd0c1e00089d285ff00044e542fd80022a4a17dc00113f10bbe000899c85db000450742dd8002282216cc001120d0b5e0008960858300044b642b1800225fa151c00111250a5e00089768523000451d4287800228ca142c0011575098600089e884a3139c25080b50259093e09b865308d105062f683b3092a0502047c08f021245aa123c36f0bda199c0a0c4fd0d8a1f2c3e687710dba050423f42459d1a3e4463940338d361a74019423b837e24ea119c3251b51086e0008942841700044c641518002262a079c15101e506be000891c8267004c065c00112a50326272850102e60fec57387c90f9a1f3c37186dd0e0a0322009c001038a26140e280cb20c24084009892f128208ec48d40cb838a004c49780cb06120d8c09984a1094a25f44af81af130e1d046f941af92be25f47fa86c7049a25ac6ed8872826742644ba81af130d032e00981c5125e0c241b18349131223b4283864302e6086c48d813312821cbc065820b0e3d04ce184813312fa09bc3ef4133821604cc4b585bd04de2bca10dc2d312e907160e2801283d301b42bf41c586c6422c12387d0835315b429d8d6c826b02242cf40239302381c4a240138026008c09a81a9131206a40e28b2f0f6d071600089850c12418c3fb897c83530c241a3860906c6199c27f85cb21160e443e487cb1e1e1b6c0d4800113061fdc4c641a98c861a8c3088690826b00044988013004624bc3048935175a1fdc49640238026008c03a8001130a0d8c84587c91e1e00044838001131a262c7ac872116f501d600089308047004c0118933125e0d8c33384ff21161f243e687cf1e1e1b743828075126a23dc46f834b0e4205cc0f489290942139c5e684e5098a1a94495863b07f611a43718135025e0324486810f9b02235403e8112819313fc15185f7019a10ca03ac509179a24d45d6892c8047004c011890506120d1c1b1866709fe422c1c887c91e1e01d448188db12162f346f58643098e139487186a311fe12542d98b3711f901d62848051979a240a011c0c90e420d1c087802300a223b44c4896b0c86139435287b71e062b44789838723ba17ac48d810b03fa0dc47b682511b2a03646c08365078a4322028c721021e0c241a383630bd223b44be898912d605cc283864109c620243ef86a512821edc3de87bf1e123c0c36d874915a23c4c33085eb00a2098c48d81fd06e225d47b682511b2a0fec05e80d9038a0d9425c855b201a10d409d85b1137e061408a8621013602a4205895f113e1aaa028c489094a1a5c2c8895e8047043c011872100a20d8c84587cb0db61c9c3e48f0f1072199c184834703522ba410d807504ae125473e402386c6422c3e48f0f0e420d1c0118c871242139448a421b928e1c8c49d41a991e61c8c473405186c6422c3e48f0f09fe0e4430a898300a225a2087c30920c2284c33a810f03523f6c26c891b128212d44c441a986121224250897d12ea25044c486412275043e184836309fe422c1c887c91e1e043c26c84e71eb2260a087c4ff0cce0e6c3ea8fdb1ef6122425090e3105a190c41f8ab28193261c27f83910fee2602009c24504360004064819d09d6043c2508933046624bc0008933033a043c2508b010cce093c00986751256237c49489230bda0c0c09e84d50ec206a449381db1481093e1b1908b0f9a1b7427f890d1256237c5ee892884670d8c1cd906114261f547bd867504660a14527423386c6199c84587cb0db6098459a8926821f24bc000819d09d6093c49984ff06c608cc087892b125a237c18b8928846700041b1908b0f9a1e8c36e84ff033a243449588df17ba20ac4948233124d093e1b1839b20c2284c3ea8f7b0cea093c5278a6f050b02fc511424f8c060d8c333908b0f961dc436d824f04c217b475d83b3149602fc510426194c229341818a48849f29a45368a65206e294a009c001033a128408580128467129458040c984660d1c18480c9130e2e0c4ba40c980020c240ce824f09422c041b186671072172c84587cb0db609841358a4904ae022432d85230226045426284cb017a02a406483db12290326000819d094213ac6c080c9025e19d4234863b0d52361c34842618002172c184819d094223c458389450216098c48f80138026360406c8083076a0322127c00106ae0674275824f130e09844af84a501122c0428e84f3050a0a1c089811501b216a4355428790de3c4c3e686dd12ea246c5ee896a850b0d8c4eb89d104db1f6c8294261849e261c2c6826104da17b44ba426d86120a1478942618b1a0c244ee8b1f2082) (ReplayFast.packedGroup 6 0x2e8c1b64237873202ba114c4850962120a06bc50101ad08763338268817f3c0c3b2826880df01bc43e40af817e239416b80af12ca087436389630452439c3994229817e0b5c0578965043a1b1c4b182570c6a252210ec949017e095c11b8229043908de05f8257124e20e44af4229817e095c186830f1a9102fe16b9061127202bc4b284eb017e257c33585090a3e122411b894906060d7410e84ff0452438c1a29190817f0b5c0578965046e2524830893906060d7444485090d8e02fc4b183750502257c0c58e0f02760c548ac4237815e259416b826d177a258a057c0af129108be2398d5c81c33dd464640af81c2222434f8f2d12be08bc1b184ff052202bc4728b051a32244c49c837103fa45bc4d640af815e2564148805512be13fc11780e11112256c410891303fa20e441b89271b7224e2057c2fb12c60a444af822f01c222244ad8797122602bc11b42fb92be08bc07088890d3e3cb48b9895a8523257c11780e1111200bc13a8667211d08be07082d704ae142478f89390d3e3cb4181822985ae095c2848f1f1272222413d8e0e81c30b5c070893920c2239428382570d3e3cb44af8667061a0d7a070c2d70452095c81089130d3e3cb4070895e8453373c472835d05ae21b4405895c843b19d483d8d6c83ff3f945cb41cb986e03fc72541c9822a044c05188b0836b09f469b41978196086c14b834b1739010e1a682ed0085027603a83470195010e0a8834d04160da41b5837f01d602742eb8043045615440cb8dad03960c4470f8e17080e0a42021c37f0bae0d5c5a19171008608bc11481c903fe45ac1888bc680870dfc2eb8dad0086087477d81b9064614c429681390ce60c4465e8e231c2e3884228831e832f0c4462e409d86d603ac0cb82fb016e02740178b7f0f7640140da8bde85f710cc17d436b86da03ac10d85d108d6175c334847706d611b223bc1fd176a19f2236c1af037e2cec14b446b843603ac0cb80b7013a09a4337867518d10da60a8834d04160da403a821b019609ec0758331866209a21b4c5d509e2382c8ff821b073618ec15883690cd203ac14b850321c6123c134431f8cd20c7a04ec0eb013911561928254869b115410542ed84f6032a0cbc27b032d02761a6809d05d9115e1b682a288ab06741514337866e4482224cedb1dba1834725442f837610ba223c1bb1ad911162989230888314e4812443d894a0b3404483a3022510ee3338a70887324cc0d5899e886b13ac0ce43798a72400216dc2db06f110ce03a80cb04ea03ac2e58268813b0a8c04e82c0823f0a7c8db811e885f3aac76983c91d2d10a67328e670796308a010c3e11ec2008458b434d813a00ba05fc913017e258a148c2fd05222e441a640598c12016210fc21f23760f641e78ea2884b11a462b85c4884712f46dd4421a1622e12206cdf91c0a11f4675440ba00e00a2204c47108e6344a1fec59f031e35e21fcc4e3175d0fb645a909f07e90a161428ab887c7158c2e243db946a2a6c4e68aa7169a29fa1e2d0b107523c745c443bd897e22721ddc01314b10ee62748a4517b2131c85943b5897e1e321cfc9c514562a445468b4d14e90e06368818f1da907163e28768804725544c382850046054427584a1038a093c2628bcc850b0e7c4c088f1050a14241c08963094a0b2a1c0c36309fe0e041a7c48f086e1f9a142c19d050a2eb41a7439f873e14041b08981038a25e421b848f0cce422c3e58771205a0ef423f894502760ecc187816f0112258a1cfc48902a214041b08981094a10dc333908b12c61f2c3b8847f07030ecc4bc4023931e0544186801300460c3c1c08bad13010e0609b84a11a4a05c44b189790dfa125473440238fee008a1afc36316350cee2758a6684d70854017405180a204cc0288609033a1b340cc818f0cea012c2cf8ef480a3182419d805104d6163c2f790210c06167c72c433ba0c20144810860919e6180c2c7859f0cea2efc77842d9a1162a5a136c2d712920b64028826d12710b6683082d68597148c7f5851c8577167c3688e5c84db0d7c05f42078cce2b32101c6ab0403011408a418d8a12196a0bac3630fe501c633383bd0ee63d1a028d0210c12180c83089170bda19d45b38edc805f014401788db05b205d4481906111f224140389041159505d616c802f10da236a028c90511f605d448582d9005e236c2848bad00a105d6480820311f60d8c47b82d9005e236c284817509d61b1c484818d20420dd43ae887f031602f414086130fe616cc1fc8380831b23d410188fb06c623dc16c802f11b6142434c83550d8e242405f88f906e62c5410082070319080e47d88f705b200bc46d85091202140c830833d11f2240c181866921721f243e58f0f0db6186448584eb06aa0f8428f863b20f1050614582bb216900be482836f21161f3c38288fb005e0e7c43f402f805e0b640a089090d8e23ec4858361236a080c48184e70942004c09b8bcd120a1314480908b08d21f2431d8f0f17163f0427285b311fe0ae447e84950595080e16c802f02822424363890b11f62eb448241418676050447f808906de09b448041418c120b640a088fd094a02241da820312050ed61b7890521161f2c3b8902d077a23e409d816f11f60c3c009414186de05021d1c109002900be47d83a311ee24140e2802f10fd0e8e47d82d9120a)) (q (ReplayFast.packedGroup 6 0x1aa435690fb1f06001488a90330bfe0f140408aa30c1610e2096c029232619340028e49197e0a8422789b281230c4401c8165000205d40ac815f047e385426284c909961e441348827025a02041e18341154608442f4809106b20b7c1418ec90482050c1df816c848311cc2388d16825b385413484c5007213a45c087a70dfa17646738dad000a04b412082110bd20e0c0a18373079a3b22120c46906f20dcc1ff81d783ae1032096c4e9088a110409683ac847f05947f88000847738b471b83c71c9d081671583cd1c4d07e61028e8a82eb057c0b281590002000c284818b06ea07e40ba827b18cd05d60b2800102b21dec05e850903160d6c1ba815f0006049438181f905f209040ba8b6d20c208fc35f823b12f2308449e423f8a122db4830865b047d05d62848b6d20c20be448b891507f605d448f865b0d7e08fe3ea84d9047d09060af816502b20004001850903160dd4440812502b200043bd815f02ca000c38190610a12062c1ad877b017a0c44121865b0481090e28483370a39090612083f911861c244694241918a1c2446b423f847e08ec48c8855124108fe4b9885512f508ee1218821047507e60af816502b20004001850903160dd43bd81250e062db40dfc887129625344108910824b057c0b281590002000c284818b06ea31943bd40038a12062c197877b010620542118124800300040018269061e0a8c065809d813a0be40c7c27b232901de27f866706bd000e000830f0265000618883310546000c0ce807d010602240ac816502be0d4c00083350262469c37e8f1d00ed00060b2815906620a8c044819d000204c47ba86fd00ef1b2c33a804b1d823bbc1e38e9e80030cc4151808907320cc4151808300fa067400183450196022403b813f00020aea03bc3310546020c03e819d00060d1404480cb06c6059415780770b3e0e0203bc609008604bc0df400386620a8c03b802b033a056417c831100060d8c0c782ef04c20d2413783f906fa0c9c39a81311e1e169c86a8099060d063e19882a301120e6403b8311000608fc0ce815902ca063c0fc83ff063107e665581cf1ffe094c30e8c1a831f063c0fc423f82b20d8c0ce80831b0204c410581bf04de00ba0dfc3f90561000e1888331054601dc015819d010602240ac816512ae0cac16e82ff073206fc00180bd1b0204c418b8ad50635000e195802b05fe0d9c12980030bd6141436187c91e1e442486a831b05fa04c455841f98b3e1b4465783fd02fa34520dfc56f039e0b941b9831680ef0cc4151808905f201dc5a881bf06560b74143838f04b60e640fc870f0e2a08fc12080bd0bd60674365833e837f0cc4151808905f201dc0d7821b033a0d940df83631eee1b44304804306960df439c8711073207e2198c0eb0196086c1ae82a304f60cc417c8075029a065c10540af87aa02ba1ebc3d7015d0f4e1e980ae80f301e40574407893602ba1ffc495015d0f9e24680ae87a30f4405743cf879e02ba1e6c3cd015d0f2e1e580ae87930f2405743c7878e02ba1ecc3d9015d0e662c880ae86e70e641b9434f86c60d3a1c9c3e7072505061878140849f13bc12743f7821238421facff503390cb684c819c80170cb400543838ab20e0a19dc33b02990fce19b91fe83ab056c5a74033806607521f1c6fd187a06821e1c49f08463daa1d9c431096610b21b2c26f04c60d921d5c2e108e611c467c43998812343c23e8ee8835306a458741439d7e3ac40a18d088727128431c437f99de0b8423a8e3c86e7341c75784751d6d027e2c7827f013d0dae1ff80ae86d302bc24a91ec82ef017c3598f7308b619541d38cb51e4104be0d782630195049e1368fb30c49047e13d827f04ca28d2050cd8104a501360bb80a1033a3c44044859f086a1bf40268357024e047c057812f170e09f430180bb19d905de050819d1e2202242cf84350dfa01341ab8127023e02bc03e8083068a05dc33a842e868b01746c08110866b017419a412f833a3c44011404d824e028421a819d06ae2f3404484a1010601f42628523068a013412784670c9e1aa40dc812f0fad049e050819d1602102c09341c9812e0442050c1c9086a02840d085dd033a3c441b485790b310da605081c9033a3c441f883688393044c050819d1e220722112c429015d0726252819f003f167c1364019803e006407440a18392028422e8224839307240894225822a10d41ab80ad0b5107260e480150229072608a843506d600a41ab85a9015202840ce8113084610940e4812f1b0107261b58357014210d40ce83ab044a3f6c0e48bb2814310d41ab83ab0b6601cc1f08029033a146408a80a30b521164050436b886a0d5c1b5845d214a16a408a436b886a0d5c08a80ad0b52118c3298169029e0c420d0c1a107ee02ba1b4c0af0b3e0682142c28515410d360e88df0868b1dac1f183a6829b06740a64337886a13ac0a64323815e29e46aa431f876602ba18ac3151ef503660448b25094a0b3406c831f0d562d5c022889f0c410c7e30e857f043d0c562bf90e50785085e33381ca842700bc43c821318aa085463842138426085c6db41cb839635b217dc6c70d6d087e1fa821f015d0b5e1c983ac8523159c5b5826d87e62bdc057414d86aa1a6412b826d061e0dcc58a90f9029a02548d6833701c509b634f804300b3016415142578546) (ReplayFast.packedGroup 6 0x1bf4050802901de19d41878013037903be014815902ca06a46b682690026037e18781ba814303ac134807700520be40b2850102b21bf40d486610cea1aec1af830f018a0d1c49540778052000417c808904d202843ab86c701be01dc1c6894710720c3c49a4077869601da06fc269110e02063338080814302241348029014203bc08681650052022413480a101de0a041b082690a020be418987331e123c0c58880df217103be17c89550cca2e9c39940df88ea34d206bc3df07ca1caa050c269112a0be4443827d09aa221418781c0810344a44a6402982ea028406b802900020564134808101be03bc0c788e9037e068c47841bf813e238a0c7c2f911e6238c1a5818e81df09a40c8894b037e255c27281910eca199c6f587cf124a1c1418789370cea04f479780ef189506fe0c8894d047e25540d1c6c70ead037e050826902ea00a4000816502be222c44683fb110e148c06f88970d8e061c44a40df8846221c43e834b09ca037c0df4081814209a40ba8029000205940af80b70102222c446888710fa068c44a8f110846225c1a584e5175a06fe5c581d70c7637720d1c887030f09f411a40818052028405b826902ea035c0408087000205640b2815f05f2068c0c388e911c606fc478809f86c6027a0dfcf110541068e0ba8029011e028413480d70102021c000815902ca057c0c381d703222534062848f1945061e2738dbd09ce45c4047826907be108c23481870322253406281bf034a19d417181a32049061e471827b030d035e37e80d683af253c4758191111d02460488407111e06444a740d7805200040b2815f0846035c0bcc03f04860ea206bc1650002108c0af8b49014205940ac800104d2148c0ba82f9047a075c36380d702f1075e0b28159000205d401480a1047a09147d08269072246a42f4830f1f4e3dfc1db837303ae0ffc70081f9050e29ca0ebc2690122075a11ec52305f209a4141830f047a05e436388e30543199c479867711d508f6134852307fe077c36386750b3e380411e8287832222120efc2870322077c4ab4287911e190444b428384d2148c10c86c70b3e09861ff83991d8505e62cf809101a63b0a050c029000205640b2815f0112020c050801302f2108c37e824307761b4c2f482459d523a541e38ec88487139c2b441ab87923a520bcc32d009a167c05887bb0dfa05e41b98661088a1d7c1d38227048606ac49990f714ad090e5058a030bda0c7c75a42279b9236d41e38dae82f31eec2cf8a5b154e1e8450340b18b1e008a050c08902ca056400080b1061e01f4041802902ea057c2918423235e169c0bc8261044e073c2cf861f065a09146e080a10dfa19d401782d10212090c13781bb073a379c67c8e3d0f5a326a121c675177e255c5f5839e844f0a0c121805d19c20d141a98621044e0ddc15242838cea06ec293802284c3148c3b382610485035e1ff80d684c3108c291804d00ba33841a98aeb1fe1091602e8ce11e49090e33a823d037600bc1378e4a847b19d45df83991da502c6000816508460c3c03e8083011200a40ba800102b205940af91af0b4e148c12180910dfa19d4058859f01a60dcc43a8ee88163090c04886d30dfa19d41da80b1039e1d9c30f823d1022239a11ec05d0212094c11e899105c226aa058c0911d8602c404d8ea107920912058c2410161090e27391d88483360422640b182f22d441bb8111012a0aa4357409187fe101c4ee402982ea00040ac816502be13a40148089010601f470a84c50a461bf412088e300260c3c8d780910cea169c12c809905d2050c5a8861b0c3e10fc05842418002059470a84cb0992131403e8083011213a40ac815f04820cb409f81070b4e096404c82e902860dbc2d98469022218ec04a8243061e004c66189570d461edc78182d90eca2b9c518424386220ddc15382ad06850906000816500fa020c044815902be02420a1c4210f1d024670a84c51fe2024412c8107a35e1e4418840918a46385426284e90f1e2e143548469216100a6048802902ca00040ac8143020e06444aa894d047f0dbc04f4107820e05940ac8001005202440a1888d112a2e142d98b18820f05940ac8001005202440a1823f112a041c5c285df1fe1041e08388a6847f06440b6c27f12a9050e1348e15098e2e147b285d90a9a05b40a1812d825a09c4017416d830e03f4096c107110d02460148165000205d40af809116da148c1e184c7170a09a47b2855f07d6199c09686c70bb219347f18f671c95050e6318c4708e6317a096cb851fe2177c354864d1fc502460ba81651e760244474802904d21bf418f83ff18de03bc650409182ea21f2014c175005221f41348165000200a44468175007205640af812d0dfa0ffc18f809102fa3412096c88d0a0a02041e18f97111e10dc24786670eca1f2c3b8848102fa328a014c03902ca00040af82f9005206444a680c504d202441e1894f15aa123c06b89370c8e0c3c49240918e061bf41ff831f194100a60b28029061e0244134867523d902460ba800102be09a41ff848f078623aa014c17502ca000404884e905f2148c28e86c709e609a4333812d028600a431d90e30d260d8c3d489c70d0e25520a1c64d1c8104b6000826902be04b41e183fe825b05940af8159062200042118791104e024429186c7076a00e40ba812d1f42)))) (q (q (q (ReplayFast.packedGroup 6 0xa5c105834b0131012e02c819d0196027402581510da2163c2cf827d1cb9012e02c819d0416010c01780cb0696086c14b802b06120c0c09d813f16f602741cc80d1017a03340d781fd223a012c192902f1012409c56b87c90f960ac403a8f0f0db604dc35286950c76456a068c21b052e00ac184850501960d8407b8182813b04ec02c821b052e00ac184902f0f9e1c14730855a81332e0c0a8402b80b2032c009805903320a5c02c802b035e2b9c3e886df043606bc0658059033a082c1a58301025e1ee202cc09d0545010e021821b00b201d404c845717460c3c17a40998086086c02c8075061e0a2c0998371217e053404c80d0829b032c02c807504de0d8c0a6820b05822dec2de830d070d04ce02c80750086086c0cc83090266032a0cbcdef032e052416785a70229065e187828b1bc20c941594133835e0b4c14b405980b20a64099405981960a8c13a85cb0631010e16281970086082c0ce8058832f0c640658303032e0c2413784d4832f032c18180cb034a0a8c01581af04ba0d741628196834b032c13a83490602383c18c40f59cde39941e48e6681e703cc07a417f9aae35341e48d6482ef30e41e58eac82db0c7c751415788e6358a0a9c23b040a0f241e98e34813b0e6c17680cb1c320be41518269013a053418781478416086c1ae8196828306140a3411f8536332a07fc94f046e252a07bc7050f9e40ba076d1a903b903867a783ac81bb068c075800b094a095a059c955032223c203cce971d560f2c61b403b9aca0f5c6a6402181660cea005c2ed04f612240d180eb094209a4005807911c6140406e89248017002c0b681a304f606fc250820901d60e6413480ff00760084070864d1e2206c433391a91ece400461d40e184f606fc07b8ad5126e09c4187802f03e20b22010c27b037e03dc0708271004103860d1827b11c5008656a802f126e0d4c0a0400b8042038401080eb001600ec0d190bb2392446c7f78353037a050407240e1861e06f2010c36d0942002c01d802100f308d413d827f04e201e432389f71e2224ca03cc27104f605dc7888a04804301e45fa400b81d6115c07584a10076068c00581a9114606f4010830f01c246a4800823f02ae03b415a8d2081db0a2c0758fb116aa316c07640e185160c3c85f80eb0d320d540fb81531f622e52010d0fb0bd240043638ffd00421ac431340218d8e13ac17d838b04d9002e250800b0bd213ac7888357023e07f452e9145037a15c435483710041002e250803b0016047c78891a9037a0c3c1a9828b01c240047fe826c801712840bf91a9034a05740ab800b01b606f20bfc17f037906960de80db2466007201dc0eb02c2056c0b282ed094208f400581a5045e088480391a9200208fc01d835301161c0c5b28b43048e21ec1998240848f13a408f85d90eb2145c30342418dee06f211fc0eb114606f4812801c844303ac15f8dab16423c34110832506a61a02110d0b50379069611e80eb05da09a4250816502b605840d180f702da08fc15f8f3b21223f645c08221216a19d40d2423f81d63cec075839901ee3f645c08f1123524004652423d85da12840d180eb047a03dc07e816d073208fc87d85e920023c4479d8b81188908fe07582691e76329c10c8f1103f21bf45c0831f188108f617684a1045e17a46b5823584f62962117c2ed01d608bc08f8f11114508be0d180eb045e2e0479d8b64845f03ac1ab887b06e206f206bc0d71295082607581d683f323a40c8894c83830c7c6ab415f8df6057a0d1c27b034606fe1328910835309ec13f82711415068e0d49061034606f60758eb8836b00040b441a981d6115c0d1c2ed01fa03fc830811d0cea06ec63c8039186d05b613d816c82ef09ec13f8aa082eb30641e78e3282bf402c179400d801a0eb20acc43d02ed04960b2815b0711043e37e819f022503be104810e81af239c0c8888a81a7199c4de40a195de2d1c2cb8f6480ef18242cf831f0b1e3a8a037c351005d00c61ff831f048d00a62c788948003034c037803f00ee022c0338003005200040ac816502be09a40d480a11c2a131401881a280ef01bc01f80d302ea000c03b8029000205640b2815f00fa148c1da842302f2041c09f82590b4e1bf45c282410c3e264469b8d35079a34c2037c0d302ea000c03b8029000205940af8dbf00de0cb437e80ef0722035a037c15f02ca0004014800301a636fc0ba8077024a1afc78884c71702193457c806f189904960af8165005201dc0ba8125061e034c0ac81a384d21bf433a81a881a705d40018077005200040b2815f0eae1b1c21180d31692049418788eb037e168422341258bd2035e0df88ea81a70594000800308461d5c3638089010e05d403b802902b2057c1ef82690352111433a8525061e13046ee81a2800700040ac816502be035c069877b0006049438140d381ae06f403b802902ca034c6b883ff13c606d44e441bf8896183a06bc0890052035c10e8d6c81af059406b8675037e0c3c2b781bd005236b47dd41bf82ca0fbc0dec02902b205942cf808907ca09a40d484450ea1068e1088d75045e3362077c0ef1ab635c41e38d50831f35341e98d6280631114291830f075a1b1c2208030814311141d34077814201dc0148165129a1bf44a883ff063e3562077c0ef079a0f4c6a540ef9ab20f246a740a180ee) (ReplayFast.packedGroup 6 0x17ac265831d0826025412980ba826b17ac2658e411cda3a8411c8ca3084e28b412981e50826001207bc00101ee3904736837b1ac503de0098089012a167a06ace33078e38a204ac089054a00ac26280830c3e0ccc673813e808f0a9403e808900563dec26280010106011c3b381350c3e025400980d519ce069407b8333027f04dc12140f79cda0dec6b940d5812a0a940048047011200043b3903d0ace00146b48e4706f607446f64095808e0a9401584c7055200240448001026a187c1968767074601f47bd84cb098a020c4ab8095027e0c5c0378fdf207a1e744ec8253177e03dc1ff8eea812b000445d8205054a1d9c0d2833304fa39b2023c089008e020c03e8f7b066a0eb422280011e3a0772023c009005612ec26280890106025405280a30486011c09b80050133004c0bd409580020cf42d34009854a01f4044802b1ef6020c0888099012a03540a182ed065a002410681930489083615284c50c3e2f6445d820584860b8c09b837880130aa426584c9098a000455686370c361bac5ec824302aa04dc1798247001208ac1ac41938326044404c80d5011208344a88911040a2532106c11105da00ac1b78143017a13cc26280890106004c09b81b5048604ec09f8183005e3c24399820c832700ac088809901aa0aa40c988dc85db044404c80d500fa02247bd8603026a0914130c26110dd09167678ec7079a3a9a0a1c2450112020c0a1804300fa3dec2cf8334848b02240418143008601f47bd8335065a0a9404480830286010c0888099012a01f47bd861f072209141dd8f251b820b44017409982220a9403e808900563dec15484c50002020c07482ed065a0cfc30f8bd901320cc41c88245077637bc6e2809d22563fea19fc02b00fa169c0448f7b098a0004041833702860cf608586751f090cde04c8331066b0a0c199c3ff080e25f2198c0b504850bb603e800101060bb445f8def05aa0bf6026835522490bb6000808905aa0134161c7bb0b3e07b2076c3e70c0900ae044802b05da0a8414c82fd00020b0c2c180ec86570f040768f7885db0efc015428784ca0b0a015c02b05da000404482fd0542130c73680431c8209f4141ce8d1d420f24761427d83ca001420987d2805700ac176808904fa0a1c1e382fd008638a41bd8283063e101c54e422783ca07cc11342138456084a00dcf6300350ca6645801a8133026400d414d829a006a050c0a10035090e121801a864f2d2400d415982b2006a18dc3c30035036606c801a86330e4c00d4317968e006a189cddd0035050e0a1801a861310f400d42b98572006a183c3b900350c0e1de801a8603108c00d42ff876a006a0c6c18d00350b2e165801a85fb2f3400d42fb8eae006a128c2510035047608e801a85eb2db400d42ef8d7e006a176ce1500350ba65c2801a85cb1f5400d42e398b2006a170ca4500350b7e19e801a85bb2b8400d42d99e22006a16acff100350b4e830801a85931dec00d42c59fb6006a160c65b00350aee7b2801a856b146400d42b38942006a158c4e700350abe252801a855b1b1c00d42a98a12006a152c52300350a8e290801a8543147400d429b8a36006a14cc4eb00350a5e274801a850f006c13e802b1c2a02245e682971c660dec143823707fe2a7214bc0431d110a1e2038a8e8507101c54a427d8002399c00d8e1501120f1c00d800101122f340218e648057358c00d802b1c2a022400d8bcd008609d66ab83c71a9900ae1df801b1c2a02245e68043005506d60da816a84e3358c6ab83cd1ac909962f0804d191d095e304859e84930454089821f034201b420b857f0c15091e00d84e70ddd090674b8c3707ae3b4a11fc3d1186d08f6100826c847733fc68183c91a1508d66a28cd108e635020a8c6270c4a044c08a81e902a2087c5ab84a3082108be0d08aef17f508a67da8b2484433f7c100c03f0401086e8418af50c4d085e33a8216840b0ffc18f86670bee081464a420b80aa036a102c36f0a021b143e587cd0ee21b7423f8229096e1ff2059c0b31129049e0bb8f39024d070e2ce87c7038507fe01f83c483fb176401741f7918e08dc46541f1845600ba0e2c43707ce07120dfc641114106f61d5837e8363042420e8402835f3a4476683c91d4906a60bc8d4c826704cc619419d833a30320ccc1991c5105de0bb8e98834b38ec71783c71ca102be0578e8d18520f3c74440af834a02bc1e58ea0834b30ac1e38c2c831f063c748419d9bea0f2c6fb413382663a4a0cccc19079638ca0c7cea5079630c20bccbf10796355a0a8c62503d209b20a6c4a501f60fc20a3c329064a3edc12a86eb100504ce1e58ea682630f2c681412f963e278a07bca7b152e27245038249146103be7548c3507963a52068c3d7186103365038a0513fa264c16a89ea81971aa4807409da2560afc8d4859c81331b4c05a8178806f153c2a98e90805b00140168037185101d61e88bf080b30d24017403b80762fc2025c5790585010e7c886d3022900ae0c78d64803700ac00d80cb052e01640ce820b0696010c017804b035e04bc57387d10dbe0c343dc404b861e036c18681fe8057032c00980588037006c097809c8037026402580cb00b20674105821b00560c24021802f00362dec4049027056201d409880ee813b086c065830300b206740a340998436032c1818059033a)) (q (ReplayFast.packedGroup 6 0x44402981b10c6e135c5ff82f282a308041d640e185660abc10090b11e3a3dd40b082bf002603844aa40cb822609b40a88fb3001e1882006c2af02ca045405582b3075a3f7c1878b5d001a06ec0658e5b1876079c6eb4167850a29fc5538ad51399058e1df870b0c490386157816302d2182c0898fb304da0abc0b4860b0c120804070416382ce058c1578169035e1c3430541698c120abc2cf416382c6059e1c1860b055e00fc1d686091e9d058e15781630bd2095c30581670c223b446b2816502b60144685821102fa076431b8ca482cf182c386809282c7013430482af02ca0b0a0a2c277005d03e6157816881a30514068818f02ce18e414b8fdf008a2f640b180f90545058e61880d11d4a0f3c76240f9828a03440c781670c720a5c7ef8045083e134c6188bc302c63a9463b8d6701f207e20b3c16718620f3c1598ec482cf03447524163856a088408a820108b20f7445d414581a230c476683d11d49034661e814501a23b320a2c145187a3b320a2cc311d220f64762800d08ba3b6482c923c801b3dec0068ffc81fb0acc16e8f7b001b14b400640f387d21b4a06fced3019708fc75540938326390a039c59f1d5a30e41e88ed4803f0024087821f00e630b400f85591c823cc40ed8dfa80e7045400f8201021e087c45d80ad082205d4039800501260f3c1358c30812709ac7524073803e159c08a404785620a5c7c8401f834a002402580ae801f003c8018047001e032c0ad80330ed6007a023c033001e032c159815b236e011c13481dd056646dc0ad81450462073a023c033001e09940bd807b047900ce30f800f01960acc0ad91b7005309b41188241033e044c10e400f81960ad414d80290c3e0ab407e82b30066024c039816102ca0acc007916b008e402c848875a808f05fc0bc804716420afc10c875b03160b4c1ba918c808f06245b2804680e716cc039855d0cae18c40078fae812700a40658033056603f4156861f04da03cc0b38093082a17a406f824081e7402c0b18c08812f2d0c7bd40938c3e09a415982ad0912059c0498097061e19d40dd8240812f0be430f826d201609a4156831105a6025c10c81e2812f199c27f88628127059c1598097061e296404940978cea073a049c26d033e03cc4434033821e032c159802901fa186c156861f04da05940b08083012605e40198a59057e14a459f82bd0cea0a3c0c2403380fa05840b285b300e60ab415a829b035619d422281d10ce2075429f90350b4e235404b803283a3161431e8b3f002506ae0b081650566186c156861f056a0a6c0d58013030b020c03e82bf23a214a40c28bb1167e16241978b7d1b2a46320d5c07d206a0a542d388d50026025c19c91c281270acc2d98073055a0ad414d855d0cae024c3184197832e332207ec0fd0195064e71983c91c5105e676881ab1d5100a60e880cb0052167c13680fd856646da014c179011e2ee40e881930b3e05fc0148ea318ea390c07e81f9911a0c7c134402983f20f24719802918d907e66358e29005303f401441d39d563b4c1e48e9682f3074406581d302f22ee42cf817e82f3355c0bc8bf11a9a0f4418c8d6483bb09b42aa8f550cce01e20e9c193019609a415a818903a2167c0e4c0f7037e05b2049c09303923eba0c9c17b03a2032c0c9826d03a6020c0b290eb03d9074e0e9817b03a2064c13685b300e605ec13280cb00aa0acc0b284d1009a02c47688e4307763e4c0ec41d382f607440c9807d04d90746143905904d21eac37e8c3d039f199c12040cb83a2167c06581ce83a3032c30f81cf87c6005a0d2c10f002d032e5dc81a5236e0ac416a83010195069630f81a4837f163c05941b9832224420d2c143043d065e66383c91989064e100876a82f7187c2cf415984d2054e18f83ff1d41005e00b828281ab035472041438f560f8a09fc0f7022e0c7c75e41359fbe0e0c0248170823f09d46b1411781ee17b405940f783f22232063c0c71129024606b81d7046e17a404882191d3503b614e811e802f03b407b8e8e801f003c00b808a81ef0f1c75140ed85060f341e98e8881470164392409585b62232023c1df037e075a015c13f1cd9002603e80891ef6000400480470bd6025401582610c4210442cb828302a6089c09f402b800202540f680470bd6000400483a304a600ac04181b90f7614b47b68371022d00ae05180890002002403e802b1ef6025402385eb055212ec26280f70506054c09f82270b2e18843058ce7056e03b455340f780020e8c044808300fa10440ac85670c42182c05680a504b222fc6f791af225e2074167832504aa0f6a051c095008e17ac0008009074601f4044802b1ef612ec2628083002603dc2b380a302b202b40528259117e37bc8d7912f103a0b3c22a90dc81ef05fc141815306f604fa051c0470bd6000400483a304a600ac009809500fa02247bd84bb098a020c07b833702b2028c095815281ef011c2f5800100120e8c1298013012a01f405680a5032e19d40958f94812b011c2f5800100120e8c044808300fa025446c8fdf0ace02b405289d904a200140e787a504a603dc1868bbf03ca074c6f340f781ee04ac70c40f7977e0d347114095811200040238009074601f40158f7b01ee04d406a8095000a079409fce65078e399a04ac08900fa00ac7bd800100120e8c02380f7026a) (ReplayFast.packedGroup 6 0xfe05781a11ea205ba01ac007006a1de40248fe7000e0bfc1528021026a22ec30f8f88806b007c0b8803f06410086003801f004200d400b8047058a09a4138815301ed00d63d9801f06d209a2016c25d11010086010801f24023dea010c0210d7230f43ac4021803e025a006c30d060a2302005c0b7008208a405c4007800e003400581850089002e003800d055e0acc005826900420544136402184d2006e33380d280170034134800b0cce0abc61e8319000e0acc00d867505a603dc06b81d7063e08dc744401b855e01e2005c0070076001c006801b055a002a00dc01b000e003415782b3004246dc40d832900150086003800d055e0acc14b817b0089006e00382af0351001e00d816502c2003415782b3000e1bec33a844505a63f1c7b387b30059001e003801b001a059413482b30cce39d401090070706012a010c2af02ca09a433382b30e36056c6868161199a046473a84051d2e074c01a83911dc1001e00d800d02ca09a415782b30042010c00383bf2352199c73a804b8d063b4a021c2b301e609a40ad81651e0a00ce13482af0566199c73a8e971c9603741bd81f680430acc079801b001a05940b082af0df619d422282d31ece0084016c17f032e03d40bc81d70d1211447474021855e1eca00ec1311ad9006e006826902b60abc1598299055a0b64151871b055209341c5801b00420cec31d801d01ae03dc0eb83fb063e138411b8bab038900766ab8cd502fe11f42bb812d1c95006e1568299055e0acc151824d07161c6c0b2815b001a006c00e87b30c4e189402986b1058d0076156829905e606040328f6107c2173c87d865d05260bc41b881cc803709a4157867500362e4c0c48d6c803719d413488870cce0374725400d855e0acc006816502b605840418033003a0a6400d821b03da2de43d9819503860154016401b85b20bf400d8021051643ac00281ed005a15ec2b0402d8cea39d46a18b93177d0076157800d0066058c159802d00860594025801d00a61ecc73b805596823b8a029c0f51f7205e2025c033055e0acc0168043001a0594041821b00a600143d98ee50bd2016c73b4033855e0acc0168043001a05940b0815b055a00cc2f4805300960c743d98055000a03b421d805b1ce633f43008a6a80b719fc0f28e4880a7043c0294055863a1ecc0028e7503ca392a029c5e902fe024c07a817906f62962019c00d00a600b41578033055a0acc0218165010601f40b0801d057e021402d810f012603d4310817900aa1a240e981d9088a15f4584405b857e04447ff828d00b9015603980f4803b056c0b282af056646a41c88007204a05fc04980f503a60dec5df801d070a0bca029c02d055e00cc15a829b055a0acc021800d02ca020c03e816102b6015402d809923520e44003902502fe024c07a862103a60dec0298bbe81330afc6d58f25036e3704222810f01ea074c039c67f02f1016e15782b3008617a400983bb01fe3a52016c00d010601f40b0815b055e0acc430802d055a016c17380050132020c0b0815b02ca0abc15982bf1e3a0aec2668401235e169a02dc161055e020c03e815b02ca0acc08480a504b2016c45f91af024a133422183250142051c317809d0eb5016e0b282b30bd20eec1448e4917de39ca016c2af05660b8418384c5049a09643c891af0cea17a400983bb177e3b82006c2af056600b400682ad049a0fd2006c2af021e045401680ab055e0acc02d8221075a111400680de80b70abc016826d001a0512016c2af0566010c065804b00b600b4077405b80b60abc15980430196012c0bb82ad0775016e15782b30086032c0258177055e0acc02180cb00961d9c30f813301a2168c2a582af0096066408987b300f219fc112815d061e048c5df8b6904c6016c0ce402d855e0acc02180cb021e00b41568176805b0abc1598390801b0abc08782b3031e00340778ea9186a08841e88ed0801b0acc157810f0226045443084050cfe0eec0168f7504420034039402d8c1209b409387670c3e0a440164045937a199c0c7800b137a0abc15980d3008a072c33a82d301ee075c27f831f069e3aa40ef8641139d034e15780fd02d1011600589bd055e0acc06989bd031e0abc159829705520b4c151867500f2037c7ba8fdf0c3e0114068822b042600bc18f8bd711a6190446b40d381ee075c27f831f069e221a005c2af056600ec0698193137a0abc0e0800b129a423c4bd4193937a355c18f88c911a62eb446b403b855e03f461e803a831f0acc0c291a9055e3ff40c78115100a0e44136418f855e061415991a9204a3ff413486670722037a0c4c1c1040d061615782b3052e0ab40bdc24d05450086010801a82af055c6ab4175836630640f78e4280eb355c03a8d6481db03b468e413196b63372091ccff02622f9a03dc48f111d01ce6118e6707a239ba014c0730246057415980292006056c7ba826903d60bac03d4151853e111403d412380e600a40ad80fd04d2023633a807b8cce037a039c02902b60acc08a8045075a14c40918f9100f6044c02a8069011a0f7415a804505ae01ca03dc07b0a5a0542014c15b005105a661e9059048105163d98078806f0514011402d81a209b40028199005a04cc0cd8037042a15ac38e85bf0c5218ac3cd80ef0dae155c0d6865882c7019c0b14111857a0afc1a98ffe80a7))) (q (q (ReplayFast.packedGroup 6 0xe02b887c8003001c007826900060004443800d01662a6c5dd89cc801b003c00c8001110e000c00e80870b1e09fc00680251ac90036134907d01ed0006001800f003a0064000800704d20c3400680b3030e03da006c00d1a8900963da8cd502ae09a200cc6fd003a003c0018269000e167c0e48018803b003c0018007055e09a437e801d0b3e00b200ec2af0dfa003c13481650566000c00383831f8e401c0e48cd50dfa0e0c0038269039200742228d6c803b11f40f0400f800e00240b280890b3e0384001810f012605fc07a823b06f62544003859f021e024c07a837b001e01dc4e3813d04ce09cc1858a77145a280c1058a56801f001c54d8aa703e605b2001c00700060024044805102ca167c087895501c2024c0bf837b01e9000e16480610552062c192889b0006001c00782f5003a0fdc01282b30d9207fc37282ba804b0aa444d8007003a097c007826905ea0b4c37e867503790076003800f05520b24030818b1136000c07180a70466177c364400f8552226c164818b05a6000c00e8269000e003c04786670cea08cc12f8e4a803b0aa400382af0595000e001801d0552226a00ec02504d2001c15282b3055e007407980330b3e00aa019c71b054900ae15282af0059007615282af0566009413480070e3600ac1c18fc70392111400e402d800e07240bf402b852e0c0c20d803908320a9415780070b3e165c045800500ca07d2012c0890049000e001800901120594003859f1ade2e4c1cc80bb0c063b3a012c0070b3e02c476a4003854a0094003826905660abc2cf80030df6117c2228fc7027e0abc1914003800e0abc2cf800304d200b40af802a805b001c157859f000609a45a8875b212200ae1cc8650804b0aa415182d305be001c0018297054a03cc33a80331add008601d807480270abc0094017800e005c8a68557002a195a00cc6fd04e1005e298912c802b0acc00382a50d920c041274013800e167a008c309003d0036668823508ea0efc2a6872b1ad9001e008801511c6005c00a800700260034157894b0cce0a941568ad112ae1f243e687cf09ca1b74382894b0a0205cc4a680c507f610ac107855a802f0054008801711c6001c15782a5055a0bfc009800d01d600443338297002a2b444ab87c908de3c3c00c85d90572106410481df072e10dc271848f08a5006600382af06020a5c009800d01d600bc0379109129e0e840128bcb08c9005e00a801111c6004c040800c802b001c00b8013001a00540c890c70fa21b7c33d4015802a00440098d7d0bb50056009827b001900460098007055e0aa417782c10022021c08e82d30cea199c765848f1306253c5bb89188023006400382d30cea004c00682af004200540084021802642ec006401985a6004c0068001042d004e00382690612004c16982e500560c42009c00704d20c2400c830f0026254200cc00704d20abc19688ed003225f44c489411012254200cc00704d20abc1808009164a23b41848311059a02f411482b105820bdc6ce81370992132c27981b508d204ec02782a71e560d6c0c187050f9e06ec360400d800e0abc006832d06120be40108019061e00b4172803d0f521edc01a88eb007e1864479403f92ae2efc8684035800e0abc1968309004200641878b25017a00d43e787050cea0c04166800904523cbc2ad813b01f246bc0208def1b0201b40de83af1dfe04ac066825b144900f678180358eca23ac0828bad242100b600382af001a00245928309004200641528301059a08a414b80d90056088c05483af00da009c6f78107001a008400c8007055e0a5c184830f054a03640a5802b859a0abc00482291c7e080c0d34019800e0b34157832d164a0a9400485e900320a5c1dd80d907da1fa48a98f8d03410066003830906220b4c157832d0bd22c94152800905421324265801901b21c841d283bb06b2092c3f44019855e0024114807f01d2006409c8de28043001c15782a505fe0c04166800904520c241968b250562063417b8d9d015200842ca8593029a18740a0802b1b5a0c44009814f0216255c07c81291b02118c03587e90c8626c452a8a570192287a015c2b1026e4702010c2b1000e0abc0048229164a0bdc1668301031a367416084f3013602f419681a123e60e5c1d8846100da07a409480b501d20c5409d84691eae16cc31d835b0cce422c3e487cb0f9e1cc478787710e0a121c2ad84b709561a8420789d4801b008444b802b1116001c15784e5110e0d2c0068301175a2e2c6f5888f0c76220c09b8312801b221c0158021000e0034169887c801b0d8c27f834b1116139490e800d21721f243e88f0f0dbe1a9435390d506fa16cc017887d05520b0445e847718cd00ae443802d0056001c333830d0cee223c09b831a805b008444b402b910e00ac44180070b960ae413781fc8057221c01088bd061a0d8c27f866700f6438a010c007002f0ab417d4007802e001c01082a5005a0004057821f0c3e0ba402f802a805b30f437e900b000e007c010814305d2067c7bd8ffd0bb2071c078802f110e00b4117402b85a207c200bc007054a0c041568035007e010c0b5832700c6005c1df832a802f001c01f801f00420bfc15d8043064200f41808327054a0ab400b8159023e00ac04e80d50122068c3c94043803e43c40aa806700c2056408f82c901ed) (ReplayFast.packedGroup 4 0x220a005c009000e0032004c005000e0b54002801f059a002c2f180090452001c02680b90492008a005c0050012007c114830102260b34003800b05620bdc16a804d1b39002e0028009003e08a40898011059a001c00781b50082002c1168def055601b41f883af16ae2e2416a400b800a007c16680130012044c00c800a8027001400382a90595002e002800f036a002400f82cd008204e409091990022044c11482ff0026002c18b80e90ab20c440038371119e0302009c0050012007c00781b5059a010408980ad01f60eba007c005003e0024089813b0b160a9405e801105f2001c007863b002e1aa44e180cf1c060a64026830f05ca0a84279801306c6016400d803706f9006e1b187330e6e3c2478186db030623ac081812e802700140048113017a001c0b38bbf0891003e00280090226007c166800f00260fcc00ccb570299004e002800705a9003e0028009022601a4008801f04520c440a4802704020532002c2af000a004c014400d8166075c03880f6800b001c157859f000e0014058800d000a006400782af000e06fc13482d30119003600c82af033e0b24087800c80330abc0078020800b0abc00290591da6043c10e4005855e0acc007826d1eea05d4002400f82b60072006c269000e072438d826901ee001c059801b00ed)) (q (ReplayFast.packedGroup 3 0x1f3c00590c71469002e0048007055202cc00180c715be1c143e7901d04d1000e004800704d213241b780030016221c44a8d19001e1ccc6c2802f110a036c006400f801202fa005c0090016003c140800301ce09a468c893d020213248d580a3068e036c495400f80060434005c00712f200240018bbb04d1000e004800704d20aa405980f7022e000c000c0c506de00140038f4d05b61f3409d86dd00020dac1d983b108e6337c763400380120aa407b800701660dbc0028269110e44f43e886df0016025409d8003000205bc187800c801700240be82a901ee001c0598887227a1f4436f836f04d2002c00a800d872a) (q (ReplayFast.packedGroup 2 0x9a427984c709761314000889502363c4c3e686dd001603dc0fd803120ea32c4656888b0d92123c13c888e801700240018cb90003002400380030c060aa4072800b001a030c2f78c85001209a4006800b0bde0aa400080f6801b000c0dc800b0006039c48b400b8012000c0038269055202cc0638adf0e0a) (ReplayFast.packedGroup 1 0x1400382cb0012001c154800110fa238c478809f11d1000600480070006180c15480e5000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28266 : (runProg 6 (evenMask 217) (s28266,get4 s28266 0) p28266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h40 h60 h63 h64 h76 h78 h80 h84 h88 h96 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s28266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4148 u14 14) u78 78) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),Z5450,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z6799,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2835 u127 127),Z7612,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4754 u14 14) u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1221,(R Z5666 u107 107),Z1221,Z1221⟩,⟨Z2212,(R (R (R Z7074 u40 40) u80 80) u104 104),Z2212,Z2212⟩,⟨(R u60 Z3060 60),Z7720,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z376 u40 40),(R (R (R Z5094 u14 14) u78 78) u103 103),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u20 Z1418 20),Z6162,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2395 45),Z7355,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3463⟩,⟨⟨Z748,(R (R Z5174 u14 14) u78 78),Z748,Z748⟩,⟨(R Z1630 u64 64),(R (R Z6490 u64 64) u88 88),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2614 113),Z7490,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4171 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1138,Z5511,Z1138,Z1138⟩,⟨Z1975,(R (R Z6828 u64 64) u88 88),Z1975,Z1975⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7640 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z273 u14 14),Z4782,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1327,(R Z5734 u96 96),Z1327,Z1327⟩,⟨(R u76 Z2281 76),Z7138,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7769 u40 40) u104 104),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5113 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),(R Z6314 u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7405 u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5223,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,Z6542,Z1749,Z1749⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z7511 u64 64) u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4314,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1170,(R Z5561 u103 103),Z1170,Z1170⟩,⟨(R u109 Z2116 109),Z6892,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2958 60),(R (R (R Z7660 u40 40) u88 88) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z307,(R Z4838 u96 96),Z307,Z307⟩,⟨Z1358,Z5954,Z1358,Z1358⟩,⟨(R u109 Z2316 109),(R (R Z7237 u64 64) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7796 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z534 u12 12),(R (R (R Z5132 u14 14) u78 78) u107 107),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1498 93),(R Z6354 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2517 113),(R Z7435 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3632⟩,⟨⟨Z962,Z5256,Z962,Z962⟩,⟨(R Z1815 u107 107),(R (R Z6608 u40 40) u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2758,(R (R Z7542 u40 40) u104 104),Z2758,Z2758⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4526 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1205,(R Z5609 u103 103),Z1205,Z1205⟩,⟨Z2181,(R (R (R Z6974 u40 40) u88 88) u104 104),Z2181,Z2181⟩,⟨Z2999,(R (R Z7684 u64 64) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z5061 u14 14) u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1391,(R (R Z6070 u40 40) u104 104),Z1391,Z1391⟩,⟨(R u45 Z2334 45),Z7311,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3341,(R (R Z7815 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z5152 u14 14) u78 78),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1556 29),(R (R Z6420 u40 40) u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2555 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3684⟩,⟨⟨(R u20 Z998 20),Z5296,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1852,(R (R Z6723 u40 40) u104 104),Z1852,Z1852⟩,⟨Z2781,(R Z7572 u88 88),Z2781,Z2781⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4154 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1095,(R Z5459 u96 96),Z1095,Z1095⟩,⟨(R Z1945 u40 40),(R Z6806 u88 88),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2840,Z7618,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4758 u14 14) u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1278,Z5698,Z1278,Z1278⟩,⟨Z2242,(R Z7083 u88 88),Z2242,Z2242⟩,⟨(R u60 Z3067 60),(R (R Z7733 u40 40) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z380,(R (R Z5098 u14 14) u78 78),Z380,Z380⟩,⟨(R u60 Z1426 60),Z6242,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2412 109),Z7367,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3496⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5181 u14 14) u78 78) u107 107),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6502 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2626,Z7495,Z2626,Z2626⟩,Z3764⟩⟩,⟨⟨⟨Z35,(R (R Z4182 u14 14) u78 78),Z35,Z35⟩,⟨(R Z1143 u88 88),(R Z5526 u107 107),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1998 u40 40),(R (R Z6840 u40 40) u104 104),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2893,(R (R (R Z7644 u40 40) u88 88) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z285,Z4806,Z285,Z285⟩,⟨Z1344,Z5772,Z1344,Z1344⟩,⟨(R u45 Z2297 45),(R (R Z7150 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3195,(R (R Z7773 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z5118 u14 14) u78 78),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1486 93),(R Z6322 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2498 49),(R Z7417 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3578⟩,⟨⟨Z883,Z5228,Z883,Z883⟩,⟨Z1760,Z6564,Z1760,Z1760⟩,⟨(R u113 Z2713 113),Z7520,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4346 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1174,Z5579,Z1174,Z1174⟩,⟨Z2138,Z6925,Z2138,Z2138⟩,⟨Z2965,(R (R (R Z7664 u40 40) u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z315,(R (R Z4851 u96 96) u103 103),Z315,Z315⟩,⟨Z1368,Z5978,Z1368,Z1368⟩,⟨(R u109 Z2320 109),(R (R Z7266 u40 40) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R Z7800 u40 40) u104 104),(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R (R Z3312 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z541 76),(R (R (R Z5138 u14 14) u78 78) u96 96),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1502 29),(R (R Z6370 u40 40) u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,(R (R Z7443 u64 64) u80 80),Z2522,Z2522⟩,Z3642⟩,⟨⟨(R Z983 u84 84),(R (R Z5262 u96 96) u107 107),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1821,(R (R Z6616 u40 40) u104 104),Z1821,Z1821⟩,⟨Z2764,Z7546,Z2764,Z2764⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4538 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1209,(R Z5628 u103 103),Z1209,Z1209⟩,⟨Z2185,(R Z6980 u88 88),Z2185,Z2185⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7698,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z5065 u14 14) u78 78) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1396,(R Z6110 u80 80),Z1396,Z1396⟩,⟨(R u109 Z2357 109),Z7318,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3373,Z7821,Z3373,Z3373⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z5158 u14 14) u78 78),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6430,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2578 49),(R (R (R Z7464 u40 40) u80 80) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3707⟩,⟨⟨(R u20 Z1002 20),Z5305,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1859,(R Z6779 u80 80),Z1859,Z1859⟩,⟨Z2786,(R (R Z7577 u64 64) u88 88),Z2786,Z2786⟩,(R (R Z4124 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1102,Z5477,Z1102,Z1102⟩,⟨Z1957,Z6812,Z1957,Z1957⟩,⟨Z2853,(R Z7622 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4762 u14 14) u78 78) u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R (R Z5719 u96 96) u107 107),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2247,(R (R (R Z7110 u40 40) u88 88) u104 104),Z2247,Z2247⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7743 u40 40) u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z5104 u14 14) u78 78) u96 96),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z6278,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R Z2458 u64 64),Z7381,(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3512⟩,⟨⟨Z785,Z5208,Z785,Z785⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6518,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z7500 u64 64),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4212 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1147 u88 88),(R (R Z5536 u96 96) u107 107),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2002 u40 40),(R (R Z6858 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2927 113),(R (R Z7651 u64 64) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4816,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1348,(R (R Z5817 u103 103) u107 107),Z1348,Z1348⟩,⟨(R u45 Z2302 45),(R Z7169 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3202,Z7779,Z3202,Z3202⟩⟩,⟨⟨Z495,(R (R Z5122 u14 14) u78 78),Z495,Z495⟩,⟨(R u93 Z1490 93),(R Z6336 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),(R (R Z7425 u80 80) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3613⟩,⟨⟨Z927,(R Z5236 u96 96),Z927,Z927⟩,⟨Z1765,Z6574,Z1765,Z1765⟩,⟨Z2731,(R (R Z7531 u40 40) u104 104),Z2731,Z2731⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4426 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1196 u88 88),Z5593,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,(R (R Z6945 u64 64) u80 80),Z2156,Z2156⟩,⟨Z2990,(R Z7669 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z323,(R Z4857 u96 96),Z323,Z323⟩,⟨Z1382,(R (R Z5998 u40 40) u104 104),Z1382,Z1382⟩,⟨(R u109 Z2324 109),(R Z7296 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7805 u40 40) u104 104),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z555,(R (R (R (R Z5142 u14 14) u78 78) u96 96) u107 107),Z555,Z555⟩,⟨(R u29 Z1509 29),(R Z6398 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),(R Z7447 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3649⟩,⟨⟨(R u20 Z990 20),(R Z5279 u107 107),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1828,(R (R Z6622 u40 40) u104 104),Z1828,Z1828⟩,⟨Z2772,Z7552,Z2772,Z2772⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4628 u103 103) u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1213 20),(R Z5641 u107 107),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2197,Z7004,Z2197,Z2197⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R Z7708 u40 40) u104 104),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z356,(R (R Z5069 u14 14) u78 78),Z356,Z356⟩,⟨Z1409,Z6126,Z1409,Z1409⟩,⟨(R u109 Z2363 109),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3412,Z7838,Z3412,Z3412⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z5163 u14 14) u78 78),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1590 93),(R Z6450 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2590 49),(R Z7468 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3719⟩,⟨⟨(R u20 Z1006 20),(R Z5425 u107 107),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1866 u104 104),(R (R (R Z6785 u40 40) u80 80) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2797,Z7586,Z2797,Z2797⟩,(R (R Z4136 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4166 u14 14) u78 78) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R Z5495 u107 107),Z1114,Z1114⟩,⟨(R Z1971 u104 104),(R (R (R Z6821 u40 40) u88 88) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2867,(R (R (R Z7635 u40 40) u88 88) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z244,Z4769,Z244,Z244⟩,⟨Z1307,(R (R Z5727 u96 96) u103 103),Z1307,Z1307⟩,⟨(R u60 Z2254 60),(R Z7115 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7747 u40 40) u64 64) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5108 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1471 29),(R Z6300 u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2467,(R Z7398 u80 80),Z2467,Z2467⟩,Z3543⟩,⟨⟨(R (R Z798 u12 12) u14 14),Z5215,(R (R Z798 u12 12) u14 14),(R (R Z798 u12 12) u14 14)⟩,⟨Z1723,Z6534,Z1723,Z1723⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7505 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4232 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1158,(R Z5545 u107 107),Z1158,Z1158⟩,⟨(R u45 Z2095 45),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2942,(R Z7655 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z298 u78 78),(R Z4827 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1354,(R Z5839 u107 107),Z1354,Z1354⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7199 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3208,(R Z7786 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z5128 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1494 93),(R (R Z6346 u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),(R (R Z7429 u80 80) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3617⟩,⟨⟨(R Z933 u84 84),(R Z5247 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1789,Z6594,Z1789,Z1789⟩,⟨Z2750,Z7537,Z2750,Z2750⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4490 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1200,(R Z5601 u96 96),Z1200,Z1200⟩,⟨Z2164,Z6956,Z2164,Z2164⟩,⟨(R Z2994 u124 124),(R Z7674 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z332,Z4887,Z332,Z332⟩,⟨Z1386,Z6030,Z1386,Z1386⟩,⟨Z2329,(R Z7304 u80 80),Z2329,Z2329⟩,⟨Z3331,(R (R Z7809 u40 40) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5148 u14 14) u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6408,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2551 113),(R Z7454 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3672⟩,⟨⟨(R u20 Z994 20),(R Z5287 u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1838,Z6630,Z1838,Z1838⟩,⟨Z2776,(R Z7556 u64 64),Z2776,Z2776⟩,Z3984⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4668,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1217,(R Z5656 u96 96),Z1217,Z1217⟩,⟨Z2204,(R (R Z7014 u40 40) u104 104),Z2204,Z2204⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z7712,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z364,(R (R Z5090 u14 14) u78 78),Z364,Z364⟩,⟨Z1413,Z6142,Z1413,Z1413⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7341 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3424⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1620,(R (R (R Z6464 u40 40) u88 88) u104 104),Z1620,Z1620⟩,⟨(R u113 Z2604 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3739⟩,⟨⟨(R u20 Z1014 20),Z5438,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1871,Z6793,Z1871,Z1871⟩,⟨Z2810,Z7598,Z2810,Z2810⟩,(R (R Z4144 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4150 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1082 93),(R (R Z5456 u96 96) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),Z6800,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7614,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4755 u14 14) u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1225,Z5675,Z1225,Z1225⟩,⟨Z2213,(R Z7077 u80 80),Z2213,Z2213⟩,⟨(R u60 Z3061 60),Z7721,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z5095 u14 14) u78 78),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u60 Z1420 60),(R (R Z6202 u40 40) u104 104),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7362 u40 40) u104 104),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3464⟩,⟨⟨Z750,(R (R Z5176 u14 14) u78 78),Z750,Z750⟩,⟨(R Z1631 u64 64),Z6496,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2615 113),Z7492,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4172 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1139,(R Z5515 u107 107),Z1139,Z1139⟩,⟨(R Z1976 u104 104),(R (R Z6831 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7641 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z276,Z4799,Z276,Z276⟩,⟨Z1329,(R Z5736 u96 96),Z1329,Z1329⟩,⟨(R u76 Z2283 76),(R (R Z7145 u40 40) u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7770 u40 40) u104 104),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5115 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6316 u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7406 u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5224 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,Z6544,Z1753,Z1753⟩,⟨(R u49 Z2682 49),(R (R Z7514 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4326 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1171,(R Z5562 u103 103),Z1171,Z1171⟩,⟨(R u109 Z2128 109),(R (R Z6893 u40 40) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2959 60),(R (R (R Z7661 u40 40) u88 88) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z308,Z4842,Z308,Z308⟩,⟨Z1359,(R Z5970 u80 80),Z1359,Z1359⟩,⟨(R u109 Z2317 109),(R (R Z7240 u40 40) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7797 u40 40) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z5133 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1499 93),Z6360,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2518 113),(R (R (R Z7436 u40 40) u80 80) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3633⟩,⟨⟨Z979,(R Z5258 u96 96),Z979,Z979⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z6610 u40 40) u104 104),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2760,(R (R Z7543 u40 40) u104 104),Z2760,Z2760⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4528 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1206 20),Z5610,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2182,(R Z6975 u88 88),Z2182,Z2182⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7687 u64 64) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z349 u103 103),(R (R (R Z5062 u14 14) u78 78) u96 96),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1393,(R (R Z6072 u40 40) u104 104),Z1393,Z1393⟩,⟨(R u45 Z2335 45),(R (R Z7312 u40 40) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3351,(R (R (R Z7816 u40 40) u64 64) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z5153 u14 14) u78 78),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6422,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2556 113),(R (R (R Z7461 u40 40) u80 80) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3688⟩,⟨⟨(R u20 Z999 20),(R Z5299 u107 107),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1853,(R (R Z6740 u40 40) u104 104),Z1853,Z1853⟩,⟨Z2783,(R Z7574 u88 88),Z2783,Z2783⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4155 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1096,(R Z5460 u96 96),Z1096,Z1096⟩,⟨(R Z1946 u40 40),Z6807,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2841,Z7619,Z2841,Z2841⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4759 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1281 93),(R (R Z5711 u96 96) u107 107),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2243,(R (R Z7087 u40 40) u104 104),Z2243,Z2243⟩,⟨(R u60 Z3068 60),Z7734,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5100 u14 14) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6258,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2435,(R (R Z7371 u40 40) u104 104),Z2435,Z2435⟩,Z3503⟩,⟨⟨(R Z773 u80 80),(R (R Z5183 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6504 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,Z7497,Z2628,Z2628⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4183 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1144 u88 88),(R Z5533 u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1999 u40 40),(R (R Z6848 u40 40) u104 104),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2895 49),(R Z7645 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z286,Z4809,Z286,Z286⟩,⟨Z1345,Z5779,Z1345,Z1345⟩,⟨(R u45 Z2298 45),Z7152,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3196,(R (R Z7774 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z5119 u14 14) u78 78) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1487 93),(R Z6326 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),(R (R Z7422 u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3589⟩,⟨⟨(R u20 Z894 20),(R Z5229 u107 107),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1761,(R (R Z6569 u40 40) u104 104),Z1761,Z1761⟩,⟨(R u113 Z2714 113),(R Z7521 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4354,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1186,Z5588,Z1186,Z1186⟩,⟨Z2150,Z6930,Z2150,Z2150⟩,⟨Z2979,(R (R (R Z7665 u40 40) u88 88) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z318,(R Z4852 u96 96),Z318,Z318⟩,⟨Z1370,(R Z5982 u88 88),Z1370,Z1370⟩,⟨(R u109 Z2321 109),(R (R Z7269 u40 40) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R Z7801 u40 40) u104 104),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z543 76),(R (R (R Z5139 u14 14) u78 78) u96 96),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1504 29),Z6378,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2527 49),(R Z7444 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3644⟩,⟨⟨(R Z984 u84 84),(R Z5263 u96 96),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1822,(R (R Z6618 u40 40) u104 104),Z1822,Z1822⟩,⟨Z2768,Z7549,Z2768,Z2768⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4546 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1210,(R Z5632 u107 107),Z1210,Z1210⟩,⟨Z2186,(R (R Z6993 u40 40) u104 104),Z2186,Z2186⟩,⟨(R u60 Z3009 60),Z7702,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z353,(R (R Z5066 u14 14) u78 78),Z353,Z353⟩,⟨Z1406,(R Z6112 u80 80),Z1406,Z1406⟩,⟨(R u109 Z2358 109),Z7325,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3385,Z7828,Z3385,Z3385⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R (R Z5159 u14 14) u78 78) u107 107),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1567 29),Z6434,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2586 49),(R (R (R Z7465 u40 40) u80 80) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3708⟩,⟨⟨(R u20 Z1003 20),(R Z5420 u96 96),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1860,(R Z6780 u80 80),Z1860,Z1860⟩,⟨Z2787,Z7582,Z2787,Z2787⟩,(R (R Z4130 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4162 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1107,(R Z5483 u103 103),Z1107,Z1107⟩,⟨Z1960,Z6815,Z1960,Z1960⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7629 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4763 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),(R Z5720 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u60 Z2248 60),(R Z7111 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7744 u40 40) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5105 u14 14) u78 78),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1468 29),Z6286,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u40 40) u64 64),Z7386,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3531⟩,⟨⟨Z786,(R Z5211 u96 96),Z786,Z786⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6524,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2660,(R Z7501 u88 88),Z2660,Z2660⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4222 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,(R Z5537 u96 96),Z1148,Z1148⟩,⟨Z2003,(R (R Z6859 u40 40) u104 104),Z2003,Z2003⟩,⟨(R u113 Z2928 113),(R (R (R Z7652 u40 40) u88 88) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4818 u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1349,(R Z5821 u103 103),Z1349,Z1349⟩,⟨(R u45 Z2303 45),(R (R Z7190 u80 80) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3205,Z7780,Z3205,Z3205⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z5123 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1491 93),(R Z6338 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),(R (R (R (R Z7426 u40 40) u80 80) u88 88) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3614⟩,⟨⟨(R Z930 u84 84),Z5240,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1770,Z6576,Z1770,Z1770⟩,⟨Z2734,Z7532,Z2734,Z2734⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4470 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1197 u88 88),Z5594,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2157,(R Z6947 u88 88),Z2157,Z2157⟩,⟨Z2991,(R Z7671 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z328,(R Z4876 u103 103),Z328,Z328⟩,⟨Z1383,(R (R Z6000 u40 40) u104 104),Z1383,Z1383⟩,⟨(R u109 Z2325 109),(R Z7298 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,(R (R Z7806 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z564 u107 107),(R (R (R Z5143 u14 14) u78 78) u96 96),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u93 Z1531 93),(R Z6402 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2532 49),(R Z7450 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3651⟩,⟨⟨(R u20 Z991 20),Z5280,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1832,(R (R Z6624 u40 40) u104 104),Z1832,Z1832⟩,⟨Z2773,Z7553,Z2773,Z2773⟩,Z3946⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4630 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1214 20),(R Z5653 u96 96),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2198,(R (R Z7009 u40 40) u104 104),Z2198,Z2198⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7709 u40 40) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z358,(R (R Z5071 u14 14) u78 78),Z358,Z358⟩,⟨Z1410,Z6134,Z1410,Z1410⟩,⟨Z2382,(R Z7336 u88 88),Z2382,Z2382⟩,⟨Z3413,Z7840,Z3413,Z3413⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),(R Z6452 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2591 49),(R Z7470 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3722⟩,⟨⟨(R u20 Z1007 20),Z5426,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1867 u104 104),(R Z6787 u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2801 63),(R Z7587 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩,(R (R Z4138 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4167 u14 14) u78 78) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1117,Z5499,Z1117,Z1117⟩,⟨(R Z1972 u104 104),(R Z6822 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2868,(R Z7636 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z247,Z4770,Z247,Z247⟩,⟨Z1321,(R (R Z5728 u96 96) u103 103),Z1321,Z1321⟩,⟨(R u60 Z2256 60),(R Z7116 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7751,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5109 u14 14) u78 78) u107 107),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1473 29),(R (R Z6302 u80 80) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2473,(R (R Z7399 u80 80) u88 88),Z2473,Z2473⟩,Z3550⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5216 u107 107),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z6536,Z1735,Z1735⟩,⟨(R Z2677 u84 84),(R Z7506 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4236,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1161,Z5554,Z1161,Z1161⟩,⟨(R u45 Z2096 45),Z6872,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2946,(R Z7656 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z299 u78 78),(R Z4830 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1355,Z5843,Z1355,Z1355⟩,⟨(R u109 Z2313 109),(R (R Z7207 u40 40) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,Z7792,Z3209,Z3209⟩⟩,⟨⟨Z512,(R (R Z5129 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1495 93),(R (R Z6348 u64 64) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),(R (R Z7430 u80 80) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3618⟩,⟨⟨Z934,Z5249,Z934,Z934⟩,⟨(R (R Z1812 u103 103) u107 107),(R Z6600 u64 64),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨Z2753,(R (R Z7539 u40 40) u104 104),Z2753,Z2753⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4518 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1202 20),(R (R Z5602 u96 96) u107 107),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2170,(R Z6959 u88 88),Z2170,Z2170⟩,⟨(R Z2995 u124 124),(R Z7676 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z334,(R (R Z5058 u14 14) u78 78),Z334,Z334⟩,⟨Z1388,(R Z6042 u80 80),Z1388,Z1388⟩,⟨(R u45 Z2330 45),(R Z7305 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3333,(R (R Z7810 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z600 76),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1553,Z6410,Z1553,Z1553⟩,⟨(R u113 Z2552 113),(R Z7455 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3675⟩,⟨⟨(R u20 Z995 20),(R Z5288 u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1844 u40 40),Z6648,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2777,(R Z7567 u88 88),Z2777,Z2777⟩,Z3990⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4688 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z1218 20),(R (R Z5657 u96 96) u107 107),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2205,(R Z7033 u64 64),Z2205,Z2205⟩,⟨(R u60 Z3054 60),Z7715,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z365,(R (R (R Z5091 u14 14) u78 78) u96 96),Z365,Z365⟩,⟨Z1414,Z6148,Z1414,Z1414⟩,⟨(R u45 Z2386 45),(R (R Z7342 u64 64) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3427⟩,⟨⟨Z724,(R (R (R Z5170 u14 14) u78 78) u103 103),Z724,Z724⟩,⟨Z1623,(R Z6470 u88 88),Z1623,Z1623⟩,⟨(R u113 Z2605 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3756⟩,⟨⟨(R u29 Z1044 29),Z5441,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),(R Z6794 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2817,(R (R Z7605 u40 40) u104 104),Z2817,Z2817⟩,(R (R (R Z4145 u14 14) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4151 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1083 93),(R Z5457 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,Z6803,Z1924,Z1924⟩,⟨(R (R Z2838 u103 103) u127 127),Z7616,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z180,(R (R Z4756 u14 14) u78 78),Z180,Z180⟩,⟨Z1254,(R (R Z5681 u103 103) u107 107),Z1254,Z1254⟩,⟨Z2214,(R Z7078 u80 80),Z2214,Z2214⟩,⟨(R u60 Z3062 60),Z7730,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z378 u40 40),(R (R (R Z5096 u14 14) u78 78) u107 107),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z6204 u40 40) u104 104),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2397 45),Z7363,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3465⟩,⟨⟨Z767,(R (R (R Z5178 u14 14) u78 78) u107 107),Z767,Z767⟩,⟨(R Z1632 u64 64),Z6498,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2616 113),(R (R Z7493 u40 40) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4174 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,(R Z5521 u96 96),Z1140,Z1140⟩,⟨Z1989,Z6833,Z1989,Z1989⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7642 u64 64) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z277,Z4801,Z277,Z277⟩,⟨Z1335,(R (R Z5738 u96 96) u107 107),Z1335,Z1335⟩,⟨(R u76 Z2286 76),(R (R Z7146 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7771 u40 40) u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z455,(R (R (R Z5116 u14 14) u78 78) u96 96),Z455,Z455⟩,⟨(R u93 Z1484 93),(R (R (R Z6318 u40 40) u80 80) u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7411 u80 80) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5226,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z6546,Z1756,Z1756⟩,⟨(R u49 Z2693 49),Z7516,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4336,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1172,(R Z5573 u107 107),Z1172,Z1172⟩,⟨(R Z2133 u107 107),Z6895,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u60 Z2961 60),(R (R (R Z7662 u40 40) u88 88) u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z309,Z4847,Z309,Z309⟩,⟨Z1360,Z5974,Z1360,Z1360⟩,⟨(R u109 Z2318 109),(R (R Z7249 u40 40) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7798 u40 40) u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z5134 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1500,Z6366,Z1500,Z1500⟩,⟨(R u113 Z2519 113),(R Z7437 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3637⟩,⟨⟨Z980,(R Z5259 u96 96),Z980,Z980⟩,⟨Z1818,(R (R Z6612 u40 40) u104 104),Z1818,Z1818⟩,⟨Z2762,(R (R Z7544 u40 40) u104 104),Z2762,Z2762⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4530 u96 96) u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1207 20),Z5613,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2183,(R Z6976 u88 88),Z2183,Z2183⟩,⟨(R u60 Z3002 60),(R (R Z7689 u40 40) u104 104),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z5063 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1394,Z6082,Z1394,Z1394⟩,⟨(R u45 Z2337 45),Z7313,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3352,(R (R (R Z7817 u40 40) u64 64) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z5155 u14 14) u78 78),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1564 29),Z6426,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),(R (R (R Z7462 u40 40) u80 80) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3699⟩,⟨⟨(R u20 Z1000 20),(R Z5301 u107 107),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1854,Z6745,Z1854,Z1854⟩,⟨Z2784,(R Z7575 u88 88),Z2784,Z2784⟩,(R (R Z4122 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1098,Z5469,Z1098,Z1098⟩,⟨(R Z1948 u40 40),(R (R Z6810 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2844,Z7620,Z2844,Z2844⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R (R Z5717 u96 96) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2244,Z7100,Z2244,Z2244⟩,⟨(R u60 Z3072 60),(R (R Z7741 u40 40) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5102 u14 14) u78 78),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6266,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2448,(R (R Z7375 u40 40) u104 104),Z2448,Z2448⟩,Z3506⟩,⟨⟨(R Z774 u80 80),(R (R Z5185 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6508,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2645 60),Z7498,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4184 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1145 u88 88),(R (R Z5534 u96 96) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2000 u40 40),(R (R Z6856 u40 40) u104 104),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u49 Z2907 49),(R Z7646 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z289,Z4811,Z289,Z289⟩,⟨Z1346,Z5807,Z1346,Z1346⟩,⟨(R u45 Z2299 45),Z7154,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3197,(R (R (R Z7775 u40 40) u64 64) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z5120 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1488 93),(R Z6328 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),(R (R Z7423 u80 80) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3591⟩,⟨⟨Z908,Z5231,Z908,Z908⟩,⟨Z1762,(R (R Z6570 u40 40) u104 104),Z1762,Z1762⟩,⟨(R u113 Z2719 113),(R (R Z7523 u40 40) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3861⟩⟩,⟨⟨⟨Z87,(R Z4378 u96 96),Z87,Z87⟩,⟨Z1193,(R Z5590 u103 103),Z1193,Z1193⟩,⟨Z2151,(R (R Z6934 u80 80) u88 88),Z2151,Z2151⟩,⟨Z2982,(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),Z2982,Z2982⟩⟩,⟨⟨Z320,(R Z4854 u96 96),Z320,Z320⟩,⟨Z1374,(R Z5984 u88 88),Z1374,Z1374⟩,⟨(R u109 Z2322 109),(R (R Z7270 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3314 u96 96) u127 127),(R (R Z7803 u40 40) u104 104),(R (R Z3314 u96 96) u127 127),(R (R Z3314 u96 96) u127 127)⟩⟩,⟨⟨(R u76 Z544 76),(R (R (R (R Z5140 u14 14) u78 78) u96 96) u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1505 29),Z6380,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),(R (R (R Z7445 u40 40) u80 80) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3645⟩,⟨⟨(R Z985 u84 84),(R Z5264 u96 96),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1826,(R (R Z6620 u40 40) u104 104),Z1826,Z1826⟩,⟨Z2769,Z7550,Z2769,Z2769⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4548 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1211,Z5634,Z1211,Z1211⟩,⟨Z2187,(R (R Z7001 u40 40) u104 104),Z2187,Z2187⟩,⟨(R u63 Z3016 63),(R (R Z7705 u40 40) u104 104),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z354,(R (R (R Z5067 u14 14) u78 78) u107 107),Z354,Z354⟩,⟨Z1407,Z6118,Z1407,Z1407⟩,⟨(R u109 Z2360 109),Z7326,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3395,Z7830,Z3395,Z3395⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z5160 u14 14) u78 78),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6442,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2587 49),(R (R (R Z7466 u40 40) u80 80) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3710⟩,⟨⟨(R u20 Z1004 20),Z5421,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1864,(R (R Z6781 u80 80) u88 88),Z1864,Z1864⟩,⟨(R u63 Z2795 63),Z7584,(R u63 Z2795 63),(R u63 Z2795 63)⟩,(R (R Z4132 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4163 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R Z5484 u103 103),Z1108,Z1108⟩,⟨Z1968,(R Z6817 u64 64),Z1968,Z1968⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7631 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4764 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),(R (R Z5725 u96 96) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2250 60),(R Z7113 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7745 u40 40) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z5106 u14 14) u78 78),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1469 29),(R Z6294 u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2460 u40 40) u64 64),(R Z7387 u64 64),(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩,Z3536⟩,⟨⟨Z787,Z5212,Z787,Z787⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6528,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2666,(R Z7503 u88 88),Z2666,Z2666⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4223 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1154,(R Z5538 u96 96),Z1154,Z1154⟩,⟨Z2083,(R (R Z6860 u40 40) u104 104),Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R Z7653 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z296,(R Z4820 u107 107),Z296,Z296⟩,⟨Z1351,(R (R Z5824 u103 103) u107 107),Z1351,Z1351⟩,⟨(R u45 Z2305 45),(R Z7192 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3206,Z7783,Z3206,Z3206⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z5125 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1492 93),(R Z6340 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),(R (R Z7427 u80 80) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3615⟩,⟨⟨(R Z931 u84 84),Z5242,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1787,Z6578,Z1787,Z1787⟩,⟨Z2748,Z7533,Z2748,Z2748⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4472 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1198 u88 88),(R Z5599 u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2158,Z6950,Z2158,Z2158⟩,⟨Z2992,(R (R Z7672 u64 64) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z329,(R Z4879 u103 103),Z329,Z329⟩,⟨Z1384,Z6008,Z1384,Z1384⟩,⟨(R u109 Z2326 109),(R (R (R Z7299 u40 40) u80 80) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3319,(R (R (R Z7807 u40 40) u64 64) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5144 u14 14) u78 78) u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1533 93),(R Z6404 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2549 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3656⟩,⟨⟨(R u20 Z992 20),Z5283,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1833,(R (R (R Z6626 u40 40) u64 64) u104 104),Z1833,Z1833⟩,⟨Z2774,Z7554,Z2774,Z2774⟩,(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,(R Z4651 u107 107),Z139,Z139⟩,⟨Z1215,(R Z5654 u96 96),Z1215,Z1215⟩,⟨Z2199,(R (R Z7010 u40 40) u104 104),Z2199,Z2199⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R Z7710 u40 40) u104 104),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z359,(R (R Z5088 u14 14) u78 78),Z359,Z359⟩,⟨Z1411,(R (R Z6138 u40 40) u104 104),Z1411,Z1411⟩,⟨(R u45 Z2383 45),(R Z7337 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3417,(R Z7842 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),(R Z6458 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),(R Z7471 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3733⟩,⟨⟨(R u20 Z1008 20),Z5427,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1869 u104 104),(R Z6790 u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u63 Z2804 63),(R (R Z7589 u40 40) u104 104),(R u63 Z2804 63),(R u63 Z2804 63)⟩,(R (R Z4140 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4168 u14 14) u78 78) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1127,Z5501,Z1127,Z1127⟩,⟨(R Z1973 u104 104),(R Z6823 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2871,(R Z7637 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z263,Z4772,Z263,Z263⟩,⟨Z1322,(R (R Z5732 u96 96) u107 107),Z1322,Z1322⟩,⟨(R u60 Z2259 60),(R (R Z7117 u64 64) u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7752,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5110 u14 14) u78 78),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1474 29),(R Z6306 u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7400 u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3555⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5217,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R (R Z6538 u40 40) u104 104),Z1736,Z1736⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7509 u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4239,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R Z5559 u103 103),Z1167,Z1167⟩,⟨Z2107,(R Z6882 u64 64),Z2107,Z2107⟩,⟨(R u60 Z2947 60),(R Z7658 u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z300,Z4831,Z300,Z300⟩,⟨Z1356,(R Z5853 u107 107),Z1356,Z1356⟩,⟨(R u109 Z2314 109),(R Z7227 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7793 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z531,(R (R (R Z5130 u14 14) u78 78) u103 103),Z531,Z531⟩,⟨(R u93 Z1496 93),Z6350,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),(R (R Z7431 u80 80) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3619⟩,⟨⟨Z936,(R Z5252 u107 107),Z936,Z936⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z6604 u40 40) u104 104),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2754,(R (R Z7540 u40 40) u104 104),Z2754,Z2754⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4522 u96 96) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1203,(R Z5603 u96 96),Z1203,Z1203⟩,⟨Z2176,(R Z6971 u88 88),Z2176,Z2176⟩,⟨(R Z2996 u124 124),(R (R Z7677 u64 64) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z340,(R (R Z5059 u14 14) u78 78),Z340,Z340⟩,⟨Z1389,Z6046,Z1389,Z1389⟩,⟨(R u45 Z2331 45),(R (R Z7306 u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3335,(R (R Z7813 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z5150 u14 14) u78 78),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1554 29),Z6414,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2553 113),(R Z7458 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3677⟩,⟨⟨(R u20 Z996 20),(R Z5292 u107 107),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1847,Z6694,Z1847,Z1847⟩,⟨Z2778,(R (R (R Z7570 u40 40) u88 88) u104 104),Z2778,Z2778⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4751 u14 14) u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u20 Z1219 20),(R Z5658 u96 96),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2209,(R (R Z7060 u40 40) u104 104),Z2209,Z2209⟩,⟨(R u60 Z3055 60),Z7716,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z367,(R (R Z5092 u14 14) u78 78),Z367,Z367⟩,⟨(R u20 Z1415 20),Z6154,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2393 45),(R (R Z7345 u40 40) u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3430⟩,⟨⟨Z729,(R (R (R Z5172 u14 14) u78 78) u107 107),Z729,Z729⟩,⟨(R Z1628 u64 64),(R Z6472 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2612 113),(R (R Z7487 u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3758⟩,⟨⟨(R u93 Z1070 93),(R Z5443 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1894,Z6795,Z1894,Z1894⟩,⟨Z2820,(R (R Z7606 u40 40) u104 104),Z2820,Z2820⟩,(R (R (R Z4146 u14 14) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4152 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1091,(R (R Z5458 u96 96) u107 107),Z1091,Z1091⟩,⟨Z1943,(R Z6805 u64 64),Z1943,Z1943⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7617 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R Z4757 u14 14) u78 78) u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1255 29),Z5688,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2215,(R Z7079 u80 80),Z2215,Z2215⟩,⟨(R u60 Z3066 60),(R Z7732 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z5097 u14 14) u78 78),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u20 Z1424 20),(R Z6236 u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7364,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3470⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5179 u14 14) u78 78) u107 107),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6500,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),Z7494,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4175 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1142 u88 88),(R Z5524 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1996,(R Z6838 u64 64),Z1996,Z1996⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7643 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z283,(R Z4802 u96 96),Z283,Z283⟩,⟨Z1337,(R (R Z5739 u96 96) u107 107),Z1337,Z1337⟩,⟨(R (R Z2289 u107 107) u124 124),(R (R Z7149 u40 40) u104 104),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7772 u40 40) u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z459,(R (R Z5117 u14 14) u78 78),Z459,Z459⟩,⟨(R u93 Z1485 93),(R (R (R Z6320 u40 40) u80 80) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2491 49),(R Z7412 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5227 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,Z6560,Z1759,Z1759⟩,⟨(R u113 Z2708 113),Z7519,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4338 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1173,Z5577,Z1173,Z1173⟩,⟨Z2136,(R Z6920 u88 88),Z2136,Z2136⟩,⟨(R u60 Z2962 60),(R (R (R Z7663 u40 40) u88 88) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z310,(R Z4850 u96 96),Z310,Z310⟩,⟨Z1363,Z5976,Z1363,Z1363⟩,⟨(R u109 Z2319 109),(R (R Z7257 u40 40) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3304,(R (R Z7799 u40 40) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z5136 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1501 29),Z6368,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),(R Z7438 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3639⟩,⟨⟨Z981,(R (R Z5260 u96 96) u103 103),Z981,Z981⟩,⟨Z1820,(R (R Z6614 u40 40) u104 104),Z1820,Z1820⟩,⟨Z2763,(R (R (R Z7545 u40 40) u64 64) u104 104),Z2763,Z2763⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4532 u96 96) u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1208 20),Z5615,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2184,(R Z6979 u88 88),Z2184,Z2184⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7697 u40 40) u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z5064 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1395,Z6106,Z1395,Z1395⟩,⟨(R u109 Z2356 109),Z7314,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3359,Z7820,Z3359,Z3359⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R (R Z5157 u14 14) u78 78) u103 103),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1565 29),Z6428,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2558 113),(R (R (R Z7463 u40 40) u80 80) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3704⟩,⟨⟨(R u20 Z1001 20),Z5303,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1858,(R (R Z6771 u40 40) u104 104),Z1858,Z1858⟩,⟨Z2785,(R Z7576 u88 88),Z2785,Z2785⟩,(R (R Z4123 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1099,Z5476,Z1099,Z1099⟩,⟨Z1949,Z6811,Z1949,Z1949⟩,⟨Z2847,Z7621,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4761 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R Z5718 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2245 60),(R Z7106 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7742 u40 40) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5103 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u76 Z1442 76),Z6272,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R Z2456 u40 40) u64 64),Z7377,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3508⟩,⟨⟨Z776,(R (R Z5188 u14 14) u78 78),Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6512,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7499,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4210 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,(R Z5535 u96 96),Z1146,Z1146⟩,⟨(R Z2001 u40 40),(R (R Z6857 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2921 113),(R Z7648 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z292,(R Z4815 u96 96),Z292,Z292⟩,⟨Z1347,Z5809,Z1347,Z1347⟩,⟨(R u45 Z2301 45),(R Z7162 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3198,Z7776,Z3198,Z3198⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z5121 u14 14) u78 78) u107 107),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1489 93),(R Z6334 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),(R (R Z7424 u80 80) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3596⟩,⟨⟨Z926,Z5233,Z926,Z926⟩,⟨Z1763,(R (R Z6572 u40 40) u104 104),Z1763,Z1763⟩,⟨(R u113 Z2726 113),Z7525,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3862⟩⟩,⟨⟨⟨Z88,Z4406,Z88,Z88⟩,⟨(R Z1195 u88 88),(R Z5592 u107 107),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2152,(R (R (R Z6938 u40 40) u80 80) u104 104),Z2152,Z2152⟩,⟨Z2989,(R Z7667 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z321,(R Z4855 u96 96),Z321,Z321⟩,⟨Z1380,Z5988,Z1380,Z1380⟩,⟨(R u109 Z2323 109),(R (R Z7295 u80 80) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R Z7804 u40 40) u104 104),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z546 76),(R (R (R Z5141 u14 14) u78 78) u96 96),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1507 29),Z6382,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),(R Z7446 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3647⟩,⟨⟨(R Z986 u84 84),(R Z5266 u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1827,(R (R Z6621 u40 40) u104 104),Z1827,Z1827⟩,⟨Z2771,(R Z7551 u64 64),Z2771,Z2771⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4584,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1212 20),(R Z5639 u107 107),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2188,Z7002,Z2188,Z2188⟩,⟨(R u63 Z3018 63),(R (R Z7706 u40 40) u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z355,(R (R Z5068 u14 14) u78 78),Z355,Z355⟩,⟨Z1408,(R Z6122 u88 88),Z1408,Z1408⟩,⟨(R u109 Z2361 109),(R Z7334 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3399,(R Z7832 u64 64),Z3399,Z3399⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z5161 u14 14) u78 78),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6446 u64 64),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2589 49),(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3716⟩,⟨⟨(R u20 Z1005 20),Z5424,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1865 u104 104),(R Z6782 u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u63 Z2796 63),Z7585,(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R (R Z4134 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4164 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1111,Z5490,Z1111,Z1111⟩,⟨Z1969,(R Z6818 u88 88),Z1969,Z1969⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7633 u88 88),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4766 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,(R (R (R Z5726 u96 96) u103 103) u107 107),Z1304,Z1304⟩,⟨Z2253,(R Z7114 u88 88),Z2253,Z2253⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7746 u40 40) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z406,(R (R (R Z5107 u14 14) u78 78) u103 103),Z406,Z406⟩,⟨(R u29 Z1470 29),(R Z6298 u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2461 u40 40) u64 64),Z7395,(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩,Z3540⟩,⟨⟨Z797,Z5213,Z797,Z797⟩,⟨Z1712,(R Z6532 u64 64),Z1712,Z1712⟩,⟨(R Z2675 u124 124),(R (R (R Z7504 u40 40) u88 88) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4224 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1155,Z5544,Z1155,Z1155⟩,⟨(R u45 Z2084 45),(R (R Z6861 u40 40) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),(R Z7654 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4822,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1353,(R Z5830 u103 103),Z1353,Z1353⟩,⟨(R u45 Z2306 45),(R Z7195 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3207,Z7785,Z3207,Z3207⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z5127 u14 14) u78 78) u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1493 93),(R Z6342 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),(R (R Z7428 u80 80) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3616⟩,⟨⟨(R Z932 u84 84),Z5245,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1788,Z6586,Z1788,Z1788⟩,⟨Z2749,Z7534,Z2749,Z2749⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4474,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1199 u88 88),(R (R Z5600 u96 96) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2159,(R (R Z6951 u40 40) u104 104),Z2159,Z2159⟩,⟨(R Z2993 u124 124),(R Z7673 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z331,(R Z4881 u103 103),Z331,Z331⟩,⟨Z1385,(R Z6026 u64 64),Z1385,Z1385⟩,⟨(R u109 Z2328 109),(R Z7300 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,(R (R Z7808 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5146 u14 14) u78 78) u96 96),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1535 93),Z6406,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2550 113),(R (R (R Z7453 u40 40) u80 80) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3668⟩,⟨⟨(R u20 Z993 20),(R (R Z5286 u103 103) u107 107),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1834,(R (R (R Z6628 u40 40) u64 64) u104 104),Z1834,Z1834⟩,⟨Z2775,Z7555,Z2775,Z2775⟩,(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4652 u107 107),Z141,Z141⟩,⟨Z1216,(R (R Z5655 u96 96) u103 103),Z1216,Z1216⟩,⟨Z2203,(R (R Z7011 u40 40) u104 104),Z2203,Z2203⟩,⟨(R (R Z3049 u107 107) u124 124),(R (R (R Z7711 u40 40) u64 64) u104 104),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z361,(R (R Z5089 u14 14) u78 78),Z361,Z361⟩,⟨Z1412,(R (R Z6140 u40 40) u104 104),Z1412,Z1412⟩,⟨(R u45 Z2384 45),(R Z7339 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3422,(R Z7851 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R Z6462 u40 40) u88 88) u104 104),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u113 Z2603 113),(R (R Z7473 u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3735⟩,⟨⟨(R u20 Z1009 20),(R Z5432 u96 96),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1870 u104 104),(R (R Z6792 u64 64) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u63 Z2807 63),(R (R Z7597 u40 40) u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩,(R (R Z4142 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4170 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,(R Z5510 u96 96),Z1128,Z1128⟩,⟨(R Z1974 u104 104),(R Z6826 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2877,(R Z7638 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R Z271 u14 14),(R Z4773 u96 96),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1323,(R Z5733 u96 96),Z1323,Z1323⟩,⟨Z2279,(R (R Z7137 u40 40) u104 104),Z2279,Z2279⟩,⟨Z3158,(R Z7768 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5111 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1475 29),(R Z6310 u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2484 u80 80),(R (R (R Z7403 u40 40) u80 80) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3563⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5218,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1737,(R (R Z6540 u40 40) u104 104),Z1737,Z1737⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7510 u88 88),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1169,(R (R Z5560 u103 103) u107 107),Z1169,Z1169⟩,⟨(R u109 Z2115 109),(R Z6886 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2950 60),(R (R Z7659 u64 64) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z302,Z4836,Z302,Z302⟩,⟨Z1357,Z5864,Z1357,Z1357⟩,⟨(R u109 Z2315 109),(R (R (R Z7230 u40 40) u88 88) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7794,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z5131 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1497 93),Z6352,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3620⟩,⟨⟨(R u20 Z941 20),Z5253,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1814 u103 103),(R (R Z6606 u40 40) u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2757,(R (R Z7541 u40 40) u104 104),Z2757,Z2757⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4524 u96 96) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1204,(R Z5606 u96 96),Z1204,Z1204⟩,⟨Z2177,(R Z6973 u88 88),Z2177,Z2177⟩,⟨(R Z2998 u124 124),(R (R Z7681 u64 64) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z343,(R (R Z5060 u14 14) u78 78),Z343,Z343⟩,⟨Z1390,(R Z6054 u88 88),Z1390,Z1390⟩,⟨(R u45 Z2332 45),(R Z7308 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,(R (R (R Z7814 u40 40) u64 64) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z605 76),(R (R (R Z5151 u14 14) u78 78) u107 107),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1555 29),(R (R Z6418 u40 40) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2554 113),(R Z7459 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3680⟩,⟨⟨(R u20 Z997 20),Z5293,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1848,(R Z6719 u88 88),Z1848,Z1848⟩,⟨Z2780,(R Z7571 u88 88),Z2780,Z2780⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨Z174,(R (R Z4753 u14 14) u78 78),Z174,Z174⟩,⟨(R u20 Z1220 20),(R Z5659 u96 96),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2210,(R Z7068 u80 80),Z2210,Z2210⟩,⟨(R u60 Z3056 60),(R Z7717 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z370,(R (R Z5093 u14 14) u78 78),Z370,Z370⟩,⟨(R u60 Z1417 60),Z6156,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7354 u40 40) u104 104),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3460⟩,⟨⟨Z747,(R (R Z5173 u14 14) u78 78),Z747,Z747⟩,⟨(R Z1629 u64 64),(R Z6478 u88 88),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2613 113),(R Z7489 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3759⟩,⟨⟨(R u93 Z1076 93),(R Z5448 u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R (R Z6798 u40 40) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7609 u40 40) u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,(R (R (R Z4147 u14 14) u78 78) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28266 ok28266)
