import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s12985 : Store4 := (node (node (node (node (node (lf 57349) (lf 1107989974220161190) (lf 1957999) (lf 1130534357884059662)) (node (lf 1171471) (lf 140750441906352) (lf 3162371) (lf 1130538762373087342)) (node (lf 31337759301641) (lf 134705007206597) (lf 3490145) (lf 31337759301641)) (node (lf 59926403964941) (lf 140752589668572) (lf 139650057355316) (lf 59926403964941))) (node (node (lf 10000343173) (lf 1564843) (lf 16443662517) (lf 1130538756467507222)) (node (lf 46731190542357) (lf 4899528773) (lf 3440925) (lf 114361021104176)) (node (lf 1302683) (lf 1108007568553951430) (lf 3342711) (lf 1302683)) (node (lf 3288653839) (lf 7852630117) (lf 1835104) (lf 3288653839))) (node (node (lf 4764917767) (lf 499757) (lf 140204310192311) (lf 1130517866820010022)) (node (lf 6641530511650192507012) (lf 936859236700815496) (lf 3457325) (lf 6641530511650192507012)) (node (lf 86441664369572064459407374) (lf 1827037) (lf 3506559) (lf 86441664369572064459407374)) (node (lf 12148170899) (lf 7986864231) (lf 116559775957036) (lf 12148170899))) (node (node (lf 110511187370117) (lf 1040447) (lf 14093884494345342271550) (lf 138005219033144)) (node (lf 100615985488019) (lf 1835217) (lf 3547567) (lf 100615985488019)) (node (lf 1324114369164140550) (lf 6510338079) (lf 100066161770526) (lf 1324114369164140550)) (node (lf 1098981675319574692) (lf 197919140266056) (lf 1130494775062216712) (lf 1098981675319574692)))) (node (node (node (lf 1138821) (lf 35737953558581) (lf 16040935654) (lf 1130531059751780372)) (node (lf 9597698182) (lf 1026937276696404100) (lf 3482023) (lf 7305586267904576503816)) (node (lf 1677893641) (lf 1098999269653364884) (lf 3195235) (lf 1677893641)) (node (lf 90673421238059478307651596) (lf 942181) (lf 1490998) (lf 90673421238059478307651596))) (node (node (lf 11074117765) (lf 2056371) (lf 1103514964915290292) (lf 2056248)) (node (lf 86321931657363) (lf 4899528713) (lf 3359007) (lf 129756331606096)) (node (lf 1279055281468424204) (lf 1108007568553853078) (lf 3375485) (lf 1279055281468424204)) (node (lf 7449436199) (lf 15638241477) (lf 86871887822876) (lf 7449436199))) (node (node (lf 13355786375) (lf 12953559197) (lf 16510779624) (lf 1130537658029604902)) (node (lf 30238650343447) (lf 15705137290) (lf 3408183) (lf 30238650343447)) (node (lf 999903581552459918) (lf 1827027) (lf 100065759117336) (lf 999903581552459918)) (node (lf 31339638579237) (lf 15638257863) (lf 116560447045686) (lf 31339638579237))) (node (node (lf 9597722763) (lf 17114341567) (lf 9445881521099197104318) (lf 1130534361507938372)) (node (lf 118208171532423) (lf 7718232147) (lf 3457357) (lf 118208171532423)) (node (lf 11208532105) (lf 1040479) (lf 1294366) (lf 11208532105)) (node (lf 1098981675319459988) (lf 1908937) (lf 1130531058946473992) (lf 1098981675319459988)))) (node (node (node (lf 80273610948740) (lf 1405154423445291032) (lf 7986913395) (lf 137998776074262)) (node (lf 3422724115) (lf 127008023060679) (lf 3211529) (lf 140747018862606)) (node (lf 10268885140) (lf 5839151175) (lf 3260777) (lf 10268885140)) (node (lf 6936768500368374268044) (lf 1925351) (lf 1572928) (lf 6936768500368374268044))) (node (node (lf 13221798021) (lf 4362575925) (lf 17114783987) (lf 16846225512)) (node (lf 86321931657349) (lf 57729259970569) (lf 3490079) (lf 140753327095916)) (node (lf 990878240020267148) (lf 6510272585) (lf 3473789) (lf 990878240020267148)) (node (lf 1450033) (lf 16443547845) (lf 139648446742556) (lf 1450033))) (node (node (lf 11208417415) (lf 4362592311) (lf 2056435) (lf 1130517867491098672)) (node (lf 84023517546404981246148614) (lf 7449747471) (lf 3391803) (lf 84023517546404981246148614)) (node (lf 12148121765) (lf 9224371956932425629850) (lf 1245208) (lf 12148121765)) (node (lf 64325255864357) (lf 16577781959) (lf 139652204838996) (lf 64325255864357))) (node (node (lf 7453250302387237781643) (lf 1581121) (lf 8658083905) (lf 1130534361642156102)) (node (lf 7895918115861830975622) (lf 1089988771796639890) (lf 3277145) (lf 7895918115861830975622)) (node (lf 15637717129) (lf 17114603743) (lf 109962706092076) (lf 15637717129)) (node (lf 31339772698647) (lf 16040943819) (lf 1130538755527983112) (lf 31339772698647)))) (node (node (node (lf 1409392645) (lf 1548467) (lf 16577880275) (lf 1130531059885998102)) (node (lf 14161207443) (lf 126457260597382) (lf 3162391) (lf 7305658333195195957270)) (node (lf 237595) (lf 7986667543) (lf 3424627) (lf 237595)) (node (lf 8707709974640019669132) (lf 1876069) (lf 139651399532616) (lf 8707709974640019669132))) (node (node (lf 4764803079) (lf 4094074925) (lf 17114783927) (lf 16846340214)) (node (lf 117110136316053) (lf 110514274869385) (lf 3260711) (lf 8781713125362212110384)) (node (lf 1302559) (lf 5704851481) (lf 3383707) (lf 1302559)) (node (lf 1466419) (lf 7449944167) (lf 105563719991326) (lf 1466419))) (node (node (lf 9740205143286557491204) (lf 516151) (lf 208915800096828) (lf 138004279394360)) (node (lf 100615985504407) (lf 1712209) (lf 3375425) (lf 100615985504407)) (node (lf 125906229502117) (lf 123160135106716) (lf 116558702215196) (lf 125906229502117)) (node (lf 134702322573461) (lf 1621353597059760200) (lf 1130481580922486792) (lf 134702322573461))) (node (node (lf 3020136461) (lf 11806492703664705601584) (lf 17249067201) (lf 1130537662458789992)) (node (lf 7896026205551422750854) (lf 5704818709) (lf 3539291) (lf 7896026205551422750854)) (node (lf 368683) (lf 17114587295) (lf 105565196386356) (lf 368683)) (node (lf 65424633159703) (lf 130307833233580) (lf 1130537656284774412) (lf 65424633159703))))) (node (node (node (node (lf 155653) (lf 1107989974220161174) (lf 909419) (lf 1130494775867523092)) (node (lf 2080497671) (lf 11953940565910847266820) (lf 3187075) (lf 5534689829625983565832)) (node (lf 1677910025) (lf 134704470204565) (lf 3514795) (lf 1677910025)) (node (lf 59926672416781) (lf 140752589668560) (lf 105565330604086) (lf 59926672416781))) (node (node (lf 11074084997) (lf 1564827) (lf 16443547861) (lf 16845684774)) (node (lf 46732801155093) (lf 57729259987013) (lf 3473693) (lf 140749300564016)) (node (lf 1269907) (lf 999917328870719638) (lf 3449251) (lf 1269907)) (node (lf 7449485351) (lf 7315693605) (lf 2080894) (lf 7449485351))) (node (node (lf 4765048839) (lf 499741) (lf 9372058511608756486326) (lf 1130531060959739942)) (node (lf 7822230218758660702340) (lf 1044945627757707400) (lf 3506479) (lf 7822230218758660702340)) (node (lf 105014031999119) (lf 1810643) (lf 3539327) (lf 105014031999119)) (node (lf 16308953267) (lf 7986798663) (lf 117659287601196) (lf 16308953267))) (node (node (lf 13490135177) (lf 8523341855) (lf 9445881521099734106334) (lf 1130512371275055172)) (node (lf 118208171532435) (lf 15034097864) (lf 3195205) (lf 118208171532435)) (node (lf 12282290311) (lf 778327) (lf 105563719991326) (lf 12282290311)) (node (lf 1098981675319574676) (lf 197919140249672) (lf 137997836550152) (lf 1098981675319574676)))) (node (node (node (lf 1138823) (lf 31339772813337) (lf 17047609578) (lf 1130534358286712852)) (node (lf 10604372106) (lf 125358554259588) (lf 3514795) (lf 7305658325498614562824)) (node (lf 3825410069) (lf 1098995421161226388) (lf 3309923) (lf 3825410069)) (node (lf 90673421238057828838834188) (lf 1594336947366314084) (lf 139650191573046) (lf 90673421238057828838834188))) (node (node (lf 13221601413) (lf 2056363) (lf 2023543) (lf 16845930564)) (node (lf 99516071190675) (lf 57729259986953) (lf 3408159) (lf 130855843250256)) (node (lf 10478020865789331144716) (lf 6510272597) (lf 3391869) (lf 10478020865789331144716)) (node (lf 7449436175) (lf 15638241445) (lf 9371810766343270563868) (lf 7449436175))) (node (node (lf 10134610055) (lf 12685058221) (lf 17181884648) (lf 1130538757541249062)) (node (lf 47830836387863) (lf 7315529797) (lf 3424567) (lf 47830836387863)) (node (lf 8191210140077751713934) (lf 2056415) (lf 105563317338136) (lf 8191210140077751713934)) (node (lf 64325255864371) (lf 16577847527) (lf 117659958689846) (lf 64325255864371))) (node (node (lf 13624254603) (lf 12819292319) (lf 9408965512754617893054) (lf 1130538759554515012)) (node (lf 118209782210711) (lf 5839151123) (lf 3490125) (lf 118209782210711)) (node (lf 15637733541) (lf 778271) (lf 139648580960286) (lf 15637733541)) (node (lf 1499191) (lf 1925227) (lf 1130533257969762312) (lf 1499191)))) (node (node (node (lf 872488965) (lf 516147) (lf 7852679219) (lf 1130511268676403222)) (node (lf 82814444134824463330082835) (lf 118210990497927) (lf 3293449) (lf 675621311724306452)) (node (lf 84122707067016) (lf 6376054855) (lf 3309929) (lf 84122707067016)) (node (lf 8707709976289488486564) (lf 1990887) (lf 139650862661696) (lf 8707709976289488486564))) (node (node (lf 1006706695) (lf 4362575917) (lf 16577880279) (lf 16846258284)) (node (lf 99516339658901) (lf 7047094345) (lf 3522847) (lf 9445525690541763067942)) (node (lf 990895282651873428) (lf 6510272537) (lf 3506557) (lf 990895282651873428)) (node (lf 4362477613) (lf 16443547813) (lf 94568603549726) (lf 4362477613))) (node (node (lf 13355901063) (lf 532543) (lf 2056427) (lf 1130531061630828592)) (node (lf 87421443301523) (lf 7449665551) (lf 3506491) (lf 87421443301523)) (node (lf 12148056197) (lf 15101305045) (lf 139648178307096) (lf 12148056197)) (node (lf 64325255864341) (lf 16577781927) (lf 139652339056726) (lf 64325255864341))) (node (node (lf 1155085) (lf 11806208975238779568176) (lf 70927023611969) (lf 1130538759688732742)) (node (lf 7896026205551489900690) (lf 1744981) (lf 3391835) (lf 7896026205551489900690)) (node (lf 127554490237064) (lf 15101321375) (lf 1409068) (lf 127554490237064)) (node (lf 65424767508519) (lf 1941613) (lf 1130484879725854732) (lf 65424767508519)))) (node (node (node (lf 2483134469) (lf 1548459) (lf 16577880243) (lf 1130533258909286422)) (node (lf 7748434236364146507923) (lf 1035945575462789254) (lf 3277079) (lf 114360215797796)) (node (lf 253979) (lf 65426780905495) (lf 3539315) (lf 253979)) (node (lf 8707709976289488437388) (lf 7315726437) (lf 1736788) (lf 8707709976289488437388))) (node (node (lf 1543626759) (lf 4094074909) (lf 16577781975) (lf 137999849816102)) (node (lf 99516339626117) (lf 114912455614601) (lf 3309863) (lf 99516339626117)) (node (lf 10551816850382935736334) (lf 6510157849) (lf 3408255) (lf 10551816850382935736334)) (node (lf 3691421747) (lf 7986815079) (lf 117658348077086) (lf 3691421747))) (node (node (lf 1188989885655097350) (lf 4228309023) (lf 208914994790460) (lf 138004547862584)) (node (lf 118208171548823) (lf 794705) (lf 3408193) (lf 118208171548823)) (node (lf 1026919682631049348) (lf 6510338135) (lf 1277980) (lf 1026919682631049348)) (node (lf 103915996881045) (lf 197919140266084) (lf 1130484879457419272) (lf 103915996881045))) (node (node (lf 95118293049483) (lf 106115624304816) (lf 141304358772929) (lf 1130538761970434152)) (node (lf 1253401) (lf 7852433429) (lf 3318163) (lf 1253401)) (node (lf 11611234443) (lf 1843297) (lf 109963242962996) (lf 11611234443)) (node (lf 93694038668630720082395158) (lf 15906717868) (lf 1130484879860072462) (lf 93694038668630720082395158))))) (node (node (node (node (lf 1161938600137375748) (lf 1107986125593821334) (lf 1040495) (lf 137998641856532)) (node (lf 253967) (lf 117111478853765) (lf 3260675) (lf 6124994647185017716744)) (node (lf 3825410071) (lf 1098999269653364932) (lf 3539297) (lf 3825410071)) (node (lf 59926403915789) (lf 140752589652176) (lf 109963377180726) (lf 59926403915789))) (node (node (lf 13221568645) (lf 2056383) (lf 16443547829) (lf 11811553307)) (node (lf 46732801187861) (lf 40136939708425) (lf 3490077) (lf 13959299128)) (node (lf 1269899) (lf 1108007568553951382) (lf 3187075) (lf 1269899)) (node (lf 7449485327) (lf 7852564549) (lf 7896026202248525037592) (lf 7449485327))) (node (node (lf 9597689991) (lf 12953559221) (lf 140753999134952) (lf 1130533259983028262)) (node (lf 7822230220957683957892) (lf 1044949476249747592) (lf 3424565) (lf 7822230220957683957892)) (node (lf 999886538786652302) (lf 1810635) (lf 86871619387416) (lf 999886538786652302)) (node (lf 1089971177462849682) (lf 7986798631) (lf 7896107283534492270646) (lf 1089971177462849682))) (node (node (lf 1138699) (lf 12953575607) (lf 9445881521099734106302) (lf 1130531062973005892)) (node (lf 118209782145171) (lf 1728595) (lf 3162439) (lf 118209782145171)) (node (lf 15503646887) (lf 8523604055) (lf 109961766567966) (lf 15503646887)) (node (lf 1098977826827436180) (lf 1908967) (lf 1130511267736879112) (lf 1098977826827436180)))) (node (node (node (lf 1204359) (lf 35737953558553) (lf 17047609574) (lf 1130538756333289492)) (node (lf 10604372102) (lf 1630279) (lf 3547567) (lf 114358605185036)) (node (lf 3825410057) (lf 1098999269653250196) (lf 3178857) (lf 3825410057)) (node (lf 97318390243469) (lf 1892581) (lf 109964048269376) (lf 97318390243469))) (node (node (lf 11074183301) (lf 2056347) (lf 69826975031351) (lf 16845946950)) (node (lf 99516339626131) (lf 7047028805) (lf 3440927) (lf 140751448047696)) (node (lf 103914386137229) (lf 5839167561) (lf 3416479) (lf 103914386137229)) (node (lf 11142112670088564097038) (lf 15906676933) (lf 116558702215196) (lf 11142112670088564097038))) (node (node (lf 11208351879) (lf 12685058205) (lf 17181868264) (lf 1130511270421233712)) (node (lf 47832447000599) (lf 7315431437) (lf 3178809) (lf 47832447000599)) (node (lf 1351717) (lf 2056403) (lf 109961363914776) (lf 1351717)) (node (lf 29140480991253) (lf 16040911047) (lf 139650191573046) (lf 29140480991253))) (node (node (lf 11476787339) (lf 17114325175) (lf 2105473) (lf 1130531063107223622)) (node (lf 118209782145159) (lf 14430150867) (lf 3408207) (lf 118209782145159)) (node (lf 11879620745) (lf 8523603999) (lf 98967589650476) (lf 11879620745)) (node (lf 31339772796967) (lf 7449976939) (lf 1130534357481406472) (lf 31339772796967)))) (node (node (node (lf 1409359877) (lf 11584834534455200006170) (lf 13651122103080490516530) (lf 1130512368188047382)) (node (lf 10134659219) (lf 126458200129735) (lf 3522835) (lf 96766955749396)) (node (lf 10268885128) (lf 7986667591) (lf 3285391) (lf 10268885128)) (node (lf 8707655931444491223180) (lf 1990891) (lf 116561655005256) (lf 8707655931444491223180))) (node (node (lf 1543577607) (lf 4362575901) (lf 16577880247) (lf 16846274670)) (node (lf 117108525703317) (lf 7047028745) (lf 3178789) (lf 9445840942515679576102)) (node (lf 990895282651873420) (lf 6510256201) (lf 3539325) (lf 990895282651873420)) (node (lf 12953460909) (lf 15369543845) (lf 98966650126366) (lf 12953460909))) (node (node (lf 13356032135) (lf 4362592287) (lf 7852630077) (lf 138001863180344)) (node (lf 118207768879251) (lf 1504262754990161934) (lf 3522875) (lf 118207768879251)) (node (lf 15369412773) (lf 15101304989) (lf 100066027552796) (lf 15369412773)) (node (lf 93091568025198314593337364) (lf 15503777959) (lf 137997836312584) (lf 93091568025198314593337364))) (node (node (lf 24740957888523) (lf 96718788228421268288241712) (lf 8657838145) (lf 1130534362313244752)) (node (lf 7896026202252887867526) (lf 7852433491) (lf 3440987) (lf 7896026202252887867526)) (node (lf 127555161342088) (lf 17114587351) (lf 139649520484396) (lf 127555161342088)) (node (lf 65424767508503) (lf 7315742765) (lf 1130494775330652172) (lf 65424767508503)))) (node (node (node (lf 4630618117) (lf 2056381) (lf 2007157) (lf 1130534358420930582)) (node (lf 1220629) (lf 126458200121478) (lf 3375389) (lf 114360350015526)) (node (lf 221203) (lf 118211661586583) (lf 3162487) (lf 221203)) (node (lf 3288686631) (lf 7852597349) (lf 139652204838996) (lf 3288686631))) (node (node (lf 2617368583) (lf 499765) (lf 16577781943) (lf 1130511269750145062)) (node (lf 117108525670533) (lf 114912455598217) (lf 3326247) (lf 117108525670533)) (node (lf 10551960982613777399830) (lf 1549285556453179416) (lf 3441023) (lf 10551960982613777399830)) (node (lf 3691405331) (lf 7047274567) (lf 98967589650476) (lf 3691405331))) (node (node (lf 1188989885655097348) (lf 8523341879) (lf 14093889002893308837950) (lf 138004682096696)) (node (lf 118207768879239) (lf 6510223433) (lf 3506497) (lf 118207768879239)) (node (lf 3691307015) (lf 794719) (lf 139648446742556) (lf 3691307015)) (node (lf 134702322458773) (lf 1621353597059760200) (lf 1130485978969063432) (lf 134702322458773))) (node (node (lf 95118293049477) (lf 140750441922748) (lf 17248821441) (lf 1130537662727225452)) (node (lf 13745439023113) (lf 64327135043605) (lf 3375457) (lf 13745439023113)) (node (lf 15772000427) (lf 1585337444088922192) (lf 116560312827956) (lf 15772000427)) (node (lf 93696104730989123407855638) (lf 130307833233580) (lf 1130485979371716622) (lf 93696104730989123407855638))))) (node (node (node (node (lf 1106053) (lf 1107989974220062870) (lf 139654017663206) (lf 1130512368053829652)) (node (lf 86871016292486) (lf 125357748953220) (lf 3293443) (lf 675614714654539784)) (node (lf 31337759285257) (lf 990909030104334484) (lf 3162467) (lf 31337759285257)) (node (lf 90671650296583557193433100) (lf 843877) (lf 116560447045686) (lf 90671650296583557193433100))) (node (node (lf 10000375941) (lf 1466539) (lf 16443416757) (lf 16845766704)) (node (lf 83418980840614172431630340) (lf 7047028807) (lf 3522845) (lf 114362497499206)) (node (lf 1279055281468424212) (lf 1108003719927611542) (lf 3219847) (lf 1279055281468424212)) (node (lf 2886000655) (lf 16443580645) (lf 117657945423896) (lf 2886000655))) (node (node (lf 10134560903) (lf 12953559213) (lf 17181884660) (lf 1130534359494672422)) (node (lf 1237015) (lf 1044949476249731208) (lf 3359031) (lf 1237015)) (node (lf 999903581552459926) (lf 2056413) (lf 98966247473176) (lf 999903581552459926)) (node (lf 1482805) (lf 6912794663) (lf 9371846809433940754486) (lf 1482805))) (node (node (lf 1006739467) (lf 12953575583) (lf 9445881521099733975230) (lf 1130533261996294212)) (node (lf 100615985488007) (lf 5839167571) (lf 3293511) (lf 100615985488007)) (node (lf 126456052375686) (lf 6376054815) (lf 116558836432926) (lf 126456052375686)) (node (lf 9002857884217955877012) (lf 15638241481) (lf 1130512367248523272) (lf 9002857884217955877012)))) (node (node (node (lf 1204363) (lf 35737953542169) (lf 139654017663206) (lf 1130494776001740822)) (node (lf 1543675923) (lf 12027736550504451858438) (lf 3178761) (lf 114358739402766)) (node (lf 84122774184073) (lf 1761367) (lf 3211625) (lf 84122774184073)) (node (lf 130304007577765) (lf 1925349) (lf 116561118134336) (lf 130304007577765))) (node (node (lf 13221666949) (lf 9224227824150015983770) (lf 13798700558169410289718) (lf 16846028880)) (node (lf 117108525670547) (lf 4899512329) (lf 3473695) (lf 135255768875116)) (node (lf 846763051944411276) (lf 5839167513) (lf 3441021) (lf 846763051944411276)) (node (lf 11142328850567661961230) (lf 15906676901) (lf 117658213859356) (lf 11142328850567661961230))) (node (node (lf 13355835527) (lf 12684992669) (lf 2089211) (lf 1130512369932877872)) (node (lf 47832447049751) (lf 182526178623500) (lf 3359035) (lf 47832447049751)) (node (lf 1315106069726666756) (lf 2056395) (lf 116558433779736) (lf 1315106069726666756)) (node (lf 31339638464533) (lf 16040911015) (lf 117660629778496) (lf 31339638464533))) (node (node (lf 13624270987) (lf 17114325151) (lf 8658083937) (lf 1130533262130511942)) (node (lf 6715326495144419672198) (lf 14430134419) (lf 3457359) (lf 6715326495144419672198)) (node (lf 15637815461) (lf 15101321431) (lf 100067101294636) (lf 15637815461)) (node (lf 34638441930791) (lf 16040960235) (lf 1130537656016338952) (lf 34638441930791)))) (node (node (node (lf 4630585349) (lf 1564861) (lf 16443662547) (lf 1130517865746268182)) (node (lf 12013707411) (lf 117661167575174) (lf 3277077) (lf 140747555733526)) (node (lf 10268868744) (lf 5839052823) (lf 3482023) (lf 10268868744)) (node (lf 8707709976289488486540) (lf 133056612319460) (lf 1638472) (lf 8707709976289488486540))) (node (node (lf 2617319431) (lf 532541) (lf 17114783959) (lf 16846323828)) (node (lf 99516071190661) (lf 128106595147973) (lf 3162407) (lf 8707800048277673082928)) (node (lf 8117414155484147122316) (lf 6510256153) (lf 3359103) (lf 8117414155484147122316)) (node (lf 12886352044) (lf 1892455) (lf 9371765731446508404766) (lf 12886352044))) (node (node (lf 1188963496369373188) (lf 8523358271) (lf 208915800162364) (lf 138001997414456)) (node (lf 87421443301511) (lf 1504262754990080014) (lf 3350935) (lf 87421443301511)) (node (lf 99517413499013) (lf 14832803997) (lf 109961632350236) (lf 99517413499013)) (node (lf 99517816152213) (lf 1908841) (lf 1130480481410842632) (lf 99517816152213))) (node (node (lf 24740957888517) (lf 11806492703664705601592) (lf 17249067233) (lf 1130534363923857512)) (node (lf 7896026205551489900678) (lf 7852433477) (lf 3490139) (lf 7896026205551489900678)) (node (lf 127555161325704) (lf 14967038111) (lf 100067638165556) (lf 127555161325704)) (node (lf 65424633258007) (lf 892973) (lf 1130531059214909452) (lf 65424633258007)))) (node (node (node (lf 4630683653) (lf 1564851) (lf 7852433461) (lf 1130537656955863062)) (node (lf 29139004497941) (lf 1646665) (lf 3391773) (lf 11811618864)) (node (lf 1286299) (lf 135804116066455) (lf 3277175) (lf 1286299)) (node (lf 3288686607) (lf 7047258181) (lf 1753174) (lf 3288686607))) (node (node (lf 2617434119) (lf 4094009373) (lf 16577650871) (lf 1130512369261789222)) (node (lf 117110136348821) (lf 1044949476249747652) (lf 3391789) (lf 117110136348821)) (node (lf 10551960982613777399822) (lf 190221820510234) (lf 3473791) (lf 10551960982613777399822)) (node (lf 12282405043) (lf 7047274535) (lf 105564659515436) (lf 12282405043))) (node (node (lf 110511187370119) (lf 516127) (lf 14093889002892771967038) (lf 138005084799032)) (node (lf 118209782161559) (lf 1712328) (lf 3522881) (lf 118209782161559)) (node (lf 6912663591) (lf 8523620447) (lf 98966650126366) (lf 6912663591)) (node (lf 846776247694688404) (lf 1621353597059760200) (lf 16845438984) (lf 846776247694688404))) (node (node (lf 94567463469188) (lf 140750441922736) (lf 141304291655872) (lf 1130537662861443182)) (node (lf 31337759301653) (lf 134704470319301) (lf 3408225) (lf 31337759301653)) (node (lf 26941055131661) (lf 123709958095056) (lf 1474612) (lf 26941055131661)) (node (lf 855784546461073558) (lf 15906668716) (lf 1130494775464869902) (lf 855784546461073558))))))
set_option maxRecDepth 524288 in
private def p12985 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x26e06a809a8e9708840cb451983e2146228bc40b01120f0c00785168e8f09ac101474180821d2a39bc30305150c1618280c28e6b09b411745a5807e1d3229cc3cd053914b608281f506321692292c6f10a1e0e1a291c26f0a3f0de40a4451b83d6066a28cc39f0335145e0f580f4874b0e9414143e384921afa1f0c589019e167a1c3c3e3070e0f82024c049052d052e1bc814a87bb0e7c1ee451586e60522285c47d04fd140e1aa8130892f0e6c1ed4005892e0012280c3bf0e6913ee155873689f30efc3a84211806e0842270c2a70e8d0c360f9830c897b010c25e413b823604ea09fc11b027d04a608c81288257046409541418236050209ec11b0279024e27080928967138425944a789c2129a268c50309a113de281850089d7140c275448789f6121a274c51709d113ce29184f2892b14b424a44858a5a1212263c539098d13d628a851e8903149424044158a361052279c51908290e2e285838a867f13e419f44d389ea0cfa268c4f7067d1256279833e842b134c10a448589a20852049c495012500162428004890312040024487890e0012393c11f0e811c361aa87268787010c1e14521855214820a7c3a3029d12961b5870c8247047c252409b8246026a231c44f08c5119e227846688d3113c234412f823e04ba098c11f026104de08f8136828b04840a2414b8242052a389c24308ad0a6e1e8829a8e2309b438846f5889e1c4a02ac0550de91c76176832081a30ab4068419b877e1c740b04195832a086c0cd46e9867e085437484f68ea70c3c14b4299879a0a62374c50309a50f661ce83d881a3007c25b86e901a11c161af87048ea3017438ec71d07bd1d3e004808881a30e7c068474d877e1c5a3a5c317051d1d2603583508e8f0e7439944e389c6016214dc053063e0a6a07fc03f01fd1d160248298861b00dc1e2830c842307cc108805c899f14e4267821489af0e5420444bd83e20f0a186c05d082210bc26b84bc840b10fc102430b86160d0c18644e78086139a3a1c43f064d1d061ab81308e7f0e3c20444998a4a126238bc1f102c100ae015828689cf0c5402e871709cd149e06f81148a4300e418a44d789ae1482284c5270a120e2a28ec5250a391c8e01b805d878a1c8a02dc05b0002017239ec01705050fbe1f784088e3f127c25544e38e3e138a39dc01706510f0e1e38160862b0f0c18a828e8e7309bc1bc81468e2f13ec25d470187360f7a371c3cb0dc6110a1a4c4cd0a190ca61d282f705050ae615c8716864f0c9c1a483288937015438042f985da0c92068c2f90505000e01a80d1000601620fcc1f909350c6e1e1831b051d1cde39980390927144c02c820789f6124a102c205043e081a39ac1f302c21c741f0449b877e00fc0b040ff811e03fc0f8816101a212e410cc515093507a6027829883cb07a410c81e487ff046c1af826308ba1b1c09e437f86de0dfa184c0db06ee0c9207bc0b506ae0c22079c0f7001a03ca180c43906010fee1ff838f07f5130628b84c08e670ef41ef4185876a056a078c09501e1053e00d8185029d1cc605f81e28e5f01a4044407f80d201fa04cc12101320d42394c0af0e511cb6044817b00d206621c2c1b504fd0e0e1c2834107051cae2a184d5842a138426a453d83fa14f4265c52309951ca61ab86be826b047c09a472786e60dfa043c069010d1c960bd80108e4707cc0b0472180860a3a38fc52709211c76205850c89cb1394292848e8e37003438cc00f010d1c5e012828888330e5c228841906a109d612982748e2b08d413b44cd8a4a139220bc451082e0d4225bc39f055a0f7a108c211096e1494266471386f209bc23440d984d60362388c44f06ea1104233470f8236096c064813c8e1b046c12f8085027d13c612984f08e1709041fb845885f70df413c82818a02140c26e41478242051a093c11905f6049a13fc281042e09fa384c3f105911c1e035807e88cb014c232470586fa117c37bc53709f9119618f86f6860309b423242ff85fe0c041a843b987720f82381c42708911bee0df82008da300bc06144f1846e09e2235c44f08d50f261da8031050d04961e4829880e3049403844ef8a2a13c2254c6fb095112be24484ae879f1b442774167889e059c1e783d308d51c061ea82988dff025407744a586aa129237ec24f02651bee29c84fc8df302f4057801082670d5c09946f787a20a7237ac3d502cd1bce123827c8ddb047c37644978a2a125a378c52709c5122624484ee897f14b425f46ef8a5613fa376c249026913161f482c68943131429184a08dd70fa42254465889e1192374c4e30a4e143a373c3ef07f114be26285230a5d1b961e584068dc70e5420346e1891614ca36fc5370a511b76123827a8db71b4c13b449f8a5a127a36cc6d304e906460a8824b0321026604c81468daf027420e83088dab046409346d38a56136a283c24d01661afa206c0b9022d036609080d9028d102e29284b6811b102c1c8840c8117022c005808c89bf150c13a848d891a137a241c4830a0e0e2a368c5170a7d1b3e04a8010829304840a446cd85da0c22295c52d0a551b2e26c86c98a7212a2363c5410963140c25845378a7214da362c073032d1b0e122827a8d8314dc29c84d8894b093c09a448b89161292099c11f016a04ca35fc11f02651af608d836104aa04f235dc063022d) (ReplayFast.packedGroup 6 0x202a066c25d01ce10b4066853c8147107c051852e81cf0d94073482d8daa1c4c04e882c905720a437087868fdb07543f646dd836a099c36e41cd819a20aa0c3c1cd030d20b620e86cc83ab090c0ea482b84ba10b429e876283ab127c29586d503a7074c38940a5814a0752414c23b014a1b52413c25104ed1fae12d87ea89171c4c299848b0239078e0f1802d03c120961b6826302791f5613187d489cb098c272480b84ee1b2c40543f9875e0fe2073c42d08c1038607380e1002107de12e836d0fba07dc09e4029804e00a40f2482384de059a410c0070111207e119827881d709ac07544a3884e0d5c251469986da098c36485370d311e5e1368796894702fc3664215896208520c4c4a30311057e12b847104f105760af815d071503be02580ee903b09a423c879490371b4c13c48198da61c4a13ec26704f9205e0a3804b0291205612580bb00fa04ba3fec36704c61d8c06787fc83af075c1174813898e1272408c3e902e5203e21c877681d710fc0758202901b03240fe480b86da1c3a404c251041a09da026c37904de0132403c23708ad201606d81109007109c05c81e48ed30da43b4480187d211323ffc0dd05260c9a3fec6c702791a663ee869902791fee12b87fa884b114c0be822e82b3092c0ac842503c11fee29485350faa1fb23fcc159084a079207bc2ed01ed147e121851f0da9055e0ab80b703c905360a681de8a3f1b8438944a38982128a0b3c14900d21f32056c0ad01760042026c167009a147a3fbc6c909491cfe1c6873e8feb05440f240f5844e086c0f04099828e026407a41af894a097c0d741e7826a1afc013807e833306640f347f1845e05f41cb47cd828e052402580888e5b1cb43f887cc8fe71b2c13947f1808a1cb23f7c00f01e91f463bb87d10de911ae1bc826f08d51be61ab86f88db7094436d47ed891a09da259c4b3067d1d9612687648fd7033c1b3813c861702e41854199844e06623e2c1d7033110f621a843d072d1d1e0df87468e670a8c39947b7823e1eda3e1c0370f851cc621387308f4f0e743e2479d84da1e723b3c2ed0f4d0b3e16d82ce823b08ec3b34093823a024a3dec23f0f791f761b687dc8ec709743b1473b848604a217ec2af0e75007e00f82fc8ecb0d5c3b2431b80820c6a3f4c2670a291f9e1248132805f0ec40174185806206123f1c2630d9214dc3f147e584ce13a23f1c36d0fba04f421580c706491f861b983808df31afc09a80690df11f7e05e81368e6306fc39847dd84c611723a2c243093e14ac36a87450e251f6e05087d984861b523b1c3650ec51f5e1b8826d08cd1f561b686c90a6e04f40fa845c8eff093c3bf400580ce006400247c786ce032c09e46f78dee11723bbc37904de119a0c9c24b02a2064c3bb4737886e111a0a5c26f029506b612881b302f209cc10a81ed03591cce00b839f09f60ef41cf8733002e143c28686f1099a0a0c19787c6805f00bc39b4407879a101a0cdc1f10335123e2478741899a1d023e9c3cd08111f461e584088f9f0c0c06247cd809e0b12272c36d027d0af61218458814f1b2c13b4005800a029a143c103062e1392012c3ad004a0af414347cb8b221f260d985728f6700b43d947c780720a3a062c1dd01891f161dd83de8f87043402c439187220ff23e0c2a30e651efe12a82768f7b01e409447bb86ee10fc07583248f73114c1f883508f6f0d5c037806906a2087409a47b581c603a400847b383ba1eaa3d8c26b06ee03ac0a347af86ee036c0a244e986ee036c0a3445b89d2116a3d6c3d708911eae1d9815a8f5310dc1ba84668e4f02d43934773849a1dca3cec4410f391e9e05a83068f4b037408a450786aa141a3d1c26908f61e520eac41f03a91e8623e827c82830db4131842d02811e7e1aa847b0f311e7606f82028f37098c1b6845e8f330dc41c04773816604ba3a2c09d0ee5129e11f8745083e129c29a845a8f2b091413e4141819e11843638140835f1e540d747978872119a264c485099207ea3cac4b109851e4e12286848f23092413e445b87ee116a3c7c37108ee0e023c6c41f0a5d1e2e1d984488717121c1c5478984ae11723c3c23d083e115a3c2c1510382077a3c1c1bf03c51e0636984588eff0d5409186bf004e01ec05480108a5f08f429784568efb0ec4143477b86d604f2379c26908f21bca3bcc24307e611623bbc15103c11dd617683228ee710740f147718172078a3b7c2df070512be25782d48edb099413d476b86e60362395c42d03761caa1e7c369079d1da6202845e8ecf027c36a452f8a5e07521e7c45f079e0b520c9c22703251d9605f86be8e571cac23043e386aa0f8a3b1c42d08b91d8623e87188ebf0dbc1c04745847201e4052812a8e330d4c1c046ed87a21d12275c4eb0a6513a629884e9059d1a66063842b04051a2e1aa86ec8d130d5409a429780a60a5a342c26504f900fe34c803f00860104342403f8d321a2c01f86888d3300d401b80390d31139601b82a9078e0164272828e8d9f02142a244e380961b3a1d2c20700b5025e04b81c481f3012c38c80f88533013c14c432989c60ca217ec2fd07491d7600b84fa8eb70efc1ef4759877e12da14ac30f0529135e1c984d685130ed41444757876a00c41454755802e0162144c031051103f607e80588ea306fc1014717807e1c5a3a6c3410649)) (q (ReplayFast.packedGroup 6 0x1bc417e403f856a0abc3324025808205bc114822503fe008c022884f004a00fc0d181550bd2178428c85e482ab068c0b481548347114422786190c42185430983bd08860c3c14783490f8105a60f8810102d212f42d2866c82d3114422784b909760864103800300b20c3c00b84430cd50556321860f0c7e18f4080839f0eb90116011804102de0edc02286430bc2183c31f82ab091e0404155805a80931d042864045804601040b78045079619ec2f886210ce60aac2d28101074a12ea022c023007e01040b78229044a07fc02281f10bba186430a82ab0092144c103810f821a016a022c34b069a0c8c1db8161081614340b78045004619b433883b9056a179a022c3b702c2102c286816f00460114024c5dd0c32187415583b8808b0c5c2e54041804605d41f2802302ea0eac015c45308a20e5a012c0250bca0aa4331402585420abc2f3402382d205b4020829f008a008c01286ed045208940ff84510696113c1a6832308860f2c153864f0c7e068c338402580460114020816902e200941de829f021e0a9c14486570c7e1854339831901fe181c1818448804b008c020829f06960d3419280488047008c020829f02aa0a6c022816d02d205c4229845108920ecc1cb83cd055a18f432681a30cd1008e115816d02d2055442783cd00820a7c01183b505720a6c0228171043a0acc14880250056065c14642918ca219040d18674851b1c0c0ad41558082055402241e9811601c20aac2a70c59043e15382ad0cc501160b88630808305c4020810f008a19b2087c04102e20c1420581690c8605b432984cd089e010c1e18721034607ac148830f0dc619da022c17102d205b40208653060a102c32c8643008a1864426846505ad0116229844f0e2e068c1db840f0ced0106182840b02da05a42298225089e08a4313810f03fe01041df81a102aa11441a5844f069a18442fe8045051a18840f483230886068c1e5861c83d3114c1a7822d06960d1c1e88419109e0ebc309861b0596185c15d81e8851b0d2c1a6842b09ce0c9430a81a30a7218720aac71703f2068c32e86e50cc101060b48229044a043c0ff816d060a189c26684510696113c3078155077a18fc020831b051e192c18784430796212c2ff81470115055608781690c1e18ec114822503fe0c141c3851109de14741a5834d02aa0f443258325063207d429680630b890556146845308a2213c1cb863d076619240aa864b03ea104417bc319085d0556228844f02aa110a146c45308a2113c1db83bb109e0e5c325863d0766110c3248155861e0bdc082833c821f0e1c28786f102aa0edc1df810e82ab05b4182862708161144227828d02aa05840f58291062a0da61e8831f08850c56266840b034605840f58451089e0c5422183cb0c690c56229844f061e0a3c1b44291860a068c26682910cc2197416b83150cad0a46182840b00ba18e20aac1690c45043e0b4802308a611441a3834d109e0e5c31e83b302aa192400f810f0c050a36146846505210da63728670852305a4148428d82d20a34148c62d0086188a146c169051a0a4431142d782e2114c22883cd0f160e5a148c62903e618e2146c16902da189c229844f051a0a440d081a3080e1802148c453089e17fc0d284070c8d0a360b4816d0c4e114c227828d0c96068c2038680851b05a4311816902da0c1431381a30452089410080470a3a0a34031845308a2113c04484c7061e0a442178397081e10441d9867e851b05c40b4816d0c4e068c114822504020204146844f0b8e112c23683690e6214fc24482d6860b05c428683870c61043e08780950609213e2298451076a0e5a426c1a30ced0ef61de83bf0c7d212e0d0864705a618fa152c66d0cca0a942f4478988e61e223e0c39f0f81069e12a8231037609cc0d384d885f709541b082fa824f136c24f852b024e1c4a424c37304ce051a423c24b084a1022390c3c70e4120c61af88310f1121161fb857290870b742cb484186a61b320ccc24b02a2066238fc7d90e3e04f241fc11d0e3e1f1a0e6c1bb03991da611d86d48e6309843b444c3849a1cc20d6c4c30359145e02585168e570974395483d81be1d0a04dc0ab013520ee1af83610ad51b86370870a81e309543e3405180a203c2362c7450e76089c362471584aa1c5241cc4ff06f912a6254837c87ab0f541cb454d90721532418c8310a811fbe12b870480db01b4117454d8fde1532056c0ad0d7d057e11b815e90730cec19a854e805300a403f48378a960cdc2c7409b85de026a41ac5750366164a0e0c545066e159a04dc1c101350e461c68390906711ac137829b028d1fc612587f0895312a409e4735889e06fc39a483189ee0df240dc2371036201a410c52b0e151fce1b0825506fa12a409f47ef866e1652263c00b0fdd116e1fb824108b507ee414871f0fd5069e12f811b0d92131c267813b034e07ea3b3c25b0fe51c6e1ab87668da70d5c09a40ef8e3603ba058c07d016204ba20dc0091041071620d81c489bf137c3b14275846e08243c386d304e91dc62138770905f037402281148fbf0d5c127807d0fbd203611b8458833b06740fd441987a210623f9c4ad09961fca405c179047212123f9c1bb0416203229ec2090fe514be007800d0111128621b82f883fb082c0fe442d88820be2052c23b1052128405240e784c6) (q (ReplayFast.packedGroup 6 0x163ec80050e7504a61ba843708c503f607e8528821f0824413410787ee16f2073c20d01cd040e40584da80b3083c02c4101844e086c0ef40ff8e621b1c25240fd8a6e1cc207cc231041e09da078c37108c5002611a800881a31a3c35582d30d4d0316132875080ff098c3e3405d88e61fba02dc23f030604a202cc0f10d961efa02bc26908f21e42024c475100d011616d837c808309bc3d4403f894a021416d84ae807b109c1854039836600de0bc8085035d00d61228782806709bc2744031847a1b643c34029846e2022012c52b0f0d008e23f8446803f0d7c3c4401d86aa0e0200bc3410d7d00561b0825b0951004e37087bc801f06fc3a2400984ae09da001c41d013a147a000c00100120a7c24d800280130024001c0030c59002600a800f000205ac00983b30c62002431b40158c56000c00083b50c5a004e229845107a9003e01185de8007008c2ef800305560e1c0008017109e0f4c28684cd0a4218e2004c52505f9000600080038c620eac1f2802a800318a40018023044a08a400980150bc217941df839f003a179c00f8001007a176423282010be207cc1ed80230be20e7c1df84510a1e1434378851d00120c3c2178411055a03442f782830bb60ecc01c400980a60e7c011821d068e0a5c397813501120a7c3d68009001e131c141811705e6031200fc023003a179c1df8451089e1d64286840b00ba05842f881eb06d1007601187c1073e0a8c02184f90be20efc2ea80c7089e143c28685130de2102c2668161051e07ac0f6830f06c61b8c2f682d308061764284804b0e5e022417485d700ca0074243833f09a6024c00f84f2802b004c00a80178e6618aa00ac01300460f5c0ba86290006005c31e8037002a1c8c205850d056a0efc38080350ccd00563318451089e19ac00a831f07a20a6c1cc8443053e146a00bc62900060e7c15880290066005c378850f07be1d6c1de84650c95005e314802905620e7c00b82070a261d6c0184017802e18a40148025006100ce158839f07760f7c287850d0de2102c391803185fa1922014c2b1073e005c2298451076600a41dd83df0a1e143428986f10816081c39e872305e610a40a9815103ba0ff43018645020e0b3402c85f5006601fc2ff402987660ac41cf8453069e1144116834b068e00c41cb8419076e0f7c28785130de2081c39e802900730bcc0ee842880630ac41cf80170c7e1d6c2898207004900a6325860d006e041c022401588a60d3c116834b068e19ac20c8662802718a401183d702ea00fc02480150052004c1cd839d006a19f2009c013021a13ea00ac01506061d5a014c62900460f5c0ba8049006204340144031909e0e6c1ce85f90cfa06341c840298c52008c1eb8175007e012400a8029055601043ad4029909e00c400985f5031a06143d9864909c2143426685210c960f2c32382d3005217fa018c10d01f213ec0c7839d0f66192200ac0310c06005401a80f880630434155884f006200e400a805b031a139c03f860d0bf60f2c169860a80730aac01c805681f31914086839b09f5016e00980150be5015e2498386809300fc01183d702ea18a400185e10086008c2ea884f076e08741a58225068e0a9c27385f1079617b416983870bb21434025840b099a0f0c14781eb03de07b40d4830f06260c4439780f90f9a04d428b800f022e01242f780350bd61154374404980621f3a01fc84f076a008c3148453069e08b41a58225068e113c114803f0bc2179c20c83cd040217c42f681f3080a173201fc02307ae05d401f8049006a19ba024c03f0c52008c1eb8175076a114c1a7822d06960d1c20c80350c8a1abc01b82b50a0101061d28512807f18a401f8513040e0ad4087403f909e0edc24b4025856a1f0a001c023008205bc00185e30c7619643088037077e0094330803f009219541ee8513040e040c02240498046178c0b78659007e0efc229834f045a0d2c1a383b50832195c02480230bc605bc32c803f077e016c32f8057031e1c0432d405b877e0f6202bc34b068e114c1a7822d076a106432b87b30c0a0054143403f85620aac32a865707a2213a012c0230006178c31d80370c2201040b7865903f212ec20582070a1a009415a87a70cbe1ecc302801501f90096020816f0006196431d861103f2102c28683bf031e125c32d4003808205bc0118025007e000c3218619006e0f1439181010976081c02d8665002e016414f82a50422071c07f80570f56056c33c838d052a0c3207fc007005a18243a980fe80b705bc32187230976081c0808057030a071c108405782de190c01b818d0bee004c02b40038082009401f803500b619141cd82b50005016e1dd803f0e46102c2868497006a18ca001c3bb07b6000c01b84f88007144c103850d0932183c0fa81010632000a01ac453006900fe0b780230bd217842ee81f90816143425c84f503e60efc1ed838905ed00d60c783f8804b01040b78023004a00d42f485e10bba17c41df85a507a2102c427850d096e179201ac453069e08b41a58347007e190c307864b006a04041e88419109e0ecc31e864902aa011201fc03f07a219ec31085a5020212ec10382b500b501161588754807f00dc2298451109e0e5c1cc83b3007e05a41df803703360f7c309861f008a143a0b4c03f0c32199433c8101002e0ca20aac491008b) (ReplayFast.packedGroup 6 0xa601482090a8d013e1af801f000e16342bc823d05ba0df427f852b0652115c20e80f70676152a016c587066a1612011c565066a159a00fc00709460bfc2a64007849e001c0998007003e1674034883b0046026c2c0402385fe001a00fc02d009e01ac00f825706be0dec0438023083a201c29485330d9214dc27b8130810f0ac404341138b0e15dc04dc2b10f0d01262b38561051e157a00fc42b087e0d7c00f85410a86123429d852b04ae08dc0248277010e046c26882f50afa08242c340878ace1e1c2af406b86be0ac4194404f800e01ac04387ff061a0c5c063804f0ad1021e05987f9085605a400f817d0a76150c295848d013602cc1278049101a057c20e83f30362055c0cb807b060a017c089406b8572158a016c069000f093c00383570fbe128c01685930aa6160411b820f00d620ec2b587290d7e095406080a70526031c06487430b1500b600384a30fbe0d5c12780870e521afc0608293005a0c9c06380ed002a0d7c02785450ac200a4082c281008900562b1858305b60052016c42b087e00b2043c06b000d00b61af802d003e150427b8044805b0d7c2c1825d0dee0112003c37b106e0c4400381c1005a10ac02780c7064e0c5c1498135010e11fc12b835f0d22041426c84dd0a6e13dc22f82d106f9041612b823704ee0414367404f86f62094255852b00921074011402d8236095c1af82370fba0ffc29d85430a5612340248277020a125417a854e800f0dec003831f106e095c1af8377049e10ac22e853b0a8614ac246880d02be0fcc0d88145029201f43a540078326093c016819b063601f4003812e805b064c41b825706be093c215845d0a76150c295848d101a057c1f981b10616013c03e80e3025e065401680c2809f0ddc12781470646088402781970a5e0ba20c9c83706f60c7c12b835f085611742a1848d0a7614ac0af880d009206c41f9841d032502b61938317052602b409a43298b1e1e1c2bc431f88fe1baa18dc327062e013c18cc2e902690c5618a871a861b093c059809b06190c5e1a1874c862b1df407b4313868604d2188c553066e1672113c2270f89075e145875707520eb439640018002075a03ec07b00f9001e003852f062101f603e87b486231d3c061410f8462043a182c0dd06090c3609b82e980f60ba2185c24f06860bbc09a86bf00fa030a183c221102e1c92147c209083e0a3a182c0d5002106be0d785a285ff205417f43038e4a08ba15cc25f010a0ae217fc0b301361dcc03d801101ba044217ec46f0b450bde11585a2817b093c1ab8135017a1afa038c07b00e20d1409a40ad80f602b2179c47508de164a15cc2b90b2501a605887af01b60ddc4028115105e02a4031801100d204d41a183230dda0c92003c00d000e030a0c3c4bf0462094c0bc818710150ba603e801085af08dc0ea87be802f034c054801685a709143d042cf842e059a058c24f01610b3636f878683bb07741be428d893e1b12126c40908d503860bd80e0804f0934013428788ea173a062c46f0ba501460628051050d009e1aa86890d7e009c135828d00d21452165c4eb059d0ae620282db079d067625584ad090a132c0ce42b58ece1c3a02ec2db080a0172159c70b05631bbc02241f784c6046c364853703ee133a157c49d0a52016c15e42ad842e1a62155c47d0d090a561e88294853b10fc0624035884e00d214ac29d08ca013c0a54169887610cc1cb4161846a033c1b380a6825b036c0ff40bd825a02f40b081690df2013c14a422d845a0c82151c05f0f4a0042112c05f022904c6151837c80d70ddc3b282ed06ae047c11286cd0d7e0c1c0988423042e08741428153028e01ac3da422586ee0bb405780bd02c21edc3da801105260a520b0c37705da0d5c08f8145029205843da82250e910a8e151845e8553093c09742a788e609da152c79b05470b44272422d8a460a6411640a38a56127c3ec80a30e250a861b782f8853f0c643ee40998e720264263870881d706fc075429b837e1e7214bc2370f7d0a561bb877485231b2429b81a483f3047440981f8851f08dc36d8806851b0dcc07081468183004406080c300f61b4a09ac24f0269084e0dd878c81e311dc0784203880a00da0a1c43708d503be118821280db11d40c64017802e051a025c04b01de02240a1806c838710d40e1820285130dd41444059846201620e6c20b03990a2606f842c83370ddc0cd428784ca1bea0aac47702a90a0e121882c8133205c04c41ad89ba06b2139c3650e5502b612680ac845b0de4419422b84d211e43d442198fee13f20d2c4e5034a1e6a109c2550a7a1faa051c41d043100960128213014508a60d982728437206413b4219813a21020a0c405010a0502108c53b0e61010623b8040814b06ec052420787d21122100c0df040907fe1ba84a083fb018c40841f9837607f2053c0a7027900f601e83c9100507ce1ae804483df11fc35141ed84aa07ae23a83f70319077641084fe80c311dc03041af81fa1e1a0d4c3f70d61063e12483550d12063c35f41a38292205c37c419b85de038c192418f909205a43f4418d846e1e0413c417586e211ec134846682df101438240258462083c13b802509b505ae24f852b0fb21b5c22b406186aa1e6202fc06100be00420b4c069004e138a0b0c149042e04d20aac4390fad054e20b82ff0851)))) (q (q (ReplayFast.packedGroup 6 0x44c0df87710b3502ce0e380070656091404281130b361dc40dc817904be046c1208485095602ca007c2ad001d02160e3800702260cc404280b90d7615c2062c36105b60df42cf84fd0d9202ce3f58588810b0cac2e0405380a604c203cc4b3020501160bc823f00f100fe3648102800f02940368007008a16ec12f811b048a031404285c302f2004c2d780b30ee601cc01f40c5809e169a042c46d0f2a09a4062403f8e1609041fb803e808b001c022822b05f90116022807d80da15a2034c475046a0d8412980690182136c03e86c9093e038c35e403f8a5214c426784c1037205340c5400780da001c143846d010a0bcc0948401007d021623a85b8800f167c03685910ad20d8412980070f92021409f86c909b213c2097c0ff0b55038e09f803b01c61b5206cc7cb036e07ba04bc1650df501b6036857e807b11e413e4017824202c4127801701b2205c4118307007a04bc117846b09ae025a098c2950a7211aa002c1bd000901b6089806d04ce1b0c3f2859f02620492036c06d0b2104c6401816d081904b6197859a808f092c023821080df01bc1a882f107260e54218824c80db15fc0368127814a044c0a88803024b0cac2cd406d84a609c43e5884500d9044e0278550820b046c064819d027606840cf84c88207097c3bd410187de0e3437340958192025207ac4d70e7e10a2078c53b0956069205bc2c7030a05da055c25709bd004605580b7002103b627682d481d311b43af409982aa0262072c3730ec100b6121816a800705440c8802d00060402068c253041206ec08180d0814f082405340e3811e0012070c24f0345026623b86f500820d5404c40df886e03c206ac0c7054102661bc826f089e0262068c23304a608a2000c24b024209ac0df878303c607842128159000210f406840c386c20aca022c36104320112027c04f01850346070874681870ccc2cf40c189b20abc40f405d846608c42b6404f809e08ac17e805c80f31ef403c8188807f0d8401f40bb880a1aaa02ec2db009e017417b40af8e1615ca056c4ff0a561c2c2d940a784b60582012c20f004900060ed80008053095401440a5800e167a04dc3b102a5025610481a6811708cc0d64087846a086a03ec243024d01c612981b303d501ae125804680d3094c0d9881e80bb09840b7404f800e01261bd82e1036e0b6c1fd87cb108a1ada023c52b0ef20a3201ec1c50605001e00381b5048e1db401e808b000e06d4123837b05c20b6c023805504f609a404680d0808f0b6c1bd82e1000e06d434786a103421a7201ec6dd000d00b60a880f50321001e003802388ea1642003c0070b2100260df87450ab5001e016837b0012001c0238023007a013a023c29b08fd008e004800706f60b840a883e900c603b41624007805a008c003837b08fe07fc06382db06ba0df427e86c90d7a15a2011c00705b60d741be82190381001e0168007086e10ac004837b00460b6c4188310800f001c016c37b05c20b6c356400780120dec0038023808e11fa003c023000e0024125837b05c20b6c317802d00ba0c42016c3770242148c39c846b083600b41ac81d706a20c7404d402386ee0024011854d05da01242138321024a1112011c37706f6008c2a6404f8b36012e19a859680930bb4190805305f1011e07583770242109c176824b089e04b40ff84370a4609bc2358321079a012c0b383ef044e1fd2014c25704a216da004c591008e15fc014804903e613fc282849f091a047408781d505ae00242a28561051215aa024c0070ab500a6024857f008e0bb43dd81f309fe141424f848d023a043c01440498afe0d7402382ed000e1eec2aa8105021d011e003857f0ab620ac2cd40298a9204b40ea80090b150086010859c80470bb423f8437045900862ae882b0b01007e10480a4802b10dc0244007849e001c00a801f06ae1f7c05a813700f60c140ff401f802a001c00f80df0402058c056401f802a0bfc00a8007086e00cc00f87ff015a03540588070803f005400380331086008c1b0837d09fe1414295848d06520a5c2c482090afd005600380af002a001c1ba8437010e153200ac007009e00541bd82e10a9a008405d801f0dfe0a4c02382c1058a0f9c1454021812a1b440618021098900560988343009e093c0978007086e031c1ba832100a60ba407280150f0a070411b836104aa1af405381130d921364014404f800e10dc23580e901c609bc1ba824f023e0dec03e854d009e0b8403583cd0da20adc034884680fb01f415440af83fe10dc1ba82ed0642014c1ab84a30fbe093c09880af018104c612786be81db01540b94071860a1c940458070815b10dc1ba8317064a0bbc18c409b87d20afa043c325015a0c2a024c049064d01ae21b819b04de113c1f482c700421c94061822f00d30764224404f80fa0c4c190404988d60a640a5402d87e201bc164401f84da1104127811f102a1cd43a8817b01da03940084007800e007c2cc802d0fbe0c5419d8552805b0cd42ce401f803e001c127804f00d200b41ab87df062a1ca435f80c10fbe0c5411b8049087e03b4193849b04090126024806b0b0a0cec2a4406b86be01ac02240498aca0cec2a2402d8a9a00b441e849b040100b6024802d046e0d7c3fd806b06fa0b742ca87870af501ae12b84fd0a0a1f5424682a680d302f400380690a99) (ReplayFast.packedGroup 6 0xdb40638825096215042028460803320742d188250956127c131836d002e11f41b7801d0ab61c7c3ed809d0b36109c42040158486095400a802d04f2206c0c684d909b60e843648537093e1cec3ec80190096168c1b6845d0f36209427283c108220fb401d808f00ce0e2a025c25504860054016827909b21b2400780170096167c3f5804f82aa1622025c05710350056138800f002e20ac2cd80150b460dc43cb8589021e029c26d80a30b3d00b6121857f005a127c295873b0fb21c4c22c80730306027420e83f3033215ca016c255001e005c25584db0e2a0dac09e802d0b46012c0aa83e0805b09c4016404b818e1c442c481f103ea10dc22586b5064e0fa424d400f802e003c23b85a2801f11b4121801704c611f42c880150b3620ac2bf802d04f2136400786c90a6e1624272879b035607da016c0150b3620ac2bf87cb036201ac07840158b22098c1b6801706a600542bf802d0522127426c85290ed2074c38a402d8486046413c84db005a0b9424a4015802e164400a859f0ffa1624007815f0362012c2a8807f09561b2403582af0ae5012e0df80550f9501263428793048e15fc022c4a70ae5010e1b7801d0ab6142c0d883850ae62114022401f803e1622000c1bf04d604841258001084a0564210843d012e1fc201ec4770e3100de2838098801f06fc26c800f09b500ce0db87cb0d3d00c63af859e805300a4086810b0d0500a634381090d25008e0c78016802b11c400a401b88e2039a00ac26306da028c29d84ab0fba04f421580d48027005c1aa80070b3e0dfc16c8061001615fc1b7838108da017400a82df0026006c01485890ad2166c05782090376046c20f8535006213540bf845a8037149c15d883c802b001c2cf87af004613a2009c00b000e167c08f80f702661c9c38d8285043a1c1c04d400d838610a2005c0070b3e02c400b835506fe1dfc005800d05460b7a003c0170a0e15fc00b8355000e063c3b5830f0026005401b803d0fc211b43e5801b016a174401985c8807b00dc00a8007002e0d540c7876b0fc211b43e58068806f005c0038015061e004c0c785bf011a1f2c0db83fb07ee164c20286b88047085c0f3401b86aa0dcc28182cf0d7d005600380170e1a1dfc091807b05be003406b822480271ce4069826f0a46113c1aa8373023e059c3e6872700dd001e2b48013002e018401180070026005c37e8271036e1f2c05a850300e608f4030825502361a5413c84d909b601b400a8574800f004c003801b004711c42d1401b800e06bc2cd4007800e01842d040138ad2046c00b823d0b2209243cf847d0d0a006c2d18405002605e4139858880370f8c054868b0fce0d9c03d859b0ede0b9c02f8115018e00da00bc0070b41004e0a0856e800f001c046801306f60b8416d80ba8027168c003c04f002e001c09380170afd001e00d80070026151a00bc04f0aa2008c00b801b002602941ad825305b6012a00bc55b009e00f400b8550807b008c2b4801b05b6012200bc26f06f2071c227801b002e004a011c591009e1bcc00d80130aa1006e00d8022806f046c03c401b85fa20742bf82fd0046006c115859f0666154200dc46d006e1ddc215880f0dea0de41158269038e0dec01e859f048e1ce42918817009a040406380530e5e106c04487d100ca0fac1c7815b03fa0b8c421869d0d521a6c35286a70d1a0e8c0a781cf0036010c1e384b50902120c0e481d105d6024c20a40378de615a4115859f0ae605e412f823908da018c01b858880c7046c03e40378ae615a41808401006e06c413f4057883a1cda010c7eb019e046c11880ef041206ec010405584961dc2025c37d047613fc3f68504809309541b0811b04621fcc17d837d033e13fc28284850a56123440381cb0f7d00be1b980e0804309640ce40158366061a009c573002602cc1fd801508f206a200ac01501fa1c2a00ac01501661f9c2d840158b3602b400a804b0166015c03887870a5214dc2d187dd08560cac2cf806307d21aec2938449005e1ecc02a40158166005411580aa802b001c00a857f06c200842ad80491051005600380150b6a20ac2d440b3816e02cc2df40b78166005406185b8816715cc05980ad83e6005405640b386c2001c0f681dd03620b6442183e900c602da024c49d093e012441c407d837608543f5406d8d9214dc14f882480931b2429b82a4802b0054024837b05c20b6c23c86ac802b005403687e50b3d005603e80150e4e01cc42282cb015d01f616d837b05c20d6c00383fb0ab60df435286a909fe0754083405580c60fa40b98055058501b61bd80d8806708c403e4015802a00cc036859f06b60b6c0ee85c080db005401980aa80d309d42c440158b3601a4195859f002a1ebc274821703ce0d0c130806d06be0c2421582cd08b901a603480ab0fca164a034c32b0b3e1ec40368271106a09d42c540158b3602ac034800701b610dc0a1801501ea081a055c32b0b3d01a6034859a810b1d8c360810e80d301b4415806880fb08240554071800e15fa034c5ad0b621cc429d852b0f0e01b2003c1c700fa071c0348007061e01c40e38125000d01c626180c480d3071c003832b066201c4042811300d2156405c86bb0aad01a60e3811301f601a405c86bb0b2d01a6034858e80e3207404280b3002601c409740b3838e001c059832b048a)) (q (ReplayFast.packedGroup 5 0x10ac22e853b0a6e01ac0608572800306fc13586fb02ca1f2c00081590055002e0028569002e099c00582d30afd002e00285690046156c13380170f42039412380450b35001600b800b08fa010c00b800d0aa2002c23e800f0ab600142cf801106a6166c02481fb0b11004600b800b08fa142c0d8878f0b460e141018572801f0d5400380308017002c2ad800f0b4616442388014801716440068551000a071c00580130ae5003e2c88005002e0dc4007859f02aa11dc06f843700c21ea42ad8223003e166c1a982ed0e3a1ee43e9400f8b22005c0088004801b001400b800d0b3e003c2c8805908e2168c008c15500421622007c00d0b3e0d9c0028017001e168c0ba842b056a013a007c00d0b3e0014131800f107e156a007c00d0b3e0014124800f08da1a142c481bb04161014066400f802e07342c4824905550036002801706de003c2c8800d0b12082c008855b06aa0f8c04e801904261d842cd401981d2005a008c00d0b12032412d800f0b22001400b809f03f21c7c215836d02ea168a006c00f0b22005c1b78005038e099400885a306da098c00c846d087e007422584470ab60e9c04f871f018e0be40064019802e003c2c8847d002e0dbc002843f003a111c2ad841d0915004623d8710801f005c1b7800504aa00442c4800f01f2009426c859b05da1f8c0aa85a2801f11b4238800e802300141078255047a06ec0828094801f1c442d14005802e15fc00c80110a0e156c007811b0b2208dc00a84710b4605542c484a50956127c00d859f06ce00a436a809d096203ec12a87f5100215cc2cb817901160cb42428083000900a6213859b05ce125200dc0170032141c2ad80110b2208dc00a84710b461294255849f0daa027400780df0f52100410f821703be054401c8572803300442c88017003205542d1847101fd00662a88139002e162400d85a308ee00a407980188053005c2a8801b0b4611dc21b844b088e0fa421385970672166a00dc0110b2208dc00d40198aa2167c06580110b22005c34b84710b460dc401e812c802300a400b847d048a1a143d185890b4600440a0859e8023005c23e80190f2a087c28582450022045c0b681de8023005c00c80dd0a0e156c12180c702720274008802d025600fc24e402d802e11f43af83450f2a088403981e8803315440638139005a00642cf80f300a200d40964029903a168c131836d002e11f401d8551009600642cf80290ab60f8c05f812c80531c7c04e80a10b36109c0f2844d02e200a2025c0c90196162414e859e807720742d1826306da005c23e82450d0a141c2ad8111013a1c7c02183e0805b10ac40e85a304c6) (q (ReplayFast.packedGroup 4 0x1c642cd82e70a460204137846908020b641b1849501d900060058591000a15a400084db0a56000c2bf87870b3600242ad80070b3e1ec405e85890f9606dc2b9862501a1001e0058591002e00142b483730002136c29580030afe1e1c2cd80090ab600f42d18007010a15442c4820f04d600bc0194009802e000426d852b000615fc3c3859b06a6127c26c8537000a15a41b9811d050615442cf876b0b1200f43b185a28007000426d852b093e136429b80030ae600242ad81190e761f6438982bd00ee01d40c083a100b60fd426c853709b6002c2c88237000a15a400b81b704a61cc424285a30122104c0aa8477009a16240ae86b28013005c002800d0ad1000e00084db000a15a400b824b0006162401380088007000426c8537000a15a400b80030ab6003601b87310b45000e005859104a2000c00084db093e021c00687d88007000426d852b093e002c2c880030ab61f64389800d813a10743fa4003800a15a400b80270a0e162410685508003002c2c88237002e00142b483730002168c0aa826f0b12094408782790afe06c401b855b0f96059c00140018016164411b801704ae057c13b81b100021624106810f0aa215fc283855b008e1f2a000c00b0b22095c0af81b1000a15a400b876b0aa203e42bf802701d6156c2cf83650002) (ReplayFast.packedGroup 1 0xb800108da0e0c00b80050ad2002c2c8800108e2168c23680610ab60464020859f06e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12985 : (runProg 6 (evenMask 217) (s12985,get4 s12985 0) p12985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h44 h56 h62 h72 h80 h87 h92 h102 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u81 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u84 := (R (R (R (R (R Z4795 u8 8) u20 20) u56 56) u72 72) u120 120)
  have u23 := (R (R (R (R (R Z4822 u8 8) u56 56) u72 72) u87 87) u120 120)
  have u38 := (R (R (R (R (R Z4872 u8 8) u56 56) u72 72) u102 102) u120 120)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have good : Claims4 f s12985 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1408 u92 92),Z2787,Z6156⟩,⟨Z300,(R (R Z1658 u80 80) u92 92),Z3317,Z6696⟩,⟨Z573,Z2179,Z3762,Z573⟩,⟨Z1105,(R (R Z2484 u80 80) u108 108),(R (R Z4837 u8 8) u72 72),Z1105⟩⟩,⟨⟨(R u65 Z63 65),(R u93 Z1490 93),(R u124 Z2976 124),Z6288⟩,⟨Z472,(R u44 Z1820 44),Z3454,(R (R Z7426 u16 16) u80 80)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z2236 u108 108),Z3857,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u23 Z1154 23),(R u49 Z2527 49),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120),(R u23 Z1154 23)⟩⟩,⟨⟨(R u1 Z103 1),(R u62 (R u29 Z1509 29) 62),Z3044,Z6420⟩,⟨Z506,(R Z1866 u108 108),Z3531,Z506⟩,⟨Z750,(R u109 Z2313 109),Z3885,Z750⟩,⟨(R u93 Z1286 93),(R u49 Z2586 49),(R (R Z5490 u56 56) u120 120),(R u93 Z1286 93)⟩⟩,⟨⟨Z182,(R u29 (R u23 Z1568 23) 29),(R Z3237 u61 61),(R Z6528 u92 92)⟩,⟨Z550,(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),Z3620,Z550⟩,⟨(R (R Z960 u17 17) u20 20),(R u45 Z2386 45),(R (R Z4772 u8 8) u72 72),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1355 u92 92),(R (R (R Z2653 u20 20) u56 56) u60 60),Z5980,(R Z1355 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1414,(R (R (R Z2836 u87 87) u103 103) u120 120),Z6212⟩,⟨(R (R (R Z349 u72 72) u87 87) u103 103),(R Z1762 u97 97),Z3335,Z6770⟩,⟨(R u44 Z580 44),(R Z2185 u108 108),Z3767,(R u44 Z580 44)⟩,⟨Z1119,(R u49 Z2492 49),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120),Z1119⟩⟩,⟨⟨(R u65 Z67 65),(R u93 Z1495 93),(R Z2997 u126 126),(R (R (R Z6308 u16 16) u80 80) u92 92)⟩,⟨Z486,(R u44 Z1827 44),Z3460,(R (R Z7463 u16 16) u80 80)⟩,⟨(R (R Z695 u16 16) u46 46),(R Z2240 u108 108),Z3873,(R (R Z695 u16 16) u46 46)⟩,⟨(R u23 Z1161 23),(R u113 Z2551 113),(R (R Z5069 u56 56) u120 120),(R u23 Z1161 23)⟩⟩,⟨⟨(R u65 Z118 65),(R u93 Z1529 93),(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6440⟩,⟨Z518,(R (R (R Z1920 u97 97) u102 102) u103 103),Z3574,Z518⟩,⟨(R Z774 u80 80),(R u109 Z2318 109),(R (R Z4739 u8 8) u72 72),(R Z774 u80 80)⟩,⟨Z1309,(R u113 Z2604 113),(R (R Z5689 u56 56) u120 120),Z1309⟩⟩,⟨⟨(R u65 Z221 65),(R u93 Z1583 93),Z3261,Z6556⟩,⟨Z556,(R u45 Z2095 45),Z3675,Z556⟩,⟨(R u84 Z1018 84),(R u45 (R u39 Z2396 39) 45),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120),(R u84 Z1018 84)⟩,⟨(R Z1359 u92 92),(R u124 (R u84 Z2674 84) 124),Z6008,(R Z1359 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z1437 u20 20) u60 60),(R u49 Z2895 49),(R Z6252 u92 92)⟩,⟨(R u1 Z414 1),Z1799,Z3352,(R (R Z7081 u16 16) u80 80)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R u44 Z2191 44),Z3797,(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1142,(R u113 Z2511 113),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120),Z1142⟩⟩,⟨⟨(R u65 Z71 65),(R u29 Z1501 29),(R u124 Z3026 124),(R (R Z6328 u16 16) u80 80)⟩,⟨Z496,Z1834,Z3465,(R (R Z7482 u16 16) u80 80)⟩,⟨(R Z719 u80 80),(R u44 Z2247 44),Z3877,(R Z719 u80 80)⟩,⟨Z1201,(R u113 Z2556 113),(R (R Z5189 u56 56) u120 120),Z1201⟩⟩,⟨⟨(R u65 Z128 65),(R u29 Z1554 29),(R u109 (R u93 Z3150 93) 109),Z6464⟩,⟨Z536,(R u39 Z1987 39),Z3591,Z536⟩,⟨(R u84 Z920 84),(R u109 Z2328 109),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120),(R u84 Z920 84)⟩,⟨Z1322,(R u113 Z2615 113),(R (R Z5849 u56 56) u120 120),Z1322⟩⟩,⟨⟨Z244,Z1606,(R u62 Z3268 62),Z6588⟩,⟨Z560,(R Z2133 u97 97),Z3729,Z560⟩,⟨(R u84 Z1031 84),(R u109 Z2411 109),(R (R Z4803 u8 8) u72 72),(R u84 Z1031 84)⟩,⟨Z1368,(R u113 Z2719 113),Z6024,Z1368⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u93 Z1485 93),(R u113 Z2933 113),Z6272⟩,⟨(R u65 Z447 65),(R (R Z1814 u97 97) u103 103),Z3422,Z7323⟩,⟨(R u45 (R u29 Z628 29) 45),(R u44 Z2199 44),Z3837,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1146,Z2522,(R (R Z4867 u8 8) u72 72),Z1146⟩⟩,⟨⟨(R u1 Z92 1),(R u29 Z1505 29),(R u124 Z3032 124),(R (R Z6344 u16 16) u80 80)⟩,⟨Z501,Z1848,Z3503,Z7678⟩,⟨Z724,(R u44 Z2257 44),Z3881,Z724⟩,⟨Z1254,(R u49 Z2576 49),(R (R Z5264 u56 56) u120 120),Z1254⟩⟩,⟨⟨(R Z165 u20 20),(R u29 (R u23 Z1564 23) 29),(R u62 (R (R Z3182 u46 46) u61 61) 62),(R Z6512 u92 92)⟩,⟨Z544,Z2030,Z3614,Z544⟩,⟨Z927,(R (R Z2381 u102 102) u126 126),(R (R Z4761 u8 8) u72 72),Z927⟩,⟨Z1343,(R (R Z2649 u56 56) u60 60),Z5960,Z1343⟩⟩,⟨⟨(R u38 Z267 38),(R Z1630 u16 16),(R u124 Z3297 124),Z6664⟩,⟨Z564,(R u44 Z2151 44),Z3741,Z564⟩,⟨(R u29 (R u23 Z1044 23) 29),(R u109 Z2424 109),(R (R Z4827 u8 8) u72 72),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1380,(R (R Z2782 u120 120) u126 126),Z6092,Z1380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1409 u92 92),(R u39 (R u23 Z2803 23) 39),Z6184⟩,⟨(R u23 Z317 23),(R Z1736 u33 33),Z3318,Z6748⟩,⟨(R u44 Z574 44),Z2182,Z3763,(R u44 Z574 44)⟩,⟨Z1111,(R (R Z2486 u80 80) u108 108),(R (R Z4838 u8 8) u72 72),Z1111⟩⟩,⟨⟨(R u65 Z64 65),(R u93 Z1491 93),(R u124 Z2986 124),(R (R Z6300 u16 16) u80 80)⟩,⟨Z475,Z1821,Z3455,(R (R Z7433 u16 16) u80 80)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z2237 u108 108),Z3861,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u23 Z1155 23),(R u49 Z2529 49),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120),(R u23 Z1155 23)⟩⟩,⟨⟨(R u1 Z104 1),(R u62 (R u29 Z1510 29) 62),Z3051,Z6428⟩,⟨Z509,(R Z1868 u108 108),Z3542,Z509⟩,⟨Z767,(R u109 Z2314 109),Z3886,Z767⟩,⟨(R u93 Z1293 93),(R u49 Z2589 49),(R (R Z5495 u56 56) u120 120),(R u93 Z1293 93)⟩⟩,⟨⟨(R u84 Z187 84),(R u29 Z1569 29),Z3258,Z6536⟩,⟨Z551,(R (R (R Z2081 u72 72) u103 103) u120 120),Z3633,Z551⟩,⟨(R u84 Z970 84),(R u45 (R u39 Z2393 39) 45),(R (R Z4773 u8 8) u72 72),(R u84 Z970 84)⟩,⟨(R Z1356 u92 92),(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z5988 u92 92),(R Z1356 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1416,(R (R (R Z2837 u87 87) u103 103) u120 120),Z6220⟩,⟨(R (R (R Z350 u72 72) u87 87) u103 103),(R (R Z1763 u97 97) u102 102),Z3337,Z6809⟩,⟨(R u44 Z581 44),(R Z2186 u108 108),Z3773,(R u44 Z581 44)⟩,⟨Z1120,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4848 u8 8) u72 72),Z1120⟩⟩,⟨⟨(R u65 Z68 65),(R u93 Z1497 93),Z2999,(R (R Z6312 u16 16) u80 80)⟩,⟨Z488,Z1828,Z3462,(R (R Z7464 u16 16) u80 80)⟩,⟨(R Z696 u46 46),(R u44 Z2243 44),Z3874,(R Z696 u46 46)⟩,⟨(R u23 Z1164 23),(R u113 Z2552 113),Z5147,(R u23 Z1164 23)⟩⟩,⟨⟨(R u65 Z125 65),(R u93 Z1531 93),(R u124 (R (R Z3103 u92 92) u108 108) 124),Z6444⟩,⟨Z519,(R u38 Z1936 38),Z3575,Z519⟩,⟨Z776,(R u109 Z2320 109),(R (R Z4740 u8 8) u72 72),Z776⟩,⟨Z1311,(R u113 Z2612 113),(R (R Z5694 u56 56) u120 120),Z1311⟩⟩,⟨⟨(R u65 Z227 65),(R u93 Z1591 93),Z3263,Z6564⟩,⟨Z557,(R u45 Z2096 45),Z3677,Z557⟩,⟨(R u84 Z1019 84),(R u45 (R u39 Z2397 39) 45),(R (R Z4783 u8 8) u72 72),(R u84 Z1019 84)⟩,⟨Z1360,Z2681,Z6012,Z1360⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u29 Z1473 29),(R u49 Z2902 49),Z6256⟩,⟨Z429,Z1800,Z3357,(R Z7177 u92 92)⟩,⟨(R (R Z615 u92 92) u108 108),(R u44 Z2194 44),Z3799,(R (R Z615 u92 92) u108 108)⟩,⟨Z1143,(R u113 Z2512 113),(R (R Z4858 u8 8) u72 72),Z1143⟩⟩,⟨⟨(R u1 Z89 1),(R u29 Z1502 29),(R u124 Z3028 124),(R (R Z6332 u16 16) u80 80)⟩,⟨Z497,(R u44 Z1835 44),Z3467,Z7577⟩,⟨(R Z720 u80 80),(R u44 Z2249 44),Z3878,(R Z720 u80 80)⟩,⟨(R u23 Z1203 23),(R u113 Z2557 113),(R (R Z5218 u56 56) u120 120),(R u23 Z1203 23)⟩⟩,⟨⟨(R u65 Z129 65),(R u29 (R u23 Z1555 23) 29),(R u109 (R u93 Z3151 93) 109),Z6472⟩,⟨Z539,(R u39 Z1996 39),Z3595,Z539⟩,⟨(R u84 Z923 84),(R u109 Z2356 109),(R (R Z4750 u8 8) u72 72),(R u84 Z923 84)⟩,⟨Z1323,(R u113 Z2616 113),(R (R Z5859 u56 56) u120 120),Z1323⟩⟩,⟨⟨Z247,(R Z1627 u16 16),Z3274,Z6596⟩,⟨Z561,Z2136,Z3735,Z561⟩,⟨(R (R u84 Z1039 84) u92 92),(R u109 Z2412 109),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1369,Z2734,Z6036,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u93 Z1486 93),(R u113 Z2934 113),Z6276⟩,⟨Z455,(R Z1815 u97 97),Z3427,(R (R Z7403 u16 16) u80 80)⟩,⟨(R u45 (R u29 Z634 29) 45),Z2209,Z3841,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1147,(R u49 Z2523 49),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120),Z1147⟩⟩,⟨⟨(R u1 Z99 1),(R u29 Z1506 29),(R u124 Z3033 124),(R Z6408 u92 92)⟩,⟨Z502,Z1851,Z3505,Z502⟩,⟨(R Z745 u16 16),(R u44 Z2260 44),Z3882,(R Z745 u16 16)⟩,⟨(R u29 Z1255 29),(R u49 Z2577 49),(R (R Z5299 u56 56) u120 120),(R u29 Z1255 29)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R u29 Z1565 29),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z6516 u92 92)⟩,⟨Z545,(R u39 (R u38 Z2032 38) 39),Z3615,Z545⟩,⟨(R Z934 u81 81),(R u45 Z2383 45),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120),(R Z934 u81 81)⟩,⟨Z1350,(R (R (R Z2650 u20 20) u56 56) u60 60),Z5964,Z1350⟩⟩,⟨⟨Z281,(R (R Z1653 u80 80) u92 92),Z3300,Z6668⟩,⟨Z565,(R u44 Z2152 44),Z3756,Z565⟩,⟨(R u93 Z1076 93),Z2435,(R (R Z4828 u8 8) u72 72),(R u93 Z1076 93)⟩,⟨Z1381,(R (R (R Z2784 u102 102) u120 120) u126 126),Z6104,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z1410 u92 92),(R u39 (R u23 Z2807 23) 39),(R Z6192 u92 92)⟩,⟨(R u39 (R u23 Z320 23) 39),Z1753,Z3323,Z6766⟩,⟨(R u44 Z575 44),(R Z2183 u108 108),Z3764,(R u44 Z575 44)⟩,⟨Z1114,(R (R Z2487 u80 80) u108 108),(R (R Z4839 u8 8) u72 72),Z1114⟩⟩,⟨⟨(R u65 Z65 65),(R u93 Z1492 93),(R u124 Z2987 124),(R (R Z6301 u16 16) u80 80)⟩,⟨Z478,Z1822,Z3456,(R (R (R Z7436 u16 16) u80 80) u92 92)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z2238 u108 108),Z3866,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u23 Z1158 23),(R u49 Z2530 49),Z4996,(R u23 Z1158 23)⟩⟩,⟨⟨(R u65 Z115 65),(R u93 Z1527 93),(R u124 (R Z3099 u108 108) 124),Z6432⟩,⟨Z510,(R Z1869 u108 108),Z3566,Z510⟩,⟨(R Z772 u80 80),(R u109 Z2315 109),(R (R Z4734 u8 8) u72 72),(R Z772 u80 80)⟩,⟨(R Z1304 u81 81),(R u49 Z2590 49),Z5666,(R Z1304 u81 81)⟩⟩,⟨⟨Z194,(R u93 Z1580 93),Z3259,Z6548⟩,⟨Z554,Z2083,Z3642,Z554⟩,⟨(R u84 Z971 84),(R u45 Z2394 45),(R (R Z4774 u8 8) u72 72),(R u84 Z971 84)⟩,⟨(R Z1357 u92 92),(R u124 (R u84 Z2663 84) 124),Z5992,(R Z1357 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1419,(R (R (R Z2838 u87 87) u103 103) u120 120),Z6228⟩,⟨(R (R (R Z351 u72 72) u87 87) u103 103),Z1765,Z3339,(R (R Z6938 u16 16) u80 80)⟩,⟨(R u44 Z585 44),(R Z2188 u108 108),Z3793,(R u44 Z585 44)⟩,⟨Z1133,(R u113 Z2506 113),(R (R Z4849 u8 8) u72 72),Z1133⟩⟩,⟨⟨(R u65 Z69 65),(R u93 Z1498 93),Z3018,(R (R Z6316 u16 16) u80 80)⟩,⟨Z491,(R u44 Z1832 44),Z3463,(R (R Z7467 u16 16) u80 80)⟩,⟨Z714,(R u44 Z2244 44),Z3875,Z714⟩,⟨(R u23 Z1169 23),(R u113 Z2554 113),(R (R Z5174 u56 56) u120 120),(R u23 Z1169 23)⟩⟩,⟨⟨(R u65 Z126 65),(R u93 Z1532 93),(R u124 (R (R Z3104 u92 92) u108 108) 124),Z6456⟩,⟨Z522,(R u38 Z1943 38),Z3581,Z522⟩,⟨Z883,(R u109 Z2323 109),(R (R Z4741 u8 8) u72 72),Z883⟩,⟨Z1315,(R u113 Z2613 113),(R (R Z5704 u56 56) u120 120),Z1315⟩⟩,⟨⟨(R u65 Z232 65),(R u93 Z1592 93),Z3264,Z6580⟩,⟨Z558,(R u109 Z2110 109),Z3682,Z558⟩,⟨(R u84 Z1027 84),(R u45 Z2398 45),(R (R Z4800 u8 8) u72 72),(R u84 Z1027 84)⟩,⟨Z1362,(R u49 Z2682 49),Z6016,Z1362⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u29 Z1483 29) u61 61),(R Z2916 u61 61),Z6260⟩,⟨(R u65 Z434 65),(R (R Z1812 u97 97) u103 103),Z3410,(R (R Z7190 u16 16) u80 80)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R u44 Z2197 44),Z3823,(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1144,(R u113 Z2515 113),(R (R Z4861 u8 8) u72 72),Z1144⟩⟩,⟨⟨(R u1 Z90 1),(R u29 Z1503 29),(R u124 Z3029 124),(R (R Z6336 u16 16) u80 80)⟩,⟨Z498,(R u44 Z1838 44),Z3488,Z7632⟩,⟨(R Z721 u80 80),(R u44 Z2253 44),Z3879,(R Z721 u80 80)⟩,⟨(R u84 Z1238 84),(R u113 Z2558 113),(R (R Z5243 u56 56) u120 120),(R u84 Z1238 84)⟩⟩,⟨⟨(R u65 Z130 65),(R u29 Z1556 29),(R u62 Z3176 62),(R Z6496 u92 92)⟩,⟨Z542,(R u39 (R Z2001 u37 37) 39),Z3596,Z542⟩,⟨(R u84 Z924 84),(R u109 Z2359 109),(R (R Z4756 u8 8) u72 72),(R u84 Z924 84)⟩,⟨Z1330,(R u113 Z2617 113),Z5874,Z1330⟩⟩,⟨⟨Z255,Z1628,(R u62 Z3280 62),Z6616⟩,⟨Z562,(R u44 Z2139 44),Z3737,Z562⟩,⟨(R (R u84 Z1040 84) u92 92),(R u109 Z2420 109),(R (R Z4812 u8 8) u72 72),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1370,(R u62 Z2743 62),Z6052,Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u93 Z1488 93),Z2946,Z6280⟩,⟨Z459,(R (R Z1817 u97 97) u103 103),Z3451,(R (R Z7415 u16 16) u80 80)⟩,⟨(R u45 (R u29 Z637 29) 45),Z2230,Z3850,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u23 Z1149 23),(R u49 Z2524 49),(R (R Z4888 u8 8) u72 72),(R u23 Z1149 23)⟩⟩,⟨⟨(R u1 Z100 1),(R u62 (R u29 Z1507 29) 62),(R u124 Z3034 124),Z6412⟩,⟨Z503,Z1857,Z3506,Z503⟩,⟨(R Z747 u16 16),(R (R u44 Z2266 44) u60 60),Z3883,(R Z747 u16 16)⟩,⟨(R u29 Z1266 29),(R u49 Z2578 49),(R (R Z5439 u56 56) u120 120),(R u29 Z1266 29)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R u29 Z1566 29),(R Z3234 u61 61),(R Z6520 u92 92)⟩,⟨Z547,(R u38 Z2041 38),Z3618,Z547⟩,⟨(R u23 Z953 23),(R u45 (R u39 Z2384 39) 45),(R (R Z4767 u8 8) u72 72),(R u23 Z953 23)⟩,⟨Z1353,(R (R Z2651 u20 20) u56 56),Z5968,Z1353⟩⟩,⟨⟨Z290,(R (R Z1655 u80 80) u92 92),(R u124 Z3309 124),Z6680⟩,⟨Z567,Z2156,Z3758,Z567⟩,⟨(R u93 Z1077 93),(R (R Z2459 u16 16) u46 46),(R (R Z4831 u8 8) u72 72),(R u93 Z1077 93)⟩,⟨Z1383,(R (R Z2785 u102 102) u126 126),Z6108,Z1383⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1411 u92 92),(R (R Z2834 u103 103) u120 120),Z6200⟩,⟨(R (R Z348 u72 72) u103 103),(R (R Z1761 u97 97) u102 102),Z3325,(R Z6768 u92 92)⟩,⟨Z579,(R Z2184 u108 108),Z3765,Z579⟩,⟨Z1116,(R u49 Z2490 49),(R (R Z4842 u8 8) u72 72),Z1116⟩⟩,⟨⟨(R u65 Z66 65),(R u93 Z1493 93),(R u124 Z2988 124),(R (R Z6304 u16 16) u80 80)⟩,⟨Z483,(R u44 Z1826 44),Z3458,(R (R Z7453 u16 16) u80 80)⟩,⟨(R (R Z694 u16 16) u46 46),(R Z2239 u108 108),Z3868,(R (R Z694 u16 16) u46 46)⟩,⟨(R u23 Z1160 23),(R u113 Z2550 113),(R (R Z5043 u56 56) u120 120),(R u23 Z1160 23)⟩⟩,⟨⟨(R u65 Z116 65),(R u93 Z1528 93),(R u124 (R (R Z3101 u92 92) u108 108) 124),Z6436⟩,⟨Z512,(R Z1870 u108 108),Z3572,Z512⟩,⟨(R Z773 u80 80),(R u109 Z2316 109),(R (R Z4738 u8 8) u72 72),(R Z773 u80 80)⟩,⟨Z1307,(R u49 Z2591 49),Z5671,Z1307⟩⟩,⟨⟨(R u1 Z195 1),(R u93 Z1582 93),Z3260,Z6552⟩,⟨Z555,(R u45 Z2084 45),Z3649,Z555⟩,⟨(R (R Z988 u81 81) u87 87),(R u45 Z2395 45),(R (R Z4777 u8 8) u72 72),(R (R Z988 u81 81) u87 87)⟩,⟨Z1358,(R u124 Z2668 124),Z5996,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1425,(R (R Z2839 u87 87) u103 103),Z6244⟩,⟨(R u1 Z408 1),(R Z1789 u33 33),Z3351,(R (R Z7074 u16 16) u80 80)⟩,⟨Z593,Z2189,Z3794,Z593⟩,⟨Z1134,(R u113 Z2507 113),(R (R Z4852 u8 8) u72 72),Z1134⟩⟩,⟨⟨(R u65 Z70 65),(R u93 Z1499 93),(R Z3023 u60 60),(R (R Z6320 u16 16) u80 80)⟩,⟨Z492,(R u44 Z1833 44),Z3464,(R (R Z7481 u16 16) u80 80)⟩,⟨(R Z718 u80 80),(R u44 Z2246 44),Z3876,(R Z718 u80 80)⟩,⟨(R u23 Z1172 23),(R u113 Z2555 113),(R (R Z5179 u56 56) u120 120),(R u23 Z1172 23)⟩⟩,⟨⟨(R u65 Z127 65),(R u93 Z1534 93),(R u109 (R u93 Z3147 93) 109),Z6460⟩,⟨Z531,(R (R u38 (R Z1948 u37 37) 38) u46 46),Z3589,Z531⟩,⟨(R (R Z906 u17 17) u20 20),(R u109 Z2325 109),(R (R Z4744 u8 8) u72 72),(R (R Z906 u17 17) u20 20)⟩,⟨Z1321,(R u113 Z2614 113),(R (R Z5739 u56 56) u120 120),Z1321⟩⟩,⟨⟨(R u65 Z233 65),(R u93 Z1595 93),(R u62 Z3267 62),Z6584⟩,⟨Z559,(R u109 Z2122 109),Z3684,Z559⟩,⟨(R u84 Z1028 84),(R u109 Z2409 109),(R (R Z4801 u8 8) u72 72),(R u84 Z1028 84)⟩,⟨Z1365,(R u113 Z2708 113),Z6020,Z1365⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u93 Z1484 93),(R u113 Z2927 113),Z6264⟩,⟨(R u65 Z440 65),(R (R Z1813 u97 97) u103 103),Z3417,(R (R Z7306 u16 16) u80 80)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R u44 Z2198 44),Z3830,(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1145,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R (R Z4864 u8 8) u56 56) u72 72) u120 120),Z1145⟩⟩,⟨⟨(R u1 Z91 1),(R u62 (R u29 Z1504 29) 62),(R u124 Z3031 124),(R (R Z6340 u16 16) u80 80)⟩,⟨Z499,Z1847,Z3498,Z7662⟩,⟨Z722,(R u44 Z2255 44),Z3880,Z722⟩,⟨(R (R (R Z1251 u72 72) u87 87) u120 120),Z2575,Z5257,(R (R (R Z1251 u72 72) u87 87) u120 120)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),(R u29 Z1557 29),(R u62 (R (R Z3181 u46 46) u61 61) 62),(R Z6500 u92 92)⟩,⟨Z543,(R u39 (R Z2003 u37 37) 39),Z3613,Z543⟩,⟨Z926,(R u109 Z2362 109),(R (R Z4758 u8 8) u72 72),Z926⟩,⟨Z1341,Z2628,Z5956,Z1341⟩⟩,⟨⟨Z264,(R Z1629 u16 16),(R u124 Z3296 124),Z6660⟩,⟨Z563,(R u44 Z2150 44),Z3739,Z563⟩,⟨(R (R u84 Z1041 84) u92 92),(R u109 Z2421 109),(R (R Z4826 u8 8) u72 72),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1376,(R u62 (R u38 Z2754 38) 62),Z6080,Z1376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u93 Z1489 93),(R u62 Z2965 62),Z6284⟩,⟨Z471,Z1818,Z3452,(R (R (R Z7423 u16 16) u80 80) u92 92)⟩,⟨(R u109 (R u93 Z654 93) 109),Z2235,Z3855,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u23 Z1151 23),(R u49 Z2525 49),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120),(R u23 Z1151 23)⟩⟩,⟨⟨(R u1 Z102 1),(R u29 Z1508 29),(R u124 Z3035 124),Z6416⟩,⟨Z504,(R Z1865 u108 108),Z3528,Z504⟩,⟨(R Z748 u16 16),(R (R (R u45 (R Z2312 u37 37) 45) u46 46) u61 61),Z3884,(R Z748 u16 16)⟩,⟨(R u93 Z1281 93),(R u49 Z2579 49),(R (R Z5460 u56 56) u120 120),(R u93 Z1281 93)⟩⟩,⟨⟨Z176,(R u29 (R u23 Z1567 23) 29),(R Z3235 u61 61),(R Z6524 u92 92)⟩,⟨Z548,(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),Z3619,Z548⟩,⟨(R u23 Z954 23),(R u45 Z2385 45),(R (R Z4771 u8 8) u72 72),(R u23 Z954 23)⟩,⟨(R Z1354 u92 92),(R (R Z2652 u20 20) u60 60),(R (R Z5972 u16 16) u80 80),(R Z1354 u92 92)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z1657 u80 80) u92 92),(R (R Z3314 u120 120) u126 126),Z6692⟩,⟨Z568,Z2170,Z3759,Z568⟩,⟨Z1098,(R (R Z2483 u80 80) u108 108),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120),Z1098⟩,⟨(R Z1407 u92 92),(R (R (R Z2786 u102 102) u120 120) u126 126),Z6120,(R Z1407 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12985 ok12985)
