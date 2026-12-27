import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s37561 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 7527046286976412385308) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 1130538755796418572) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 1107962482066391052) (lf 7986815079) (lf 7986815079))) (node (node (lf 4899282953) (lf 878296495806578716) (lf 4899282953) (lf 4899282953)) (node (lf 16040583311) (lf 8265060166213724373022) (lf 16040583311) (lf 16040583311)) (node (lf 8707854109071898132676) (lf 891802896575283236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880275) (lf 11006312484) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 963869282075697204) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 7896125292435443646508) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 1130538759688732742) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358887647) (lf 135255903092846) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 237595) (lf 17046986878) (lf 237595) (lf 237595)) (node (lf 1581247) (lf 123158724870216) (lf 1581247) (lf 1581247)) (node (lf 8523603999) (lf 8707610875103090622472) (lf 8523603999) (lf 8523603999)) (node (lf 3457325) (lf 7305793455477668479024) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 7527172387765978988572) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 1130531059349127182) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 108861181181966) (lf 16577781959) (lf 16577781959))) (node (node (lf 5167489035) (lf 810737553727979550) (lf 5167489035) (lf 5167489035)) (node (lf 3691421747) (lf 900818886352863272) (lf 3691421747) (lf 3691421747)) (node (lf 663629) (lf 1130531060959739942) (lf 663629) (lf 663629)) (node (lf 2023543) (lf 129753513033766) (lf 2023543) (lf 2023543))) (node (node (lf 14295670917) (lf 1144014369366499382) (lf 14295670917) (lf 14295670917)) (node (lf 516147) (lf 7527136372163099492404) (lf 516147) (lf 516147)) (node (lf 1549291054011318296) (lf 6493884492663606050824) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 141304291655872) (lf 882795691481956388) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1302559) (lf 963853888912687128) (lf 1302559) (lf 1302559)) (node (lf 11806492703664571351088) (lf 1130480481410842632) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1153045214564942032) (lf 1152996279987929096) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506491) (lf 1062963868517138488) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 139648446742556) (lf 59926672416805) (lf 59926672416805)) (node (lf 936859236700815496) (lf 16845684774) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 8560226076996030562318) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891447050372) (lf 98966985670696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363716799950764785700) (lf 918844280247222312) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 7718232147) (lf 1071953478740197424) (lf 7718232147) (lf 7718232147)) (node (lf 16577781975) (lf 13959299128) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546404981246148614) (lf 13422362691) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466523) (lf 7896107283534492270646) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 675614714654539784) (lf 1728667) (lf 1728667)) (node (lf 3375377) (lf 9445795905419894161444) (lf 3375377) (lf 3375377))) (node (node (lf 1368227) (lf 100065759117336) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 1130511267736879112) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 9445777875628221857800) (lf 1892547) (lf 1892547)) (node (lf 3162439) (lf 9076734941847163109446) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 878307490654584856) (lf 11208302727) (lf 11208302727)) (node (lf 8707655931444491223180) (lf 8264952079822667284510) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 16375832692) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 747680005273993238) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5436219407) (lf 864785697394393132) (lf 5436219407) (lf 5436219407)) (node (lf 65424633159703) (lf 7896017206044386557996) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364932) (lf 1130512371275055172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089211) (lf 129755660517446) (lf 2089211) (lf 2089211))) (node (node (lf 118209782145159) (lf 14228676692) (lf 118209782145159) (lf 118209782145159)) (node (lf 499741) (lf 8265060184905422045248) (lf 499741) (lf 499741)) (node (lf 15101305037) (lf 140746616209416) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 9445615762534310641702) (lf 3408159) (lf 3408159))) (node (node (lf 1026915284114751620) (lf 123155503644696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167502018) (lf 10403020812) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 127552744914956) (lf 7852564549) (lf 7852564549)) (lf 3178841)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 9371720694350722990108) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 738675560569667598) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 8707745985290935238668) (lf 7449927751) (lf 7449927751))) (node (node (lf 83572078723204) (lf 900827138327379996) (lf 83572078723204) (lf 83572078723204)) (node (lf 1071961176731369614) (lf 9371900839435329765406) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8707854107422429315212) (lf 1071946881670430756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 127554355527716) (lf 2007157) (lf 2007157))) (node (node (lf 12147990675) (lf 12080144436) (lf 12147990675) (lf 12147990675)) (node (lf 35737953558553) (lf 116559775957036) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839167561) (lf 1130533264412213352) (lf 5839167561) (lf 5839167561)) (node (lf 9445881521099733975230) (lf 6494001601647080685604) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1286299) (lf 6346382606463792283672) (lf 1286299) (lf 1286299)) (node (lf 12819292319) (lf 117661435084876) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 7231916385199915925512) (lf 17114587351) (lf 17114587351)) (node (lf 3375413) (lf 8560226095687728234544) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3228021) (lf 872488965) (lf 872488965)) (node (lf 10994736873683535806474) (lf 9371846795140289593372) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7047028745) (lf 1130537656418992142) (lf 7047028745) (lf 7047028745)) (node (lf 1621353597059760200) (lf 130851414065166) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5167620109) (lf 918821190502998046) (lf 5167620109) (lf 5167620109)) (node (lf 12148170899) (lf 864791188308672552) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 1130538757541249062) (lf 5436448841) (lf 5436448841)) (node (lf 69826975031351) (lf 11811618864) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 954862087250788484) (lf 954868679756505152) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 352283) (lf 7822338320538517733428) (lf 352283) (lf 352283)) (node (lf 12765570287955020955674) (lf 7674476113383164837896) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3326211) (lf 1071946878650089508) (lf 3326211) (lf 3326211))) (node (node (lf 10551960982613777399822) (lf 6715389545532692463640) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620231151792) (lf 1130485978969063432) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 827427) (lf 8707745983091911983112) (lf 827427) (lf 827427)) (node (lf 3408193) (lf 1153049056546455608) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 90673421184014633310388236) (lf 864777994169024542) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044949476249731208) (lf 2056248) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 10066788374) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 105564055535656) (lf 1171471) (lf 1171471)) (node (lf 16443154611) (lf 1144024264971190312) (lf 16443154611) (lf 16443154611)) (node (lf 14295916691) (lf 138001863180344) (lf 14295916691) (lf 14295916691)) (node (lf 140204310323415) (lf 16375513144) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 87421443301511) (lf 954875276826345539) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056347) (lf 8265060179407863906358) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 9445408580458776805384) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 7305703377987562766374) (lf 3522833) (lf 3522833))) (node (node (lf 29140078370853) (lf 8265006119719660945432) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412128261) (lf 1130517864806744072) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 7305550241306580729868) (lf 1925283) (lf 1925283)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 963853888912908312) (lf 13355835527) (lf 13355835527)) (node (lf 11879669927) (lf 7379517371482252951582) (lf 11879669927) (lf 11879669927)) (node (lf 114912724082885) (lf 16846340214) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 9076590800270807924758) (lf 1957999) (lf 1957999))) (node (node (lf 5436219401) (lf 963864884029186092) (lf 5436219401) (lf 5436219401)) (node (lf 100617327796375) (lf 7822239236948668891180) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667591) (lf 1130531062973005892) (lf 7986667591) (lf 7986667591)) (node (lf 7852630109) (lf 140750776959046) (lf 7852630109) (lf 7852630109))) (node (node (lf 7896026202252887867526) (lf 14362632278) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 8265096213702441074752) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 7231862342004387381256) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 8560226090190170095654) (lf 3522847) (lf 3522847))) (node (node (lf 10846928731713944436742) (lf 7895918118056491204636) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8412670172895966150788) (lf 792718755963994124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 6493992581253686394892) (lf 16443580645) (lf 16443580645)) (lf 3342681)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 7896026204447548293148) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047028807) (lf 85221681070094) (lf 7047028807) (lf 7047028807)) (node (lf 6912794663) (lf 7305586271203111387150) (lf 6912794663) (lf 6912794663))) (node (node (lf 109961364447366) (lf 954848888547205148) (lf 109961364447366) (lf 109961364447366)) (node (lf 35737416605737) (lf 123155906297886) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449747471) (lf 792724804284579878) (lf 7449747471) (lf 7449747471)) (node (lf 13724904574675183108148) (lf 135250937036836) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12147990681) (lf 1144021519816441908) (lf 12147990681) (lf 12147990681)) (node (lf 31339638497305) (lf 123156845821996) (lf 31339638497305) (lf 31339638497305)) (node (lf 5839069209) (lf 1130534364192292972) (lf 5839069209) (lf 5839069209)) (node (lf 8658083937) (lf 8560036937906308562980) (lf 8658083937) (lf 8658083937))) (node (node (lf 1286173) (lf 9371648634557661675544) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 117661971955796) (lf 17114325151) (lf 17114325151)) (node (lf 8657838175) (lf 9076590792574226530312) (lf 8657838175) (lf 8657838175)) (node (lf 3424567) (lf 1098986069003108408) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 1400971) (lf 9371864809538799108124) (lf 1400971) (lf 1400971)) (node (lf 128107132035271) (lf 137998776074262) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621353597059530792) (lf 7674638246268285353998) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 112710479093899) (lf 1008895937332641822) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308920467) (lf 12214255656) (lf 16308920467) (lf 16308920467)) (node (lf 123159329734856) (lf 1130511270421233712) (lf 123159329734856) (lf 123159329734856)) (node (lf 13798700558169410289718) (lf 127555160834096) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 17044108140563) (lf 1008913531800387648) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548459) (lf 117659824472116) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 6493893499862860808200) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 7305793448880598712356) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552459926) (lf 9371720692151699734552) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441906352) (lf 1130493675550572552) (lf 140750441906352) (lf 140750441906352)) (node (lf 106994141370981130044981282) (lf 8560181037701221892104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 7674737355146901635140) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (node (lf 95119232770189) (lf 6641602572536254922782) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 16845946950) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 129752439291926) (lf 7315693613) (lf 7315693613))) (node (node (lf 10671480971) (lf 123156241842216) (lf 10671480971) (lf 10671480971)) (node (lf 1098981675319574692) (lf 1008922871206674472) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1744981) (lf 127553751547960) (lf 1744981) (lf 1744981)) (node (lf 16577896681) (lf 114362363281476) (lf 16577896681) (lf 16577896681))) (node (node (lf 118207768879239) (lf 13690830915) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575917) (lf 9371900852629469298742) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 9127264264) (lf 6510321693) (lf 6510321693)) (node (lf 3424537) (lf 891803990382542886) (lf 3424537) (lf 3424537))) (node (node (lf 88255274414894044227608610) (lf 109961363914776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111747322053) (lf 1071941932593037320) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 8707538819708075819020) (lf 1876069) (lf 1876069)) (lf 3490125))) (node (node (node (lf 7305658333200028598407) (lf 10939990040) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040468647) (lf 9371765731446508404766) (lf 16040468647) (lf 16040468647)) (node (lf 121510062301381) (lf 747687708499165220) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718443) (lf 9445615753738217619478) (lf 17114718443) (lf 17114718443))) (node (node (lf 1225023082331226120) (lf 11543273516) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 135802505322663) (lf 7896071249239915102252) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 1130538759554515012) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711431637323710524) (lf 135253889826896) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 31337759301641) (lf 1144031961552699459) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 117660629778496) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 9002749773083725561864) (lf 794719) (lf 794719)) (node (lf 3309861) (lf 9003074048749571244070) (lf 3309861) (lf 3309861))) (node (node (lf 10847144912192639614982) (lf 810733698323644444) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5839052807) (lf 1130511268005314572) (lf 5839052807) (lf 5839052807)) (node (lf 15906676933) (lf 9076536751577721241612) (lf 15906676933) (lf 15906676933)) (lf 3539291)))) (node (node (node (node (lf 1335431) (lf 3195245) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 7822284264148849655836) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 891797947900542990) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 91268994875406) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 10469531676) (lf 13624254603) (lf 13624254603)) (node (lf 1369129474381414440) (lf 963864884028997672) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12322920488879407054862) (lf 1130511269750145062) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443547829) (lf 107763280150566) (lf 16443547829) (lf 16443547829))) (node (node (lf 14295670937) (lf 963870381587324982) (lf 14295670937) (lf 14295670937)) (node (lf 11511056563710483300376) (lf 7896026217641687826484) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6510157849) (lf 1130538762775740532) (lf 6510157849) (lf 6510157849)) (node (lf 17249067233) (lf 792723698129174564) (lf 17249067233) (lf 17249067233))) (node (node (lf 10478164998020038606860) (lf 864774695634141208) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 96718788228421268288241712) (lf 9371954913417183887446) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141302345474257) (lf 1044909887320424456) (lf 141302345474257) (lf 141302345474257)) (node (lf 3277113) (lf 1062958370958917688) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416811) (lf 8265105201110486532124) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455598217) (lf 1130537656955863062) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 8560172033800502018062) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552835717) (lf 10603749406) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 954868679756480552) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734856) (lf 1044931880975925296) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880247) (lf 135251742343216) (lf 16577880247) (lf 16577880247))) (node (node (lf 47832447000599) (lf 13087801408) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564843) (lf 7527136373262611120182) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 7674485120582419595272) (lf 2056415) (lf 2056415)) (node (lf 3260681) (lf 8560181053094384680996) (lf 3260681) (lf 3260681))) (node (node (lf 319523) (lf 98966247473176) (lf 319523) (lf 319523)) (node (lf 680003) (lf 1130500272620437512) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 8707800026287440527368) (lf 1876163) (lf 1876163)) (node (lf 3227973) (lf 8560226106682844512324) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764917767) (lf 702645109250031640) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577741) (lf 94568603549726) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710789) (lf 16846225512) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 6125057705276382412822) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3288457229) (lf 548904) (lf 3288457229) (lf 3288457229)) (node (lf 31339772698647) (lf 15033172008) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916741) (lf 138004682096696) (lf 14295916741) (lf 14295916741)) (node (lf 17181884660) (lf 135253084520516) (lf 17181884660) (lf 17181884660))) (node (node (lf 118209782145171) (lf 963886881576763476) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 123157516910646) (lf 4094074909) (lf 4094074909)) (node (lf 761933) (lf 127552476479496) (lf 761933) (lf 761933)) (node (lf 3473693) (lf 1098969576328593446) (lf 3473693) (lf 3473693))) (node (node (lf 99517413499013) (lf 116558433779736) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 1130538755527983112) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 9395699724) (lf 7047258149) (lf 7047258149)) (lf 3457359))) (node (node (node (lf 4899020807) (lf 1143997876692082712) (lf 4899020807) (lf 4899020807)) (node (lf 11476983951) (lf 9371810767442782191646) (lf 11476983951) (lf 11476983951)) (node (lf 130306155323533) (lf 90170355810340) (lf 130306155323533) (lf 130306155323533)) (node (lf 13651122103080490516530) (lf 8707800033984021921814) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1466515) (lf 878307492533633076) (lf 1466515) (lf 1466515)) (node (lf 1107989974220161174) (lf 7527172396562072010796) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804116066455) (lf 1130533262130511942) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093889002893308837950) (lf 140753058660456) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1261038683667218440) (lf 15033172035) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4228309023) (lf 112163608428616) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 7231871349203642138632) (lf 8523604055) (lf 8523604055)) (node (lf 3260711) (lf 936845484885475376) (lf 3260711) (lf 3260711))) (node (node (lf 1035927981061849222) (lf 963856087935942684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575462789314) (lf 1062934733606715404) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 7674638245168773726220) (lf 15369543845) (lf 15369543845)) (lf 3473761))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 155653) (lf 155653)) (node (lf 31339370061863) (lf 7822194192156302082076) (lf 31339370061863) (lf 31339370061863)) (node (lf 1646665) (lf 1153059502712422412) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 1152998479011184652) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760605869319544422404) (lf 878301993364799516) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 855780697633505422) (lf 112160789856286) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8117504253868195217548) (lf 1130512369127571492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880243) (lf 107763145932836) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537345171) (lf 1008905283517022260) (lf 10537345171) (lf 10537345171)) (node (lf 31339772813353) (lf 112161729380396) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553853078) (lf 1130531063778312272) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310388959) (lf 140753461313646) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 253979) (lf 17046683715) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 139651399532616) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 9002758780282980319240) (lf 15101321431) (lf 15101321431)) (node (lf 3506477) (lf 7674737344151785357360) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 7896107269240841109532) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 1130533258372415502) (lf 7047094345) (lf 7047094345)) (node (lf 16577781927) (lf 114358739402766) (lf 16577781927) (lf 16577781927))) (node (node (lf 3020005381) (lf 810734798842003486) (lf 3020005381) (lf 3020005381)) (node (lf 7717953587) (lf 918833285130780712) (lf 7717953587) (lf 7717953587)) (node (lf 663625) (lf 1130533259983028262) (lf 663625) (lf 663625)) (node (lf 69826975260759) (lf 130853024677926) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 810733705035399300) (lf 1144021519950659638) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 516139) (lf 8265006135112823734324) (lf 516139) (lf 516139)) (node (lf 778333) (lf 630578718380752904) (lf 778333) (lf 778333)) (node (lf 3227907) (lf 891802890870915108) (lf 3227907) (lf 3227907))) (node (node (lf 10551816850382935736334) (lf 1008889885857480728) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 141300197744817) (lf 698136016694919176) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589668560) (lf 7305793433487435923464) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522875) (lf 1098992666072973368) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (node (lf 59926672416781) (lf 774706000279437342) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560226109437932765320) (lf 11812429872) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 90170020102166) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828892453707914) (lf 107214463729704) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11363716799950966136868) (lf 954873077803057192) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5839151123) (lf 1130534360165761072) (lf 5839151123) (lf 5839151123)) (node (lf 16577781943) (lf 15570108472) (lf 16577781943) (lf 16577781943))) (node (node (lf 87421443301523) (lf 13423370312) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056371) (lf 109963377180726) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 7674521149379438624776) (lf 2056395) (lf 2056395)) (node (lf 3408145) (lf 9445831934216913190948) (lf 3408145) (lf 3408145))) (node (node (lf 1400995) (lf 9371765728147973521432) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 891797947497889800) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 9003074032256896827400) (lf 1892515) (lf 1892515)) (node (lf 3211591) (lf 9445669823322025230406) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 900803493190197272) (lf 13355786375) (lf 13355786375)) (node (lf 8707709976289488486540) (lf 98966650126366) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 16846323828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307833036972) (lf 8560036930209727168534) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 3288440841) (lf 918828892922937388) (lf 3288440841) (lf 3288440841)) (node (lf 93694038668630720082395158) (lf 8264952087519248678956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 936856485035114564) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 130855172161606) (lf 2056435) (lf 2056435))) (node (node (lf 6715326495144419672198) (lf 1144030862041055299) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559221) (lf 112163071557696) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 6125057697579801018376) (lf 15101304989) (lf 15101304989)) (node (lf 3440927) (lf 8560181054193896308774) (lf 3440927) (lf 3440927))) (node (node (lf 1026919682161262724) (lf 139648178307096) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7822338331541218279556) (lf 16845471756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 129751768203276) (lf 7852564517) (lf 7852564517)) (lf 3211609)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 98966515908636) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 1130493675953225742) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 8707754992490189996044) (lf 7449927719) (lf 7449927719))) (node (node (lf 900803497552822404) (lf 918823944650850332) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176731336846) (lf 8265105202209998159902) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8707854109071898083468) (lf 1130534359360454692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852679253) (lf 129753378816036) (lf 7852679253) (lf 7852679253))) (node (node (lf 14295474323) (lf 13087703092) (lf 14295474323) (lf 14295474323)) (node (lf 31339772715033) (lf 9371900847131911159852) (lf 31339772715033) (lf 31339772715033)) (node (lf 5839167513) (lf 1130534363923857512) (lf 5839167513) (lf 5839167513)) (node (lf 9445881521099197104318) (lf 747687701855387684) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302683) (lf 7526974227183351070744) (lf 1302683) (lf 1302683)) (node (lf 17114325175) (lf 123158993305676) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 7305703361494888349704) (lf 14967038111) (lf 14967038111)) (node (lf 3391797) (lf 891820483057057848) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 1417387) (lf 7822338307344378200092) (lf 1417387) (lf 1417387)) (node (lf 114912455614661) (lf 16845553686) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621353597059760168) (lf 135249460641806) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 5167751181) (lf 954849988058832926) (lf 5167751181) (lf 5167751181)) (node (lf 16308936883) (lf 900819985864507432) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 96767425577008) (lf 6510223437) (lf 6510223437)) (node (lf 13798732086116386390102) (lf 107763951239216) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 954862087519223940) (lf 954870336271843392) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11584834534455200006170) (lf 112162266251316) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827037) (lf 8707493781512778776584) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 1098968476816965668) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572064459407374) (lf 7379472332187444281368) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441922748) (lf 10402988040) (lf 140750441922748) (lf 140750441922748)) (node (lf 942183) (lf 9002893888271801679880) (lf 942183) (lf 942183)) (node (lf 3440961) (lf 1099008059235991608) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238059478307651596) (lf 1008893184392364062) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 630859) (lf 13154607172) (lf 630859) (lf 630859)) (node (lf 7315742797) (lf 108861718052886) (lf 7315742797) (lf 7315742797))) (node (node (lf 122891) (lf 109964249595944) (lf 122891) (lf 122891)) (node (lf 12685058213) (lf 954875276826345512) (lf 12685058213) (lf 12685058213)) (node (lf 16309215443) (lf 108862053597240) (lf 16309215443) (lf 16309215443)) (node (lf 140204310192311) (lf 16509747256) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985504407) (lf 963882476215304259) (lf 100615985504407) (lf 100615985504407)) (node (lf 9224227824150015983770) (lf 112162400469046) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 90169080578056) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 8560081975002093977638) (lf 3162391) (lf 3162391))) (node (node (lf 29139809902597) (lf 105563317338136) (lf 29139809902597) (lf 29139809902597)) (node (lf 97926681115943860034904130) (lf 1044920334828765192) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990851) (lf 7674485122781442850828) (lf 1990851) (lf 1990851)) (lf 3375437))) (node (node (node (lf 11208417415) (lf 1008895936929988632) (lf 11208417415) (lf 11208417415)) (node (lf 11879669903) (lf 7896026205547059920926) (lf 11879669903) (lf 11879669903)) (node (lf 130306155323595) (lf 17180917787) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735147) (lf 936831191234314262) (lf 8523735147) (lf 8523735147))) (node (node (lf 1225005487863463944) (lf 1008913530458210348) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 135801968418983) (lf 100067101294636) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839052823) (lf 1130533261996294212) (lf 5839052823) (lf 5839052823)) (node (lf 1711438234930479164) (lf 127557308317776) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 7896026205551489900678) (lf 14362001475) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058205) (lf 116561118134336) (lf 12685058205) (lf 12685058205)) (node (lf 1008927826794610844) (lf 7305649318299359805448) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3178789) (lf 8707800042780114944038) (lf 3178789) (lf 3178789))) (node (node (lf 10847144912192706764834) (lf 8264852999531353325596) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1630279) (lf 1130500272888872972) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 8707601870102859120652) (lf 15638241477) (lf 15638241477)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3260777) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 8264961085922410414108) (lf 57727649128485) (lf 57727649128485)) (node (lf 4899528713) (lf 137998239203342) (lf 4899528713) (lf 4899528713)) (node (lf 16040927463) (lf 7674521152677973508110) (lf 16040927463) (lf 16040927463))) (node (node (lf 109961364447364) (lf 963856087936163868) (lf 109961364447364) (lf 109961364447364)) (node (lf 3288703017) (lf 139648580960286) (lf 3288703017) (lf 3288703017)) (node (lf 7449665551) (lf 1130500274633703462) (lf 7449665551) (lf 7449665551)) (node (lf 16443662549) (lf 140748495257636) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295474329) (lf 900819985864613942) (lf 14295474329) (lf 14295474329)) (node (lf 35737953443865) (lf 139649520484396) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510256201) (lf 1130537662727225452) (lf 6510256201) (lf 6510256201)) (node (lf 8658083905) (lf 8707610890496253411364) (lf 8658083905) (lf 8658083905))) (node (node (lf 1279055281468424204) (lf 86871619387416) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1581121) (lf 123159530176596) (lf 1581121) (lf 1581121)) (node (lf 8657838161) (lf 882780298319167496) (lf 8657838161) (lf 8657838161)) (node (lf 3522871) (lf 1153029265336860728) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3277175) (lf 4630814725) (lf 4630814725)) (node (lf 1925291) (lf 8265096193911231774748) (lf 1925291) (lf 1925291)) (node (lf 114912455614601) (lf 1130511268676403222) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621353596925313064) (lf 936826793187803150) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 112711552835723) (lf 1008913529518686238) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 1144014369366392872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027423944) (lf 891809493645049904) (lf 14027423944) (lf 14027423944)) (node (lf 13798732086115580952630) (lf 129754184122416) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 17044108140551) (lf 12885426211) (lf 17044108140551) (lf 17044108140551)) (node (lf 1548443) (lf 9371909858729212428340) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 639585917635510280) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 8707745998485074772004) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459918) (lf 6715425574329711493144) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 747682759421771784) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 9002902895471056437256) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3473791) (lf 2617368583) (lf 2617368583)) (node (lf 97318390243469) (lf 7084324430306089467934) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772246155) (lf 13959913552) (lf 15772246155) (lf 15772246155)) (node (lf 59930162339885) (lf 134150485868566) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10671480967) (lf 123158389325864) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 14227767336) (lf 1499191) (lf 1499191)) (node (lf 5704933445) (lf 138004279394360) (lf 5704933445) (lf 5704933445)) (node (lf 17249001705) (lf 127556503011396) (lf 17249001705) (lf 17249001705))) (node (node (lf 118209782161559) (lf 13691805772) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575901) (lf 8265105215404137693238) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 107761266884616) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 936839987327336486) (lf 3375389) (lf 3375389))) (node (node (lf 88255274378863047984037892) (lf 8265060162915189489688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 1130534357481406472) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 90169349013516) (lf 7315726437) (lf 7315726437)) (lf 3539277))) (node (node (node (lf 1122313) (lf 10201096216) (lf 1122313) (lf 1122313)) (node (lf 12819243151) (lf 7527136360068471586846) (lf 12819243151) (lf 12819243151)) (node (lf 130306155323589) (lf 1130494776941264932) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 7674737329858134196246) (lf 17114718439) (lf 17114718439))) (node (node (lf 1225023082331209736) (lf 13087637548) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 135801968320663) (lf 8265006130714777223212) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 936857584546742342) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089087) (lf 140751448047696) (lf 2089087) (lf 2089087))) (node (node (lf 1677910025) (lf 1144031966183538774) (lf 1677910025) (lf 1677910025)) (node (lf 4362592311) (lf 9371909865326282195008) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 9445471630853560107016) (lf 8523620447) (lf 8523620447)) (node (lf 3326245) (lf 9445795906519405789222) (lf 3326245) (lf 3326245))) (node (node (lf 12282290311) (lf 819740897712603164) (lf 12282290311) (lf 12282290311)) (node (lf 98531217821732469624815622) (lf 1130512367516958732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 9445471633052583362572) (lf 15906676901) (lf 15906676901)) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1597575) (lf 1597575)) (node (lf 31339370061833) (lf 7896071240443822080028) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120437257) (lf 1130512367651176462) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 96766553096206) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 13087506460) (lf 13624270987) (lf 13624270987)) (node (lf 12953460909) (lf 11543085096) (lf 12953460909) (lf 12953460909)) (node (lf 12322920488879407022094) (lf 1130512369261789222) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16443416757) (lf 108862791794726) (lf 16443416757) (lf 16443416757))) (node (node (lf 12147990661) (lf 1008913531129298998) (lf 12147990661) (lf 12147990661)) (node (lf 516157) (lf 8264961099116549947444) (lf 516157) (lf 516157)) (node (lf 1549291054145634376) (lf 5239505895649074839560) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 17249067201) (lf 8560081973902582349860) (lf 17249067201) (lf 17249067201))) (node (node (lf 12684861581) (lf 900803493189976088) (lf 12684861581) (lf 12684861581)) (node (lf 11806492703664705601592) (lf 139652339056726) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564942032) (lf 1062924286098341896) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309881) (lf 1098987168514752568) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 117658213859356) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 11007123492) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 7674737325460087685134) (lf 1925227) (lf 1925227))) (node (node (lf 112711552966797) (lf 1144003926154002462) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363464596172608782372) (lf 1008911876090232872) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1728595) (lf 1130531061630828592) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 140749300564016) (lf 17114783975) (lf 17114783975))) (node (node (lf 30238650327059) (lf 1144019866924638272) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564827) (lf 8265006136212335362102) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 8559928836122088685576) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 9002902910864219226148) (lf 3293449) (lf 3293449))) (node (node (lf 352291) (lf 7084369463003828371480) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 85221278416904) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 9445669789237164769288) (lf 1876131) (lf 1876131)) (node (lf 3260741) (lf 9445669822222513602628) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4765048839) (lf 711652308504789016) (lf 4765048839) (lf 4765048839)) (node (lf 130303739076749) (lf 9371720695450234617886) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 15838961772) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 738672806019235862) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5435940877) (lf 1597480) (lf 5435940877) (lf 5435940877)) (node (lf 65424767508519) (lf 1144037459110920232) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416787) (lf 138005084799032) (lf 16443416787) (lf 16443416787)) (node (lf 16510779624) (lf 140750642741316) (lf 16510779624) (lf 16510779624))) (node (node (lf 100615985488007) (lf 1008922877850550356) (lf 100615985488007) (lf 100615985488007)) (node (lf 499765) (lf 139650191573046) (lf 499765) (lf 499765)) (node (lf 6241755165) (lf 129751499767816) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 1153012772662345766) (lf 3490077) (lf 3490077))) (node (node (lf 125906229502117) (lf 8265105198911463276568) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 1153059502443986952) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852630117) (lf 107761535320076) (lf 7852630117) (lf 7852630117)) (lf 3424597))) (node (node (node (lf 1677795333) (lf 711654507528044572) (lf 1677795333) (lf 1677795333)) (node (lf 16040419495) (lf 7896107270340352737310) (lf 16040419495) (lf 16040419495)) (node (lf 130306960629957) (lf 137999715598372) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 9076734915458884042774) (lf 16577896691) (lf 16577896691))) (node (node (lf 1728659) (lf 900818886352986164) (lf 1728659) (lf 1728659)) (node (lf 1107986125593821334) (lf 109962706092076) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108007568553951430) (lf 1071965573368102982) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14093889002892771967038) (lf 134156257230956) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 10268893321) (lf 15033983072) (lf 10268893321) (lf 10268893321)) (node (lf 8523341879) (lf 7896161336625625464904) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 7305658325498614562824) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 1044931877552980016) (lf 3309863) (lf 3309863))) (node (node (lf 26940786663461) (lf 10469310492) (lf 26940786663461) (lf 26940786663461)) (node (lf 963880284776317062) (lf 1130533258238197772) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041038983332) (lf 936825693676175372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490145))))) (node (node (node (node (node (lf 286727) (lf 3228003) (lf 286727) (lf 286727)) (node (lf 26940786663433) (lf 7895981168451274506268) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453701) (lf 1130485979371716622) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 7305793435686459179020) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187370119) (lf 878307490923020316) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176731369638) (lf 9371864810638310735902) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8707800064226900869260) (lf 1044925283906158628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16309182643) (lf 108862657576996) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147957907) (lf 1008913530995081268) (lf 12147957907) (lf 12147957907)) (node (lf 31339772813337) (lf 7896161321232462676012) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 1071971070926241872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106334) (lf 135256305746036) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 221203) (lf 17047249022) (lf 221203) (lf 221203)) (node (lf 17114341567) (lf 116561923440716) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 9445480638052814864392) (lf 17114603743) (lf 17114603743)) (node (lf 3522861) (lf 8560181059691454447664) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251147) (lf 8265042150715703230492) (lf 3020251147) (lf 3020251147)) (node (lf 5436416009) (lf 1071941932995690510) (lf 5436416009) (lf 5436416009)) (node (lf 15503777959) (lf 127552879132686) (lf 15503777959) (lf 15503777959))) (node (node (lf 5167489029) (lf 864777994370547742) (lf 5167489029) (lf 5167489029)) (node (lf 3691405331) (lf 12080021544) (lf 3691405331) (lf 3691405331)) (node (lf 794705) (lf 1130534359494672422) (lf 794705) (lf 794705)) (node (lf 69826975260727) (lf 135251071254566) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 954848893111255172) (lf 900825483422752832) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 516123) (lf 105565196386356) (lf 516123) (lf 516123)) (node (lf 778315) (lf 7231754255613330292744) (lf 778315) (lf 778315)) (node (lf 3285391) (lf 1044925280483213348) (lf 3285391) (lf 3285391))) (node (node (lf 10551960965571011592206) (lf 10200875032) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197728433) (lf 1130481580922486792) (lf 141300197728433) (lf 141300197728433)) (node (lf 140752589652176) (lf 7674728314962298044424) (lf 140752589652176) (lf 140752589652176)) (node (lf 3350935) (lf 1153035862406725688) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1613957) (lf 3473789) (lf 1613957) (lf 1613957)) (node (lf 59926403915789) (lf 810734797835272222) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 16845766704) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 91269531746326) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046286980775231620) (lf 100066497314856) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170917) (lf 963880277192015912) (lf 12148170917) (lf 12148170917)) (node (lf 14430150867) (lf 1130537658700693552) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 15838576696) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615582834835) (lf 1144024264971190339) (lf 100615582834835) (lf 100615582834835)) (node (lf 1400987) (lf 9371846809433940754486) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 8559964864919107715080) (lf 1663131) (lf 1663131)) (node (lf 3457297) (lf 792724797640802342) (lf 3457297) (lf 3457297))) (node (node (lf 1466531) (lf 7822284261949826400280) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 1130512367248523272) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 78074720927756) (lf 1990891) (lf 1990891)) (node (lf 3260743) (lf 9003056051943247773766) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134610055) (lf 918823944382414872) (lf 10134610055) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 9371756724247253647390) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 16509747227) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 792716001547780118) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5435924489) (lf 918841537910636588) (lf 5435924489) (lf 5435924489)) (node (lf 93696104730989123407855654) (lf 98967589650476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376054855) (lf 1130517868833275972) (lf 6376054855) (lf 6376054855)) (node (lf 2056427) (lf 134153707094086) (lf 2056427) (lf 2056427))) (node (node (lf 7895918115861830975622) (lf 1144030866671910996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559213) (lf 9371864829330008408128) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 6493992579054663139336) (lf 14832804045) (lf 14832804045)) (node (lf 3473695) (lf 9002902911963730853926) (lf 3473695) (lf 3473695))) (node (node (lf 8412526040113556504708) (lf 711654505716105244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 738675560435449868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 135249326424076) (lf 6778560549) (lf 6778560549)) (lf 3277145)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 7084369465202851627036) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436416071) (lf 792718756098211854) (lf 5436416071) (lf 5436416071)) (node (lf 7986798663) (lf 8707908114877520871436) (lf 7986798663) (lf 7986798663))) (node (node (lf 109960357789828) (lf 918820090991370268) (lf 109960357789828) (lf 109960357789828)) (node (lf 1071961176328683662) (lf 117658348077086) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 7449747527) (lf 1130537657895387172) (lf 7449747527) (lf 7449747527)) (node (lf 64329148440629) (lf 130852890460196) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14295670931) (lf 1144013272338382900) (lf 14295670931) (lf 14295670931)) (node (lf 35737953542185) (lf 117659287601196) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510272585) (lf 1130537662458789992) (lf 6510272585) (lf 6510272585)) (node (lf 9408965512754617893054) (lf 7231871364596804927524) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269907) (lf 8264843990133075312664) (lf 1269907) (lf 1269907)) (node (lf 1564831) (lf 139651667968076) (lf 1564831) (lf 1564831)) (node (lf 17114587295) (lf 7674638242969750470664) (lf 17114587295) (lf 17114587295)) (node (lf 3424565) (lf 936856480001851448) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3162487) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 7896125283639350624284) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 1130493676490096662) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 140747018862606) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42334217805837) (lf 963859941058854942) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 918834384642424872) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 138000520904752) (lf 6510223433) (lf 6510223433)) (node (lf 13798732086116386390070) (lf 108863462883376) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 954862087519273092) (lf 963875879145463872) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1564861) (lf 116560312827956) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 9076428662987640897544) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 1107975676205924388) (lf 3449251) (lf 3449251))) (node (node (lf 855771350710796430) (lf 7527046284777389129752) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151792) (lf 16845438984) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 843843) (lf 9445615746041636225032) (lf 843843) (lf 843843)) (node (lf 3473729) (lf 1153051255569743928) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238059478307602444) (lf 10603528222) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 876619) (lf 16845930564) (lf 876619) (lf 876619)) (node (lf 59930564993069) (lf 114359276273686) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 122887) (lf 112163272884264) (lf 122887) (lf 122887)) (node (lf 16443220149) (lf 13690830888) (lf 16443220149) (lf 16443220149)) (node (lf 14430134419) (lf 138001997414456) (lf 14430134419) (lf 14430134419)) (node (lf 9372058511608756486326) (lf 17180917816) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118208171548823) (lf 13690830883) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 9371864823832450269238) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 91268592222216) (lf 6510321741) (lf 6510321741)) (node (lf 3326231) (lf 9076590809066900946982) (lf 3326231) (lf 3326231))) (node (node (lf 29140078338053) (lf 9371810764144247308312) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681079912863791333380) (lf 1130531058946473992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 82472767504396) (lf 1990819) (lf 1990819)) (lf 3391821))) (node (node (node (lf 13355901063) (lf 1008913529116033048) (lf 13355901063) (lf 13355901063)) (node (lf 12819243175) (lf 8264961087021922041886) (lf 12819243175) (lf 12819243175)) (node (lf 114912724082829) (lf 17181139072) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 1044917583901818902) (lf 8523735143) (lf 8523735143))) (node (node (lf 1225023080049508360) (lf 11543085091) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 135801968418967) (lf 7527136367765052981292) (lf 135801968418967) (lf 135801968418967)) (node (lf 7986667543) (lf 1130534361507938372) (lf 7986667543) (lf 7986667543)) (node (lf 1711438234930348092) (lf 129756331606096) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 7896026205551422750854) (lf 14362894422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12684992669) (lf 9371900858127027437632) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 8560027915313891016712) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 8707908129171172032550) (lf 3195173) (lf 3195173))) (node (node (lf 10847144904496058220550) (lf 86871887822876) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5839069255) (lf 85221546852364) (lf 5839069255) (lf 5839069255)) (node (lf 15638241445) (lf 8781388846397831544844) (lf 15638241445) (lf 15638241445)) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 100066027552796) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 882790748645785614) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 9076473702282449567758) (lf 16577798375) (lf 16577798375))) (node (node (lf 80396297311661228071944203) (lf 1008913529384468508) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 4362477613) (lf 900814488306286632) (lf 4362477613) (lf 4362477613)) (node (lf 12322920488879407054918) (lf 91269867438118) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443662517) (lf 96768163708966) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147957893) (lf 954870335600754742) (lf 12147957893) (lf 12147957893)) (node (lf 11511025036863824265240) (lf 7084369478396991160372) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510256153) (lf 1130537662861443182) (lf 6510256153) (lf 6510256153)) (node (lf 70927023611969) (lf 9002758795676143108132) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1279072875734867994) (lf 810731499300388888) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 70922862534705) (lf 139652204838996) (lf 70922862534705) (lf 70922862534705)) (node (lf 12987084341976450695248) (lf 891787497708126216) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178809) (lf 936857579513495608) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9463472261) (lf 3342711) (lf 9463472261) (lf 9463472261)) (node (lf 15771984011) (lf 116558702215196) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147913) (lf 1130512368188047382) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 7305793436785970806798) (lf 15638257865) (lf 15638257865))) (node (node (lf 95118293049477) (lf 10603487262) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 900825483422728232) (lf 1482805) (lf 1482805)) (node (lf 15034097868) (lf 1130512369932877872) (lf 15034097868) (lf 15034097868)) (node (lf 17114783987) (lf 130853695766576) (lf 17114783987) (lf 17114783987))) (node (node (lf 30238650343447) (lf 12886237248) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056381) (lf 123157382692916) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 7231763262812585050120) (lf 1827027) (lf 1827027)) (node (lf 3178761) (lf 9002893903664964468772) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140077751713934) (lf 7084360455804573614104) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 1130494775062216712) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 9445624753240890982408) (lf 1925349) (lf 1925349)) (node (lf 3178821) (lf 9002902928456405270596) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764852231) (lf 3506559) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577765) (lf 7895981169550786134046) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053954476615417994) (lf 16846028880) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315497005) (lf 135249997512726) (lf 7315497005) (lf 7315497005))) (node (node (lf 86871016292486) (lf 327715) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339772796967) (lf 1008923970718318632) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433477) (lf 138004547862584) (lf 7852433477) (lf 7852433477)) (node (lf 17248985321) (lf 129755526299716) (lf 17248985321) (lf 17248985321))) (node (node (lf 100615985488019) (lf 1144026463994478659) (lf 100615985488019) (lf 100615985488019)) (node (lf 532541) (lf 117659958689846) (lf 532541) (lf 532541)) (node (lf 761941) (lf 108860778528776) (lf 761941) (lf 761941)) (node (lf 3391773) (lf 1044926379994841126) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414891845003001860) (lf 112160387203096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342661) (lf 1098963530357309448) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 91268860657676) (lf 7852597349) (lf 7852597349)) (lf 3359055))) (node (node (node (lf 1677795335) (lf 13087473688) (lf 1677795335) (lf 1677795335)) (node (lf 16040583345) (lf 8265006123018195828766) (lf 16040583345) (lf 16040583345)) (node (lf 114912724033677) (lf 792723704772952100) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663206) (lf 8560181045397803286550) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1204243) (lf 819754099167117364) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 105564659515436) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 118211661586583) (lf 1130517868967493702) (lf 118211661586583) (lf 118211661586583)) (node (lf 70927023792239) (lf 129757942218856) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 3825410071) (lf 15033172003) (lf 3825410071) (lf 3825410071)) (node (lf 4362592287) (lf 123158187999296) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 6494001586253917896712) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 882802288551723056) (lf 3162407) (lf 3162407))) (node (node (lf 15503646887) (lf 864776894657396764) (lf 15503646887) (lf 15503646887)) (node (lf 127008023060679) (lf 1044920335097200652) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 8707610877302113878028) (lf 16443547845) (lf 16443547845)) (lf 3375457)))) (node (node (node (node (lf 1204363) (lf 3309933) (lf 1204363) (lf 1204363)) (node (lf 57728186064937) (lf 105563585773596) (lf 57728186064937) (lf 57728186064937)) (node (lf 7047028805) (lf 936833944174329870) (lf 7047028805) (lf 7047028805)) (node (lf 16040911047) (lf 9529917454) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 1144000075715338268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12886352044) (lf 819754091852234792) (lf 12886352044) (lf 12886352044)) (node (lf 1712209) (lf 936839992360697894) (lf 1712209) (lf 1712209)) (node (lf 134705544077493) (lf 114360350015526) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14295474309) (lf 12215148598) (lf 14295474309) (lf 14295474309)) (node (lf 499755) (lf 100067638165556) (lf 499755) (lf 499755)) (node (lf 1549285556453179416) (lf 5534653800828964536328) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 141304358772929) (lf 8707655926492527198244) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 14832345229) (lf 918817891967893528) (lf 14832345229) (lf 14832345229)) (node (lf 11806492703664705601584) (lf 139653010145376) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 123709958095056) (lf 1098953083654176776) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359035) (lf 1153030364848504888) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3375485) (lf 1155205) (lf 1155205)) (node (lf 59926403964941) (lf 9371909845535072895004) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035209) (lf 16845668388) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 8560181040999756775438) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907278172292) (lf 1144001175226966046) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337380) (lf 12885426216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 1062946279485440048) (lf 5839167571) (lf 5839167571)) (node (lf 17114783959) (lf 13153894456) (lf 17114783959) (lf 17114783959))) (node (node (lf 30238650327047) (lf 1144021520621748288) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056383) (lf 105565330604086) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 82472499068936) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 9445624768634053771300) (lf 3326217) (lf 3326217))) (node (node (lf 417827) (lf 7379517368183718068248) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 137997836550152) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 9003056017858387312648) (lf 1925351) (lf 1925351)) (node (lf 3293509) (lf 9445795923012080205892) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 819738699561877528) (lf 9597689991) (lf 9597689991)) (node (lf 6936768500368374268044) (lf 6715425577628246376478) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 16846258284) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833233612) (lf 7305649325995941199894) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 3288457225) (lf 139651063988264) (lf 3288457225) (lf 3288457225)) (node (lf 65424767508503) (lf 17046683688) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832804037) (lf 138005219033144) (lf 14832804037) (lf 14832804037)) (node (lf 17181884648) (lf 114362497499206) (lf 17181884648) (lf 17181884648))) (node (node (lf 118208171532423) (lf 14228414548) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094009373) (lf 109964048269376) (lf 4094009373) (lf 4094009373)) (node (lf 761885) (lf 130851011411976) (lf 761885) (lf 761885)) (node (lf 3522845) (lf 7305793449980110340134) (lf 3522845) (lf 3522845))) (node (node (lf 810742502000967812) (lf 117657945423896) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377247941) (lf 698136016963354636) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 108861046964236) (lf 7315693637) (lf 7315693637)) (lf 3408215))) (node (node (node (lf 2751668233) (lf 878288799225069596) (lf 2751668233) (lf 2751668233)) (node (lf 16040419471) (lf 109961766567966) (lf 16040419471) (lf 16040419471)) (node (lf 121509793800333) (lf 882795697320525860) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 91270471270436) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 918833290969448500) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220062870) (lf 9371846803936382615596) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 999917328870719638) (lf 1130534361642156102) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14093884494345342271550) (lf 135255768875116) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10268885128) (lf 1144037463741677664) (lf 10268885128) (lf 10268885128)) (node (lf 8523341855) (lf 116561655005256) (lf 8523341855) (lf 8523341855)) (node (lf 1040479) (lf 7674593206973476683784) (lf 1040479) (lf 1040479)) (node (lf 3326247) (lf 1062946276330897456) (lf 3326247) (lf 3326247))) (node (node (lf 31338833174565) (lf 6715389547731715719196) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035937878814244998) (lf 1130534357749841932) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 1062926485121597452) (lf 1892455) (lf 1892455)) (lf 3514795))))) (node (node (node (node (node (lf 548871) (lf 3260771) (lf 548871) (lf 548871)) (node (lf 57727649128487) (lf 94568469331996) (lf 57727649128487) (lf 57727649128487)) (node (lf 4899528773) (lf 10403037198) (lf 4899528773) (lf 4899528773)) (node (lf 7986864231) (lf 8560172032700990390284) (lf 7986864231) (lf 7986864231))) (node (node (lf 110511187370117) (lf 900805692213452828) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071953479747289230) (lf 116558836432926) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8707854109071898132620) (lf 1062939682415673380) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056519836713138) (lf 114360215797796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295441555) (lf 12080930868) (lf 14295441555) (lf 14295441555)) (node (lf 35737953558569) (lf 8265096202707324796972) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510272597) (lf 1130537660848177232) (lf 6510272597) (lf 6510272597)) (node (lf 9445881521099734106302) (lf 140753998184566) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 221195) (lf 702645107438092312) (lf 221195) (lf 221195)) (node (lf 1564855) (lf 9371900864724097204300) (lf 1564855) (lf 1564855)) (node (lf 15101321375) (lf 792708304966385672) (lf 15101321375) (lf 15101321375)) (node (lf 3211569) (lf 9076689893756261417008) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3195253) (lf 1089541) (lf 1089541)) (node (lf 7181017131) (lf 109961632350236) (lf 7181017131) (lf 7181017131)) (node (lf 57729796874249) (lf 1130534357884059662) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 129751902421006) (lf 1908841) (lf 1908841))) (node (node (lf 3020136461) (lf 900806791725080606) (lf 3020136461) (lf 3020136461)) (node (lf 12282405043) (lf 1144013269854748712) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 1130537658029604902) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975162455) (lf 140748629475366) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 954862087519273106) (lf 918839888039215168) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 417835) (lf 109963242962996) (lf 417835) (lf 417835)) (node (lf 680011) (lf 7305541231908302716936) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 1062939679261130788) (lf 3293443) (lf 3293443))) (node (node (lf 10551960982613777399830) (lf 6641602569237720039448) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115624304816) (lf 698140414741495816) (lf 106115624304816) (lf 106115624304816)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877)) (node (lf 3375425) (lf 1062977062656868408) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 90671650296583557193433100) (lf 819741997224230942) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044949476249747592) (lf 1269816) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9224444023324234301610) (lf 96767089967126) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828892453707908) (lf 107214597963816) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322573477) (lf 13422362664) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309199059) (lf 1130538758212337712) (lf 16309199059) (lf 16309199059)) (node (lf 140204310421719) (lf 15972810808) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118207768879251) (lf 954875282128011340) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 7822338321638029361206) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 9002686722688942260232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490065) (lf 7231916401692590342182) (lf 3490065) (lf 3490065))) (node (node (lf 1351717) (lf 7896071238244798824472) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 936833943771676680) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 6493893502061884063756) (lf 1925315) (lf 1925315)) (node (lf 3293511) (lf 9445840965605423759440) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 918817891968114712) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488437388) (lf 7084369466302363254814) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 16510050422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307430383788) (lf 7305703369191469744150) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 5436219405) (lf 954857684640227372) (lf 5436219405) (lf 5436219405)) (node (lf 93696104730989123407855638) (lf 7527091331768779194412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376054807) (lf 1044942876092203076) (lf 6376054807) (lf 6376054807)) (node (lf 8658002029) (lf 135253218738246) (lf 8658002029) (lf 8658002029))) (node (node (lf 7896026205551489900690) (lf 14362001443) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953559197) (lf 7896161332227578953792) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 738665109437841416) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 9445624769733565399078) (lf 3490079) (lf 3490079))) (node (node (lf 1368103) (lf 7526983236581629083676) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1130494775330652172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 140746884644876) (lf 15906709733) (lf 15906709733)) (lf 3293529)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 7527091322972686172188) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874311) (lf 1130500273023090702) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 82472901722126) (lf 7986798631) (lf 7986798631))) (node (node (lf 900803497552822404) (lf 918841536836894748) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1450033) (lf 9371909846634584522782) (lf 1450033) (lf 1450033)) (node (lf 5436399631) (lf 1130538757407031332) (lf 5436399631) (lf 5436399631)) (node (lf 7852433461) (lf 134151425392676) (lf 7852433461) (lf 7852433461))) (node (node (lf 10537345157) (lf 1144013269854871604) (lf 10537345157) (lf 10537345157)) (node (lf 35737953542169) (lf 9371909854331165917228) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510272537) (lf 1130538761970434152) (lf 6510272537) (lf 6510272537)) (node (lf 2105473) (lf 7305658340891777351716) (lf 2105473) (lf 2105473))) (node (node (lf 1269899) (lf 85772107743256) (lf 1269899) (lf 1269899)) (node (lf 2089151) (lf 8265105231896812109908) (lf 2089151) (lf 2089151)) (node (lf 1843297) (lf 8560081958509419560968) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 1062957271447273528) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3211639) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 112160655638556) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 1130500273559961622) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 738668407972724750) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95118293049483) (lf 963857187447791646) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 1008906378532012072) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 882802294390292528) (lf 123709085556937) (lf 123709085556937)) (node (lf 13798732086116386258998) (lf 114361021104176) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1237015) (lf 1008911880586788928) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 8265105214304626065460) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 78074452492296) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 1153011673150717988) (lf 3482023) (lf 3482023))) (node (node (lf 999886538786652302) (lf 94568200896536) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922736) (lf 738675560167014408) (lf 140750441922736) (lf 140750441922736)) (node (lf 942147) (lf 7674737322161552801800) (lf 942147) (lf 942147)) (node (lf 3506497) (lf 1153055653616320568) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577771) (lf 1144001175226744862) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 13288824902) (lf 15772262603) (lf 15772262603)) (node (lf 7315693645) (lf 127553416003606) (lf 7315693645) (lf 7315693645))) (node (node (lf 253967) (lf 116561319460904) (lf 253967) (lf 253967)) (node (lf 16443154597) (lf 963886874261880872) (lf 16443154597) (lf 16443154597)) (node (lf 8929188018558074372242) (lf 114359611818040) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249001717) (lf 108864805060676) (lf 17249001717) (lf 17249001717))) (node (node (lf 100615582834823) (lf 13691543628) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575925) (lf 116560447045686) (lf 4362575925) (lf 4362575925)) (node (lf 794717) (lf 96766150443016) (lf 794717) (lf 794717)) (node (lf 3408153) (lf 882796790993584166) (lf 3408153) (lf 3408153))) (node (node (lf 55528894341157) (lf 7822320290746845429784) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 1130533257969762312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 675616913677795340) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457357))) (node (node (node (lf 13356032135) (lf 10200834072) (lf 13356032135) (lf 13356032135)) (node (lf 11879637135) (lf 100066161770526) (lf 11879637135) (lf 11879637135)) (node (lf 112713566560397) (lf 17181925504) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648386740300103782) (lf 1062931982679736342) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1225023082331226124) (lf 11544059948) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 105015642742935) (lf 7822284272944942678060) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 1130537660042870852) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711438234393477180) (lf 134154378182736) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 1253401) (lf 1144031964036055126) (lf 1253401) (lf 1253401)) (node (lf 864795044384964764) (lf 8265105220901695832128) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338135) (lf 8707601867903835865096) (lf 6510338135) (lf 6510338135)) (node (lf 3260709) (lf 9445777892120896274470) (lf 3260709) (lf 3260709))) (node (node (lf 88859811120682653817520134) (lf 774704900767809564) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6912925767) (lf 137998104985612) (lf 6912925767) (lf 6912925767)) (node (lf 16443613413) (lf 9002749775282748817420) (lf 16443613413) (lf 16443613413)) (lf 3473755)))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 7527136358968959959068) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436416069) (lf 1130511268139532302) (lf 5436416069) (lf 5436416069)) (node (lf 15638257863) (lf 90169483231246) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 10940022812) (lf 9597722763) (lf 9597722763)) (node (lf 4362477609) (lf 918828887084204072) (lf 4362477609) (lf 4362477609)) (node (lf 12322848423588385046542) (lf 137999849816102) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443547861) (lf 11140530214) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295441541) (lf 963870386754863158) (lf 14295441541) (lf 14295441541)) (node (lf 11511056563710617518104) (lf 7527091336166825705524) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 5704851481) (lf 1130538762373087342) (lf 5704851481) (lf 5704851481)) (node (lf 8657838145) (lf 9445480653445977653284) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478164998020038606860) (lf 819738698689347608) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806208975238779568176) (lf 123159664394326) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345490641) (lf 936823494652919816) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211577) (lf 1044943972181000248) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 9371900838335818137628) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 1130534358420930582) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 7674728318260832927758) (lf 15638241481) (lf 15638241481))) (node (node (lf 112710479093893) (lf 10940039198) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638579237) (lf 918839882200645672) (lf 31339638579237) (lf 31339638579237)) (node (lf 15034097864) (lf 936845489918836784) (lf 15034097864) (lf 15034097864)) (node (lf 16577880279) (lf 134152230699056) (lf 16577880279) (lf 16577880279))) (node (node (lf 47830836387863) (lf 12885450816) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564851) (lf 139650057355316) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 7305550239107557474312) (lf 1827019) (lf 1827019)) (node (lf 3211529) (lf 9445615761434799013924) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 7527082313574408159256) (lf 303139) (lf 303139)) (node (lf 614467) (lf 792718755695558664) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 8560226073697495678984) (lf 1990885) (lf 1990885)) (node (lf 3195205) (lf 9445624786226239815748) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617434119) (lf 3539327) (lf 2617434119) (lf 2617434119)) (node (lf 130304812916909) (lf 8264916051025648255006) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679437) (lf 15570526312) (lf 1679437) (lf 1679437)) (node (lf 13429720636300764741676) (lf 140747555733526) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1006739465) (lf 1335336) (lf 1006739465) (lf 1006739465)) (node (lf 34638441930791) (lf 14362001448) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544308438262509879364) (lf 130852286480440) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140753999134952) (lf 130855037943876) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 118208171532435) (lf 963886874261880899) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 9371909859828724056118) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 114358336749576) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 1062940778772758566) (lf 3440925) (lf 3440925))) (node (node (lf 88255274414894044026257412) (lf 9371864807339775852568) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377215173) (lf 1130537656016338952) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 96766418878476) (lf 7047258181) (lf 7047258181)) (lf 3408207))) (node (node (node (lf 2751537159) (lf 1144003925751349272) (lf 2751537159) (lf 2751537159)) (node (lf 16040468623) (lf 105563719991326) (lf 16040468623) (lf 16040468623)) (node (lf 130306960662733) (lf 1130500274499485732) (lf 130306960662733) (lf 130306960662733)) (node (lf 7986913395) (lf 8560226081394077073430) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237139) (lf 878301994975412276) (lf 1237139) (lf 1237139)) (node (lf 1107989974220161190) (lf 9371810775139363586092) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804116164759) (lf 1130531063107223622) (lf 135804116164759) (lf 135804116164759)) (node (lf 14093889002893308969054) (lf 135255500439656) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 3825410057) (lf 15033720928) (lf 3825410057) (lf 3825410057)) (node (lf 8523358271) (lf 139650862661696) (lf 8523358271) (lf 8523358271)) (node (lf 778327) (lf 747672308692598792) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 891809487940681776) (lf 3211559) (lf 3211559))) (node (node (lf 15503515783) (lf 918820090991149084) (lf 15503515783) (lf 15503515783)) (node (lf 118210990497927) (lf 1130531059214909452) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 792710503989641228) (lf 16443547813) (lf 16443547813)) (lf 3408225)))) (node (node (node (node (lf 1335435) (lf 3244399) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 9371810766343270563868) (lf 57727649128457) (lf 57727649128457)) (node (lf 4899512329) (lf 1044920335231418382) (lf 4899512329) (lf 4899512329)) (node (lf 16040911015) (lf 107761669537806) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 1144021518205829148) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 864790088797028392) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 1044926383417786406) (lf 6510223437) (lf 6510223437)) (node (lf 1103514964915290292) (lf 127554489745446) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14295670941) (lf 12214362166) (lf 14295670941) (lf 14295670941)) (node (lf 499739) (lf 9371765743541136310324) (lf 499739) (lf 499739)) (node (lf 1549291054145536024) (lf 76974940848136) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 17248821441) (lf 9002803831672416895012) (lf 17248821441) (lf 17248821441))) (node (node (lf 990895282651873420) (lf 954846689523728408) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806492703664705568816) (lf 2056219) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 140752589668572) (lf 1107960283043135496) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391803) (lf 1044949469739221048) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 123155772080156) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249747652) (lf 11141341222) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449960491) (lf 9076689875064563744782) (lf 7449960491) (lf 7449960491))) (node (node (lf 918820095354028164) (lf 94568939094056) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11363716799950966136882) (lf 1144019866924613672) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7718215763) (lf 1130533260654116912) (lf 7718215763) (lf 7718215763)) (node (lf 17114783927) (lf 13288128568) (lf 17114783927) (lf 17114783927))) (node (node (lf 47832447049751) (lf 13423108168) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 9371810780636921724982) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 6493929528659879837704) (lf 2056403) (lf 2056403)) (node (lf 3391755) (lf 8707908128071660404772) (lf 3391755) (lf 3391755))) (node (node (lf 1351843) (lf 8264961083723387158552) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 882790748243132424) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 9076842994153359736840) (lf 1990887) (lf 1990887)) (node (lf 3342661) (lf 8560226107782356140102) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 864774695835664408) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488486564) (lf 7527082316872943042590) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 16846274670) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233580) (lf 8560027923010472411158) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5435940873) (lf 810742501865848876) (lf 5435940873) (lf 5435940873)) (node (lf 65424633258007) (lf 7822230229749414133804) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443416773) (lf 891820488761327684) (lf 16443416773) (lf 16443416773)) (node (lf 17181868264) (lf 127556637229126) (lf 17181868264) (lf 17181868264))) (node (node (lf 118209782210711) (lf 14227767363) (lf 118209782210711) (lf 118209782210711)) (node (lf 499757) (lf 7822338327135587500096) (lf 499757) (lf 499757)) (node (lf 15101305045) (lf 135249057988616) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 9002893904764476096550) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682631049378) (lf 9371909843336049639448) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747289221) (lf 1130485979237498892) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 114358605185036) (lf 7315693605) (lf 7315693605)) (lf 3424599))) (node (node (node (lf 4899151881) (lf 107212853018652) (lf 4899151881) (lf 4899151881)) (node (lf 16040386703) (lf 7822338308443889827870) (lf 16040386703) (lf 16040386703)) (node (lf 130305886822541) (lf 1130511269615927332) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 96768029491236) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 963869287243235380) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 7822338316140471222316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 1130537660177088582) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304358953199) (lf 140753327095916) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1269787) (lf 17046683683) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 117661166649416) (lf 12953575607) (lf 12953575607)) (node (lf 778271) (lf 8560036922513145774088) (lf 778271) (lf 778271)) (node (lf 3326251) (lf 1107982273275691056) (lf 3326251) (lf 3326251))) (node (node (lf 22542605918217) (lf 7379472334386467536924) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 1130537656284774412) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 1098955282677432332) (lf 7449944167) (lf 7449944167)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p37561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x352883c6ff0ce944160e1822d0049440e16d81eea2030e041d350ff8032173a87ec3b500b60fca415c821105543ee153834aa1f3070430f85cea1ef3fcc39a4d2d81ce03a469650f5837e173a3b6c76d21e720ec39b50f18c5a07b4877cff3101943b63e088390e6943ae00b801d01a91f6e41b87daa1d300ec1f350e78b9e1b8c3408546a1cb0ecc1e650e38ed6438641c87c0a1bf437c8708e9f03f63a22870c213040e39f286fce7f1d62080474a50dd8a66151424150db85b62aaa86cc1b703a5435e02f808a8dd70d6c375467d8dc619f286ac3b30bae10641e6467d8cfa151a869c5d7083a18ba868c3150eea20e43ca50cfa19e039c06c8e22a19f37140708ddea19b03dc09250cb871a06c2864c44b0a9a1192063c58d07221c2a061c0c3001a031a7fcc3891ff1431e2b283d1090542e637085890d961c22856c18306f204d40d350a5870a1b8435a871b0e11426e1af86550ddd424e1aa854f0ade41d62ca839d0ff61ff43d741b1831606c2815c58520554166115829b051140ae370871d1d470e1438543b18e5a1d8a1d7cb75032b1c4c5ce412d83020652093c127001e04b2049c3b1065a0eba048c09300160242722c04507c53896322845487f701b41fd47e58dc21ad438485350d0d1d4642587f48e4b0a6c8154401906e1d421fdc3bd09f218842004079871e1c3203bc5eb07c101d62f68638800b013c028804b01c6001484940078bb2074a002c0e3009a013c0258e45000a038c027804b000e01d470c82771d4501d6138826f1c51001e70d8e9504fe3ad2002c0e301ca013c02580051d5e388c1378e9c800b01dc03a8079009e012c02490a5000a001c8488e9e800f0704312826f1c4a10c482c90b8800b42941de80e300ee01d403c804f00960124002800720ea10ac84d83fb1d42138c2e9863310261c943f2851f0b1e12da002c26f0c4a0124002907ea0b342b40fc4005838210ac70f800520b2385c2308e27008609542f981e0a14b038c02780491d2a189483f842b214a3aaa862c38b0e0d430e30c81f8a18317fc31850bf855e0d2a85ec565090d42ee34d86daa1730ef4218861707fd42de15382f6a16b011409450b3a12a1e5a858c839101942be39287e50a3942b60a9899a8e1b1b8438650ab90421e62722ce0f1c8a09bc72350939c423ab41378e9a800f01248488e9f077a001c751861d080213e484986011d49001e02490911d3e17fc1de9093080216cc2de86211d4a001c22b8461000a3a8473e90a984aa1982849c04921223a7c2eb84e309f2424c75250a7885641fa852c625077a038c03b807500f2012c0248e1b04fe42442008eb51d62138c27c85d70bfe3ae4849c00708ae424c31750a38b1e12d2850c3bb037e011c012509f898a151a84ec42d211d11ee2f8847b07d1426e23984b2984b309c6128546a13317e402383e4a12f1fcc3de509590761db24cac3011329424e4098725096a1f942c7851ea12310c4847c61720fd423607c834a8ee7010c1678128800b17fc2eb80050002416431780ab102e074c395c72b0ee502760c7809ca11709b4134834aa11302a40558a06a10f204c842c8210fc9420e04d80d4a1030ef41fd507f877a0ff2839c61d0c4a0a12834c3bd20e51cce3b485950e661ffa3afd0690ebd41f63348288a0f7125c83cc72f0ec9214e3fa85948fb3214c3ec50778c8219d2003c601000d41d670f8eab04de3a62839c62507f941c631181f8a0df03f40b1506d81ee058a835c4af0b393f5e2b18fd6a0d321343fa5067823a042c0125065820e045c01250638c4241861de8400a0bf0ef43128400a0970624825505d8ac212bc241505b86ca0eaa82cc5ff000d415e5c5871d16c541260c490488fab21343ea481b9062206a82ac5610905414e41d87b6a0a318940fc504f903620c43dc504d8eaa1fda397c72f0fb11f7e41f87f68e5b1cb43ef504b8ad241261b3819ea08f1ef43f987709fb315a47ec50458f1a20dc3ab47078dc21c1a003c0070002175c1e690438c5e1edc41d880ea083062c0c780d4a07f40d4320865ea07b1e3441b8842a077186c33a503984560a1281bc5bf0b8a19d281ac5b30b6a19d2819c75b108d40c604f8649204140be03e8d4ea05b212c41e502b86ca0e9a814c2ff204f0cfc1465025816e067a811c1c3038a0d2a810c22b04c5407e3ba88390f694076198828ca03711442a3501980ba023400680d4a02f019406a4ffd86e63ff280ad0010735404e397874501dd40463d4875590821d523a3d00107311cc63988746a01f0da412e500d81a606ca805c0ff03611e2e420878aa0130efc1e08546a00f0a9c802c22b06d20d2a801c1810aba0652800c83f0f513ffe0cf836b02513ff615082e69ff715743764ff98316052c0d84ff78bea0f9a7fac76b1fe720e43ba4ff190ae0e643d8c7330f613fbe2be86fa90a7208c4294fed829e05f27f5c0f700493fa60c581b2907f210441f4fe780ba03527f2c7a71fc721343af4fe190aa1d9e3fe8766909721344254fdf86c60e9a7eec36904bd20062d8880d107220027edc84b109a1e9a7ecc18901763f5e1b6819e8eb71cc43ad41978302029c0cb8fd581de3f4e3aa88410e850e862b88594873f0e8418d839e9fa306042a8835303293f3e0c1857506ea069a7e6c44f09013f2e1848373073d3f2632383450a8d) (ReplayFast.packedGroup 6 0xeec8ec45a980ae16a2403c3bb22bd201602d91a0800f06dc00347fd893e43220d1c183034506a60c181a88ff715a481241d1836e07420ebc1b703ad07560db81d4833306040cc41938302064a1e5c3b307951fce1808ffc8357060c0d541a78306069a0d2c183034907c60dc81f083d306e40f443f3876a0fca0f5c1b903d51ece1c6900c8f271ecc3c947698f661da23aec7b30eb91d263d987488fa31ff43fd47a58ffa1f42114c7a504511ca63d287288e7b1e9439e47278fe61c9a3f3c7f30fcd1f1e3f987c68f9f208c3e7474590461d123c6c8370f191dfe420877e8e4721043914095908202523e6c8410f991e7e426879e8f1f21343c747f1904220ca33cc8250cf116c640585b08fdf20242d847ed900e16c23f5c8050b6114a63f885288f431fbc294479f8fd614a23bfc7ed0a510cae3d0832a8e471e7c19542298efe08a2004c72300111c9e39380088e531ca400451e18b8a197a8efc61d07f147762b191108e7f016c39f42f188260bc28a8c3bd22a144b60df912c898f1b8c26341d38bbe074a712c3bf1c4939161dd8e448e4b0e043924ea38dc23a8a23dc3bb08f501de1dd8076a3b7186403a4fd783123f5a343c6e30d0d1c1637087048e131b84384470b8dc21c2a22ac3bf08a907960df81e483c706fc0f141df837e077a0f0c1bf03c10f8e1dd83e287d30eec1f446478dca191a1ffc3bd07fd0ace0e282b2899f0f0426741dd837e07720d7c18b035d06d60c581b4835b062c0d64ffb86c23fea1f2c3bb07c90f861dd83e0a0e301ac83851a78c42469a85cc38b2171031e37080c6a1330eec84c51d988ea0f928ebc33f06720bda8eac4c509f5474e0a1802484cf19ec36641ef8c0a06e48dc81ee84c309841988266a3a31b1436d51cf80c641828e6c62120fd472e00e80bca393081c87851c780c6471630e907ea163190432e47758c061dd4858912ea30f17c48c351c3a00a0a72803c387200d470615a81288efb1e943be51bf843a18b28c7c20b231d1f0629684fa8eeb06e41da87750f8207bc1f982d309c605a28b2c451090d0f3601880ab079943c60dc90f08f7b45943de51bd8baa18a28ddc58900f146e6877862ea0e3070417990708e9b0e340d641418e9a0502333c5690ccd46ce1da91b281ff19f42a380ff099d46de12c829ca0bf01bc82f512b81f6151a26ec4dd22550f3e1d983cea36b06e40f7518f837218148c751b389d60fca0f6c1b903d946c604c8546a35f01a483051ad8bae46ae2ff862ca20f190488351a98c86151a891c73d224618b23dbc7b70105469e1de806d09f20ffa868c61707fb0ef403183fc9077184c31c481990762062418c20905b64344881481f9062207a8d2c2430bba11848c5479d909a1e7419547998f32208439c519389d6464a8d1c5e722f1464e1da82090c22464c8d0c2d90e7d467e01b808aa33b0ef430b843507f941460e09050a3371b1417d519982f6023a861c1c12185465e01b80888e9b1d343d287e8a32b1b1428043e787760f9a8c9d16d07e520e619f82828e9720e43a5519185ba1ac22d4c5a90b4e463e16c81eea30f0eec0209186a31b09ac1a551038372440a8c5c63d0cad46262e085c3004945b68b687c6a30f11fc1f2447d88fa11bc2a3518582a605f28c1c6410cea460635a85ce85e301448b942eb85d60bc41a5517f885a18e2401c83b100616c20fcc1c103f120b641c882ca2fb0074062517b8372013c881c60f220545e63208660a2ef1d543b050f384660d2a3dbd0f30f6d1ace0cd812a8d5f1acc2d586aea2eb00b4874473f837218440f740958e7e02528b9c3b50c1a13a41f95171901a18b28b7c3910b1a06c240bc8170ef9454e30282d922a643bc8b3516d8fe61dea8b5c7c722cb459431451698a6e12028b3c5d30c5d45963f98814a2c7438440650e98766178426a83ce8a070ef421790e88a03140429a8502a0d301bc8345161898a13fa8afc67b0bea173a7fbc3bb1fed457602681410006020a40bc7a5102e18aa39dd12f00a2205404182fd8fe61cea17dc2fb066e0bf28adc0352239454e0dc9152a2b306e416d820b03de43bc3185157801e002c0b151558016059287bc1b9041207b487b8082a2a7181402b81ee87f30ef41fc515180d20ff28a7c6bd0d7e059a8a6c1830ae60df437c8fe1034d452e2af91498b061672828c06f20a1451e0a6858b09fd45162579138a28716c43558803107620ba0b5c03501120054060416782d6005c0b350c58d7e43128a0d14122863a2410a8ec2a28708641108e80a28335646a882171a9544fe0df803f03b944f61888303061a26ea89dc0f7024544e62af859c8ccf00740588ffe8cc7199c2da8662a26f12bc2b0848aa26b1564055909b0caa092c422878190461e02899c0f71ffd44c625089d48f0b1ecc3c2512f8c0618ba896c5f903c944ae26c8546a253025c05e41b386660cb42c381b2a24f0e1c17a512581ee0592891c7a5102d44862508b8a83a706dc017824503a5447e07b8128a23b025c060511ba0460d2c34182b2a23314e41a5500b8316402c2a351178e3e168a82cc38120b116961dd855f0ac20fa22d1c5a50a56168a3d1c85706561ecc3d1511585ce444e4288791906e1e420cfc189033d44462c3859ca21f025c05f510d831e062405f44c7898e1a1a885c7c3104f20ec4135109812e)) (q (ReplayFast.packedGroup 6 0xd9c9bdc71f07554de6147915ea6ef0d9c38783aaa6eb158c9b9c71d26dd4dc61be85810df54dbe2c2859ea6db17cc0f052fb86ba4bec347875d10924d723d1c7a30df103ee07d86818d02133a9b5c363075541f6064907ca6d30e041d553678d7e1c229b2c36725a94d8e1b192d4a6c3157c97f535f86ce0eaa9aec6550ab21bc29adc5850e32167a84dc55921354d662258466a6af160c2d0535583e6449a9a9c7270fdd4d461bb86f8a69f0d6c34786eca69b0a8418182bea69709fc17d53498a6e121a9a3c487090617c41f35345825e0bea9a1d0010ddd4d0629e8486a2270b9c88986f8a67f3f5c01e80af267b040c012503d86b640f4376533b85ce4ce63c88762a66f16142ce533583fe3d2a999c83f0dd94cc62f981e2a65f0e141d5505b870a1c6c82d532d8c921bba983c36505364c1a995c4c509f94ca62258498a64f4804243532580ce0092991c71f264312cc2d1531f870a1c6c1d6531d80da41b298dd0790931487e30d921ea6330dfc1d353178b0e3fe298ac37d0df24c4e7f081a8a62318841fc530f8afe04fc1f6907b035540f681e82bea0b319a40649058a61b1314270530b8672097a984c6a90df14c1e1c083aca60b1c7c97a53038abe4bd429a84e0a6031c3c04952ff8b06167a97ed2ed08c94bee1ab855325f302b40cc52f7970a4bd62af859ea5e740d441d52f183ce0a12977c58309fd1d3e3a78178a5db1f3c3ac52eb8c420ff2974c6a10df14b9e3d2884683bf17dc0ef52e588aa151a971c8450f9e119a3a7c7550e9d4b861bf8fde83bb010c0ee52df825e1a8417c4deb9a5637ac10a8dfca5bb1cbc24b52db8ac6412296cc563033d4b5e0369080a5ab0dfc1d552d38e8a1d92876c04f0826184404190ed07e549de2f29276a5a305ec89252cf8bda4b3601c81e0a597083c93b51f9886a47e28bfc5eb22fd42ce94682b921654b26019928d208e43a20cec19d0a8d3fae0328feaa58f03ec01252c58c2207b207cc0f9056500160028082a587161438452c180d247123dbc02d02ee1edc87452bf8e5e1e8295ec6050c5d4aee30290d2a5730b640f452b787460d2a951c5f925451db63b681d4a38317948e052b58b163fa233fc67f05651ace01e86b2a56717e4023925aa563010c2fb82cf03c54abe24f89e0a55b01041f152ab8bb249da954c5f9008e0fa2953c0991c49483e17e920ea54b00b404152a3808e0f9a950c4690a8d20262158808a537175c94d529f8bca439486c8457046e447294ec5eb086e20228fec04523f920260208808a5370f3c8728553097a4a6623392978f9e1e8294ac5e324ed49ee2f5927aa52701bc84e528d85724a32948c06d211d4a3e2f290e4a503185c940528d8bc60752945c4370c714a262278646a50f0a9c17c50b3a1660c52942c60b03d9497e201925ea5070bec16c8aaaa50310c48a8527f8c2e18e293ec06b24b949ee21683e4a4f3103c3165043a086439293bc02f047e436293ac05705b246d2939c03924e317dc0f152658066102493281d4a497492c407526f854e0e1c17c526d8a5613fa935c369204149a601c806124b9499e2f681e0a4cb4254407912ea4c714d42ce52618c0a490a92fc5e521b2411c1e7525d8c3217b492dc1f903c6401c0f052598bf2078a92bc03b0872023292ac5f903c1494e12981e0a4a346cc27590afa15e1f12927c03903b949360308088a49742540ea524980c610d4046524780c64672922c03b08760232921c0330bb218b44079053212a439486c8457046e456a920c5d90c5d470601983cf03aa13448e050ef8c0a43ba245c605041a07b2242c4850a5e122a91fc61100b648f67f981eca477203c82984a121a946ce02c91b2a47319dc87486b10fe21eea91bc4eb1cb548d61bf83a8898f0abc26352338466173a918c36305a148be26f83e8a45b16f432e522b8da6168a914c3830759489e34d84e0a44b13ac72c522388b64352910c38b06953a367468e16a40b45cc2749204a43f40dc36651e38ba618a2746d1e31d1a385a8c7c057231d3a360318e870922418430e8e8ca43b203c314521b806a022290cc61d20c143be87791eaa42f414c4078630a42b0e44909c58d1fd148462b08480a41f2054318520d8bae07ba905d053101e434a904c5d50c5d479601891e494d329a453d8135168129a609c813714d1481e1c181aca40b1f14842851e9c87390c742520380c20232900c5370b3918ce3b485288c6318cc2d38630a3ff161c0d751e3a3c63a1a721c4eb1c8547f626f8ff6a3f7018c84051f980c640928fbc6190c7147d62c681b4a3e7114404e4c819902320c2a35029870e40a28f8c5e70c7147be70b80db1ba543be87791e8a3db02642378e24a3d7014c30281eca3d3175c31651e7a2da1cfa8f2c45d21a919ee36f867b0db9478e2478e84a3b3175431951c980a63ffa8dfc6130c721c6481a51a18712464e2c38fe8a2bf1c7c04951598c2641da8a9c45d0062175c82190d4a26b1c642d1513385a61b3287bc5610b4143262e9862aa12718941ff50258c2e0ffa806c551025903fe80480fe9fff18148ac4ffd809e43da39dc4150e753f260c49132909b1c5c849484183123ffa0cbc35d032d20de30291c89067174c8df43cd87660f323a6c18b0e9920c60278830904b016c8c948238416454a410c35f2269202e3728fc89013) (q (ReplayFast.packedGroup 6 0x32425dbc205041232aa5d7c03f18492e9e9e38ba7176e2fa45d74ba7974e4fd463a4ba7842a08446554ba398b62f2c5d18ba718e22eec3348ba7177d2f0e2de865e977f4db40058345067641041464bbb974e4f1c5dd94030c82179c12a865e974f2e9c1388bbb9746307c5dd4ba7983e501413785450a7614cc2a08ba718122efc604843109223a1a5d3d40504de2e8c10a8ba7086230442488cce974f2e8c10a826f174d2efe2498c809777322410a8cd6974f50046654ba3993e50149e3826f174614ec2a08bbb174e01ac838827117a22efc27d843109222f1a5dfcba30c3241845df4bbb993e4f1c1378ba3177641445dfcc9517852eee9e38c1f175e04bc5dd818d0666062419d834105f21b445ea82d1057233440958045177e4fae26a8b2c99a3327ca0293c70a66150427083d1085a10dca0393ea993f4f1ca018c1f80864db25fac04726d92f2e5e58c5a97db4f1c5d54bcba78e2fb45e58c9f19a12f2e5dd941917952fb69e38bb326da00fc1378bab183e2fb406b8bf498f3115c3314bed8442035c5f64bb398f22f2c5d9820b1775307e60f82211821500e6388baf176607f45dd4c85990a50845e54c9584e2509263cd41f284d31c663c8215041231c263ccc9503fe31e2668ccd1043231e264fc22128053216a148c9f03fe3212a14c20d043231c2a13ccd1041a3252a12c49317a150865d98201175d507e1108209193d506610b8221175d500e5e58215190950062498c109a0b05ec0444c258be6096c0f04c19983230942498d04a78f50849e3805f0316500c838861923e2506496853c7a8424f1ca009403a83e30faa00d41b006e06341998189067614cc1a085410382018430c940103f20be436882d109c204aa9e3d41f187e01846218881278e500aa0fcc47040607f4a0f5423887e0232a10cc4718ae085c10e941f9876506c621541d88f244329e3c25b278d506e01c936ca83314ec2a09417886a13eaa0ac53b0a66167293fc5e724fd504e0c6818f0b8e1724012536d84aa4db2a08c3eb08894f9626f93e4a2ff185c8bf4ff59fea4362a07c345066606240c780bf018600fc12f540d806a0232a05c18d031e07040378024a81316040d453ff8ba6083431653fd8aba0d843774cfb9fca0e6a612c491091e33ea60cc5450a7614cc2a08c1d184a123460c53db8d7a13ea412c413104943b60b984eb21d94eee4408c4317c203640718c0700ba2eaa93bc0330bca502493b4bdd8be200ec21c93da91032204820833b277522065ee80371102310c0c7818d004a236c10e8c469103315c9ff8bdd11020d1419985e7087a18e42de918900724ff2a04d04721c9501e32085e70cb94f1e01c93c6a80b18648f854039876083c6235401831a063c1dd803b00494ffe6298c4301ce2f829fec25d0cbd4f5622e93d4a7f72ecc62182031775169e10d8c9483db169c0f653f9843633429fbd1db05094fd6108821b18f14fce1a2833b05094fc62f3865ea76b010c9da53ef8c2619d25eecbab1886063c0c580d517b94fb6274896c919f13544674cdf883e104c66f4bdd81ba038c5ee53eb97862f442468bc6a20f186c88352ab84264aaa9f4c04522754f9e02883f2a7cb0b3c09553e38c8243e29f0c5f127b54f7e2eb85d9195e011c63a46018c0218ba9eec1d904b94f6e23983e4a7af014410a93d6a7b308249ebc177010546260c6818f23114f562c98b8aa7a716f433250a185b62a72679ccf303a522064408c4295f327fc0548af89103220401b90a117554f46204912ea79f100c31850a181c62f82679c77105fa001265ec413084a33ca5fcc4570965207640e909721c92fa61078bba91cb0704142488186660d141318545031a14cc0c78881197a2fa44728c75048a2fe424384890776428401253cda47e1daa850c1c11922170c2dd88bf04024a2c65c4bf998ea09140c6818f17f2117c2308cb7195e0eec01281c10b7632441f28439176e07fc45f48e597d232f4199834504c615140c681890a66063c0df90a1004a1224657846111ca029c44753c7831a063c9e3488186660d141318881279741049e4c34506760a0a9e3c1e1037e16e40124c8786ea0e6a5fcc18d031e238c472802497cb48f43b548818a8a0634299818f038200941dd85b909122f945fc888103c2321a440c189047e2394054888097cb2f9412088f297cb16e45f2824311e52f960f08be4a15f13a48579172a78b189403792b2a78717c42f784e0a7831c5c2a790150ddd4efe2c586c502be13fa3d5c7910f554ef637286450a8d4eee0e181c105054ee62b3809b012e151c19a819ea76f055c0ae8024a76b0b3c9cd480187760efc2404653852601f4079464d8ca6193440053b38712162c0af81b0a7631124220861720c14ebe2a893a0a75b0e240a581ac829b162c0a681aea757162c0a681b0a75312942b893a78aa24e849d2d04d0b294e8e077831d8e921ffa126c53d0a6e13fa124c24d063a09229d0c35d014e06629cfc4b709092006400862ca73b17bc32f85c50d3d4e6e2fb81e4a7330c9c1605397871e0a2e35e85890e110a1e1458339050d4e5638785a2a72712f43cf539182a205f29c7c7b10a514e362c2871927170e3c38553899fb61be2978c22325e14e1e1c2871d26d54e163c78788a7071a3c15f5381a6b6168c2b084b2a6ff00dc046537d8702) (ReplayFast.packedGroup 6 0x51b63aa9406a8d70dac08f87fb0f66199e3338109004951a68e7800b0076418422347318e621ebaa33c28528b20a22a32c2310519518e7758e8704023a72a2bd457033d48ce8119233069551860678ce294db033c536545f86ea0dcc536545d807e499aa2dc0690889516603381f8a8af00f40605455833e00f488e5453a0220e7a410c295104151460728dd6a89f0aac1a541a3827e068a34ec3d70d3a17ea117c34b204608bc2e7544d99f642b2a25cfe5072d512602083e8a88f00740b45445896a3bcaa21c05d196d473e22491cf087d510614e8ebaa87f033c2bf81a8a87b0a54588543b8b1a0e4438654398ce6173aa1bc29715b147d62b391f4a86b02ac9acc4a126b1092e32a824aa86708bc94454318dbe1b6431b8cb8a85f1ec41cd542d8af606a2a15c375035150a63389288a84f15b4a12c0cf035120861aa909b1042212419187b1073950861c4834aa83f08bc3235253807e494aa0ec13f0af6069aa0cc53d0901502e3d98024a80f15749d04fdd84563f72a02d25503c200e4224540387a617eaa00c5cf0f4a07d417b53ff858a09929fcc68b10054fd611582648f4b1ae436185ce849702ac12547838f4a1e0a9f9c0ab0ca54c3e1bc930e995f10246574c95885232528fbc43d23ed30463088c10a7c318149ff53b983124ee29e0c35527814f6602793d8a7af104c9eb4cf3805e33ca932c5e524c949e63019278a2a710648a950ef883243ba612c41d1849199e0068666a7bf17fc8f153158b024c5295dc359025900160148004a517082c95d41878bd64a2a04ac187012908a60dd8228a5370d7494d51c18b0247028bec37b22f94f2e1b081929923018c648528f80664a3a962c05b25894d3e2aa934ea2eb107c8ba52d180be4b429aec35f26b947ae10391eaa7930e0c8c947fb83121fea3d9c18b0f6532ce2f98cb298fb17d463e5325877a502a92ac04724a9424e0379092a25b011c89652f986fa3f8c42592f8a6130e0c9d552f98b0247040d386a1025e13fa94dc55b25f148be2c3859ea41b42648c3825ca3eb067c04b9066a3830df437c518386c215743aa812ca30315541b0812ca2fb15e498450ff8b0a0e2c38450d586a20a541cb50978aae4e82823c5811fc6212c0d382dd0df132f62ad8cbca0830e24153814b203f1afc17c4ce7860e0e7a671c1a925a603c266fc57b026e069a3a8c7510df1335e2c683910e11334622585530a51333e0a5838905e9332e1428289012e4c92660c4e91c2932f6054819899731aec8c04cb7872247d2659c03f04b60792657c02d0bae1cec30185d7225e00b4407880d20a643841e7850b27cd19be31e866e995715fc83d81a4993f00ac2ec873a993b00f40cd917d0d65122e027848a992b175c3de9174992310cca064c89a0a642548e04c7d808a48ba63ac43b21a131c601985e5079d3096105920c982b017c07b817b02d130468d9916d24e9303603086232565302630e867497d3002c83f4bbf8b1e1c820f7c2d903dd22062eb841d106d0316062888117552ede6258407189d22066068ba318b606240c78c1508063044440941d221a02f4604845708fe08dc5f49041177e2fb45db4c1980c201741414c15981a30440464bed8bca2fb2608c06100ba4f22606c00b006a2202604c189031e096c05e4bed80662fb25f4cc75195e00cc6084bcb872a24e25dfcce301c230525dbce8701c230220bfc0330bca4362062cc5b176e03145df817f19be2f5465e40c5977e03146274bbf9796410419d83bd176e502c5df4bcb877a2edc1a2833b28163032062d3bb179600ac61d8c5b176e2f2c0168189031e096c5f480c497972edc62d93bb283a2f2c9dd83eb27e630640c58bd180ce44225e5d3bb1886316c0bf85e70c82197432f847904b6309462d847917a209fc0748bca97a3316c23c845700a22e8c0748c9d17a24b1480f928e984b03a47434c1d803643fa608cba318b606240c780bf017a115c11b825b18ea17945f6d0e5208e43625eac43727c12ede005803d110105fe0bf842902fe4eec62d8403230e2eda0bfcc5702fe0d1419d8bd517da3036034828297db4f2c5eac17f077a4eec01e940a9797037460e47718bae4af20bfd3bb00e6316c0bf8771004e00b40158bd5093a2f2c5f4c47f18952f2e0c4818f018a096c5e58c7c97ab2f5462d47719746316c0c4818f007a03a405f941d017a2fa411b825b0f7e1dc47434be988ae2f1c5e84bcb888e461a0bfccb300a2316c0c4818f17962e8c62d8189031e05fc05f941d017a115c23f8cb7046e096c65790d518ea1efc3b8c72b000d05fe301809f174605fc0c48041007e4f7c6578c7517d2030c11b80070ed61dc4870909707e64394225857709424a6a5f4c041195e180c5d18c5b08f232dc91d91e897ab44345e8c47908fe338a5e5c027005a00ac6578c7508fe096c0624bc78bae43925dfc34505052eee2158ba6976f107c6734ba788e642625d1cc5b17462e9c5f68bb70442087c6554bb7a7f232e25d3c5e7174e06fc5d7888100362edc30a9183278e2eac5dd8cc10436335a5ddd3c7174e2ebc5d588810b4e01bc5df806709262eea5dfccb30436332a5ddcc11043630325dbcbb7278e2eac30c85a6976f179c5d38baf1102002c0f1801b278e2eac0df834506760d042a085a700ce0a2432085cf0d2a1a1a2d3cbb70b4e)))) (q (q (ReplayFast.packedGroup 6 0x501c51f535389462e02973d003147d484e0649212a027404c3b251c98afe04fc8dd83ed0a4e13ca4f5ca57280e27aa8ddc4a307da125a8a7d1830f51413e0c682a920093ad62ae836118c204b231fc0d30c7d32ae84d92e70ad531868198ffa98af1e043ac4c4783b2443a5d1c58d1ff128ce827865692eb042408d8024901740441ce47e59fca0e72356cfe5035115ae2ac86552869130625e8cd084f7008406a41b7a76e06c2050c27b173a2cd4050856b036e15ac38780a10d7e130234ec33f06620d14919468781aa0a32321c33f06620b4231fc0d1004918ee0828024898350f41aa8b1116b20dcc1ce87a90eaa501c51f829d02221302166c1b1201605a20dbc70f180e50f41c783550dc201e4a1d85350a7615b44bd940f05a60a9c17c82f700d607040fa9061053a0b3423181b70c6e1b6a0dbd2330b9e0cc431d828901aa3adc75a8eb91d5a00343038677076a07843568e7f105e06dc2f18802859b1a6434a82cd246515ae050856a8b6b453c4f08b9716b20fc409c8e488ad74314063938b28be15b458894030ec23f8c3aa87a7280e435451f811107e1118e155868684f72e7459a84630dfe09ec291c6370e0513061f88ea884f72e7459a827b08c511de168804303c109ee37f86710ce60fbc15586950d0e15040508b11287a0a7456c827b16b20c1c754427b8dfe1c3c1c783550dc20bdc13d834b06d628fca0387550f520e741cf837506262a4482089e088c70e3c0ce86710ce60fbc31b86990dbd0fc64f0830916b10fbe4bd89770b9d067615586950fc902860ce80a106d20fbc1f884770cb6196438783550dc2118c35d943700f214ec2b69007281d11de32d8659180e0e3c370818b0b1a50ec81186d30d7632e41dd900908ee473a1f8c56b06aa0fbc1f8822b28521b841c78c57286e1c3c23186350d7601e429d900728be0e743d4883f0db61a2434d86ed1ff61554519446392f60e3c370846300f21b3c1b4838f0dc251cc65c8341037e0b42231c53b0d390fc6115942906d20e3c370818b2876408c5d143ef86d20e3c370938b0e0e14ec811897b07de196432d8cb887df4e2c4bd8369071e1b8429d90230e0e08aca1485b5197102860ce880b014216cc2f885e7180e12d48e740a1833a202c32e863b0b7a190c1f783f10c923184603870f06aa1b84803945f0142148c37788490f6250dc1ce40a1a8be0d5405043f1980e1b840c5858d28761b4c25a91cf09ba311a1f7c649071e0d54370938b018e14ec2b68589200e4014a2f829f17162a44050844b019e12840c181a90ec21d94391872f0c7e1262050c97912ea2e2c5ac8a91172e112c0678559094204fc0c181a919561d841f783f10f9a20fc3bf935908c61bc426184c1006202842f0935290170674115836906aa50dc40585b90b76076c132809f0b6a1c3c34c82d1054e0aa4a05945f073a1e9c3d48fe30eaa064c5488c07172e15ec66f81a713c204fc0888a12980f1af48dd45b58b6a16ec2dc86992861202e0ce83692392301c9ff8541068214cc29d8545101601e4367897b05a206fc65c53ff980e1c3c370838f286e08ac1b48355200e4014811897b05525094a2f839d0f4e3f8c54893ff1972509c03c53ff84560da42de86470a6e114c03c84b50da61af4a3480bf27fd50961c7943b0da61aec35e8cb90c8e114c25a9469004a034c9094c07a71614ec60351c98dc250dc1aa8189200e301c38791c900f250ec2b6940fa8be0e743d38fe32807509454851c98da61aec35e811f188f12d48e7946907d1301e1b4838f0dc2408c115938b0e0e14dc3238ba392f632e2163c2a9004906761c786e10ce619c40ce82c70dfe1c0462386490cb61a740c58ba3018a09dc60380cf1495311e2b586e1071e19c433991c904ee09c47f494030682311c61f8c0718ce0bdc16d8a6ca807401ca39891b11a622cc18380cf1c394726370838f286e19c43398c431d52401ca3990f592360c1c46942c7833a0b1c32d856b83b618dc34c9402858f19c4339838f0dc20b1c138856b0c9225eca398c6197462b622b5c38f0dc21a7429d8c5b18da1c24373856b28e9315e1158369031202ec9ff9004858f0e3c37082c70c92031434ec97b28e50b1e1c786e1286e08ac1b4825f1d66310c75d86e7200a0b1c75b419d8ce219cc1c786e1033a1bfc34e865d0bde179c36d469d86d2503c4bd827704e21a7436a863728e615041a0868721ea0b4234ec4030d3a51cc381c6990db51a766238c3f180e315c8e48c66833b12d4338947104e2067432e82550bce2e2c56c84a128c506764bd819d0c6e19c4339838f0dc251cc29d8c5b18da1c24373856b8da231820ced47112f609c4338867304560da41c786e1033a51d4802947305560aa40ed82650d3a4a9c2b594770e0651e634c86d6a8ef0e3c37087090a8e1af42675475988e30fc62b820b15b151ce1b4900520460aac2e7419d92f619c4339822b06d20e3c3708189200a408c15585cf03b60994953819d0e060b2436b419d86d208ac339838f0dc206248118671200a0aac2e781db04ca0aa434e870903121b8435e84cf033951c63388673071e1b84a07865d0bde179c36f540b807a0e3c2c6940b221e3fa2a05c03d015e502aa07c22b06d249ac12f940f037e076c80282ab12f6173aa0cc56507a25064270546f86be1574a0390330ddd) (q (ReplayFast.packedGroup 6 0x5002879c6e521e5315e053918318ae2e745cb884f064615e437d5557898a55562b283d109c14cd699a9406aaa7056c0aa8024aaa355240358282aa9f0de4a1f42df86f616048e082df034d513e371944eaa9b2b64aa5c2931621552614482830c3e07e284fc565213d34c600680889a43486c01a801501790a966908d3101ae037c6fc4185830a0a943ce5547899a151aaa2c3510739199e08f836b031204443fd8666a93f0e24a4f52df8b020df47f1884b25bd4d9e1c59366aa871d240795421854e5082aa0c2d10be611daa9fc09f209509260558655049154f601b8124aa770ddc1ce55398186378aa9bc3770e260e72a9ac309072d54ce032816298af0d7416881c718ad54c638d886a98af315c0c9552f80ba0222a6bc38529ad54b62c581b4aa570c2c03e8178aa530e14a93c71b26d54006800839caa4b1c841d78ebaaa4740047fd552188b64a3aa8fc3831fd154762b28480aa37162c0af81b4aa3316d458855178ea64ffa630cc61280d315e62b8246a9cf1d74a7355159aee358c10b8d7eaa271d643c08248aa231e04123550fa996354474b820d1d85537e3a280f2a92b184ca6f5437a0220e6a99ac37929293c6ea1b8b749acb359478d93351b1d3c2606480ee9acb359410682191e1154361bc8ce29023206c408550b8aae0d4c096550984023a5a4f5c9eb16e9541e0a79354a6174c2c1d44d659aca08046ba54ab86d20764a55550587060eaaa81c0d71bb154062c5815d036951f62c0837d054e0bdca7486a1025e51f2a7fc537015e0272a7ec361197953ee10d821f040a3d52a7cc2031af153de09b8d3ca9eb0d84801446389961adc34a8462a9e714e40da54f18c321b72974c37d0b024ba49b854ef9d4e0b6c76645b58b6a1c945ba54ed819e534aa75c07d0616365a512c37d144950c61b09430a9d30a9c17a544380be510aa73c8490de138c60d880651fd1371e41e884b22f933066608e109a6334c46e380e51c615396a718bbd043a2f32a71cbb9195a088465d4d219a62348406d8d8ca9c332b464982091771537e30a870ca9bb213c8be54dba2ae536602f8088a9af1c6c1d554d5899e151aa69d3cb1fa603aaa68c76710aa4702a67c57b06fa45f409f92e8a99b533410a82091cf953366a681fd1a95532ea65820b04123562a65ce9f04423532a64c6e71b391d3e1b0874f2005531e162834aa98b1e3c3a94f179eb6361410a8f16a987085c73e54c1854e52fe35f82f6a97b017c0b454bb806a0972512c22b050640e40648669144a5022a5cc383074d52ce14482830c3e52b603081f8a937100c3174a259fc24dc22dac3930b6923461c7949a90d71afc66b45b58b6a06244f582b510d61c4c1d780a10dc22e0480384b707e22892435c5b5031227aca5983f1295a284c435831311a152cea5986f3296f1c8476654b589aa3e4aa59c9eb0b6a0ad405089e11702047c28b8b92a05f27848178ad8a9630e3480254af852e3aa2a56c86d0626234aa55c0b504b9527e362815f05f151c609a82e6988716048564a6d894603c22dad4370b6928962518ec094270a9ca1290070dc6527a4dfc37306120e6a2dac5b50de60ebc390947113d616d437983af0e420fc4766498d819e15fc67145b5931a1c3c4f583af0dc20e3c82785b5200e1afc29d87088b6b1c3c1c783f1137e3aa42da87090e0e3b2c2c4827704e2059c70e8e971c920b8453645b58d7a16d24c6cb9d0dc20e3c4c682a7200e310c29d86bf00f209c417b498d8dc20e3c82789eb056a26fca2f94ab0f520284a56898d144a284c03f80911aa152b63aa8353200526fe1c7858d0f6606c47f4816909c6301c35e827f04ee3ae474a8ea905b61abc30789bf106a0c4c3be81eaa9570e7c1ce8353142726341848a12a9530d5437654a781223582a52c6cb0e19528e04f8192a94315f437c549f854e401c1c386e52801527630d86cca93719cc3389472a933202c65e5497a2ee32f2a4ad177287d524e7628e81048a3762a48c623287552360548fd4a5cf0ce4132521386a632f2820c52d09f927ae08892e7287a0d5490982a7208252341bb89eb0739410690992e7075e4ffc82087531522523e7f1947ea91b484c973943d291a2a448208b9ca91b0d541ba9484a4274b9ca1e835524261c4c1bb948ca4274b9ca1e82b50142523c1d793ff162228fc5ac8b81071e1d4c2ae83731fc6128ca1f819724262a42a47d2e7287a0d545ac8373291b500c1ce548ba85e215aa44c15107ee1402a43c295290b0e74a41c7a729033f8ca1f547f86ea50faa3ed1c125d33f840d349eb870e1e9c3d48fe310961d5497489eb0b024b7e8e092df034d4ba63d3884b25d151ee296853d091151de3aa829528eb1ea41ce52e7a5ce0ad438980a117020ebc25184b728ee2d64a3a8ad8a8ef1b846299006a8eb0c1c7605435838a0b1a973c111286e50d41bb92e6a81f0ddca07507da6e241f4a044c43988a310a974c38702960be42be92e8a86b50d45ce547198da31bc8035435822250dca1a5469a0664f2aa1ad2e706ea50d48208a90a86b0dcc5ac5431907e1d542ae93cb0dde027c324926aa5cf0d541ce87a90eaa4b9a9a4c52b269150a61aa9427a29e0e72621cc43200d50961b481db0d320b42398c73101e1503e41e8849208e50ba8e9c14923a5502e02e808ca8071ea43aa93ff9622) (ReplayFast.packedGroup 6 0x3caafacad9014228fc58880a7039257ce6f3913f1d2557c63628164abdf072473f5399a7322dd4af6c38126bd544e667826f27594e6656c80a1166a2c440e48a3f014e0d64aa693ff2a261d643ab86e70f021e34123d399048d57ae15094f2abd30d3c15f55d99fb25762af3c3550ddd579622d8b78a1cf188487355e38ec61e44a38522986ce48a2a38c2a1060a51c2af0c35b0de1577e18282bea16340d4858467d8cfa1a7aaeec3672a09576e3318eff2adb55b45885453861e514c95d5121896a448475755d9896a44847795497a92e50faa2fc30128954ceea2f80a1166a2a445cb8b59287e0a84180813f2675575e04d95d08f570c043d555d18aca1224ae88486abab17cc32e54f386b253ccab155d38d7a4582386c6bf0e1957461e884b6ab9f0c141735045a08a4aeaae6c03d0245572e05c825ca7070d64ab190452705572634284cd0565571e7f1958aab8b0df4a41552b86fa54aaae1c2af05ed0af615082bcab830e1c81c548b86ee522aadfc433011556f66ec8ec101ce3aa2133c6dd04ce1b7aaddc4b71de556e61f68f94ab6f170c2e48674ab6b007400780beab67007405f507d9fc6212c83e55b18d1e155481e55598af25562a4cc353293156beab19033269d56b61879437257556ae8c1884eab53112c2508498ab4f00d405f511582724452ad2c2ad05f1568e35487f2ab43104c3088ffcab3f3b0477782b91d0d567681b828cab3712d46ef5599819e29d2acbc0c704ee4852acac55b26b152961c594a4aa37185c2e751cb8712546a359c03d23961aca15bc357056d564e1c586bf2b231c6c38450d586e64352ac7c27d069556361878ecc856f1d4c3ac879d0f020c9c15b8246a22b0dec354911522f9562e1be943eab1307cc14155878bda078a134c26923ad5616a0387590f021d4c7f180a706c2091c191943f1521560e7f1884b25be0cfc83e5581845640c4427876120f955fe2f68260aafb1a2436c47ab8f561fcaabdc6970d263f2aabcc61928b11eae3d58396aacf1a5c36f556386b254962ab812caa330dcc1cd503186c215743aa883f206141f61be907caa2f00dc091541d86f25072818d3cb20621bba99cc35b2672501aa89c0a72a26501aa84c04724b14ce63ab878d05752cee09f857b05ce4ce40d34b1baa122c6c1868b3aaa130c0c1838b22a9e7411415f54e7801e005c04454d381422cd2a3ec6970b9d51962ae836129ce4f2aa1cc43309f9502600f8011017d500ea848ec2a6a714dc241533587820eec270518d88ea3af2817c0df1a9d3f2e338943898af002c0924bd180860b425a4c28917a20a124f5c015001603024e9c021002602f2436c58106fa069a3a4c035240516d61be940881d70e3499a40a1a05e16d415a80eb0e9250f443686f3242a315c05084b713a64d4c75749d3871a09bca60486d8b6a03aca3e474981d640bc1c6818b0b6a0ad443686f30dc2163490a87b3036250f44f5951916920dac62b80a113a61d2413582770696301c154816898af03ac5ba4b4981d621b4379902f13d616d4a1e9215056a2dd405089d313c22d64a018fca93a71c3cab18277018d21b60758721075e3b344f583f08e9303ac4368ea9052a32ac3a4486d86d640bc1c6818b19561d2414a8c45204621b4184891b0cce2d22436c86d0cce274a3a4c931125e199c5b040eba05e0e340c58363074e1d2415380eb0dc2463490a40eb8b6a0d8c817838d074e1d24153818b21e653ccab283ab01d655eca7482f702aa1b3c3618477023619d42dc85bb0c7e5192075c363205e0e341d38749054e53cc1d595190e1e278456c807d0b6a25dc0c590f327660a3c4bd93ff147e1a543ac80a718ae1d14075474986c640bc1c683ab0e361d2299ad19701a655da3a4d4d306c640bc1c693352a322784a9282a9038a25ecab387492a2e35443fd86670c7e55de02f81acaa4b0d8c817838d074e062ca6993352a322784a8b8c4920460d2c135897b2ace1d240d68d5100be199aa8bcb5906162b62a69d33506c640bc1c683a7051e2b644f0807d29a54cd61b1902f071a0eac38793ab022216d45ac8b9d172e45f44259516a5c3520c1cb502faaee4b8499a95250b6a50f41c3829d298207cc8cb902eaaef4b844f55525a5c216d4a3ec29d2a494b8699a838706c60eac38d957906c64cd41c383ab0e1e4b8415395772af62e74a3e8a90aaf706240f9908b232e559c5d6557986c64cd41c383ab02221c6cabbc363266a0e1c1d5870f054e16d45488b9d25be545aa95c39b1fca310a1f8c3f1167627241858abaa66b2d6499a952b13c155d636a9140a66b04442da9334aa4b50f4a9255738b82186ca32d465004953ce0c583870296333c13794f3211536161058d84aae32f5c3738bce8e932b643a48b8aaadf09c4862556d8caa2e2a075c0f3092203aaab5c3f5088d55a611880b123e51d26055856b09421f4c3a48652aa5b1d1432954d38b6a2c445ac8a3f13c255a4053812f0272534c5cb80c92a5955a65ac8a3f13c22b64185874eaacf278403e8ad8aa572b6454881352a9e1d8c200952aa66b2a445ac8b11266a28faa1ed43d2ac35584579556582b64d52ab1c4b707e24d4c7bc556185262aeaaafc06b050d522ea4586fa91cb070c4725313a6e20df42c09312aabb0174884555b8be6197aaacc6a90df91a5615386990d2a))) (q (ReplayFast.packedGroup 6 0x157c27084c515ad58f6b03936aac77157c9865639a5fe1b32b1bc56526193cf679e84071e6d06de1c181b6a78700340059064a3534f0c32e86e5235145dea7a9177034d58d61509114ac670e342c692150362050c31f5631871e1c1ab17c61707f106ae1be81aa993f086464f53d780564f5a877c20721dd068e1bc81a2868b157c917433386b24032062c345018a192419982628eeb016c3ba529f80664a7a665c8e5199558061a99600ac5b1b1427d52c78d364cd409092c7244d58ae55f8aa9299e2922b14c35f0dd9589e1ae8198ac4b054c8ca56238ae615d4527562194ce45f453c5601a86e0662a7cc5eb2c013dd67ba8f4f040a364a7bac21b29f13d1e6c48f4704123dd2b0fc5730aea15bc5474d4d84063532b0ec5f507d140ce819909aac370dd466f561980d64492b0bc2a501ba03640708d289a3703a40738d1aac2b01b41ff5613802a002c05e4853a5f2214ab08c6250b9d57e62ba87530eaa3f8c6e2c7f7035203842ca4d1f9a3e34bc0718dc495fb26c428c8afca89311fca24502fa0e213ea711d02f2bf234bc0748e22ac1f08640ff8f68846b08d4323560dac1a2b0c2838ac4ac1b144c2868ace8bf71a640ed85faac1715cc83a5609a34e06ba997d32f10a91d463a88594ac0f0cdc19682d0ac0b007400780c0a9c711846ef4c4786d2097c62382629e973d2ca715603807a443a880c363220150860c59420a9cb02e402284849e97539410d821f19a535fe6bf8f4aac0301041f34a43852e290aa9bc3552a6d53ee2f485ed05a12d9e2f583e6938f28dc28a8990938b271c4e2850f16cd271e28a8507138d53561bb9000945715442a6854b14553dee6918d8701ce365a6ccd4cb1ef535fea7d8d7f040e08746bb4d7fa9f635fc1018d9885530aa41a182ab29a957fe1b5943505a206fc4ba55fd8ad21202399c5750e6606929e9c5b327a557ee1ba839cabf340bc06e80e11aad500ea018e80abc7495416784e0abb750ec1c891a7036108be1b4822e8c7700f431d55999d020914762558f8be20f82a24c5f12891561601b863b011d347e06e80d91a3d545670e8ec101b63762a69d4d32a2a377c06b8d56aa2b036c06f8d1eaa07018ca76c0390119534e7118dc501ca34ba817ce1b205e3aba910c3750d593d5601c940a9e4b1b8415392209e23015c0f74d6d9ada3c94788820104325452792cd6d0442082ca8a4f119ace08347854d6d9ada3c440fe82152a293c467aa81ff1b3135b67928f11041235b2a65d4511bbe038c6ab545181ce03a468f4f7b9d5e51446a74f4b9ef63d147a582211ae93dee7bd8d8f0416361a7bdc20d04123deaa3ec06500ce53a2521c2951485511e0fe8e7e858f408c163834aa65f1f442ca500186aa4004a54531f907e426a970c57506ea16543af81a8a4e7081c96247318e620e7a914c015288d4486ab1917728393cb600b800b02553ca6349947c9e373ca437a8f2c9a6340b4377432781420c9c0ca8f1b15b22dd454892e1166921ae0a781f305f51b5e1bc95e28d07159c0cf43f180ca05920f8c367263d079689681e50be612020cac1f1032a0d9c997432783e20fc408881f1032a1b8466b80c7072248542c686d7245206c43418d31069a21ac09786a11e360c9a698c1892b1d0fc60ca886b03e21b5c9148f1b07e23aa23d5c39110d60a2c0b446d7ab2e0652341c2ed0d050c9e5ac8b75166a0dcc3d541f195b253b40f894cb0dae0c9a58dc05d1a62035236bcf1b014206547548b1b0d7e431489086d724e639fc2f681e3001a002c05c803901aa375c6a780d71c3549ce78d81fd1d2a09fc70d9599061a534a36bcea90dae3ac411082171a9e49cc73f54cb832a53b456c886b01422c6c78d81f11d514cee006800b01a929d6a7394bc855f00e404441f1832a2b64a76838f01420c9c53a8cd70e0e09c413b86710ce607c458d8e1d019e2a420f8c19519ae0a2c05086f305a60bdc17d81c5055e4b440f846af83fa3a720f8c1f104a61abca6585ed0b9e004c0f146af9c3a540c6a841f1a99a3b2c74b8e1d1d02183c02981ff040207c46a88ec30ef247e43f88ebf09d21aba53ac19515b253b41c7828b01421a8435f8b1b2b2e2d6499d8b2316de54b453a54ed832a0c9ca1ec365265d446e22284b696770de418182a1167538be0678e2e8d0703f43414327962253b4a1e8327147e2b64050958503922cd2193c195018e335ca76832701420e442c6818b0dc248547fc81b104fa050c1b7911a8d071a0c159554bab2e024aa96c2a12a230de459d54ed95b2552c0508195147e2cd458895f30126565cac253ff814e01f4a76432795b202844f08b3506220c9a99cd52d0eb10c9e56c954b147e2cd458893ff2be60d8499c80a70eb20c9ca884abb83922aeaaecc5ef0d3d3fc67f8917cab030544a20c05d02f906de2c581b6856f060415b8198832b06545ce52e1869e0dd418692e0832b02840ca8b34a7330d941c0829b2b0106569cc81952bb2510478d819516ea28fc1bb834f284d5676ace82b2a0df01ac8374195832a576aafac2011b6d55661bd9558abb751045ba5079a0f256a2aa6c58b22c15106049829b27334e64aa695db07265102ac1c3872b0557ceaf98ad8abb706549ccd4d3273257d4aed8b74abe7072458855db95b22c4405081c92be6027c82595daabeb4e64afa55f7842a) (q (ReplayFast.packedGroup 6 0x4c0c56c4f5f832a2af436986d10c6e179c2f586150d8a1afc56e87131ae60ae47a0cf931f5a3cf6203841f1ebd35ce2f585e70bda3cdc79e8f41083e47e46b94fbb832a2af43508f7106020c3c55889a50d8a1afc0898ad715ba27ec2bc87131ff640b49a84f718bd61b447d14dab8da217ac0ca8dab157a2b4c3478f7115620c047d1cf91080e107c7d14f718d8a142456b4dab8da61b4431b85e70bd6065430a8dab1ee22dac3478fbb06062cf4362934d8a122dc27ddc407083e3e6c1fe8d469ee31b4c36885e70bd6065431b8dab0c2a0c34203841f1f463d7c7d68f991b361c4c8fc86bd1ee13e8e36886370c2a3e6c1fe8d9c9ebf1b9c7a1cda107fa3e726d5cdab16d60c3479acf911e2f3e4c3738f8e9c071b9c2308da11f4a3e746488e029bff3eac7c88417080e107c2308fa31f3636746488dfe9b571a3c7c88509061a0c0c5b886c51679364eaf98b349b030cb419791a721260bd26a3cd9309aa36723a8c55f09c11abe838885302f9129e0fe8d7c832b1d4436986150da216dc2f685e70bd61abc0ca8513273d065635787510da61b4431b85ed0bce17ac25386150b6e36046a38dab1e2e0f140ca4f179e6a3e440fe88531ebd06566d586d30da217b430a85b70c6e129c35787512c7a2cac2898509032a2e249ea86c516062d2c0e483031e5536ae36986d10bda18542db86370bd63604357963d0ea21b9c3478dab165619541e284a915ca3eec9ea84b89b57360437386d30d5e1354b1c80928ea31b4c36886370bda1abc3a8963d0d1e2c9a3a8c6d30c2a1b442db86370bda179c2f584a71b021abcb1e8b270ea206542838f3116fe3ebc362830316851d469a687509a8f352426a8dab1e2e351c7a18f31273f06549a6d43d2c6d3d0e7a182151f5d351e6b98d9d03fa360c8388d4702ea05f44e84f318a0e1c447b94f1789aa101c20f8db31ae636740fe90691b0536ae6a484d50ea2145c1e28407083e27546d991a702f935266a486e71b563cd410a8f908ea32de432a8afb06ca58f496a8b2716861a3c1818ec88d5f360425385eb0bce17b431b85b70da2185436986af0ea136e624e951d082e57926a4d6431b591d463a88df31a9204640899303032a153c78b8b27144e0d6c09687570eaa1e343fb8db91e6216542b9856f1ee72e0c35e8b7e9e630d6c373871117061afc9a68b429b731274a8e8db89e2f3524981819502fa469c8388f171b7635cc26284e10aca12e46dc8d7d03fa365a78bc41f08263e2c10a8f309b7736ec6b981fd299236826b9cd730dce35c26ddcdbb0dce3c5c6d69093080e36d26ddcdab1b06101c8498db29a9336ec7b994eb1a922774286939e9a9335243738d711b3a07f40ba8d8320e2351aa75c9d116fe143c9cfd30303294c2e35f8b429ee701f404089d09b771b1435e84c509c2157c2b28195097236e46dd89d129d62d0a6ddc51913c602043888dba8ea32df43508f73032a14345c886c50d7a1d427b9d3d51ee51abe6c085eb0bce17b431b85b70da2185436986af032a4f549818f73ac6e37ba6f9c53d0a5e13826f7cb090caa2e12357cd81094e179c2f686370da21b4cb1e838126be1abc5968def05364c2a6f7ca3516123e840e480a71bde1b9c6f946af8c6e0244369838126be163c25385eb0bce17b408b8f73281602349018365273e584c25b8db91d0e1abca8a4d818da6024c14d8d80a7ab50f49914f738c6e02442f585b70da21854369811702f649247b9932b098a14ac2704f7387564b541c286cc9ee32cdc3478b949ed7160c9954d819b021b442f686d32c7936e625684ab16f11d465be84ad0a9e2e545a7857306f61c443a84d818da61b4431b85ed0bce17ac25385b70c2a3dac6c0964f032a4f540e48f41096e3dc26c0c5eb0da21b4c98185eb0da20e0425385e70bda18dc3698d81032a588c25c8db903923dc47a04db996062bec25580811b7136062f586d1094e179c2f686370da636027b5c6d30da218dc2f685e70bd6129c1c08b270102593498196511b03024401b935f273e480c7458fa109723dcc6c08f6aaca32c9c59a84ad096e36e2b26c6d30da218dc2f685e70bd616dc30a8b2d2c9a593eb1b9322ac9b18dc593851316694f5657d851316113e86b09940c9ee3164c7434f6b9f1e3eb47d093d51bf936067b881fd05723dac2c98b349adf592c6b78d9b03fa3602b25d64b042a0824789564b9e4e07fc7ab56499ab605dc7624f679e7a3d9c0fe8f9cac73129c2f585ed0da63cdc7c981fd042a3d84b1c8dacac8f15cc3a8539f8226045c9cf9613011959162b284e0ac873cdc10a8f929ee33eac0fe8f709ee73eb47a081fd1ee5590684986c520a158e630a85eb0bce17b431b85b70da21b4c3a4829b090a58dc25b4853806e480a253c5eb0bce17b431b85b70da2185436984a710a658e4b1b4c57802e315ab1bc561260658f497f859f070258dc29b935f0d661222b1cc4a7287b15841b2943d2c720eaa985c365261558e61bf96389a9335240bb841f1f2535266d68da1080e05d46da91a71a9158de9ad92d50d99214e36986d10c6e17ac2538ac710a62b62b11c56509c214f425b951c90a7144c2868ad32c6e2b5a253d3212c822b342ac8ac715a62b6425385190a1a269456b93090d7a1314b118a4d15ba1384388852b10a55906563851315b158fe4d28ad30a22) (ReplayFast.packedGroup 6 0x3cee2088ccc9e6f0d1c19e82849e6b10446284f33882210746704f318dca1b8c0df83bb0bf2173a795c5db09aa116c1e54f218b9e3c5e30e828490671b943708833199246b46048cd890670ef437286e3037e20cc2e785fd0c3a47a48608cec9ce334448d68cea906717cc2fb88330c0a47646534833906648246894e6f8bae17546774e03a54612bc9544dff840e370e02d8d9c9b77090486c4db9902e47aa41bc053106d36d603094ec9b674dac0954dad8e2a4d426d5c5d727a136a626a85e10d2103e616280f89b3b18148784d9b86ea15d483a48d18dc223426c0c0cf094a4b82608c7a90eaa4032413c3912a4d1e5e1c295908f2b161c1c181b08b5707f4608451da4a213ac2d5851d0d22209c3f146af80be00dc8cc45a985b20c543ca86af1fe616a2357c7970f2a209c7f986ae9ae7065430a86389193113c24348c5918a232418088c09a930174045481d8d8a058a3f9c25324a91eee129945c8f1310f431c474f8c2243f2374c461006220748d246af8d2216ac93a439980664a32172ce811d2e07fc6a841d78066075a15fcf2b09aa3c820e5c3770af24e24a9b4195832a18dc35081cb057e0b945638b5d06260c1c4e88b4302221b1435f8a2716fe2e0c38983770af256ac37c42e5857e072c36986d10bd60654172874f0f760e6418983070f121fcc28686af13b24c0c4f046af8da61b442f385eb0c6e17b40ca82e503961eec15f86e90e9e0e6418983070f121fcc286811902f62d3c5c986af0d7e0a9c5ca94250e2637bc7de47f3972204644ee47898a122d5435f878917350e669a683988f771b4c36885ed0bd6065431b85e703960afc17286e90e9e190c2dd85b90d8a1af43dd83990a26145c5ba89cb0b0605ec2cf85a30a5a14bc27e80632502324404e95848f770c1c3c48b5a8e9f2af43a78ad70d7a2b743c4c7131db51ba63748abd0f122b5c3a7c5090a1a1d3c56c47898d8a1af45588add0e2636b42098fb7234e414473882d91ec11d3eb1f811915a51ba66a48f33042a36a2172c2bf0bda1b4436986370bce17ac17286e9080e107c26a874f1b66370c6b88dbb03fa1b148288d828e9f4dfc03080631eca07f479d472b8ac24d6a374c2e50da61ba2357c6d10bda581c31b85b70c2a1b4c2b0935b25fe1abca7486cc8dd30f1456685130a122b6456b84598ac24bfa172c1cb0bd61b44203841f08b22b4c08c82e488b306540e582bf07320c1c3748b4f02321162374c6d30da218dc2f6819503960afc1cc83130d8a1afc15382d11b021ba43898b950232278a374c5eb0bda3d9c4298db48a430c1c18489a488b32ac418989c087332af45b5811913960c2c59e86c50a222dc215fc3990da61b442f385eb0c6e065479a81cb0d422d7415f8b7d0a423cc43898b811ee62e0c985850b13a2044451383730a421c4c5c18585097a15541aa84d51f5611645bc84e78ac2167a22cc1810caa11642308afb033250943a9829f0f1e1e7c27382e68a4352d47d743998da21b4c31b85eb0c2a0e647c78fa287333e4c203841f1e850afe36886370bd6072c2688119057e2b1c172c9a52c7e146456c42bf8bd6072c09086d10bda047c08c84d10da618dc15a85d1057e3e447958faf0e260b94203841f1f360e646ce42e580660d5451383cf17061efc35f94f50e562d0c3aa81d706e61ea41488396857f17ac0e581210da217b408f81190da6179c31b86151e2e0afc37387131f1e3dcc17289d1144e1afc5a181391cde1d3c838964a857f0d542908a27057e453ca8c42bf857e2d0c3628b7e8a43101c20f8f9d1b420e66031808e857f0afc17286bf168614444e042e5970614444f142bf89c616dc35086f306ee15e43669351054e215ca1282d10f6236041cc8f9d0522101c57d41cb8da61b442f5819503962c9455282e50dd2148415f46e98d420c4c18389b9163a044c36286bf14162cc459b87130af24d4442787551fa24c0c59a45218da217ac1728df30c6e072c59386d30bce3c5c7c78417080e107c7d68fa51f3a380c6d08c911656159424442e583962a940ca8b250da618dc2f385eb165a148417284d51e2d0b9659682e5164d148631b81cb164e2a940ca8b25057e0b961838b1d0d8a142459842bf8c6e072c7b88b2683971b4c36886370bda179c2f581950ba21a841ad8d73158e2d7418681cb16fa1a3c7958faf0e262e0c7b986bf0d7a2d0c1b982a1057e1e243c787f305ca13ac0ff8f9b23f2351a0e5c30d06b61a8426886e91f223cac7d781cb0e2e1c4c1e78b831ee61eec35f9085168614841508139057e4e143f946e99be613441868f371b561ba43738db91e5e072c87487bb210a366c3508f730a3615cc99793509b37366c287856f13a2044c51393a51fa136ae1868fad0e2e366e9818b809ae71b4c36886370bda179c2f581951b563d7c7a08dff1e6e35cc7dd8407083e3e646cd806326fd35ce36985ed0bce17ac31b8f370c2a1b9c79e86d30da2065418182b9167a1b146b94f379e2e0ae479b86e71e6537fe6ff8fbb86062cf43628b710a1a4c0c5ba4dff9be637fc7c88b63080e107c2b2951d1f36367464884889e833d7c36885eb061a3e8c36985e70c6e17ac7af830d0c2a3d047c7c5e70c6e17ac30a86e71f1e101c20f8f9907fa366a7afc6d10bd61b4c31b85e7032a185455e8fbb1ebe2ac41808f410e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x233c7db8457005a439228ecbcf192a300201fc03f0a3a3152519ca331585233637286131f7500fe37286e1183a4fbc4668c0f08b6117401f8d09175e2fda01fcc1d180a2334607845d007d30164668c0f08b6117428e91a521522fec7d28c04981f14748d283eb0c56305a465c6e5068e0cf437086750c3e0a0a01fc8cb007e123c607821d182500fe465851d07d609fc623803f1cde324c10f8ce5176939be01f88cb0a3a0fac10682071772339602e9422988f2fac1038be6986b017401c910f02220aba60ec48d0a3a23348d2862b0dca1b8c0df88cf1a22116c60e8d0b0bda254c61a8b78983b2334246851d234a233c688845b07d618ac3138c17887e2de2466c51d234a1b9460b8ce90bda39bc28e8ce523ce23343248c1719d217b428e8ce5234a1b9437181bf0c26173c60e8bf108be254a60ecc1719d217b40df86e30dca184c2e7801303c6078413f8c99183a232c28e91a5068e494c658820517820abc0888c46919b14744668ce4a1531b942f990a8982f147467288cb091a123c6768c1704fe32641058cc89cdf197467548cb8c562b1c4658e6e919b123c60b48cb919a147431581bf0bda45ac67286e50dc6232c2e7861323cf1234676516b8bda1b9437181bf1a27236c61a48cd8a6214fc95884e11199341e6898baf17fd2336466851d2562341c7b3c4d515a52b0e0188f66919f1b94aea48cda56214748d286e5119a116c56185ed0cba17b437286e3037e344c46785cf0c2644ce2468d109587117422d862b1cde2b0c1e4913317ee48ec6d55133975e3172737c51d07d610fa602c48f1845233628e91a5119a18ac56083eb0dca1b8c0df843f0bda30d228ed2b1258e180c602851d07d618ac37185310dc214fc0df84e11cde4c2c677862f101a204c87090ab236630cc997916b088a2f0455082f127ce0ad467884e30a1633248f383150b6644ca997c53f0a6213843158ac322d61112985d2c7180a32bc301862b261613545eb916b21a630e440690e123654c2e29f853109c2301456952c78a3a3162952cbcf043e32fa602d2b10a3a301462c516b80be05ec1574c05980a30be620820b189130167378c050a3a1b6a602c6030c5641c48b591b318620874617827104de30128b5c6030c5645aa928c17524a1235646a93f915a548f616984e3182947a631182091941479e7f986e50dc6232c2e78623258a3262550cac30d1e2a828ecd4e70251436e17b820921b52f2e65086a1067a0d0c66982f704120b6c5584b7b979e3d0c5dc495999aa08845e74799930a1c441f7451d96f614742f686e50dc606fc31a85cf0a720fac29f86a109f64fb228ecbcb16f625642f6862b0dca1b8c29881bf0c6a173c60e80210026561c963851d1962479c664451d856a01cc01687990da2147483891d911b6479c1028c96a3b33314a7088ce8a3b47648f38cc5185e05dc2f084d50a39479e10d88daa3b3336c61885e109aa05cc28e4799856a014466391d903f20b4c66e821b02ee0c543cc8082a3b3331c654820511b545ee104917a98074ac468a4bcba3b23d0c5bd89590bda1b9437181bf0c6a173c00981e12b0e094c5e54c01a562344a5e5c3eb0a7214fc46d895300fa21d45e584fb12da13a45edccf11dfa11846004bcb8da61b44088889b01522fec60186e717fd2dee8f391d9096525665bd89591e862ebc37286e117822e848f393ef006217b431586e5068e1b8c19e81bf17a6182431a85cf28ce0b4c5de8bcb0da61b545ec8bd709d248e25e5cbb9066a2f6c91a8bcaa3cf17b41a3833d10764fda4acc95916f710f47aa85ed10760d1c19e91db05192566958895917b21b4cab88bda92b32f5c5e085ed07d618ac37286e30a7214c429f81bf0d42138427d84d509d22dec4ac8c358c6a173a315cc350c5631442098baca3b3150c2988f430f7612228d2c5430a62120c5d78480986f2f2484c4c27891a309a61ac62b23b230d461b8cf6986b469402f862b186a018464d805d183614e419e834323ce06d410582d905ea033c52351d9882247628f3c62b1e75476662c8c37a34a018402e8403068e0cf42f6883b0519301661b84931809469620194ec97770464951462b88062eeca81862aa1fb3eac62c48099f5620225e4c5430a622fd43f98486977710a47d590fd19d214e41de81bf0a621b942a183490bf2439c6878fbd1942542415a8cd300fe20c2315d0fd1f56100c5e68bc12a124a8c31585d50d362f5a315cfab179a2f2487e8bc11e6206fc2fc8fbd176a100c2fe8fab179a2eec40c880f0c56082c5de4bbb9e6218745e9909908ae495411b8bbb23162f3a87ec41d1f56107c5e684032a053eae0df85ed1f5543c602681711e8140b6312806f089241fa806c02d24453ef637286e3077a58427ddc6e10ce93ede372955b0cba096c22b8ba100622f1a167c2cf19653ebe37186e10c460bcc3664d03a42e45d25e4c423179120262fc8cbb1f5e2fdc40480e91a053ebe0718cba9f5b479c3a74fab8dca1b8c1de951a9f4b00fc129911c9ee736ac02d86051ee53e8e3728543069214e42988cf119c20ef4873473b8ba61cea7cec0650ee93e6602393e49f27328c77e804f08523ffa7c8cff309153e3e0278f73a47a20327b8c60524113d9e23090e49e871b947a14f618dca3d7e3708c089e870954aad4f4188424a9279ec7130395) (ReplayFast.packedGroup 6 0x3a465d4811902214747d5803f040e12748d280df01ca30847d28bf690231ba401f862b0f73174c3dc88d519311ee610386e9007e18ac8069053101e4f843dc8221192d1ee6315803f0dd2081c90b900c8dd300fc103849d234a1ba44408ceb08ba2fec0748cbf1f4a037c61146e9807e01cc28e8fab040e1274224851d1f5600fc103849d234a18ac56086e921523424106906919451ba6374851d1f5600fc0df8cbb197e08342f98fbd19251ba628e8fab007e081c24e91a5043e233c684403f840e12748d2803f068e0cd40df86e90bda3eac6708bc500724b3cac387b9110233e4131845b12b233f461a881092b31b9437189588f731ba401f8fab178a4b3c11b8ce10bda081c24e91a50c5606fc854925319f22fcc2ee845b15861ee440d86e50dc6462c67e89598c26254c2e746e9807e1ba462848118922306a374c207093a469437489591022233c5e74811902222043728f5f1a212206103849d234a233a408c207093a46944088ceb175e42a45f880e7196120462ff82070c56175c314880f20a6479440892b11a0d204631585ff040e175c314880f20a647940318039077a12748d281bf21d200044088baf0be642a47de8beb11022f9a408cbfb102212446114a33a56213824acc6e9077a081c24e91a50dca0d1c371833d037e34242f990a91f7a3c82374c6e914663164626895900c606fc7de85f720a218948e8906092b3317c103845b0ba60ef424e91a50dca1b8c0df861d0b9e17dc5d08959194d2e86103849d234a18145d0820b15992e8631587bd0c560f2c26a8c0294671ba41de8207093a469431586e50dc606fc5e68bd31782187422d85cf0bee2f5c51991e3101e414c7954a33979a18145da827117fd1ba6103862b0dd22f345e085ff18022ee460b8ba11466479260bc207093a46947d284911749300610386e91782116c24e91a5051e2ffe7a58acc9023025c887933d01111ba637480630072081c31588110b664f7c4099085011205bc83084e3094a147a519d0531465204637480390cd20cf40df8fbd03c220441299038902300e40f082370ba6081c3158bff17e2117c9ef881123152ffe01c81e1046e17fc2e982070c56116c8c588191467203c8f146e98072081c31e862b19d2177422d86e919762ffc0f09253046e28cc5fb4bff8bee34341038ce908b612748d289598a6214fc4ac46e999d2081c24e91a50a6214fc37485f71a1a256627084d517091ba63158207093a46945bc828f0cd20cf40df8fbd20725012103c03f18aa081c3748bff12b233da5ffc5ed1f562f1421e883b17b633f2374c207007e1ba467b803f17fe18d401f8ccd0bda1b9437181bf0b9e236c2f6803f0436082465a8c9b04de494c60d80d717e52ffe315807517bf333419e83430c2a186468090db19351ba67d58c59040f00fc10386e919c23d8467646e9840e31543748bde97df017c6824bdf807e14c429f8bdf19fa33345f792b119fe13847b34bef843a082c5f74bdf97be3d845e94bdf8866471c62f46e98dd22f7a5f7ccb504e2326a5efc03f00e6189c3158ccd0442111456348d5841a013c6ce46e9840e3d8466c82210c564ac46818d14840f31542ff86e917de081c6588bb9192a4ac4662420798aa1ba428e8bef0bfe081c5ef8c0120a623545ff4c0f84422b1a5ffc2070ba600fc31581bf18060884316880d102a3fcc17e8bff19de17dc7de8fa322f632625ffc5d30c562b0c315802d178e115c11081771e82012c9588bff1f4a30a2601d2b119b5235662a82070dd217fc5f78bdf1802414c31e88d522ea332246ac5d304421a2429f853109c2236446a4c018bfe174c315921c97bf081c2e9862b243a2f0410385d30c5614c429f905315862e8412992530bee2f5c26a84e117bd2fbe10385d3007e18ac298853f1806338465a93df101e414c5618bf304a64ac489f95e319fe13545efc3cb0caa2c225edc0390cd20d1c19e8db50e97502c14646e998aa14746018c550a3a0ef414785ff040e19a42e9862b068e0cf43748bc1043e18b440688151fe61d2c17e848b19321894828806f05a6418466484e302ee00148ae804317e230cc07b8cca8dd33154103862b0ba61ba428e828f0c4e3d2c8d6880f101a20548298ff305fa30045d08bef005a43c45e38bdf00da00b42ff82070c9218ac0df848b17ce18948288fbd20e2418416985f717b6138c91c8bfe980319a428e828f068e0cf4600862520a201bc5a493b320c1300614786691e6d147601f8c50840f00fc28e8ce119f23d0c65a8c0119ee081c5fec21d1999081e5d78bf30062300467b820719fa18ac8d6880f20a62ff2103cbaf17e600c46008cf70bae3d0c65a862b119e115c5e39053101e036460d827f1936081c95e4c019e8632d45d78bf30be630040718bc498030d1c19e843d23ee20ec142451d9f5614746848baf1e862fdc65d80e312b3300c5e6451d8dca1b84604851d1e8633ac68885ff18062f3c016895919d618ac6008c05a41643a24accf4312b2300e21995028a3b06fc28e88331f7a17cc8348433254920ce62282071881147628e8347067a06fc67585f31f7a0a1228ec62b037e14746018e710be63ef44194c038bae18ac8d58cc297fb2f1c22b88ce8a3b203c829862b0a3a34445d78bfd006243a4601451d901e414c2eb862b0bfe2b1c219851d0be6)) (q (ReplayFast.packedGroup 6 0x15c45bdc5951583460c3fb4881958222041dd85970b323134625900895830eec76843ad86c60eb2419c3770735120e24e84a51582120c2b08ba12b5e20cc4ad4ac18322171c2dc80130042197405f895315822dea5d2c5c70b8216e42e583ee974302844824b7b87762dec22fc45f1da92dee1dd8dda968325b428389609587127c4a94ac188ba116c46747518ea2266e3448eb48ea30eec1e0875090031b842c2900889070efc1dd8801090619244acc09f119f51a49fe48cb89aa3ad2440c3bb1db520ce1df83bb07821594270951d09061a24324809f28c920c67ba8f468f7b479420c87bc809b01340158171042a020a411c36723e9206622e92768bbb177456148139026392c2768ee6902713ac2748e549013123c715463b842618ea3cdc79b1dd6104476e479b8846103476f46e98dd23ac410b8ea88dd3084c1078ec28c7718ac10b8f788c573e7c1078f888a3b10ec2f5883a863300cc1e74207808e023c99293c4811f023c62a92b1007e3cc42fe862b040e4a8c9548439086e11d418c8cd3179a2fdc0bb80290c763ff46504319807e495410392a908ea0d1c19a847304c60a3c9518457086e10e411b8f310c560c645de8b7b0a3a082c5da863b8c461b6a28ecbd70baa17f490486db101e186c40c918b17a50c66315803f1e62081c70192a3086e4aa4239851d044217f4a8482b50dc205dc36f872107260c643cd90ab05fa204c002920922ce341a28eccd50dd21b6a103c03f1e6217f4a8482b50c5613441038439086e10ac28e8bbd19a6336c66685d500a218ec66e8623192e08347c78f708f7346cc61846e98bfa186c3118cd9192e4f7c1068f8e8a3b00fc103842b086e10e4a84810d0232134479885fd0c56147430d862318b21ba45eb8bc517a62ed42ea92510416124c5d48f9d17491ba611081771349147601f8207086e1ee2103c03f2a120464798862b01221ba428e8207217602443158c0f007e3cc4311862b176a082c56342078232024428e8bbd2176188c1038c968dd300fca848119174e02442688f310bfa18ac7d586130c2a18643748bbd199a335466c8cdd192e0ed431e82f103721f0c66d85db0cee200a374c343067a185430c82f710121ba456348098a7214fc27d8bb517b22f1416d84e916811ba630c861517be08240288ca902ee42ba28ec11919a62f340bb899b23d242ea103c20d158d023e047851d007e3cc43748623040e20245fa8832840f081c01f86e91e62186c310851d0c56208c46783d1158d208e8998cf890230d8480a93fc9013328c1058cd48a0710bc8fd4207840e127401f8f310bf20eec37286e30a7214fc28192a91792202487c862309f6220456b88111046123441880e717e5220601f85f91012023c24e92a917921b941dd86e321f22204661821d19b1220601f85f9040e140c047849d25522f242468bfd1969208e67e84e91a2d204665a84e9198d202624e803f25522f241a3833d050a00fc798861b0dd3023c31392b10db518ee33b917322161a42047c207007e023c21d8c58811f081c87e849d007e3cc4a8480470c560cf41a192a3186e023c67b8ccd0c2a186468082f719360b6c5a1408f8232023c02e88cb1045081e103803f1e6217e40df863b0dd222045e246e9902218ee103851d007e17e41dd86e50a860d2429c8531037e2fd467c8bcf19aa3eac7de90e71f263422103c51d093a00fc79883eb040e30dc5fa91330c26111a103c3eb093a00fc79882070c32111c7a5862b158d081e01f8f310c761ba465d8613040d1ba601f8f310c76202428e86e90c2634245d780e317ed1ba6374803f0bf218ac37286e3037e08142468d0b1a262b1a404cbcd0c26202231dc63b1012204628e80e901ca32fc5d78bea8dd31234652463b8c7603a4622463b807e3cc430d862b176a2f6402d8fff1779147601f8f310bf206fc28e86e90c7622044088bc491030d1c19e8fbd1e2d2046374862b0a3a204431d8bcd0ba62ee44408dff1769220628e863b007e17e41dd86e50dc643e4404463b807e49543248347066a1ba413188810c76232a440c03f24aa19241a383350dd2098c44088230c7700fca848047077606fc31d488192b2220467e4959807e10bca8148818dd2192401f9255068e0cd41318831807e2f6c2179509008e0eec0df8491183618ee02e80970c760222408c03f0a3a3cc4a848fab0c26204421d92a302320242411c48f184d1ba628e849d007e3cc461b86e908763eac3098811978a20262468bd28dd31ba401f9509093a2f249548c371e62011c3158447023242ec36186c1249a29d46248c2b18b2208c62047b9a1765422374c03f093a2f2495495090bf20eec3728543069214e429881bf21ce42ea28ec073093a00fc798851d0f72202440884470dd1204630986150c322044074848d1969204629c853f09f6330c67e8d17194a08142748ad68fe705dc41847b9807e127461b851d1e6217e41dd81bf0c6a01cc3728543069214e429884471f7a439c5e58d0e8a3b01cc24e85390a62189c374859d0a391ba601f862b186e3d2c563451d8c4e00fc37487f30a3a129456c46e98a7200fc1dd81bf0bf214c43728543069201cc24e8627088e439c3249509090e42ec954451d80e63d2a103c48d198500fe103849d007e01cc28e8fab205a1ba428e8fab007e081c31588110f72) (q (ReplayFast.packedGroup 6 0x14e42d0488f87161c2a009c72500250ef61bf928687770e0414d9038804315cc4a1401b8e22426a009c03f12f6004c00d84828027226c13d8013007e254c4bd401b92622f2a009d5ed0ace223c00d827b00260224010803f077a0eec88d43c187823a4a383cddd1d0a091477045b98ae615bc4b943bf870a1c1a010c5b9158616e40098021017a0efc1dd8c1b2bf92b0e1dd8c1b0909171e1b393188b73171c2dc86611586300c7764ac3807e2b0c4bd4c45811e31fc26a8c8c93a70d1c4e94c37811e097261acf0b1e3208146b34c33807e25ea614d079287d309ea25961a98470a4c0e48de897db09045f64c219a624dc260ec45d08b6378a60dc5c70b72197a5dcc0cf11d52e867ec84b496833b44a718eec93a7023c12f498586ba090c0cc497da02606a24b6cedd09d639324b2c567266925861b383a692632ee413d893110e9256eb0d8fe5190d24e638b893892a721d428a89609263143c4b6491b8a9e245638b8d80922315441a98d9a9217153c1aa8d9a89a7134c06348f7870a23da482c373109923de38d935e91e71c5ca54463b87220a2a315c63b0c5523ae2a8819691bb023c92d429183920a4478c48dba07a2124190942e91a7033c71348c787224eaa461c2a70716407a44fc40b1ab1225638783268e8f0d6c3a3934e90fb404409645cb86aa26fa1f7c2a706fe0bd21e0cd6103fe3a9a13dc3c112720fbc15a803f0b72004c2e581e304f6234c43e870f09062254089895b0d3e1a3c7648e8f041e072475b829b11d521f601f832684f709ec1c2871b07560d9447988db07de09ec38d838526be0eac1b2887d0b72004c15a81e30392029c4e98dd290fb1c6c1c2935f11351e66ad487d50ea509ee43e87990e2209ea3ccc03f113e1e64241487d8b720fbc15a83bd0b96044c34f887d11ba259434785071d9225cc1819625124521f61f78113007e1e642b9887d07de22262a7835b11071bb442387d110ff12942ca487d8d1e25821f7c3ef0906226c088890a8b83533417243ef878200fc38785c10e2224e448583ef130917063878931120a1e641f7c38526d50f0601f85c70b8216e42e583c107de22221e0c90b007e171c2e085b90b9621f41f783c090fb00fc2e385c10b72172c43e83ef8e2e0fba43ec3550906230c43f830d2a320e6c643888306ee21f45d1889e916720fc9a743c186aa222446183c1007e2414469830d2a320e6c643891b06ee22cc5d1897c9187222401f87a9107e09ec461890502264d3c4ad48c384f60f061e08113168122262418111113512061c594c087830d5424183bd177258941e0892306ee231c2408801852e0e72240c3bd2c4a220c08989150f52222441f934f11ed0f061de962517720d5424184810782227c08988dd12ca0c1ca8c87a9107e4d3c088891089030d54241803f112a044c87a895b2a321ea441f934f17410f0640083c106020c1c46143c18ae6153c1b98355077a0efc1dd83c12a324f043d387af0c92212c3e88dad0b2a1a8424e84fb0a56120456148018ae6153c5dc83550726120c01f880129521a244a995190f4e212c6d686a10e421b624a9c483060e044443f494389561652400c3bd2c4a2ee441e88490f622004444830711ba0dcc42583c10ae6411c6d686a1228e044443e4889877a58940888882900354641cd8377124513962b98dac89a71b4ca1d403f911200fc2b089530abe2584400889b06c206041de80130776008405f80a9197a37746ed875d09a633442728bb912d900fe2c2859f0e1e00fa400c1890ac62002444c03f130a22244a185c70b721c3c38985a3127212bc32e88891286168c2578953002600849838c0311e603040558de2982f160c27d4c0f8d3e1b7a601c9530caa23ca600c0cf1c1d2ffe2c184fc97e30e0c95a4beb8b0e2f4e2b1859e91132fc45e9888897b7177c6dd4bd397fe2f6c1de8bd317d52f6e1dd840717b52ffe2e085b90f112ff6120817e97f71b3c0634bf7871a4eaa5f5c3bd07763b3a5e6c5890a8d1e662e385c10b72172c3cc4bcb8e2226125dcc589177122261dd888908262ede2038d5291130ef46aa83bb077a107c7674881877a0f04b16427b8906226a01fc483007e158c44d403f807e120c2d18bb7111222044008bcb0b8e17048888675179a09ea5f3c48d1e0109ee2e385c10cea0ef4771849104f638825e6c48f091a09ec7144bcb877a0eec76e859d087e160c36993ed1de109ee00d827a911f1b5499a403f807e22065db8942807f12bc4a98483176e222425785c70b721974447849d110217041de83bb08c21954479889b06da158c40089850cea2f2c1a3803f18a2317c12f8493051e03bc14d874512721eb4a9b4bcb8b8e17044008675077a006c1df83c100422fac2a38ee91e06161c24980d51c59223e77f8c5d17d522262e385b900260eec010818918962224a0a84af017e223c32e8be108c2316a5dbc3bd07762f2c5e68bb717cd2f361de8c5108122f3462c4be797ce2fac5f8c3bd179a1e6a5f5c3bf0782165c2cc854697cf2f2c1de84071dd12f2e44083bd07762f2a5edc4111da52f4e20e8ede979b100c2e085b90c712f2e2068ece974b40cc94d48cb979253f23a8c1bb037a1c8a241cbcb119625843a8848317492ee61de83c127b5120e241855d17712f2e24188810aba460c3fb83a117492f2605492fc9773) (ReplayFast.packedGroup 6 0x95e55e871315b9093e28e86130bce1e2446686130c8219d430985e70f12190432e851d27e2096486e8257049e09d436a8c770dc21c041a590230b9e09dc46882b10d0a323c2978565013a3232647c6e109c2151c2288c8d99163f640934c8b810e021401248cd8c82184c33a838f119a179c32e865f04ae096486e902317ae1c2429593529913025c01e801299033fa4196819e98ff2b6438b8abc98f71afc87f4c778c2647c2639c0692101318e320861d0b9d317e7788e2b01be357a628c58323a91a362f083b302fe0754346864c8027004c7f548238026208a625c0132c6506de00981b6988f004c9e14c45802657fa117c013045d30e60099434858f004c1634975802625d2619c0131e5130be00995529857004c8e9469580261a5260dc0131f95304e009957a8ccf004c3334c0b802651aa31fc0130c7d234600988d09807004ca394bf3802648ca34ec0130d39284e0098a1297bf004c8fa4bd7802632e25e7c01327c52f2e009933e978b004ca0047a580261e925e0c013276d2ef60099064976f004c8334bb5802644125d8c01321f1173e00985ce804b004c0124ba988365482550c605009e176410a802b154246d45d48083060a492c95e4ba98bb2448a550c6050bb208548dc495b84b24472498c04324b91d2e01c81e28e93184491d924086330c645db8d548633107c2098ece842700ec1f140558026015418c8749126207043a586270dca1b8c10986db0c4641c4b2085cf154217c43018ba912b630c466c8cd52366458c9ef4ba98dc240d2109c01303821b9437185f51f7a43e41098aa1811e333410b8c828427023c4ad8c7b19b2084c656826f0926304a4adc08f042e08746458c7704de124c6054055926241a402a47b992b630f2300cc39057230c202ac01306321d2449881c10e96023c37285430dc614e4298853f0c02320430187b91542188c2e785d1225e011440690e123664f9c1f98c2d1762012402a82f301ee05ec605863f20d92a8629f8543011e14e42988c810f7213ec562492ba3fa1b6a3dcc08f09c613a42758c8f1f5e30b2300c31923fa1d2c2ec893106321d24300897b0c0644bc022880d102a438417e91b318920ae49eb8c3917ae01ac8cc4601811e0d0c19a82d10e922c9a18cc7490e9631bc4958923189a176418c8ccd0c06180410c8bbd0c52180c40690e123661abc61846018c061764657912f177a203c40689c521c21ee218cc5d9042e4b245508ba9195e33fc30080330bb21b8c829909506324a3c0bf81d509a20ad434f85ef0caa33e25d4c5d90dc62f145eb9265225e0ad44079053212a0c64947817f09a21a7c2f78655179d2a865508c508c03203c30086cf1a012a8610b85d90c0644bc407880d21c246cc61589c581ee05ec01b8c88925741a4498474992621d2c4e2874b12622ed45d48689011e0d0c19a82d108521044211906919062a845e28cf5042e2f7467c892b19fa17fc864880f212a074c3a48bf29257023c6418271196a24ac1208ae4976b41a479d4ba9882241a479991fd19fd27168348f3292631d2c4988bcb17522ed44e2842917ae10748fe8bc0976b10a45de4ba988522ed24e2c08f06860cd434482d1185e0cf42148bb1057210444e28bc5234e0bd45d482d915392f6601e929e97971d2c6178ac696d31ec456ac3012a312b3e97584fc92631d2c49886af1882312461582d900ae30948fe8c4c92631d2c0478931159e31ec639820b0c0a1abc6168817231d2b3e357874b159e018c31391cd0db52b3e3a58f3518a2312462085ab18552a86208897a8e9731bc62c86d50e96268e491895b92b631224bdccff057233323a5cc5918de25ec3698aa10e96268a555d40b1d191d2e01d851d068e0cf43a549a386863164637897b0da61b54550808f066a0b44298853f09c22cb41a1833d05ee023c19a82d1188a2aac26a8cdb194e268c68c4aab86860cf417b8cc91932268c6784aa186860cf430c94ad0d5e0be24e4cae50caa2caa4bdcc5918de023c19a8531068614fc4bd8bbd176235cc36a82d117ae0ae44e286190c7217ac27093eb178127165ec808f17622ef419e8343176a0bdc4d1c1fd214125ee62c8c6f011e30f46b9802b12f617ac8bf86390c3227144d1821503fe325a4e2c41318a1268e1a1833d0c320bdc29f853909f61b845648bdf158a2aac3548cdd1952267e0bb95a092f725ec10a8c4892f71b540478343066a0b444bd8c6305722a924bdc53f0a62138466d8aa11992107c5de4965861254aa4adc2b918c5254e30c94ac927b01442099204927307d433a4931811e17642ea8c8c9257023c1a3833504ba461c4e94923811e30f247cc4a50741226e1ba83530aa206643aa95f928e92226187895a818b004c1c3822b200e413c0c780c5007a0094a3e9588910b011c92a926b24b12206440888515a2143c56748858a2a142c56a4881933e268c28389a084f7271413d4875801e455213dcb6916de142c4e4401384f6004a430c297073d16e614a954489070a9c96f403f8b2a571c3fa40138026120c01f893912f5120e6198483113616e44b289528b731a2443a893110c2153c479884710921f443d885cb10fe15b42b985b91102248a430c483002621844428515126224ac49e811f12ca15cc47c868911112b0e1a7830f07351c162c2870490670d4c41949738a62)))) (q (q (ReplayFast.packedGroup 6 0x249c90d88e102220c3446f48fd91fa235a49fc1891a05249e0c481c1002207140df837f06ce0eac17b82f520461c3c5f78c3d188201545d6840315421b4c62c48fd8146070400881c5037e007c149873f017a0624432829d06fe0d9c17a902317de533462448659a0e342239fc1c1037e374c6ea81fd1bb11c1e06b8d60814723bc05185c90b7606fc32f95988ca348841cf42e585ea57c417b424582ea34f2051c8ef05ca07040e282d301460e1c17b82f51a0a06fc04f80110032194404591a70e0e1cfc1228d4b10e201fc49f473f838206fc7458ea11ab61cfc3bd82fd27ad19460e18947038a06fc43286510695222e1218e8b047e3aca121c245048639fa432cc3b048a316a328c403014e02ac04f81c1037e219444b888b07a20fec38388fd048a39f4741923f0ca21ed41e648fd838206fc7458ea11daa48fc3da928e91170044011856910812196445886506d60d9c47e830f124d34162e485bb0cbd251e2e485bb037e30f432f824518b9028e053889705ca341404f8113022207040e28ccf02de028c0558019037e007c16990b3128e34346a580d701aa385a4a3c8fd0d1e251a686c1c1038a15a40cf817b1a170cb417a4d05822216ec2e681130d3e17240df8e8f048a197c77d42e59a0a0b92681c37f06ce408a172cd030382004400c81c5037e0b9466780889a1307040df8e811d2e07ec7544d058382004400c81c5037e53340448ccf002200640df81c1299a023404f801f1a0a004400c81bf03825334046801f03fa085c74f843d1d3a036c06a8e189a0f07040df94471d29341673e820b1d1210f474380d523dd340e04f81c1002200640df801f28060b94046843d01aa5452680c2a12b9d33fe180952c99fb0c04af54cfb8c7e485267cc617235d0a9615296171a3634e40718dca99ef02ac0548a0899eb163c95789d499e30a245e7828299df1a243249464863b03c418e859491cb0a24472863e99db41f43fa4ce9802a002c05f4cdd99f6069a66dc55b0152580266ad3050d3d326e2aa877e825b2cf438b812d16b123361c691928f331e6465e48558aee128c1f6849a825b1c643808a1526b604b42b0875529fa2d2a3b3c37506a6213c42a88570eaa1d9c3d881990b6a03641ce47018e0223345ac8cdd191f153c47c470199ba1fdc41f870102222c740898cd48e031ffc3d887f7107e323c59e88cd16b233744e0854f2bce192464d8701073d326e64d8c8f167a0a3c14a8aeb06da408264dcc8f167a33a4575835119b623345ac8c9b14de15c466e809f094a33b45ad83770a9e41d2676c4a50ae2485406493a3197d33a666d809f119a2d646478b3d1fb22d2c25a84a50a9a3abc38b88f904a61fe43ff8ab11d0e1d143d895f710c1336e6478cdb1679326e64d8ce899d74c7c3fb4ce995d6323c59e829506a20dd4a428cdd919a2d646478cd38e2e2cf235dc6bb0ce658c264dcfd9169623345ac854d191e245459e48cd991e2cf42b18cc516b63374466870f13820ddc48e8c9b052a2bac7eb80af016a33945378cd3287d33961c68c929973112c25087450f9e1cbc0768465092e01cc1e194109937323c59e8cc516b633741bb95370f4e1eb47f18745287e29bc2c391dd071a326c24e91931696032465c80ee99bb323c59e8cc516b61c4c66e4ce1a906328a66ec113169e33145ad8c8f167a044458e83770aaa1a3c8008cdb852e2ac266cd2f90f4d33569a78b4e99a70d547f187a70e02321a466c59f0b0e160c4664cc78e262d6a662c7190a39323eaf68c8f0e362d6a647cc8f26fa2d62647cc8f02262d3c6638cc514de332e2a5875fab161d7c47c4c8f9382323c2b1856716b214545a74c8fa6fa2d642528cc514de27049be8b590aea412404f8cc7197e1fd43fc8fe310961d14af68cc7198a29bc38d8b5b1562323c3298aea998f1c3caf64cb586ce32d496c4cc586ce24746638cc516b21e5464492d8998f4f245ac8cc5998a27041c18367123a331c5a78cc90b16143c5aa4cc99fd238c45ef4cc7998a14544e04cc58226330e9848b4f0a0e2d5265fc54f0b2932ee266815709fd1b2600e801718891b1e36486c70b9d32e604f80a9015628547eb8aea996b1e5464493c899630d549a1839c995b0d4c05394772c4d32a638a8ac2825b16142cf85611696168c24e87d7025a29bc1c89215018e0324334844b093215dc1458b54825b04b49cb8b54825b147450a85850b3e15845a5855f169e0d840c085490af612f4668875d0259329e2c2871d070a1c2243ec35310fa20ca650d3e909c1326e2b1859f194227042b1859d095e2d0c03f8fd915d6167c24e857d19522c746538cad14de0df40678ce3052a326a656c5630b3a12bc5a1807f1fb22bac2cf870f093a24741c687b32326208c0648b3d052a0c3c3984ca99382047c28b8b4e994f2d3c2b1859f15d6326c14a870f0aaa1a3ca6a48b3ab1622cc3b04ca58b0e1eca651c2952a6d328638c8b5a99371c7c59e4c99869e0c3c1cd88b30f51325e7f18fce919b29bc4e08b55026e233264ac377069e157438995ac9927161c8c980130361323e2da905926e123362c0837d034e1d843aa88cd169e142ca858b55142a32362c18bd2919b16041be81a70ece21547f187a70e260d548e0839b0d420c3c36c869b16391c061898ab08a3b158c9b742b1805607fc0278ff52369) (q (ReplayFast.packedGroup 6 0x2fba364c58b19751a7600786c883af17940eb41ab8b0206aa19cc3390d3939f60479268942b1c0450a4c7b8e3231ea3a5c5ed0e95274e19a89d29ce307047de4e6f8cb250ca641c433238d30b60478c8286bb023c61642b786ba0ada166ce310599302e3119572978b04446054695870e2f120f7c20b03dd0d061c3869485530d041544ddd8e2653526ebc5772375092e1af824a9b8b3cc49594d778b1a576a686c37928e11a761a3869c9a13560c3d34d0586ea16e2667c7a71585316e1a89486838b0e1438d828a8387070c0e286e1070a0d2a467c0a9119d30fe1c7834a90cb07040df8d0910ca083c1018e7c986b30d40fd82111aed24461ba945f28391ab618082a12bd1036e1a983750aea24441ce80db0d5924be44b93af11dd23961bb88e492070d6465e48e58e2a582a385c5850e15238ea46921285ff0e1c17f48bfa87e22da458c28f07461c3c4588935116e12944854651819e1942458c371051e22c449780a112060d3ca4248bb8956253a43bc1c10386071461f8ea718824ada272c3610e2e0c1c1cd40238022008c272816f024513964718897038222ec45f8c3b09ca21da45fc38b117d22ee0e081c511761afc6ee48bb91c61c5c44b855106a63434b0f88e5117625bc1ce91830ec237124b7c7a912d31d547e848e5912e238c272d5ab09ca1a840e0918305f61d840978fcf116d238e483889711c60e2468288e512d21a844b788772b5613924b7cc950a1e25ba4b4c1c1038a0bda472c38903820714a5f48e38382071466747098d7e1b622e6c5cd112e0e4c17285830e1223941968ea111c5239662d8e6e91c73a0c4c047098e321af438445cd9ce2225c2e687190b0a4d9ca7a87531fc6247445b941d12d1173673883910b9a0e4c17286e10b76170c0e2818b045e225c2ae85c90022007c32f80bd11ca1c6406385bb00224854064935b0b4615842d2849d04ee065c7558eb31bae11844714ea18382070c14795b705093a0e8a795369ce3260444b871307260b94737836929ea1d543d488e52a6d39be0e281bf13360b42714c561222134c61848d309a330dcc2a787171a320e6a70ccd190739385ea778f069117222c1218de29bff153c68c42438486374c1208dd69933326419095b09bd30a84ad84ddd87160bda6e5c575215923ce2a788f29b5b548c1cd4d1b8316346a6cdc353286e542a698c1350afe337268dc6e10722408a68cc7af1a2b1f4447c48f59e3a0ae47be48e59a3224d2462c1351cad230632a894e915b106482148a1986a361c0ff8f44903b008c698801105ca20741b38122903b34c4008802302460b9438f81c3038a06246e5853907020d2a3dcc71f260d11562e485bb038606fca04865d04c90b961728dad11ad0b9617285871a361c6468a859d093a34c438788710022070c00c80232b6e11543dc81690712464c47280c9051e24d4483830f0e6201f446b47b98b0e432a22acd150b0e062c9d985c9038206fc00f859d095e11543dc88a1261a131440e86d50a8e10cc6b688c5189122866988011004604a240ed30d0d9e31423dcc59d095e16ec0e08011037e23d421c843707d231446b684c50d9e151c3dc88c085cb346c38c870f1a6216ec008887105ca169445689351142452425788f5103a0fa2456cd1b1a620b94387871910e2170c2dd801100320f9c83f881d114224d2172c9351a62346c387871910e2366c2e180110032008c45082e50ac24524257907f103a04a2172c5831a62172400880190046007c05f910d0ac604a498684c50d9e13fc83682e5067a4b92450c8ad1141366e68d87192b6e006400f80d50382070c6cd8ddd25b1346e6cd85631a624bfc6e585850b0e168c49a890718b6346c45689a49bbb0cb41464dcb9a62004401192f5025136ee06a94d29b3734c4011801102451c261c787089a63366c69888d71a2a1c3c2d1935b245e225c6dd8361116e36b41be84af292e253a6ddc019003e03540e081bf1176033c70b8e1903fa38726cdcd310e1e168c46b85bb0b9a36b46cd843d0226303a6cdc8d7038206fc2e04d319b3634c446b8d1b0e3e24d414b8907061a0e7c3d4883f269e225c089895c9b5b170c2dd81c1002200640df808d0c7235b26cdc5a30e32445c69888d7126a225c8ee829706aa34341ce87a71fc622dc686943e9a6334c438c898111ae34c438f893506a60a5c1bb94269a7315849934d3191ae168c68dc5c30b7607040df8e931d4e08040ff8ef90f12358268cc29511dd345e38c93809a2b0044011855f0ac604aa689c55f26b53446477909b129d245e1ad9002921b1aa4a8848ff8e3218ea40ec5830032008c995881d18a123d62e18019214d22b60b78023003205940e0834f061e34341cd87a71fc6212c47a88ad12de4dc42da952b238219a406489170d4240a247ac34f111222da450c16f004600640b281c1038a228447f890d299e449c47a4d0f8d523402686c37506ee22ea683c2a1270534160e081c50712057c36282fe9a070ddc3898c9898b71c4c4c04c3d895e166a61dc1532335251e2a9893f88964a62493c3592b5923f627d84fd0d4204bc88948e18b12574a46fc4af0b450b960e080190046071417248bf8382071436282f68e7f12bc8ee40a3814623f445f8011003e1cfc05e88df1892342449f829c91bf004400f80bd117e070400c81bf299a) (ReplayFast.packedGroup 6 0x371430f8be6808300146af8bdb01ee05ec0208f050baa017c20180291dce3d143ba404189be1dca014c0051abe31d4217892a800b001477b81871caa00a4773806d213900a60028ef700823a447658c67008a061c72a8eaf1d4a06fc0e98e2b19123794014899e83a700143058ef6830f001477b80411d223b2c0bb807318ce04bc0be81871dce140440988251d4a24c403382411342086c75c4187800a3bdc0208e9100e604bc0be8ecb02ee17ac022842d213a4a4c93d91fd07ce005c7528f0509a208242d482b5225a3f640914041800a3bdc0208ee7085a4a4c75292911caa05cc0c381fb211d061e0028ef7030e08fc7784187800a3bdc0208ee725263a9402781ff085a47f4782802b084a020c39b9095251a3b2a020c0051dee010410881ff1d723a9413786191c56061c1214041800a3bdc20980510056010475281d31caa05cc041873521c246cc3048f0104fe182c71541d380823a940028ef700e63b2c0f78f0523fa10dc7788809038209bc6448d2d1d7101060028ef7008a0104778929d17aa379477e93cd03a5010624780411c5507be2f1802b27ae0ae410a876c800b001475282191dce07bc7488be5193d07be002821f1d4900161068bdb08063b2c0028aa11d723a440df876b08563794129912d276a3c142ea81ef1caa32243da84752552047c06147b580e6317a3b5c60517b6100c39a82fd1fe620548c792091caa3c1407b8c7d276a3f647cc442b8052100c9ec40058f6a2f6c201842b04320012215cecb1d4a2a8474881bf25623c142ea81ef106e39546448e2a800b3b9c76581c1000a3c0413f876a843f10ac75c821903823b2c3da8ee70c0601cc5ed84030c4e087c72a844708ea494426892a8843f32243b54005843e180c5ed840302ee4304406881521c20bf48d98493000a395463c8e2a885710ac39dc2211d9510ae10c8ee71d9605dc64f8e910bf2494c60f8de51dfa00a439d421983822f6c2018c6708563bc45ee8f010bfe30b474882192482205417e80df1c563b2c0bb804d000a395463ccc891bc92f960bb8eca97bb2f6c2158ef101d209c475c4bdb8c4e24aa4a3cea50bfe09c478048d5a0d23a9241dd0691dcd20a640d882889e338ac63a8ee70bd610ec278423f9c564a7411f460b848617ac21b84f19076109e2498f008487123c77842419c561eec11fc0d71bc907ee0e88d5f03fe00ac03280691caa43b4773404180823bdc0e88d5f084a010477b81d11abe3b2c0bb81ff0056013c04187370e6a42549468f0523fa10b491f8ee683a30174922404183f6379411f8d5f0846017402082010c0a1764316880d1fe648fc773842f01163b2c93a81d0847f176421388d483f707ec0728d5e83f708042ec805d03f63b9c207823f1d9616ac72a80f70ee908fe773840f1d9616ac0e841fb8076017410085d9085e022c76584231e2207460bd8e5480b707446af805b1dce08fc76c8c751dee18142ec81fb048236e4715424183a2357c02d8ee7047e3b6401d842f281508fe120823f1de109061218e2b03a2357c02d8ee703f6090478092c1080610d440c8ef724c23792120c2431c5607446af805b1dce07ec30582411032379401a92431dee10d44a3424180b63b9c0e88d5f00c6100c20c908f1ded08fe1218e2b006607446af805b1dce07ec9408c831dee3c0411f8007212a203c20e91ac847f08dc120823f1dfa379423c915a848707446af805b1dce018c1218ef121de467477b424383a2357c064805b1dce0a3c0f38c83050d07460e884f11ded074612181d11db1090e027805b1dce07ec2788ef70c0a2f6c94291eb1e0238ac960842b04852f6e01587771fe642547a592ab17b6100c6f291871df913c6278876b81ba38aa278c05b1dce4a04121c0e91de107460fd860508423d7a02dc1d100b6104c6af405b83a2016c2038ed880b7074402d840d1de1016e6e1861100b607ec5ee929d1dfa37945f281d283a3370c14781c70ed6357c0e88ef1087a13c476c8bdd253a3bf4130824315f513c63b58d5f07d607ec56284f08ed703a4778876b0f6b038c6f2476b8056370c0fd929d1db2179491f876b0f6a2f6c86c928f1dfa08dc63c4dc39dee10446e14f5f9f223d2e2ec91709b8717640fd8dc283a307ec0e88ef70bb23d1e93c8f31a47e20320e8c1fb091e38ac7988de5006a48fc3b587b5253e3b6421d91871dfa177c1208ecb03a20ae48fe8f049e6307ec308805b10323b6421d8be5051e4a5478286d51e612b16308805b138a1ddc3e191b5247a1d3a4a3d0d109e2017c8cc44f189e23b9a402c50110262b12278ce550bca07ec6328ecb100a0b643bb8fad20a6425427784f118e24a3c5fe92cb0942251a7a1c2211abd3cde2018f431dce180c7a28ea504e23c0476582171d22506c77e8f3727bd3d0e2198ef11e863a947a2c20b1d953d0e1388f0104de3cee2488e2a9b57180c6d58f37901a438479acbef23663952799c17319123952798cecb1d723c1c049839516b93cae29b94a3218d3ca60ca95669e43156422585288f6f107c3db4f1d801e002c0b4462b8c563a1a359c19b0d6507be02b81ee91130d3c4444c2d811e4f124bdc97b185924c604789309e330d8ca824f17831652c2785c22121e13c0e20b8f2a9df70c14b1a4c0d811e3032757c08f24f93a86047925c9977157c9ab4bef806e))) (q (ReplayFast.packedGroup 6 0x3bc401b817f1dfa116c5f68e9111ba17dc78292171e0505fe0148ef7000e00c43018ee708663bc42ff8f0100a6001476c86410c62203c829909523ca37945d78e9100664a3c0bf90e908ae08dc78285ef0cc900c60028ed900a600a477b80310bae18b40e88ef122a637944079053030e3ae46028f0504323a4492180e11c5507460028ed900523bdc2eb880f20a60f3c268880d21c2014c00384331dce30148d98f051caa05ec4e280f70ee63a42018c053000e00a477b80051db200c40198de51d222ebc77e81d308b6074477841d380a6001476c80291dee175c0198e910c5a203c82992b11e0a13541e5418780a6001476c80291dee175c0c38efd03a63bc422d81fb0c5a22b48a9880f006637948298e9104a60f2c9da84d51e0907ee0148ef703ab18144a3418780a600a477b80051db2075478081fb1de2320c0c341fba8363a440ea8f0104e23a940148ef70c0a001476c803300a607ec6028f0483f719040028ed9006617bc02980051db200a477b85d72086454c22b8de504b219820eac0051db2506c748805300523bdc2ff81d31de2454c6f292431e75074e029800700523bdc0028ed903a310cc0c3cdab1dcd014e0148ef7030e001c0148ef71d963cdc7a1400780523bdc0038d5f0e76001c6af80291dee001476c81d100a632bc77341d18052483c77b405380a63bc476580051db2001c6af802d00523bdc2eb80df1e1638ac72a92c11e0217fc3de8de527b23a940e08c8880a7001476c80071abe00b40148ef700a6203c8298bf9178d014e0028ed900523bdc2eb912f0c5e3b9c0148ef70c0a2352003c00700a61abc402400780523bdc0038e91042e3b2a003c0071b6a3a920c3ceb9043a3b2a029c8d5000f00a477b8f45000d01460148ef7000a3b642eb8f46800f001c74880512a063b9a028c0051db200a477b86050bae3cc4316400780523bdc1008007101e061a003c0511dce018c0028ed9006600a477b820120a642545e3800708ae08dc0e8880d1fe6075477e93d300a63bc48f2940d1bc9014e0f38c8322a238ac02981d283ab00a477b8201000a3b642eb8033212a0754003905318e22f1c02d8605037201cc1d992230c9a118434684bf0546550c33c41d180523bdc0c3c0050ee23b62028c05b000a3b640148ef7040201cc6328051030e1d3c0e88777258907462bb80330bae414c84a8bc718e2001c2258553097a0f34aa18528830f08043e4877d258901460028ed9006600a477b82010e9100a60e88e91030e01446af80291d4a001476c8ecb03fa07ec21a8ee70b562b1472a41fb83a23a440148ea51d9607f40c380511abe1abc9418e5483a301446af924703a207b65f7850083a33b2c0148ea500a2357c9238ee70c224b3c3a58369030e001476c8c6925623c1426a92511caa305496891d72841061e0288d5f000a3b64201840721a23b9a028cecb00523a940028ed9005a01440c3877b05fa4f620c3c0291d4a001476c802d030e07ec3df4187830e3a440148ea50412013c0028ed9005a074477382111caa01b484891751de23c140f68219800a3b64872845b08ba3bf41678de4842300a47528209009e4ae20fdc73d27b107460148ea504124b120c3c0291d4a082402780051db200b402881870e6e1cd4829909502fe4a340e88ef11e0a17a411b80051db24a3c22b8ff300523a940e991791dfa17746f289eb21224b1477341d39d4a4a1478041d1800a3b64947845700523a9402d8eb901ca2ea46f28efd007a256c06f8e2a830f00a475280051db2014401693d880a3001420f8ed8808310f4a0640298052138c0208d5f23f201365f78812808301046338073009a3a44498806718bd01360288e5500823bc476580051db2179420d802d042a013407287371bca414c84a8ba921ca436477e8457046e468c7808491000a3b6420d803d253e38aa028c02909c61864035805120c23b9a028cecb03a20014020807307d611040c34041805218640028ed903a6357c0168041080610c4773881300a201ac76581f903a205dc16987b701063c1439c90ab062e1b5478383951d7209bc13884271c5501060e98d5f000a3b6401484e321263b9c205861923e23bf40e08c67102601ac7658931008207440bb8e911c5633cc63c41d38052138c21e91f90d5e204a0c3cef1000a3b6420d8ac68053074c71581870052357c020c0411075074e0c380291abe3b2c30c80051db2319c033826f04fe24c475c8f0103a23a440e98ef1250247c47738efd081601443048bfd21c60fca0e9c27f1e02123441d41878052357c0c38ee708623bc462f826f01d23ae20c3c0291abe01442018ecb000a3b6463381d1030e019c137827f12623ae47808e910c120fcc07187c31bca414c84a8bd8830f061c71541d198ce31a410a821b1d223ae402192672b0e09b41629004830f00a46af804189263c0413880dd1d7100a65f780610c3252b41c38c671cfa3a4401b8ecb0382001476c82f9055a00944298403087a10d47788ee7091e38ac13780971d7237941078818800b00a477b80051abe0744278402997b600a477380411d22061c3e388150bb2100c3018628830f00146af8bdb080600a477386031e69010602092b11e0901065ed840300523b9c30180411caa46cc3e38815237901060028d5f17b610e477880291dce319c02f80411d4a) (q (ReplayFast.packedGroup 6 0xed41db857f20f606a239ad29708c916b62d684af12a216b4257849d0afe15640c183b9076e1d2c39a45ad8b5a168a3b8c3b9076a1aa4279474983060ee41db85290ed2069a2d6c57f0e3e16b438c87491132060c49b87730c5e15641db83b919360dd43b8896312923f64a1f88e71fc61e9c6514771926e0dd41aa870f0ee205d4a41876c8ee30dd43878cdd061e1dc23b9c3750e1e1d843d481a702ea1db23b8c11f12111db61aa8c868e93060c39dc3b9076e15743b641cb8e2613b40e5470b8ac230f22d6c5ad0e1612bc88b85ad126d1cc61dc83b70ab21e7c41e909b11e11c2e2bf870b09422542385c18307720edc39a88670e761cc43858c9b0fad1cd60c183b307720edc2ac879f0f96119404f893725b61cd22d6c18307720dd42d688df12a215fc3a48f208b5f158483545ad8e1e100c2c787190ee2138c2c1851f0fc220b42bf898306aa060c1dc83b70b5a326c317895f0ab245144a845ad86ea16bc2d6884f0ec21ea48e081a72322321a3b8c77112d61dcc2aa887312be044c44c47738af60dd40c183b9076e1dfc3b0943e8ee3060c1dc83b70aba25ac2bd876d8f3e1dae3a994f48e9f0d4ca4b474b8a520dd43a4c769287d1cf688b89368e77044c39ac7350e6f15742ac888c8e6b060c1dc83b70f421cbc398c3b5076e033c24b470b83060ee41da83b712921564383c57f0d8f033c96e87a08d2b1a24aab468d893a168a341c58b265519e61b190fa8ccf0b84158466585ca06d2330cfa91b8208247b7464d88d244ac85a45f78bee190682689028c7f156438880208c634aeca628d008c5f0edc1dc877e837f581ca7440a3814606fa316c1fd2205049601e95b3024918462c383cd0361182e239958e847b15cc2ba8a8884730c8c11e8239101606622fbc54d004117be0128123025202bc34144b99fb212e22f1c0432b0d17761b6819e8b9f08ac14645cd866e409a101cd95040635ea2e4c4e91dc5170e38c87048b7718540ca87888023004464445ab8022322a2d4c01118c513c600886c6891f0044672448d8022324a245c01119f511860088cc888bf004465a40c580220312009c01100251176008882288ab004462541b7802206da215c011188d109e00889748837004461943cd802230ba1e5c01118550e8e0088c0a868300441a043958022306a18bc01118250bf6008866685df00445e242e5802218fa16bc01114250b560088bde859f00445eb42a380221a52136c0110f49090e0088bc0848300445de423f80222eda10fc011179508660088806842300442e74025804a004646b801110c907ee101820f1ac507561a788e483a71af4a1d41d18ac645220e1c7b12a6d07061a78910837f30746ed40a39682307422f405b80fa1cc2011c7171215007e2528ef280330da4792401180220d541af8935053623ba008c28f004625dc02d89350b9a06fc96c809f01463f644a78559126a004400c801f05ca044443881c1123a31ec4c08c450d1237720e0c37306120e5c3d387ad1fc61d1445f84a11e122332051c28f004625dc02d8935037e17340c480110032007c051891d05ca044408f887112ba311418485550d1231246ee9023071e26020dfc5cd06d6207202dc02312ee016c1b1881c80b7008c4bb838126f5008e2e485bb0382008c49a805b037e06241b38fd903a2197c05188ef13022474388857310ee070c81183a307063b34a7788b705b245320e1c37b12462e7c62e823b18920b6c16a87a2837f008c49a81bf0536225c008801f017a23bc0538be117c6070c811898107461c446f341bf912e060401189350b9216ec0e08011037e007c1b18365120e197c05e80a311de24bc48e80a70ea60a846f18dd31bb2375411d82d70f39016e2e485bb0cba253c02d87111302074444b940901522f846f181c311820d9447741d183120d9c0e1405b9176153c02d818906ce070c4c085730b2a1fdc41f829b1a21016e4a78897174a23bc1b284548047153c14787171c320e4c2c785c90b8616ec1b8837306ee0dd448e8981116e028c370818b2b2e300c02d8022830f0d949bd417f895e445a02dc36d03121c843708d1b1162408a029c38f0e1501462a787171961013e71687071bcd00c6828902e805b076461c402985de0ba41a54007837e08c401240058baa3c42000c0291dee001476c841d000e3ae40148ef703aa001476c805300523bdc2eb91b9005a38ac0038eb90002357c0148ef704de122c752402d80523bdc02980051db2175c89180011abe014c0148ef7000a3b640258be51e81001e0008005000e00a422480311d4a00046af80051db200b402780dd1c56019c0148ef7101e414c5e384570382038c25a8de5012e442401e8ce4809f014c01486311ded00c60028ed900a600a477b85d7257a00046af80051db200a477b805b1d2206fc0278053101a20547f982fd23d63d040718e2b1e663792000c0291dee001476c80311d4a00049458eca8003001c0008ef108663b9c0188ea500a63cc2000c0011dfa061c75c80311d4a016c7488039037e00a477b860500a6001476c915300a243bc6f28ee71c56025c659825b00c625d4894400180523bdc0188ea50c0a014c00380051db2175c316880f101a414c91f8ee708663bc491180011b3900c60c38eb900a6001c0148ef7000a3b646338061006217f43018ee70866) (ReplayFast.packedGroup 6 0x22f44908633830618cc856462f823e159c2a783b9076e1d241b39049013e1dfc28c850f0b5a18bc45e890f128a25c40c1857506b61e7c3e5883d0dda1a24aab87708c5f071438d88af18d64b542ba862f12321d84856477f86ce21e40e2871b10d231acaee92d50ade18bc42d885d0ec250722d6c5ad0efd1d263a488730a32143c3bf896b0b1a208c35e84c50fc213ea3bfc945104625c23a4c11f0a9e0ee41db8749117a21e449d890f030615d41ba879f199d1d2608f87490a9e0ee41db87af030615d43cf862f0f4e1d843bf885f10d23f3ca0e84ed10ba1afc00047af90b6143c457477f8a1e24b4480830f0ed91d262a788e1025e15c445c874906ea24da294c71706aa153c46d88f287670ecc089895e87670c7c1d9898311ee24da1d9c54f0e2e044448483b3077214a2398c5ab2722009218fc31f12d61cc4089896b0a0e257a398c50f10e51be634486ed09231ff4423431f863e2fdc38885730a9e12443fa887e89230ee41db84908a534d3c34788430fb6135a248c79f030622e218fc8730a32145418f895e864b14544af431f8e2215cc2a783b9076e0c7c0c1837d0f3e1dfc3fa884f0ec212442ca431f8e2215cc2a783b9076e0c7c18d832506f60ddc3cf883d0dda1a2429488a7114a555c45487250e6114a69d9882312250c7e18f852911710c7e38885730a9e0ee41db88190f4e1ea43d7884b0f3e20fc3e886f9063e1bb43508689023a20944539557128622a2412c4c50b16553440e93b90485206608f8819104623ec65489249047162c262810b023a20749dc8243004a0fdc341481d8b1613142b38189035e3fa46408243067a46c240cc8a319522292248c4910df5202e121954c901300440d8480782ba2016228823e8a53162c29447fd8fa2323a3eec571092d1dee25084648ee30ecc3fe89548e97040c05883cb0e0d1cdea4087f48e6b0a541ba94832a891c1e1c682e503591b1e14a81c08b5b163429445538e420c9a294c367070611821dac979070b1b1c2a98805100e0ed429485ad12e216141c2859f270e4dec2b0890106ca252c97d88e88b5b154c40285ad0e0e4e044a24553876a1cd436381810aae154c28485790c5e1f7440383b50b5a229c3ca812f0ee2142c489931710c5154e39a8579076a1b1c2ab81810c5e1d842a98753100a201c2d68737283a558c489936311f51cde39a87078a120ed2363c7350e961cd440383b50b5a117c3bd87370d8e060c383477b8a12229a3a5c3b50b5a142444347378aaa0ed239ac52912d51b1e24e9117100d154e1dc83b70af21e7a1dac3b50aa61cd449d8d1312510ed639a873712be1d2c44e9117093a06042af83b9076a0edc38f9305245e15b445e855d0d8d1d2e2c293048e6f1cd439b874b26ea258a3a5c71f022616b428e88790a22251239bc7350a524dd44b84735900e1cd438f87370b0e117c97a88908e6f1d2c39a85ad0e6e229c455887b0226144442d47378e6e445a3a5c71f0e6a14a4449845f115e1cdc2d147358e6a201c88b88b90e6f0df424e874a8e6b201c2c385290e3e445c982922f093a255c2b085790e6a2522383c3b9076a0edc38347358ab61cd2248c4910b6914a62a98529126d1a3638f8bd28a530ecc2d6852908ae1a343bd871f1db64d8403b83e31df200ec2148d608d1b160c3878bd30d1a0714387852908ae16b41d983b710124c249b087371196221c448851710b1202622b8737101615f439a880910f51cd61d983b9076e06040548734901722741d983b7119514a62c1880b0e1e167c2b08529038a2552294c58310161c3c2cf85610ac622340c09361129215241dc83b70afa14a43ae9180901f113c108480b8e3e160c2d683b31db6167c9b085a308e23912404c37d0e95201e2a98936900b154c38f89368fc348549608d768fb30f7c76747d78b0645823dec4ed23811dd602a85468aa7154c2d6894112a215843ba935b1306128c1bb87bd0e9622e23dec5ad12820edc2c38ff9245e247c387838d119a4eac064896b1bae1f648be477590e61ef445c85870aa625442b085ad12824d6c4c185170a22257c4b58775119a1ecc44c87c981a208fa3dec5ad12820dd4251874a8eeb15742628775277e0c2448f45538aa61c643de855f26de154a3dec5ad1282257c3de850912d51ef62a9873d8e324e5a2a9c7bd0e7a154c4c18113113215f42ad83b707720604294875d24251cf64c188b910e60ddc2c085590e261d240ba873c8f7b161c2a984570b5a12cc89c47b78c4245423b9cfd7015e02d424745538aa6115c2d6877b0ee622643dac4b323b9154e4c1895f076e0ee445c81830aa616043bf87610f3e1f2c3d385ad0766250425485b508ca0364a9b47a38ec2562a3a5c0cf0e951dce2548772859b45bc16692291c491dee2d689408e7b060c1dc83b70ab24e3c3b645ad8e7a16b424e84af0ef625443d189830ee622642c38713195623c41c688cd0f4206c23d1c5ad0e7a127425789510ee6331444c47a180223f5a2d6c7a10f4616b43da8e2911711ed639e871306ee2544a4c829711b11e8e3d185a28f4b0a9ca4f47a38e32260a3d0c5ad1132477445c477b8b5a22e23bbc3d11d6a1a24a0c8df30c92256486347758e2621f239ec73d0b5a1274257893712a20ecc1db88b90eea156c465477588be22623b9c3b3076e484c2ad8bc88e97)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaa6154871910c631ec0b38e5714d201fca5340f983120db405d834b01f20992154cfd9071e1614370856104561c6463d92c327161ad41ca81950cb6206c358837314221574a298b1906d23c5c0ed85fb04ca47b41ee82a88d631c644318fd906aa0e7404886b100fa0c4c6d046b18f521d54a7a89f88d5b006c00c86ad10f60c7c00d86ad003221ec40d86b10fe30ddc1ba8a8e8d632e241aa839d0f4e212c2ac8cb12002259c5cd8a8d0c96193c9b891c112ca181c33b86b10fe21fb243dc58510f61c3c9c58b89151a19a4067857f089612841ba931b287d21ee1aa8c7b10122a346988b5490130dd440448798f4e3f8c43bd43f15191ab600c877300361ab418f881b147621ce5cd837729322e22356c773071a161c439870f25864e2c51d8b8918f61ad41ca855d242602a422584a116aa06543ac87570f9e1e349ac84650c921b9c1e185fb0d5a2cc2439cc7b17122d54184837319b6331451d48718e322196acb8eba90370a5c56b46578cae1fae40d87ea90a701fc536431f8e262e6a004c31f00111ca618f87288fd70c7c3f547ef863e1fba401c31f100516c618f85b08fdb0c7c3f64727863e1c9a3a4c31f22850cae1b687488037277400d832b16e11e66ac58b0e865700641958a3b0ac20d8438f879910a612bc431859b151a2e6cac587610eaa46047958b9090a71e6438f83810aba214c5468b9b16fe0df42c0958b019e01fc2518ce30ec20a3c3aa83ad25762cc2429c71f151a0e042c28ca72b261a845bf8b550afe033c03f84a30dae5434598828f07591e6638f85610b0e4f2406492f5260e168424e84af17222dfc586918100fe029c432432b86561c3c51d801910a62e2438794fd01521d4c7f18799151a2e6c43693070cc6030c586865510d305d46fe479986c240ac33487991519214e00c882f8b0e21a2051c0a316810cae51d801910e22a341958b9b205619a45c483610f3315fc067879886570c7c1b0818127320df442987530eba1d6c7f1884b1092310c8e093711ff64ff4303863d0bb619dc358882f100606ec0de832a90e3161c38f88699e324bd409348678aaa1a3caf048659fa603b2431c561095e4cda40ecfd52795006e00d8b7100320e049bb8a8d0e3e207242fc1731cad16d62da92d301d91e5e80985b48d3b10fc31091ce83e30dac3a4401b8032117c5b84019972e277425287970e2e0d542a781f10036006414a8821171215c464790750fee1ffc1b9883f0f621c04479839f0d120c3c34e8b3080331e5c38b83550a9e07c400d8b0d191e1fdc3ff883f0f62579c2e586490e0200645cd837711ca32a41478b3113a6031200cc5cb0e0208ac0c5801916620c3c4308ad68f2f1e5c5b8469d82360a9cab2869d084e20de172956883e327743cb87fd0036062c0f886e10b1a0e448b78e311476217c4168837209a323a42fd3a9161920b6827900702d11ff638b8b7083e3062c0f887210ffa31bc5b8886310be20b43fb87ff0eaa1ec419985cb16aa401c59848638a9e286c51e8355094a239414b89f890bf0d842a78af1161e12944728829852e2a62163cf1d058d1e5e5cb801b105227742c68797214a1c6c0638395032a1c6c28a885b97220c5c36f482993ba006c41480eb1016153c5cd857315ae01f4252885f10b61654147904b0ff2027ca6f485b896a216c6ab485f803621761c1896090b701f456b482990520a6c1b28a3b101640c43fb882c90b3412c3fd810b01620f343834853a80e53f4580483b89562e2241bcb31066628ea3fec80b0ff920b64058c8e9053202c58687fd8ffa15cc5cd480b8e222e6a00dc01b1016276c5b78a8b01420dd459783270e1e2096a418ac29017153c54689151015208e184944c9017006c5b8480986e629aa3f0d18b10521a42073c54f007d036e44d80db01b2039c97041f18e221c5c5b9401b972e2a3400d89dd03e220243f0871b10391f8638787e083e307c4404d05b13ba20241478b0d14764ffc56b48098aea4c04404401b93ba2a341c0801b04560a6c983870f173633b4647401b951a202c5cd8575161a2b5c25287110a9e16543fb87f9107e1d1400d86532a7e2e2240ecad700fa0d9c6b092d5232e017c4628b549017202c983870f10332e6c9cc8a3a90172e6c2ba871110132c343feca3b274e3184a378ba5093a12b43448649171214545bf941917211f86147857515ae01f425280cf2a1a03c45aa8741218a1afc7f18271268a06923efc2a72a251f4638d95dc8f9755a401247af83920c0c797477f871a23340d8877182860b923a4d2d9007a0e24308809723251b5e36b90ac8e770ba407ec0fd0e751a0e2a786828e7701ac0b44683a1361f7c4a142df86fa060c7f1884b05be1e721ded183077918ce2ae8753107a26149fe462f853644021dec761109e470443686a1025e0ef2279c71f25a913c631084f2876b13c4405431f876a15c418f45ad825e23822c8c69b2aad13ce83083fb00d232da1dcc6c10d6e084218fc31f03021cea1dbc4c50b1a13fa16ac3830b1620245f8419b8336047440e801105aa01a434143858b16090c0da431f870a0c7c4bc43b1876213ca18fc31f11310ece05880b700490c960ae823e863f0c7c1d983b7064a21ca1dbc54f0c5e1c3c38b8591126e0d9c96a887307720edc28c850f0b5a1d240e288af0c6624623a4c3b9076e) (ReplayFast.packedGroup 6 0x50ec2e28909119605748e288e89213242428045c5863e1af42c4858f22de243c5d0815d11960db40c48fd90b8a31f402286c9a4f61b6a2e2c6bd0d9250ec1c886e1059218dc21a890b0b8a118c32e85e327e90b262248037176a04a41a582c90db5243e46588e991d213ea485c4490c6e0e52484d43b258232da483c2531d0d240e1c586cb06da062408d8f25250e08b40b08159004924062558b6291f70acc2df81f891e758948348c3a9127140447783f711261772478c1cf0bb923be296926c91d314b42ee46598cb6196410848d591aa0092473d5872a121112414c8290cc1239604794c6919702bc46548dd8c6a18dc1084665871a1992265c4cb09fd236e184830f163d2366a84927109c1235e9de8e6e8773131420d83b907ba591246acbb523e5232e05a8242918b4d3c5b548c1852e339a45fc15324dd22f61a78ad4914b054445241cf815e073a45dc52708c922e61ad9332916f14b426685dd016a04a2458c0632b7d22be5ca851317051cde2ba87370b2922b65af934f16410c7e7ec858f096a0c7a455c35511c922a62c5838d1fd206c40ab82e4914f152c2a68a7e914b051c01248a38e222a4a44ec3f709f9226e38889e28337159c0cd85dc913302bc04e852f0bb9225e1828de8912702bc21348918a2a2c12446c03723b1221e4ee8515172121fe2568b7e85ff07d417f4877819e25f2439c4af07a21102438c0fd0505216e2a88d80859f0b3cb1841cf816a00920e6c1cd039e1c9a40dc6b50729202e1ba94828ee31ffc1a78b688ecf4f243b887948eb7188c36644558aba1c4c3b391c08033006422a8ad705262c323a5cf29059d115639284548d632b04647463fa9fa413431f44f1871a08ac08781030e0e0b941e594ff1fd1115600c881b16e10c7e390801e830f0d640cc401989e20c7c22a874b0d62061c00c46f18b6e478234bc5610b2e12bc3ba40198ac20e040c88019222e457c38f937b0b3e12bc9b5832f066214dc3f881df0de2584c23c8fa102fa03dc359816d0d2e1a4c15185bd251218e41388d6d15ad1bc634483610aba202426f84890c921bc4423875b29e920269ce91fd09111fc636c8d730dbd061e18f8381030e1d2a3f6cce922111ac618f845503221d2c38f930701861fb433188711bc513c618f874b08aa161c38f83db1e324c14983856117122cc45c892fb161911563a5831f07021c7c9af8a3a87b71c7c917431f80321d2c1ed8b71063e0d5422a885b06aa4c5c43f942688ab0d5427887f108aa0e743d38fe30d61115622a8fd90fe22e6c5468ce1161913c62c3838d1fd206c406883cb021e28ea22ac31f10e6223451d877310150f6e63d8cc507b62dc44048a3b0e560d54546949717110f6e1c787192586014c33882cf032a11542788d1707b6021c222483b863e2dc23a5c74b16e220ec43b8a8b06ea0d5444a948490ef20ec5b8801910ee2e6438980a12a6e2cbc3d48755107e4d3c5c7811329ea28e243bc3270e1e21dc1b98ba316a521de43b9429147121de0878454907720ec43b8b7090f3040c383483b90762dc42a78355094a23945cd483b80322dc42c68ff910760dcc5aa4877951a008e25280228fd71fac8c5483b8e2e0d5440ccdff0739202e5868cab17111fbe1d9904a8e972e5c00c88190e9620ec4058a8d161a28ec05384a5019e2072393c7270fdd202e40c8381022623dc825935f0222587c058913f15ae2a34081880b095a2c345c88b3116fe1a3c0e485ab2aea3a3a405c80b01ce2e6a41dc74b0032206441d8877151a2c345dc8a3a90ef20ec40c811311ee202cb0f854f0b2a1fdc41f811110ee214c5c44877960a4d3c570474b8032206425288770e9621e4387954b101521e62a788f90fee1d5451d93af16191d2e825810f0e9521de33184b51dda21c65c48655161920661c0836505364c1ca5c89610e1e1c6c40c8a8c90a7153c6758594905308846c247ed8fda02ac0548a048fdb2c040538a2c8f3316149c58669019e15fc61447978942033c3cb401980322772356c37506aa57141ce42a98152207200cc01b00320aa435687990fda0c7c5868a8d10c60a541ba943f019e2dfc3b2874510a51fb618f838d0e1e4b0c35f88288f330aa400d801910e221dc3cc82950fe221e4aa24799961e1fb43d38fe30f3121de5868355052a221c3d38fe318f6202443b4887873a31ec404487180321ab4154801b10e22c3444388910f521d54a038a3a91230a54a9b8b9a910f161c0c582ef0f662334068823f16622e6c6818b9090e32c3414a88709053161c3d9916f01ee05a2356c2a900360064356831f17122c3463d856b16aa1f4c18487b121a91ab615486ad00351fb6a9b829510511e663cc8a548d5b2e244108b0c8553006c00c86ad05520c7c00c801b0d5a0aa43f68887103622361aa885b8fe2216c1ce488783163f6451d881b0aba514ca14837705ae2cca42dc85b0f4d1fb600d881b00321ab400d82a90fda21fe1bb837316ad1fb600c86ad00360aa47ec8355073a1ea441f87550f4e212c4b38b9b16aa28ec2be93510df619b42ae89272a163fec9fe86a50cd6176c348c69110561fb243dc6e3217d216e7f187f110ed0aa62c2838f05521c3c961938b10c6186c35a867116fe08440ca851710b51ac6a1f89e881f30e3c370822b01760db40c480f904ca16dca27804303c5)) (q (ReplayFast.packedGroup 6 0x1fe43a287f70f9a1fd43ea8fe30a9a25fc589844b287e033cad486c101560c8c0d280ed0c12119c04a8133026201ec337881f001125de1c390fa92eb02ac4fe49718e22287a4b7c3531fa225bc643875302ea325a4aecfe30eaa42b44ae496b8bca00923dfc7290f7d25a66ae81771d8d1496055854d0a49259e6558a5a92c71fdc41f909b14b1257e84d89ae92bb285494d8aea92b7278c28a8b948d2f1c3c34b4931861e326224fc49f126117be1ac85ee91cb0b2c472467986fe19e2308c3890c210016105800492970dec4a543af83ae0eba174c2e920dd07661ba81d892b3007c00c495780ba486a47ec37b11f925561a98dac92a30dd466e494f86c23042272c37309c9252e09c8d0e9293085c8594947883a3012177c18905dd251638a8b8c91570c2445547278e222db21e4d4310fed0f1e1e483c70e4d1496429909b0caa149497148ab86a65462229c54f115508d622982349287038c6a849418b125294365934a8ccf199c496401f8e4a007a497c92f1afd24ee01d83e8926f543c03a85c0926b4264906825e926315c4994492f855e437a496c6e1179924ae2f3957e925314ac8b449258a5a14ac27e4923a8f65912490ce331ef203746cb491f8216073a48ec0370116246602f8063265524564c789138a2a28d2488c7111729243e371865913a5129e63e844483ff3a1c2538d9703fe3d4a253c215094d20a63888adc857f0afc414890f03fa35e426a8d82921f35c426a8d68905308541048f1509aa3c3215fc2bf105207fc6a348299eb213547a74661a806198410594c28cc33a240fe8e9e841b19844148da1041a3d6a485d29109f5242628a8ad2891314ac29b8488920f16cc91649038a82199a478c6db11d316dc46bc5bf0c7123561158c19011a00e4a5d48b79d82355c1048e9c91333b040bb8d56906b0634846482b8cf6303a1ebc3d7088917ce13185f304b91dbe26288b68d5707cc0b0919a8ccf14fcae4834a8c5b08b444c45ef8542577a121c429083a36920ebc71703ad007e121801f03ae007c2eec70f272d090e38b801e83af1c445bb4079898a489a00fc01f0486075a00fc0790a9e007c47c87f70eaa17722e8c58f0ba1177650e918116d5075e0eb858f003e2404a2241d783ae199c2c7872111aa17ba0ebcbbf0cce118c60386bd072a148c3338c0708c60e5434c81db0d7a1b841c7904f0de608ac1b484e30b1e129425b8e8703ae196ca7293f504be02cc1388025009200047778e9d0cee183c35588350efa18b476041d78d7a0ad411b8e4500023bbc768867703ae1dbc4158da88487199c12185dc912710fc01d84468373455c86640db8c4218542234021898a13ec0369160803f01e400f81b90bba153c2f7889306a6036c5418cbd0eaa2a4c3fb80209127153c44945ef8b1e199c2ee84c50b12238435e84fb094a12d40368c5305ae046483645dd8cce1a6c26283690b1e0464aab81210bde015408685dd0e42162447084fb00da2ed4012906d031e00a424042438b16062c34d84c52aae1594b22812100aa137446b8242803f199c0dc858f11aa1c842f7801e91ab0e343709215209e048417245ef8cce1a6c2c795570ba31294add444d852e29320ecc37706e629c20dcc60d00f206e451a854b112506e63338369045606e42a788f90fee20fc45481d90172099432495e6837301e4515889300f228ac47c87f50faa15c425286670b1e12d42f78463242a301c13f83951d3a174434c81b9089a3bba360c5710896127c24b46678d82199c3e1c55111f21fdc3aa92ba8ccf01e43338a1c8d83199c59243b98d960ee4a524667894a01e433386c10c1a1f0a44fc99b2aad224e6c089ec8f87153c2b88d810b2a1ffc3d889e50e930c3443046c18c1a153c33388f90ffe1ec445e93b31429199e333860d8aa223e44b487f689330a5c552444d89c61bcc35e92152876000406486690cee126424d844d0c1a1d22333c07914150ee6280866907d6126a0a8c4ff09f605448e2424388a2090caa686c1077117be3908ef28843460c3b04415882a1084204889e88433b7c2108d54882b3b3c76984151aa517960c695468bbb1af439045c58602341a25cc99309631454543431f91aa02cc01242f1888217ac1f442e18dc208ac61f42c98d3e1b6a0aec441088e18dc1f4414780ca41b203cc31f00f2044c47086bd0b12131427d806d023e04741b6810b0bdd007e25a801e80f30c7c35e858f02ba051c0a88078828f0c7c35e815d0a020b2403480630016051c83488ef0b1e08dc25c8fd90002177471184a507c6094c7268e9d1aae3b44743860f0bca199a0a3c31f0d7a163ca4482c900f3051c0e78589021e05ec4528bb51fb2226403c84b504ee3662164c6bd0b1223bc27f84cd11e1057618f86bd0b1e05747ec82c9094a12c41708fd90b121abc7228ed105e201b48e294a520d90bc66ab8001046e13ec76e852d116e0bc42ee82b50f86004484a8e2303ae241a170c6bd00023f642c488ef09fe140472685dd099a22dc83492ad039e230c74e8ed100c60b846ab8173083e26f2164c31f1126162435e85c51fb203dc16490b5008a240c1f4906d0c6e0fdc02f84468593162435e85c501ee1b841b6818911d201b40b181cf0716240c1648129086a00346dd48e997de1102449cfd92145171627f8893116d057618f86bd0b12) (q (ReplayFast.packedGroup 6 0x2c068c1898e95e3030c19187991bbd25c64b8954895cf417c5738286812b165404a87f6858f16341c6818b1fd21ecc8b780d104d65084163492d86c652e2438c33f10e10ed6262818b0aca24b422783b495db09fca489458870b11441c24ae7850640dc81a861d06712b8611891f295af29049d48b128b6f16dc2d986cc92bf257c4ea47118e222d6a134c3630dc209a256ac71713952b167f1941d138102563aa8094958300440be4aa18e2e29da54cca350a26289a547d4fb0db509a64619593090209a429d8028863b05d48bb417182e20c72545c861137129fe572909b16551a1634282b294e31c4459b4a6d94d22dc2535cd7f21be510c1574095812a2752534c50716d5299e3548ab081b7036c366449f893e0b562b482d5033d26ee8be89ba94ab143c525c50713b1195e2ed865687bf12b49d343b587be0f741da4a3d91ba1b6a51ccb5b060e2b72116c22d23e527f6504917d13f91f861bb87170a9e114c28384ab06aa15bc1ce900100a21e9c42585db1e7a1bec35187e08fd718f43f54a2d86aa3462515c375184d287e2c486bd004208fa4e2c589180e1af418b89c494370514ad2480f890a42f41ee880e942f003c005816c9303260450b821703fa3db250bcf3f04163c4a4c0cfa71e4e08047ab4243942e090c4c04a17882e108c2128da6942736dc2088dae942301141f24a0180da05924edca5713b629824fccf1d227527a6005812293cf0cbc68546438c860a324f2c4c5194108ce119903a93b7072452549c5aaae054219bc337067e0aac678439b9a120e6a4d6c44b135926f61bb8ff08e1b0c343a3438b87161c324d9c105022a00920ded0c50d7e0c5c36c41bb837606f43ce47d38b061a323c2d17d1fc2068a194c70f25fd092e22585590caa0a54055856b25321f4c194878504951f262c387b30f9223324d6c57727250b3663d82cc8dfb161c982449586f615f424a95590dfa0fac00c86a109f5267e14b899e932b26b41838994935b265c18689b293431c4c14b86ac933f0c1c1cb48d3866208c4a2b43f991a60fe24cdc2a11219262e3548cfe931350744ee49879d62107475549819f72107c6db48d398e61ee240cc0a9130d1ee630e9069050d18ee2248617088111964f089d508ca1ee433189af0caa02ac31d89931032158c1b3945511a520660618de30f3302ac05489888c77117ca9c4465930220644f089cb0e1e1e644c98c7b059a263c4ea92130eb21f3c3ae863b13ba031c63d82cd131e275405481810ab244c422585771e42119425d84bd078627642af831709c11e6663d89c106e61e644ea481993c226044e5881913a911861b68460859b1c6406388ff0ac60b32170c18906da0b8240cc81918f6270240cc98b13260dcc41089af0ee620644c7498b86e61e6638c87988b871af42e149819302278a4c2c1cf1fad26064c0898b13aa272c4f08821135e26143b98992930b272c4c286ac9317278c4c089d51396263c1bb9499130b0a5c4d24983825e1f5a4c0c9e312ff1c4c4e548198a42336a166c58d07221b8416642698d7e09a440c497dac0a27ac0b24979814e2b9a4b8c2310049258e3888a4092bb04e409b8a66928b1a6c36f4901879a1992430c009103f143c00c431b863632f240cc71b24691fe611889768e2b0a5458946c1976a5082353c369045630dc78b469186262182003cbd1000e2392337c313154918ce35083552afa1bb2306c83502511776004801885bf1a9c34840098bba00244ea423986ee18241aa940f05be08e49fe46098f4e18ccaa240c585ae0d2406245dd80121b0430485dd00121832304c0090e2a002433787f90c120ddc1b98b4c8c13002433787f90bba047c30483551bfe0e6a3fcc49f0b1e1c8400f86630bba05643378eff2b1a2722306c7150d7a301c2c484c50ace0c5c30647158a2a2e12304c30f0c110566362838703120dac153926f0d5643cc0ac834102360094168823111c91b261ba88228c1b13ec270811d0d91177600487f90c1a17743878715272e28c22eec7f90012183400f8a01052a177439a89e72766283c1b988188c1b00243fc860d0e1e1c549cb8b8c8c1b18343fcc49f0b1e007c0618009142e2bb405389012b351b063879397128a19be004849f16c518261848b168bbb0d441a98a008a4b0d44411449f8012275424f80090b1e129425a80eb159a01f46ab449f8a4a1c4424f4525838a00245c6449f80122a0c1f7c573094a039a191c9ad274e262a004c4a50b1e002419183ef075f1c3c31d83ae87df07142c784b5003e0c8c331807b0caa3bb2191c3231956007c4d74323894a0c8a13cc67904f20fba191c525003e00242c784b501d6355c03e8a9a80130c8c00489928647127c2ee8322893f0c8c004889a812b02544d743238956002400f85750a9a16543fb883f12bd025694d898e801300243879397012a228c004409580121c3c9cb809482672c4c38a8af482631c5c4b840958956002400f807b012a04c49f98828826315d43a0895d0e85025600f800900f612ac38786c510524fcc3a1883f0db21a249ae407b8e222c4a004c01f0b1e002425584b50cc63bb401fc65514b10026004854d0aea12ac2ca87f50faa301c33480cf093d002625580091526007c2a6857312c61652004c4a5007e007c2a685750012165201fc5750a9a00fa004c4ab0aea) (ReplayFast.packedGroup 6 0x71408f854f0ebe256a178c19d000e047c25c419d833a0b1e3878239054b075c13cd39715aa143c3fe423986c64da20cec007054a06742a78993135e263c4e5835f06ea18247f18fcf025e08e44f188c31382262435e8001129e0b74643423986ea182411c82f113810676152819d04f20b1c2878a3a858f25bc2878b7084f3001c163819d854a09e42ba82fd140e28741af819d0d8a49bc09789fb0626254217ec96f0a2a2dac34d95570a322d7213cc00704f10bc61c38482854b001ca9482a50a9e278c3af8992854b0a9440f42c78a1e2a32152d529054a14545ca869b0557555c28c8b82854b001c13c82ab077a0a9457591830ec2372a155c519122a164451342a5800e09e41de82a50d36555c8c187611b9614645a142a58a2a153c5a78dcb0ec21d549d042798a2a2a1c34d95570a3229f2110c3750aea208c1a8850f112106762ba896f06ea28542928a0682674144a5686230a0104c67e68674818343ac1f8409584de07cc3e54007812a001c060838d0c5e075c370904f003e04c4090848a8183025431780c1000d04c61c6818b04560da4a27862f0e1e075c370858d018e234466b904f0cb6076c0ca84cf0bf611f41324095800e1c3c0989597000e025444d811f00f6258c41493af014e129499c4131812a001c387838d075a075c09082a5242903f61538977011e0b4204ac0070e1e088404a80d305fa001c3878095019203f40989597033904c644d8133094a04c44758515052a1c9a0cec58f000e1c3c069838d03ae031c338867319ae067413f8211032a24bc63f40fd800e1c3c04a838d06c60ea413b80c701f9088678c80c0812b001c04a80070e1e3c6207ec0071222145444d40c190c22b5204ad21503ad001e2c780c1000e0884430809519ea03f4069826f096a465c08f8279116e377c40c899c81fb030408f8007044200240c582d7071a163c0d684b51e3a29d491480bf29a502560c582d70d3603f404a42798242443a07ec0d301a203f408e8c4481fb0da4115960327ba03f204ac18b05ae0252110c0070182048411082a50d360e342c792151fd2220429a95550ba1088600380c103160b5c09080fd854a02561158908800f001c004886119ea00642b78095023e0302003c0c1023e09e414e80c1021a048417292150182163c09080fd0d360d8c08682e5000e0e34a8f87070a6e48a40b480bd00d65744aa0833f044109e649680c10d360e342c7812104f20a9c08695650e0e0b9424580250e4208c414190710db109e6060812104f20cc448482a5821a0b9213cc0c10b1e048407e869b071a043438382e5091621c4155872108ee09e4a3c40fd871a062c2c58591021a01541728385213d001e1b1838d03160a9cab2800705a1030607e886119ea00242b880c1051e062c152836905ae18bc4ac854f0b2a1fd43ff884b0f620bc437082c685e326ec1aa845313860e72152c0fd0b1e12d44308cf5064615c4060828f03160a9433c836b0a9e272c2ca87ff06aa114c3d8839d06e60bc479289c085e32184178467990c22bc2152c58f096a218467a80090ae2062c2a780190b2a1fd442580950fa2315433c89a9054a18ae8be89c0812b21842a78094864703f4430857119ea0304135823104560cc407e8861053a153c2ca87f71602547c295945685e326c4152c86110a6275a060c0fd018200244308b050031030607e886119ea00242c780c101a2034c25a8571054a54bc61c82f1188a443c35389a506461e646fd8d29043637e2178d61d27610a9601b80fd0b1e030425a80d3001201149d8420fa0e646ba060c38d018200dcabb8088818303f4004838d0b1e083c25a80c10506417c17882a488870fa422042a58b1e12d44308cf508864aa431589a4818308ac11880c10549083e07e858f096a00f415241718a5a4d0207ec0fd0f4a1eca07ec0fd1e32083c0b8882d9fb20a720b8c20f051e03f47668c6f071a062c2a7893712b2401400f856f139a032406880d304de20b40168ea71cae3a4c16c81fd132e12940b849cd871a06b478e90cc926f03f41078f190539083e07e8c6f041e0e340c5822b06d24014827890901a2034c172802d2b9524261c695510359083e75d8ecd12120874107821b1df23a4c9678d60910f0a5454d47b394aa221a3adc50f13b10aae2db8477067e0aaca4e828889a71d6c36e4279a9f611da07ec58f01fa0a9cab282fd04f21c842c69215090209fc1c54279854e0e340c5836321e60d045e882d1219a023c13c81ac81fb03f4370916f0b1a1ecc41692152a520e34576829d121229ac26994950ce2465c2e0893724ce23742318f1c905b0e340c5801f105903f62c789cd01fa220614d872081fb03ac07e86d3071a27342c78b0f003222040d68cf91025220678e9267163e01ac2e08880961f0a744548bf104de242402185c081fb273407e94e7161e00dc3834b0f853a29d402f8bf1055e09bc330890881fb0e344e680fd161e06b2110d03f051903f64e6829d16322c5c78e8221163e034c03680fc963f0bf486642218b1e12dc2528eeb1d82355c110960c81fb03f41e9844481fb0e341b18477067e0aac07e828d293a1b6a58cc58f0d322c5c78e81e12282220258bc29d17e22c3e137950f121324244d249cd8b1e440439049c386e6270a4d4c9a922fa26c24ddc9bb13992c16283850d139d)))) (q (q (ReplayFast.packedGroup 6 0x5bc430447188e219321f7c7130d590eb625593a529f90e8e24e8b7a847b1ac40a1823d0226281a0a1c143074615d425293a68747050c1d1823d0aea044c1d68a410e3612942a785950fee0e1441f83792c5228543448708875b0fbc0a1c23d0226050c23e43a18b563fb4012423d847a2c24123c2470a9608f41d183a111ee14921d0c23d0e4e56bc50342478cea08f61d68143048e0e8c1d088f7047a1a0c5ca8b8501ce043c82580b1095a2df408187310b560ecc00c817d299e053c5a743ad848e050c54343a18e6e091e123857507460eb4289854b11ee1a0c2838019020618243af8b8c848f0e8c1d6814307424d3c422878110861e34347835707022584526828f03920924541904b013e091a304c10f209602c439843ad87460eb40e28608875b4ea43d7854b07591ebe07e814314c656bc4f645138286144c3d783a311ee1ef23d7c3a30286144c28387af038a1ef653e8ccb115d1ebe511887f14f615d49d3470d92ea283a366c0cf10a9019e033835081cf15d40734693861a2a6a1dcc30d0602291a1d1cc8f0fea1a4c366814307461f547f184a50ae229dc067954f034a04bc59e858907710e8e1d1811300321b345344693991e1a4c36687f51fc6562c5bb46cd991e1b340a187f51fc651fc52c46cd8e6a1a4a15ecfe30f4e22f20e6c2bd0d4a0732349c14307461a4c0898a868d2703f40a1854b14c64d3c68a88468cf32994544870d149d19d60a18a58829312ac0a443a3874619e450e83a38746216c0a193a914b10e8e33a83a28cf34ea457a46758e6a281a320c6bf05e117ee26289c487973f8c42587bd10d90a46186829086bf0c041af43a3828627b21d0c14301fa298a178c86b070e286c01241438286034c3e883a0858f0b1c18b943a828748540a142c7862e2fea0a1c1430f950526320859482870e8408984a50ade153c5bd8143145e32ac50341438742044c0a48143058e4ea457542c782960e840ccc1170cf105261d08143022e28540a5867882870e84178811707060b4c27180fd0cf205240a183cb05ca08c45708fe9013e14d429c81990d260b1c1d189710742045c33c814905a60e9436e87af0c6a07e470b43a387461b320ccc383074217ec2a882d30ade062c07e964507a2129433a8199297119d63f883a50ce91f46068824083330d349d281988f5f138c2c784b7094a4b5c7e184e91f8d1c1e73d84eb1f8119d61a588fb2b3917ee1d082d309c6045c33c8c15071a0e8408b867902860b947f4853507962b8433a82d309c61ebc38385fb0a9e1a2445c884e8f5f0e841788117071a19d416980fd02fa050c1e582e504622b847f485350e0e4e6c163890913f60e943d7470781fa59148968475094a567a163c38d0316050c1e582e50cfe0b1a178c3a1022e0bc433cc1070e0d0bc61d08117071a0b4c0a4814307960b9411882f08ceb03f4505462b869e18aa1d0c6790742231c3ef8675174600642b787d1094a1fe44298b088ff32bfc5a38b5f052a241233ac3a1118e18221d0c4a50cea19e43ef8bf7003203f42a787f90ffa0d6c3d983a10fea1fdc425883f22fa1bbc5a3865515d11ff656f8cab16511fe65858cab170d1ece08787b28fbf043c43c8143106e0f2a3e5cbf700311ece0a588788f331c6caa54737a75228d2393c0fd15c919e633c867527522c22390d3a9161519e651a867597ee1822339d17d1fb622f2315c3011379182628380188bf727f450245dd8672191a2e8c84b22fa1c022c8c7f5109618aa07ec007023203f2241c507150d12062838b0881fb001c08880fc877b55bc24040fd81fa153c24185911406141c2898a0513fe0ef43af8a088b2315d42528b7a8a4b1d7c5894483a752120c29283bd1531149600c85238a0e28d2241c0fd2752153c1d6c75f148103f61d680fd08fb4ea44f6446383b20e721f8c6c5117d0ef623186bd180e148c1ca43ad81fa29621c2c4a50e6d0d7e09f895086a341440fc8619088d0c8e1539507064626ca1a0c0652abd0c8e0c787f885fb485406880d313650bc614e954881fb001c07e82a72a0e4eb406889b281fb001c07e8105022a05ec38340fd800e0e3407e817d020a04540a482e5053a25c2163cfe904624462152c6db0b6e0fa213dcb6522fa2ce207ec38d000e3f7c3ef8827000e044407e426d815225e2134ccf7171903f600393090a9e2b5c07e80070232330a07ec0190d520dec2529646800f0b1c07e858f0c5e001c16b80c50a7631b4390848104e20e2a003c0fd12b215bc0ce800704d233d42a789930b2a2b143fa426981fa18bc0ce80071fb2264c4e5885b131d08862878958833b143c4ac80fd81fa21840ce8ad50bba27544d78ba50a0e0d444c7419d81fa198c4308009000e163c0ce819113aa264c4d789dd0aea195467a8853113609a40b38a15096a04fc73c419d81fa2184a94889b13aa263c5d289ae81fb03f438782a501fa0674387836b26d108360e2881e81fb03f417e82f10a9e36044e54109889e237207ec19d0b1e001c17e8109023e0bc408d836b031206441918221142a0e1c15390f3068203f4118802503e64d5424090b7025e4b4439086a104da0654106914d15b908862c7822104f50c8e0ce82fd023e0bc40c88159142a372c7f185150f4e172c5b542fd833a0c8c17e80190a0e0d4608f89d88647207c17ec19d05e2) (q (ReplayFast.packedGroup 6 0x6f44ac856f03ae074c0ab41d780f62854537885b1679074e3ff87b10fea3f8ca0e8a77118229320abc07b094a32fa05bc3690645008e05b80230a9e01ec0ab823d137223e43ff87b101f1055e011895902ae143c4dc4157804625642b7854f00f6055c50580b7094a16543ff87b103a62c742728aa483a7008c03d8157141602dc42d8ba314c5055e4ac856f0046153c05b807b094a16546c087ff14c61ec427889b901f31a4455240ef83121b8484f8451143d02de01181bd1649008e03d80b708fa05bc01182b5037a03e418780ef072245bc90a81570aa2143c199892728a600644ac8757064214540e993b306de09f43c695e9075e240c34482e082af008c0de80b702de03bc90a916f0722062c23e82b50dc2075c00c895903a64ecc0ab836f04fa240c1a5867f12260b862b28ca083af143c05b40ef81f202dc03d80ef0aa225bc287945312b2290a077c0f90046246c4f640b780f61ac407780b701f2071403d8ba3142a1dc464740f981f2071603d86b081f306f40118a1c81df008c4c740b7816e01ec2a780f912b2360407740f9816e15bc2a7807b123612942ca87f70eaa4aec01189ec816f06f405b807b12b208f44e540b7837a29dc0de8023016e0d6c2a7807b14d214a464783850fee0de441f932d00f6008c0de858f047a045c07c86412306283207cc22d012e575a05bc56f0a9e01ec50e83ad16c5008e07c80230b1a0fc40c486e1016e11f4187851503ae143c0e241d780f60ebc1cf40b7804616340c486e103ae02dc00c8481001102de0eb8023090603e41f8820d0a9e0d3c03d858f0ade26bc41089d5058e1294426859506e61fdc380883f0d7e182426386ef072a19241ee80b683af008c241807b13b212449a741c58032427c22881d681f312c408e89590ade008c241858d07e20d3c03d858f0a9e15d405d84a50b2a1fdc41f86ef0c92574422882e1038a03e22bac9590a1e153c2b7807b226216543ff87b10e922692258c023090625642838fd908fa2762011c4b107e201ec33a802301de0c3c521839f9bfe0e7a011c07b047a0fc42ba85ad041a008a2d6c34f061e22244a885ad003119d625883f11fb211f448d8113132512c633a801f07e2246c25880ee8ceb00642b783f100f612942a785950fea3f8c283947f150d122e41f88c48903427c40388e0816f0b1c24080b70216122a241c07b09e208f21f8c1890dc20fc424185890d7a002484f80211009120e0de8019090614a628789ca8907044c1f8c1bd07e2007c03d823d16d614544e543f1837a29b21dac07b1fb208f21d7c2951611083614a89ae801301ec004801f0479075e0c585890dc2427c1da8df30d1214a20e2c2ad120106f63cc820d20b603bc03d823d038a006438d8507191e27640de83ae81df01ec11e899280f701ec0eb871701de001c03d870f272e09e608c8a6c81df01ec07786ac80f709e4387848300f63c64451407b84f218bc13c8483000e1c3c03d838102324d7c4888963212e1d4c7f1868300320fc433a468384f2120c00381190a0e2442241d52904f10ebe3fa87f71fc61d54a0e8a15275e2baa13cc27901de29c43cc8a6284f303bc538905b04f203bc53881c500321c3c47b8a0b275e1d4c7f1941d0a0e2cb40de8b1c84f32b94077c27903ae0ebc13c80ef113611f415a882900fa1a0c4518fd901d60774241807a8d0709e43878683260e01ea341c0ef056a09e444d823703ba20a40e4831100fa359c8cb805d1c5d0ebe07782791136258c19987590e8a1c3c983807b014e0ebc41440ef8e1e57b413c82b50e1e024c1c09307075601ec414832f039203bca8987110606077474040ef84f203bc4b14675aa9e1c42077c2790e1e4c1c03d88a3275e1d4c7f1958b275e1d643a280a7094a033c077829315b9194eaa7947f167d164e0558c22893715bc2b989de890707246a543af8b26194a167d089145e029c5814279859e0ebc3878278875f1c3c24180c7075e0b3c4ac87170a0e0c5c5b544838e2e0b3c1d7801f09061a1433a4483859e1c3c55083af12b215bc2838b6b037a334c1bc813f22ed0ebe167858f09060ebc38780c719ae1ad41ca87171e5229b2241c2cf15421a0c38784830936334c9cb80190d8e1a160898a6c89370b3c38790b9003206f4283868489070b3c55086830e1e19d49d787531fc6120c669941d272e0062241c70f2172120c00c44819be65742167c79911ee0b3a0d2c0cf01de4b4c0d242cfa0b60b3a0c3cfd5030d0efe3b0946d135d0b3e0e280190e1e120c24089ed14b2141ca0380a7150e1d6428687cf062e29f42b583bf1d462a0c79486b50a6a14dc1e882cf19de5912240c7270902126c2914727862e0efc350873709361c9c50a473795d62cec54d43178ce20c5c3a586d88e4f0efc3508b3b13f5126ea0387531fc6507425280cf11d60a4c5584483837a120424190c50cd2148c2b794070ea612940678fe30faa126c0d2470d80be0592255c4ab150509b6136870c893713ac24d46bb869e0c342eec297072d0b3e35d85dd059d1c2616c8ab08d5b1c5c59246858e2e2daa341c71715e919d638b8a1c835b420496b80690359193600389b88c1316341c5454b966e0c3456e45259056235c34f449f86ce127a16ac36705a9144e2a78464828708dc0a1419d82de0672080c1010d0908b6059822c88fb) (ReplayFast.packedGroup 6 0x12742cb854709761a0417c812f076a0e6c541824b14b10e6e1bb839b11161a4a1dac3a303561d841d8c83f115a4d3c84d8aee875b0e1c04e82830512191449c439f812a158c19388d30cc60c942bc870f070e4c5c14e8b490cd20e7c1bb86fb109e20fc9a78def075e3aca1cfc39f06b60e8c610855516d50e8e5398cab14a50e7e6f7934f107a212c9b88a76864f087c7eb810f015e005c1d0432582260254662856309c60624192832725b2043c081832f06620cd4a838025073e11448f983a3053a502c0be8d9901ff165c34b80ff0d0223c426743a3895e0a745bb854b2b790a46527829114b50e7e04a8327064a33141c8c66303ba0a744458b12864f02541928327053a0e140a7944106dd0e1608183b286df0e1c0f988392a0d0cce087810307410c9e04a8325262e27ac884832709660a74a068e22864f025498b832513d64424b02856311a61c3c1c38cc509c606240ee829d16920a0c5739037206a2ec4267869f277a15b42cb835b03aa0924711893b1d1a10fc369800109da13a44a882b91dc90c961c38cc509c60db410f8fd71fb2043c057801703e6053c43583a102fa1b4c98884b311aa094c3cd866115910c8629383b085c329e427887df04932bdc6558b6483ab259c5424095800e2cd4003809503aa0e0408988f726be1c3c1248701060637a45c94249800e0d6c5578ad115b61a3c2aa81d2812b07541b384e30e4a171c96a81dd049206740e482e12096043c05882f102061b4c04a83a11ada12dc55542e1800e0724ab682ab8cc63a2a124c0070e4a2c4211ec56b0f060922106c007064d07560038895047a006c00381d50fbe083454841d5800e0754278827d19562e2a0eac0071522001c1ad81d484fb001c588423d8f6608f400d4279800e295c6558a80848f523c41e423d800e2a44003837510161aec56c4221907a3f8ca0e420d800e0d3c193870f03ab15ec1af8b5883a7371c37641c5800e2cd2050c007014106f61969454833b001c56c41438e262a4a07ec7a9107e4d3c543407b800e2a42028c80b194500b63a38a888047001c5c9401f800e2e7200dc00716e9002611583690d4e00b412e4007801201ec07e8007064208dc15a8023003e1f84147801b0792323a00dc009000e0c8400d81190a45007e03d800901fa001c00f862f04f1008e0048007023206f2004c00900f607140e981430ae606740288a8b15ca0f7c0118b2680a3050c0ce863f03a60714268800912b2088402889b683a7071400483210ade050c0ce863f1656008c2868b26838b002459680090a2a141c19089b8833b002400d8a0a8287091c004c00900f61f0a028c50d0a1e15cc3ad89d1004715440a14009804600242b9805106b6071400c801b033a14540e981d50a32289a0eac54f00f6555c344888283a7006c51a41c58036143c4c7402380120144011807b0bee11f44ea402388fa0672004c0510036008c03d8009038a56bc0e98959003209f444f93a915f90716004801b004601ec4e389910a1e14642a7835b003228a437c955680a30714028414380f60e8c3bb405180f608f402887250a9e006c0a184a503aa075e14b89fa8013006c23e800883a7008c28789e28333052c0cc419d8036263a0a1c01b143901460eb801b80a211f40a180e70036143c00c858b02160c9408e86648037006c028819d0a2a2cb20a1c54f003601440ce807b048e1d7c028819d14c6006e03d802300a2006c1c9830f0b1e52da073c0d12ad1006e0a1801b0ae6014423e816f00f6153c1ad850f0a32006417080e7097212942ca87f7107e1bb4344955714f9039e2a780e7003505261888e8082870d6c00d805100f614542a7857308fa143c28c801916d612942ca87f7107e1bb434a8b5c80370d6c03d80510a2a153c011847d02de050c00d8149094a15c42ca87f7107e1bb434482aa8287143c02840e780f61d7a028c14300a2039c32689c1060228b2073c4a50286153c0e985731396014403d80e70b2a264c2c882e1003101460e98143000e01ec1b7839106ee19341c2820d06661ea441f854f08a63774028934f093a12b4344864913b250644e84391894a050c0e989cb06de01ec073899305c20e44525801887230d9c42c43859fb20dbe0e985730286001c03d8513226216543ff87b1070a0dbc4dc43858286144c03d81d30ae644c42ca87f7107e257c11581430a2601ec0e98573226216543fa838713960a6c83e885d13250cceaa2833307390dbe1bb86bb1349074e0e9814386de0e141da839f07220c8403d823d09e2050c08887e1052e29121cfc39100f608f427884ab0a9e11340ea4391876a01ec11e84f1075a12ac1c8839e875b044c453439f864215bc03d823d09e2008c2ca87f510961c94b10439180f608f4278839114ed0e16011836f00f608f42788a9286df0ed42a7807b0ebe01ec6c08183064201ec11e8023070a129406788f906f21ccc3fa836f08962d945a683918536171a1b7c7d50ade1e7c27787dc86670d3c4d34323860237a2190c07b12b208f217ed34f13b10b86984849e84fb008c03d8721146d05260118b94801309f403d8023001226444eb849b029109f601185510a9a28c2123c023166d075e0118a4083a7008c4f141bd804601ec5ca895b048e141c4ac415786da073c81040238046001c17e86e1004601ec07e8007016e))) (q (ReplayFast.packedGroup 6 0x2bcc5b08157029e08f20dec051003205340de93aa81fb014400c8bf700a200640f2856303e6044c2c185af11e603fc2cf83550e1e331410f8a4314c603f4231421f83ca331402880190b0607cc2d788f303b203fc2b1859f0e1e064410f948315ca22f450a421f83ca331402880190b0607cc2d788f303b2158c2cf870f18b507ce07f8051003207942c185630b3e1c3c662811303e629644108a8283e70d541ba873529060e741d78b1311662b920f2c0ff00a2006404e88c7041a1c3c0f985fb03ca001c0288019118e2a420f9c11304f207961ba8007048e51fc7f187a70b722b8c9a78b0683a715fc32840e59b0e3de40728df682af001c5798abb1645054600389da829f001cab0410f924203840748d3281ff1c9404ac05100323f6408780ff012900167548e951c8e3ac44c380051d6d025600380510032025435e8552812b001c2a980510032053c278822b021e0db42c4838f180e240c0a884ff2912229404a862c829f043c1b686c502a60bc447780af033d03fe2b19149043e005400b8731096502760038552812b08ac1b68051003206241c78c0721d64424841867104ee09fc0ab85f3187619742b4866680a3044401640418e2645f2016c09526fa00b404a80411fb21f7c6628b2514c62b940288b36808300b404e80ff012a33140a78b370e2601040e0c10f04f5053e0a78713166d053e59b83cb107a29fa07fc0950ee600b45318fd7015e043c10f8cc5166e1c4ca678b1d070e07cc1788a250d420a3c79e409d805a2c92020ca511956297a016c09526fa0254662856300820274917802d1fb2237c08980ff16d614245ae40ff81fe1c4c0f240ff83820882016c14f013a02542b1922f00823314089802d0e2600b407f83010e0100b601681c184ae050c3808297038100b60ec870103aa00b20a7c09d012a158c5e9856d245e0104662819102262ddc0a78257142a2dac5b18a7705421aa41bd8303097a060c09f82e70f26334204ec113012a02747ec87df0e1e0104662822103ca074c04a4221844207643808715005b0c040e0802c84432cfc5b682e104424d3a0eac29715b903fe0a78701131637a4543409d812a1c3c020809d01fe1ed408981d5029e0796380898b148618aa0eac09501fe1ed404e870f008233145bb81dd053a0d3c12f829081ff02542b1809d11a61c3c0208cc50322044c07f829d03aa0ddc0f28087010a09ec1258669054a0a1c0de8284854b07e44a985bf0b66188c16441e5832205f40878103034a0ddc271824b02da19a41a041d5812a3314020870f013a044c07f81e5010e075413dc5870efd07561a781d504bf15ec1af870083cb138c04a8041013a33140be810f020607944f5839083cb05b40d2c2e5119903fe07f8af5195609ea04ec0950e1e010466281910ee6087c089809d00c201740f281d9034a092c3348287051e097a125c5790df6213c41f934f142a262c54341a5832206920f2c0950226074e3878041198a2ddc0a7c8c50ba220f204ec09502260274722821f0ee61c3c0208cc502fa01b40a781d3051e097c0ec867903820c645a241d383b204bc0c883410cd207920a7c095043e05f4036806b022602747228fd70e1e0104662819116ee053c129835b04961b541528559142a2dac34781d2854b2d7c15f8ab6849710546b68ab4829f025410f806504560104aa8834106e219a40a741e5834a15e437d88510f22568c38041a5942a0c8c5ca414f812a044c3878cc516ee15e437d80ff8916213a04ec095021e044c10f8041198a138c042817d00da053c0f286370886138c04a8cc50082044c087821f010a05f4036814f03ca0db403588e7013a0a3c032812f0ac63f5c04f801704561dcc3878189093a165c07f8371253a092c0d2825f8c561c020d2c6790af60692125c21f02fa01ac0898b6b057e2af20f2c2a50889053e36a84a681ff0a3490f9037254e40d4159867d21e628f204ec22b04be42c41a040418226025407f8bd30a6e158c0208fd9021e237c14e8325281605f400888090fe1010604a80ff17a614dc2d18387262e33142b19321064e234c0ee829d00824b640878103065e0e8404e80c9029e0d340f2825704930c34a5741e5853a077433183911d760e6c521414f853a053c12b8b630b262bd20a7c249029e1a8417c812f0769053e1d1824880830e1c4f5910916920a0c81b903510561a7c02086d905e605f207fc113012a4c5c2b184e30312092c7ec810f03ca0a7419290eb281605f40a7801121064d1c387805501fd0c96662836f075a0e1419892d883cb0254125810f1fb20c942bc870f070e158c2d784af066614dc0f280b125b24d24197939d053a0e7c6cc817b05f21a849a8884f107e4d3c1d78f3c873f0a745b58abd15ea1a3c0e482931e3d092e04a9317198a158c12584b3073e234c14e83ad26764474a058d98875b0e1c1b78283051240dc81a92f30d3e1b6c179817d021e02321cfc24b064a15e404a870f070e0db4115821f03e6053c435817d0d42235402e828f051a19a437b884f10ae20fc3d888c5069e54ea125c3250af202543878387262e33142b184e303120c9c33188d3073e4b640878103065e0d3419a83a12a0e077414e83ad0192420c1258d9902f60be435083a326a2213c41f934f1bde0ebc47a86ea87470e8c8e083b1109d092e331870f070e) (q (ReplayFast.packedGroup 6 0x1aac3f741498e36007a075c29b06de08341d281a1014203ac1d68151029103ae0b7836f041a01f407581ec85ab1b4ca0b41ed82de0e945d68bab0b820ba4137908b240e2fc439d41a180fa06840f68bab05d107b6106816f00fa06841ff82d50122114c369843503d9114e0b7866100c2465a16ac0a1034201f400c813702de0b54228c87522750b560b782d51a790ffe0b7818905d2465c030806300be198436985010737204c00c42e982de2eb42e08d51211605d41748d3c820304041a5436f853602840ee43419aa20b56a739516836f01443e9801882d316cc5e14131a0ee04c20adca9f157256bc4fa4155962619545c6403f807e2a0a06fc137027229ba014c5830031004e0098bf1005200dc06881b68053004c16a845f00520f2433184b5068100a600983830b1606c416a845f11960a6c25a8d9880271c94014801900a20e0c22f83670322217407583ab0e1e004c00f8a150746067477d86a9061601f40638d9f222a16dc367829f08ed004e014801900a248548b7806501a209ac78e801302d100a60149207070606c42959049012e00f41b382e5002609ac98c4029803201440ad919702b600a4a8f852b209205540e787ef0cc605540ad87ef08be00a4a8f852b2092073c1e4815b005205543f7845f1ab612d471380df1dd900a61b38383074e00440cf853102b6117400c805108be06241b79197033a0e6c88f804304d600a42e0439b833e14c40ad815502361b021b7c45f02aa056c3f7836f0cc60f241a0c3411dd90dbe0ad81550fde117c25a401387060dbca8f801303610dbe1c183670a7220d21a0c4a107410cce21e84b2838b10ec01d83e682af13ac76f40c7838a0dbc53183330dfa2c941a08b1d038a0ccc2af81571662031c4dc836f14c6161c97a935b0e1e2cdc8be8fdb0b950d060e2833302ae2cc406389b906de298c2c38341228a14445934341838a31ec59b833306de298c2c39305164a0ddc1a08a0b25ea1c3c06389b9165619bc66d434186de298c1c481c52326034419985871c6208fa199cb2d018e26e40ab850b1661055e0e2815707fe134406381270736055e0e2836f14c6055c50583330f922cb2199c1c506de298c0ab8a0b08be2c9406389b927662c7438785cb0f5220fc3b980c7137207141b78a6314fe1cfc28b8b2682af1c3c1b78a63038a4ecc58e8341018e26e48a788aa818f0dbc5318451038a0dbc53181c11416031c3879317163a1c6459b95ab22f9031e1998b2d06de298c0ab8b2526122cc425e81c527920e0c0e08a0b030215542c3859f0b46158424e8b2b0152114c0638b370af24dec1b289c9127d114e06486690aee112c95f95a882af0dbc531815708a32fdc5984157838a0dbc53181c1141606041998b2d0aaa48bc2b08b2b2426055c3a9433386de0ccc53144438af60fc609b917686df0fc41c2836e85bf18f433b85db05bd0ffe9b08b2c87e307141f88b310b0603e45058385164a0ffc3b087552426139c59543f1870a2c94a3f83f1166e0e1459280f914161d8441f855d0e2618cc22a43f1870a2c9407c8a0b038a16141ff87610eaa484c59590f701f2282c3b0875524262cac3b1872d0eca1cbc0e28585095e2c9c06783f10cd21c1444786a123922c721ffc38528fe2c921f8c7650e5e1b321efc713034d001e0038464879b001c49e43cb800e364a1e4c0072ad90ed600390568763001c28f43af800e146a1d6c00714c10e8e00389e08743001c5c5439f800e2d621c8c00717010e160038b35070a2cdc8158669194e1c741c8800701f2282c2ae93a10eb21f3c3a987d51fc62cd42c280cf2a9e15ac58e8b2b0d96158459885a110aa12bc5934391a60e2b921c2c37d01f2282c1afc421287d03e6003835f166a158c97f8391166e2cc407c83850e262c921c2c007070a26e4598813706be2cd42b181a106ce4b540b385a30a22033c5938e0f095e4c1ca2a40f986be0e4459b94cf163a03e49b28b2481f30e4459b838513720df407c8cde86bf1c3c1af8b2528fe03e61c289b91fc61e9c07c439b800e323459a4391800e2cd49ba8b25070a26e463d8b1d06120d541c88b31093228aa1c8c0070e7a2cd21c2c38500a22cc21c2c007166a160c34682a4834f0df42c09183109e1d848e081a70d42260a1b7c007166a2c9438c8b3713422a921afc0070e3e2cd21a0c71f16490cce0038b35022e09ea192c325064e080473684eb1f2d0c9e7a884eb1cc10c9691b8f2286470174a2d431981a20f32179c71316d50b9e068861085c32d74164c71317050ace42f8d608563183c15842a5822203f2148c5830b5d09e619c828884bf161c8c993b90919092e37186e5042102ae12589ef015627da125c0a701522a5a123c637047b1c641128227871e4b0a112c81b27190886754821f928637620f9c06307fd07960038d511c9205f40b98464839b38742498ebe8357001c51f4157935a2cb20a7d4d110d904f63898a4082274614219962481fb03fc07e8af5027603f40898a76827701443e54113829e014400c811302ae160c2d788f30ad2167c3878cc501fa060c592835716ee0df438082a1019e2dac499868f269e20f44218fe310961e743c681ab23824dc41128227027a04ec16e86070399055e07e801a829f014400c814f0b06158c2cf870f01fe03f45b18cab15e9053e00380fd01fe) (ReplayFast.packedGroup 6 0x2e3463d828b025a2e120cbd4f50ea63f8c0cb947f1505065ea7a87550f52052c014800707421e9447f8b4b171a1c4c455414b8052001c5c4819702962a0c1ba8442832f2e24014800707421c3c38c8b8d06ee32542ae8e83018e32b41478b0306d2031481894dd1695052e5c48029000e25340cb8b8d192a052c5664197971200a400383a118f6335c5a586a106e604e40cb80c70aba18c20cbc029000e0e845c4850b170a14445bc8247128905460638159169500b664a80c6805300a40a882df018d00a61d08151018e04445178b6300522d2c98b802d150500a65b182ad0051054615a815107422d8c15a819716964c5c1bf8a8322be4dec63d80f3051e0d945c68a2f1606198c061837d0aba00a40538de3056e077411d8dd2832f00a41818acc82a3031c014830d159900b61a983a118f62e341be8713229e0e74682828f018a2c0a014c1a5074205440cb8a2f0d1a00b40144197874205448af828f222e127438f81a50aba071c37e8a83019e4c1c0cb8b02838f0e8438f80c706b62e14ab1868f0eae1d74015878d10922d2c161886725aa071c3248365193a524c5814151834a031c1d08b63058231ec6628b4b145e05442e28b848583069416080fd145d0b061608b62834b069416fc04b074106960888a2f16c60694160cb8d0e26453c41941a596c60e840888a2f06c231ec5a58373034a453c1cb42bfa5fe2e220a8cb63145e0544156c3071599069614b8acc82a3046406382a102a20694541424986e6267a0d2c3a10abe4d6c5c6890d07be2e220a8c3a1068a1c3c8a788bc82530a74af740f386ce13ca041c4c5099a04a2025c71f047100ae15094f306060d64ab187570f1a0b042f782d30fb61d643e787450aae13440c882b5034a115c0548151000e457c88b828f093a061c07980c9009601cc01593c9010605f439c8f2d01ee42140b684e30761069615094f30606069456695630ea63f8c2b088df245e553c53e85091519089638795ae834b08342c184e7159905462ab84a9078a02a445d84d6825b56bc1c985c50e2604b45ad41218aba249a086c3750fca50b202dcb0d04922964086827d262e26bc0908af500b607c45038c7b16260ad44768a9b02971c4c1aa83770af20c4c14b8d9b1022522c4aa82df1e79016e13e9317135e048457a83890b0e031c187814b17d647747f4870f093a032454d829700b5052e13e9317135e0894063412184fa1c7c0098f190296031a086caeb04922964586827d021a281c0098beb15ea1c3c38c8b1306aa19cc8be80c710ae04443d889bf135d043613e824914b2161c0868af527921c7c2cf85a30192158424e8b0301524de440e410d95d6092452c8b0d04fa04343a9884b02421c3c38c917d16250486575827d0b0e4bd458485c5018e05444d7811504f50436575824914b22c3413e810d018e171458483450abe4d6c3878673162504361248a5929fa2c0c1568b09021a04840d2827c855b09f41248a590b0e2c342d7850915f5092607c8a07055a2bd413e82bf15360ba45758c7b1626092438982a7070e4b7c3b5424995ea092406342e995360ab457a837501f2281c1a98b0d283a0c1c7f187a70bb90afe14e82ad84fa1c7c15689af22be0afc575936301ae2a6a15fcb0d01f2281c13e82bf16261c7c1748239018d0ba64cd830315350afe13e871f0b0a54a463d92f5070a2bac8908b08855b09f438f80f9044a031c1b182ad06e20df41bc83a916260ef457542ad81f22c3409b8a070af645da07ccb0d0af609f415f8af50e3e0d9c9ba82ad25aa2c4c4d78aeb0a161aa458486d701f10afe5868051135e0dd466f87650e5e15ec13e82bf16264e3433480cf10aa56a457d886316050afe0a88713111203e608f80f8855b0144586428b898a160c2af87190d7a170c14588e118a2187419d8ca105574ef420d4225940e052c13e8a59044a157c9ad8b1306fa160415583f116190aae2af935b16264d8438781a6844b0ad40b78126834323bc2199148829709f450382250342157c0a541a18342281a112c587140e4c140d0c15100324ecc5848aeb0d1e0a8418294f282a3142c584414ba6b62c4c64a8af482071c7c78c40d782960a6c1c0871f26f64d7c88b81dd020609c413793c902a2035c2b088df25fe167c11282ab0342188ca7842ab8de205a48f884d2844b0cc4197950703ea06849ce847923e609020d0c3312512106c29285f50d66122206bc26f0cc60a3c06b81a11d163b1410b8ef481af030c331828f066606846f58e2701ae356a0d0c1a102a907b637a85c88343296458190890f2d054688b871f0db21b7c83885bb02f9040e14d81dd07024dec19791170e3e4d7c0a581510dfa48bc9d587672a26158400c86630966021c6b68d6f008a27240aa81a10da2040a0d0c0c316062bac84483030d5238020a8c29b03ba0e049bd8331065e445c38f935f029605442b088df25fe167c3f881ed051a4cec0d0940b02d247c46b641eda5e61b746b6921f006e541c04641a1a67644a48fe848882a3198419985c082970a6c1c0902b0e3a4b0c1388225032a07743304103857e37ba075c29b033a09f405080c701d608341b7829b03923a04181815102060e8c1cf81ab0e36052c8c1801f0f4601ea081c3a302061c020a8c3c90555052e9d6814b2a260ab4172803702f9040e02880190206))))) (q (q (q (ReplayFast.packedGroup 6 0x331400f420d8e7a007a0f8cd13003d066e9ca801e81cf039c53e87130e6a0e4c0f88a27054a1c4c0cd89ab2b163f8c3d38691152907c6389822481cf066c57d801f06ee1c4c2dc87a90eaa501c5138393054a20fc3d3884b052a20842c3820d003245f45a1838903e238c4063934f16fa2de4073823e841b0ddc389801f0b0e4ecc5a18b7913a20bbc18487c9164e1d1c5be419b8de60e4c1708225144e3f641128a27031201540cd820d072608945138095000e0d544b28a7d0ee6007a0cdc19b164d08961aa837723061ea44008ac683370ddc1c9819b054a289c1128ac7052e50a20cdc2250336274453e83772b8a2b0a0cdc6f307260b8400f8377033600643398b4306560a820cdc377003e066c1568773144d0ab62ae89272b5e273a0cdc37703360a86513855d124e274213ec7730539089637982c884471aa45a1420da00e2d0a0f3c30b16290746553830f157d06ae1568af8835313ac7724095822202520cec1d1003d064e8a4801e829b054400f41498b3a007a090c583003d03f689a801e81df02240488063087d03ae8c7820b102d02860af809d8a16006203dd16f00ca4852011d0450bdd007e106870f014203bc13e8357033a0e7c07e83a3004601ec09a83790306027418282a101d60e0438d801f25d221b433487610ec61e4417192f10e4503be106809d029203f4106870f033a0e7c1d1802300f604d41bc809d01420c1415092e910da19a43b1879105c6079c1dd4023841a008c38d809c80470c3400f80fd013a02841d1819d073e3bec00c820d01d615f42c5837b002606ac1ac818107060c141508225122e008c3a984c510961e7447e86fb044641cc3349466813b028400d819d073e0dcc07e83a3041a1c3c56187a71fc6053410680fd074606741cf80a100360274182870f06e62b0c3d4878b069e0a8415a83cb057502761c6801b041a1c3c07e83a3014206741cf8373013a006477d801f0b1a048444b81ab08c2008a04ec22b071a062c106870f033a0e7c00d837301420ad407e83a30b16027409088970d7a06ac01183b706da159c26280ef058e232c3338df323520ba2050c0a1018d0536a3f807a81fb0534106871b01420834387819d073e006c06380fd117a453c0d5414d833a0e7c00f814d00320834387917d10ae1ec40d480eb032506a6106870f033a0e7c00d80a1117a031a0c9c01f029a006402881a9071a06741cf820d0e1e45f4427875503561c941d3827d069a029c0c941a9841a1c3c0ce839f299e01ea0a6c19d073e007c1bd820d0e1e05345fb807b0b020adc00d80eb070225840d581a90ec21d549cc940704f90ade106870f033a0e7c050942b057a031a0a6c0c9019e053403d419d8142066403d819d00360adc07e81ab06231084a3f42b7833201ec0ce801b06ea0c3405080c7104a0e8a0cec2b7033a06aa15bc20d033201ec186871b003e1574075958327321d4c9d0827c833b0d9c1bf80eb074d06660cc8ba3033206740af8941239506761d180a1018e06640ce801b061e163418680190d7e0e2c338893100460b1c2638a3d072212dc8ef84a32b710676009819c83330c440cc819d0745066618881ab041a02840638199056d0c46009809c861b1c3c106417382e639220cec19d0142031c0b7831100fa0d02183cf7709d63992174d50904c90b7e225877a859b1ee41fe42c3a0e641fa119c28304660a1a160c24b17e50afe014865515350ade1128022855b08dc84480a714410a7e6e781731a450a2e3e0859e84772d7c0548a18838f39ac0b98d96834b191424341979d0e583cafa8d7c832306442128423081a36c20c8ca130852104c7df40a3814600a20acc45b0051054629692628297265489e89b4825b0cb4973412983ca03e60ba81771a79012e2979200805723bc8a44029874203e45b1804b074200a4003802b01f22d8c0978795150604dc5c48583026a2d2c09486c50dba1f5c47784ff049a1b642f485410cf904a607c8b630e3e0e82015c0f916c60e8438f8129171a00ac541858106fa031c07c8b63074204b48bb8a2f06ce21b43b18791057e04a45c680f916c600a4003894b25aa2d2a096c129171a16041be83a10ac645dc517402b818e0e8407c8b63002628bc2c38029000e4c145c2868f0a1600ac5c493b3169504a609480c701f22d8c1d09375145e0ed42c28029000e245c3ab878d025a2d2c2f7868f25ed04b607c8b632a620e8407c8b6326ea28bc65386a10052001c5418129018e245c3a9878f1a1a31ec5a5412981f254a45b140f9825a28bc1d080f91506329446680d1084e031c3b98b03052a0e4c56681dd025103e607c8b8d0e26052c5c48029000e586c7f187a70d222b3207cc14b171204b451781890052001c1d086e1071e0d540a8870f044e1a8463d82cd16962a0c184951119fe28ac14f80c7052a401407c4151874204b4517835502962e24014800718f60b345a58a830af61b220a5c3a102961cf45c6414b829604b451783a102a21f245414151829613141d08583025a28bc0148007023e031c187871319b21db20a5cb85074204b45178029000e0d540a5870f0e3224c45c680c702a22d2c4b28a83023622a20a8c12d02b228ba0a5c355074204b45178029000e2fac541814b171a1c4c681896502a1052e39e83a0825b052c0c88029000e0e840cb80c7192a) (ReplayFast.packedGroup 6 0x105400f82a500860a3c259933b08ce0464235826124e2248a235c29304560a3c9dd865b08d64cc412e83350822006411e844888cf0a5c53b8a1d167a1086210954e88cb112400c85010d42115655e8add13f611545264463852e020453b85b516ed112612b8460882b10542248ac088c32b7455894cf1499112601a940a882b007c0ad82a50086112401a8fa1011a33a4230845d00c6118c02f83851c2638ec1ce84eb1c6e006420a81c488c7118c72083a31c79118e1c583a91c75118601a808d00c60184147847508ba08ac14394b3071e4bcc2308e35078a38f2230c39d075238e2224c44902b6010c22ec45d08bf033c53b445d852e11660678a4c88a735541ce8d528893007c0ad82a5088734bc074828f0526110c07383ad072238dc71d917f1c81110e221844781ce0eb41c88e351c7241446b9828706424bca221c22b08ea24d4674832d2a910146028801888530b8c76e4425846208ac05e442391ca04aa0e0c0a90051056e9bc801e8087010c00f405b9116016a021c8cd01a20e342c393ab04f6329498b81c1051e457c00c8043035a10940ad8f5512a600d4211829388520a5c1498af48853221c55e4423a07231dc130415b9ae600040ad832114ce2b72190c719044d056e040842280870a3c00785af0b56010c0ad906120a2083c4838d7f0456030c1904241857e378a0adc00f0b5601142224043801e16ac147915f0032091c31a824103f226cc02185c104ae056c56e80c70ce62ac2212c04507e5108e1718d54883f2dac14b8ad2883b1df43f44419883236341d68f8288330e8c1dd8d8a882f1bfc604414182820ec220ac58312310a46148801e882716bc00f44118b06427a207cb3d026a29da0b9c1731aa103be0778242881b49549088baf20a9102e2b1805125fe0062204c07f1a79101e7f9880d293502b6056865508cd06860d08500880b2914551831b13e106360c7818d0b5506a60d48e5288070da49fa43f387e63b7c1ce8ed287ff0f141c58ed087e70ea41e28ece87e338841ce8e1e863702a406784a101da1d043a18fe30eaa0c6ca1f43ed8b06168c2cf84332081098e1b4826287bf160c0a88acf0055050e0a18a7682af055c72743cf880618a21d8c40307610f2e20183ce875f100c1d743c988060fca073c41f01cd0f1620e80e68103020407343c18952039a1dec41901cd0eee21280e6876f144407343b58a12039a1d6c41301cd0ea620880e6874f103c07343a3881a039a1d0c40b01cd0e7e20480e6873b101c0734393880a039a1c8c42901cd0e2e21180e686ff562c32942e9a0e60ba2075c60501d5097e08e825e85cf0b9c46640758c2e01d20e2c5eb038908be125822e86270c4c1a7c30f06122a720a5c99502962662197c563006e210218ec5810aba0c7443e43038bd6284213bc01713d109be20b80e684db2dac06395af143909a67ec800684731a6454741c7869e071a0f6d161098a242a0e4c51701cd06e635b84ca836f168c00f417f89d613a47344163895e007a0a7ce6709da3e1a081c18d0ac2151c2c390ea81e705540a7803e81af03dc0b186c52249013e07b871f009e035c0bd80f32a2e2514a9e40d781ae040c2228191095e31f2081c71f07f61b7206bc71f0dbd013e0bf804f01ae445c21b81b70da21c7c981823920e22fbc07b85e3025600f4983837e81af18dc368871f01e6035c36282ed020620bc43a410381ee048c1b1930708ed035e079871f01ae040c0b381b90abe32ec21b807881e7004c3e980f302cd035e09389f90abe2792027c17f17de091c31b871f0db24ac41c0930726be030c02785871e324f2437e85a301263354331826f04ee4a0409395c302de07b40aa89c9057e035c1e081c91e360c0c1368df10dea37b20f6cd6f1dfa02ac69583cd1c15013e0bf871f07024d7c98380c30db22fbc123863501ee445c8af937b08620cbc145838b00324cec50b82f704e24c1c1c0935f0002013c0f682688517160c145438b8e3e457c95883810e4a4d7c9bd80c30cc636cc19892f5083614dc323827106ff17041b7c66306430afc0558de280ff01fc073413f8026158c003836f06fe445c24e84af01ce264c2c080cf07161c3c97f80190d520fb409f930f0642068a1c5c0131326033c1bf836f0fa61e1400c43858946039a1bfd37513c50dbe07989c084d3198c0aa82691bc50d6e2d2914886b3158400f42c9803e1894037858320c1043e0878ea881cb03941648f7a86af05d40088d3c82cb017ca5e91a102c90d3e0bb834e8487090c22480e6869f05d46a14345811e42649518469213d0c360bb92d11ac10ba682f91af05050b8e1f680e680eb10c403a42e1871a41cc16183f922a25402164c0e901c637ea163c88504c10af62db87028323111c0c880e6830f1054073c18701cd0aee2b0922e8543116400f4223815256520efd5b52b99061e15687f1055a4c1c0c385e90c7218643688001003e329c15d9117055a077c2b092ff26d22e0c1c0832f05ee088c00c41df83be17a431c86190666170456341aba646007a0c3c2bb055a0a8498381df030e06ac06186631bc237646f18dd3042e0afa0c3c01f05760ab49838093222e127414782a1144e15841ed80c714fa2bec2ae80a7019e061a15dc2ad04710ade1bc9496855b1c7c00f42a1803e4df4073cb5d01ce2e0c68b801e844b)) (q (ReplayFast.packedGroup 6 0x562c7f187a7069e57ea074c01f0e3e034c00f813f131e03a44c980d1077e562a074c01f0576001a071c22b070e401c30640d1800e158406892ff00324c1c4f1897f1326272c0718355069e0432071c0cf1325036623484dc81a7278c068c01f0e56001a05fc3ad073a3622050c4e91d5900b61c3822b1831009e2c1962c80370a4c016829701a21dcc50e818b00120b5c0688773004e006c8c087590e8a00b403e829701a2161c2688009071209b438781c901421c2c0da8029038202fa013c043069d006e01682970036107c021834f052608ac2c38009051e009c170809f02be4caa04fc3b70031009e00493b3051e0024149802d00fa157c1158587052e0e24021818b00320ba42bb8933013e06042ae802701a6166c3878777005202a4a7e844b119e1d4c3ac875d0f3e19243e788490976274c16f8ffb0a8e0f0c3448df281a715740c0855f0ee6161c1c4818b093a12bc01480a929fa112c3a987590f3e1d1425d80ed235203244e981b5200e44ea013c55d030215dc01380d3093a12bc01480a929fa112c3a987590f3e1d143e784c301da088c16f80cd0196193c3df83ca81a70f640059197088103460cc8008805b00240cc80430316002463d834f05261dcc16b8abd15ba00b44fd40bf81921284076409f85261dcc50e4009803e0a4c115828f0012027c2c3840e813f0a3c074849d01c6007c0ad84af000e0a4c1158009017e027c1f8845d01a238740bb8d2e81a301cca5980ed071e1d047f1837e817f002407180e9052608ac0ad80bf060a036205fc0e301d2007c149822b051e0da493585f3066e1a9c7eb82aa8013038c074801f052612bc14780bf01f2054406980d12c06002207cc0bf01c603a400f82930456056c2578007051e1dcca5590eb2a6654bc0b9815b01d2038c00f84af01f2001a05fc0e301d2007c0ad8305017e4cec87595332a5e12bc0f2415181d2038c185801e817f056c18280e301d2007c149877301a212bc14780bf02a201cc1a04151807a088205fd52f017e088206cc28f1212387406e80d91aa23764648843d29b600d490d8ebf1d86392492680490c0613ac74b83c922da49ca074c01f02b6038c147913501d2539c0a88019297a071c044821f26760e34149822b041e224c4098953243e40e210fc15b01d2071c90d90ce81c3087c070825d8e0e13b42748e72843f087c27684e91c21071e074806100c601740ad94e702a252f400c9135051e0a4c1a782870456487c166845d07e204dc6604151851e038c0ad913501d20a4c0e3825d00be05445ff425d82b6465a0e3c22b20a20fdc1fa921b055e0974130832d20ee40e2074c35706f20a3c07481c7002236621abc15b069f269414b89ca861712bc3f682aa85cb56d40b6421f9c7e13ac70a410386c2525a074c01f093a0de4071821f28a2025c147829301d20f4405c84410c76090c034890f004a1324008964502064ec4368824c81d3087c2af849d06f25144074911107e21fb488482a500ca01a40038f6b29ee006210fd451003e087c24e8ac106f1087e24e837901c6019c17280e9051e087c182829310c602ec185806500d2034c6a68464861702e404b802506161104237944913a60544081430b812e02e461c80bb084a0c2c839838d22110c2e4878f1701a90b96172815b000d0b96070816f05ca0c2c01b80892a5e017c0ba8e0e86170b94074849d051e0de41ab8d9885cb087c0b7849d051e56f407089571c39087e0748d5081c7038c1fc830b043e001c03f8d50843f007c172830b07f2087a172c41501c60b941a790eb2a66117424e829307f2027c05d8475221201a40c38d730642118c232441585ca117414983f91a3e02ec22142e5852608ac18583f9051e161c20782e501720882207c38d2aa206d2172c28f06160fe411082e5069e0a3c149838d0b0e1584236847913a6402a1a7c2930456158418583f9051e0de41a7838d05c2103c1068019070a0b8c7ca440f83224bccabc9038869f0fe40719337229200640b38449052e02044e5840f1a790c2e071834f13960d3c185834f15790c2e1858b3c869f038c14b89a5052e0c2455843058296079c14b834e83cf052c0f38aa9060a2a7a0f3d13d03cd0fe6071809087e3113453b4379851e388a166c28f1211056e021815b054a0b3455889fb08422932166c04302b60a9423342ab851e12bc14982ab052e29dc50e8b3d00520de4aa794970ec20d343e690210c92088a155cabd00522ac44fd8a4d06e61d3a071c2ab01c610540219019219d0aae20a94cb01c70b34021801f02b60a9420a83f905560fc4149828f125618e430b845301c6039c1d68e0487e311741fc828f07e243ac99d82930456107c147846b08fa039c26a8dbd02564ac4807447d9b4e038c703446b8722111e1e28d5287e3111c69a83c51a750b36021815b082a0fe4147901908ba0b341f843f987f20a3c14984b308e609821fcc28f24aa54245d3926a858f0b1c14942ab88d61054155847d07f20374240447d88fa0aac4a983f289030fe41d680e31b9111f6235801f0abe10540ad828f052608ac141832d071e0974519815b098a0064152804308ce11221fcc47d01b234dc1ce8d34855711ac20a801f20a2157c14793bb07f21ee41438583098a0aacb1d447d9a4a0e7469342b793ea29245548ab706c20ada235c15b0526) (q (ReplayFast.packedGroup 6 0x7c2a183490a7e14e4298859f0d2e001c034c1771759019600f8543069214fc29c85310b3e1a5c047834703be049c8d48265059e2f8a02ec6cf0735009e00f80550e1e25ca008c01f0ee601940588069224a0db48cb80110e4a08ac037810b070e07d409c834304960be40ca8147004e02c41e9805c828f092c0ca86e521260154016870f04321b7a09cc8350107073c0e1406f803e1dcc03280b100d244941b68019002208ac0c4905f1026188c0fc82eb199a13ac61840699fb202c4003801100c201ac0d94065803e00440588065001601bc035808317fd019600f89850022005c26680f700ca07e436292ef003d019600f85830c461894282405d8366001a013d05f005900460138725016200440858c488023007c00880650176160c02e80270e4a02c43b98563031201a48ab906d263a020c00a85471fb2389408581cd12d101a6032805d004e1c94058810b02e5004600f80bb004e02c43b9814700221dbc00f85830ac606245ff80690a8d004600f8773017604e42c1853f00aa00440e14139803e09b405dcfd9003e1dcc01380b102ce1c9402e80070176007c05880070ee6009c0b387250032017409c813712ba29741878172817705fc0858d40816b0c8c8844065816209a202ec0270162017403280b5051e465c03180ba82170c4c0a540bb81621c9401380191fb2001c11288130d4202ec06bce4909d63afa05dc1e71e7a236a05ac01f06da08ac3b98563033e5574141838f003e01943b9836d0ac6067caae828700e20194013805d0032487c409407180c64862032c01f004e017405885630b0600dc04184fd1162452202ec01f01621dcca6d402d888a061a013c01f016a0e1c058836d0312086c00f8fd7003e00b4013805d021631ec39280b10ee6158c97a93610b4614d400c929d09c21b4417d8bef140200042e084e904ae3ba2016c01f004e01740c4822b070e0db443d80b10dba1b7c3618f2909be0b0407782ed038602ec48f8007264200b445881b2805b007c191872518f601c4016866104ad01762f192b10dbd009e00f80b100ba447c63d822b070e0b4c3b9823717de035cac386d3038e13648bf802700324494032828d0c263f6483b8007000259242748e851d3635542ef82b0838f007c36986d517de134407b80b10ee608dcb1d801914020b8400084e90b823b3c742803324bd035e00f8bef0e1e0e1c058836d04561dcc2b1818901ae0bdc36d834309be136c07785971fb2067c3d08547254e0a3206bc38710f60bb406b90f306960a8c03683d700a901760588fd9000e01740d9c17f0365070e7eb801e80bb007c17d86d30e1e31ec1c380b1045600b4a9781c703c500b600f8725233600640588773232e007c17d86a118f60e1c169822b009200b402e8063051e0a3433481cb03a2396c72f8e590416070a0e5c13702ea0c9452481cb149d07461db82c303860c9c736860503d2176420341c383a215e437b92e910ae070c52442c3864a085c0fe8e62816b02d47eb421b81c6447c1a182f4840b21cc00f40bf861602fc7c041fb83f639fc16188a083f730d410d81fa840720c41858203043608141d08f5084070e74101430b817e039c6c542c383fa08546ba41bfa5a206fa13ed5090bc6090a11fc00d001608fa12fc3911f0908be0548dcc837b0e04156935e836734f40ba8172812f05eca1c406980d2420a008c09701aa004444e417782ee31220bfc07302ee05ca04dc09b012e41720a7c5f1127504f61c28876827704f450e411ba5aa480c4f340ff87760e8c1378da28163044407f4095a84a08ba020c0410031016e0bf814e8027007c09d801300b61fec96c80b1091d016e0098587065a38c40d8833704fa004c7ec830b065a0cc40d9836b03ba161c0d880f704be477425785871c620b0c0c38227050a55e430c93b323e2016a009c0130236007c04a85630379046e00f87730656046c1b5834f25b10d5e75481771a9d0cae00380130036007c195827d02ee3aa213ec01304f90cae18580130036353c1ab832b05390d5e6a883138626079a1a7d11d11990d066a78eb300fa0afa19bc0f707650ca65f5801e84bf42d426c825e863b11a402284dd16cd0c2e5f791ff00ba465a182c8691ba10bf62b09164844f184c31c92f3237e065411342ef98f6007a174d1fb07fa16cc1ad42e7878200a2170c45301ce0eb476742cd859a36941d68fb0859b039c1ce8dae857b1c3c2cc8774855735cc0f6426d8ac60ca2130c06d224909264bf80d284434c448ef92d7205100c62c1905100622ffa10fc6d309f5083e92792cf057a4b320f2d6070c85071e81a828c836b0ea46aa41ad888e35620ccc3770639057e0a9813f8d8a23ba07cc0f9027e3b4c1c98ede827f0ef41d38ece815b156c94d92ed015903e676e8ed1073e3baa074c0d301d225fc09f89c101d2272c1bb801f01f2161c437800708ae057c4d785b90f52066441f898f05de031c3e482fc82bf03a44e5813f138221bc00384571fb2263c0af81998afa0ddc3d387a910961d5441f93510df61a94303866b02a1057e07489cb06aa09244d2413f81f24ecc07489cb069e54dc3d487ad0e8a04fa0a8cffb27fa501c32b413f93ba03e41c4801f000e04fc24e84af05c6464c0d682e7019203c41da80e70fb2276209fc01f23ba2c0207cc99301a603a44e5897f06aa) (ReplayFast.packedGroup 6 0x87410b81591bc63a2c05e8eb2809300c40f48003000a0714271816f00923af476a85d307621f9c40a93cf079e082c10e85ff1d323aac1388ed6809300c40f48003038a0ffa018c1c500623b4c923812103d2000c0db814d043d00c609081e9000607140db814d04020b540bd82f9029a057c018843f07ea021c0ce809709c605bc024812b01ea393c74f8ec300ae0b640a0404982f604840a485330a62012c002819d13660b2c162823106960e040dc804903b60844a0f827500960014187800906863e22024c0990091057e090815f02910be6090814902be001421f804b061e053401882f909f20d0c7cf94631ed21c2473b43438052116c77a42f9824205240bd88ee840307a4001804b038a00141878201248e0b9c7754201836e053409084fb0da60fca0f4c1c50242017c0318085065e14b40b6805d84b60fca001c037000500ce15686dc800705ec0e2808d087a10cc0b78033256201740f480031d7d07a617c808c80bb01747d985e11f8901762eb85d51f69000e2718e9b00ba3ecc73a8fc500ae0b6426a83b102821f8c001905307950176302820b00b900ce0468433087a138c0b7835d00663e5c73a81e905f23d8a0f4c1fd00ae0b641a781e880670d0c2198501038a05bc17c83791f163d4401982010c0a251c3678f9a86f3176428084e3042e1b3c02e83b10c0a1f8c7ae8f65212a0e621b7cab3148e2aa400483ee86bb10cc21e84e302de3ce47918e5d06b63c3c17cc1130265025e09081f7098a246401b80970119071609081c503ee246492b41c5807607142fc826d05f107161a48e85038a0d2475f41c5838a0d2476f85d9069205ec197814d24ae018472580eb1d350bf692a92a901660bf202ec05d07610d6e8c7834f883a0ec21a4c03b00c610bc046413d8afe04f2126c1210a7a14bc126864509fa105c0b540bd84a6026605e80c301320c3a12dc6d30a01005600680150119074e7bb8d8b1e921fcc7c3418f86b2063c80d415b894200a20a9c9ed28de296208ac3532bf500ae0e98a4c800b064c0fb8115029a054c121817b027e001401580310cc100ae0ce81f7032604540a98243036e05ec015813f01fa0734387835900522af44fd800903b25262015c037115100160c981f7022a054c121817b027e0d640db8907295a506c01586cf02b600120a9c19306b206dc33186d3005605ec0a9825504b636620a9c1b70da600ac0a9817b029a064c8a381cd0a92192407e81b70e1e053401880090b822af40ec8cb0822b011423d409b81360e8c08a409b9f1a0e747ca401f8136007a17ec2fd003d089e113801e85d30ba400f4347a456007a018c031003d0d0e1f6801e867b102c00f43379ed6007a0d0c1a1003d0cc6206801e865f2ffc00f432d8822007a195d373003d0aee15d801e81a3034400f43218642007a027c04f003d0c9e197801e82cb059400f432387be007a189d055003d0c3e908801e86171c2c00f428b8516007a015c02b003d0be61ad801e8097012c00f4247848e007a11ec23d003d069e0d3801e84f709ec00f42f787b6007a17acbd3003d0bb6431801e80a7014c00f42eb9a72007a168d22f003d0af6653801e8563147400f428d98a2007a141c8df003d09be466801e84db380c00f4269a792007a132d2d9003d08e696d801e846f4bfc00f4225a5ea007a10dd317003d08668af801e83f346fc00f41f7a296007a0f3d145003d077e89b801e83a3444400f41cfa272007a0e6d117003d072e815801e838f417400f41a58abe007a0cfc585003d061e2c3801e82ef1c6400f416d8b3e007a0b5c59b003d052e2cc801e828f165c00f41318ac6007a08ac26f1f15042e0858edd073a3b42085c3a304de3b3a083cedd07163b7a057c3a307523baa051c01f0c3e15845e781a5042101be00f85610c2604c2034c01f0abe2362032cc17003d01369ad801e80931214051403d803e019401e85390692150c29f85310b3e0af434b86e50dc60044392804d11ba0122032c01f0a6200f40cf85390692150c29f859f0d2e1b941a386e3067a1b841a1945513d606f414e9549051240d4151405da10e526a026c01f0a7214c42cf83490a8614fc01e819f0d2e023c372834302220b4434c80070cba01a44e9816a8093007c29c85310b3e067c04786e306920cf41a1829d015e004421382d1012a01240fb8c7d0d9e313462480011882316416d8c24807b007c03285390692150c29f85310b3e0af434b803d009a10cc21c805d09c1013600f842b0dc61b9446e85390a62167c19e834302fa041c03786cf094e106c026806d021501be08c89a3018d01362538625083500f600f80650a720d242a1853f0a62167c15e8697011e1b94371833d06862374026817d01ee01bc03683fb0db600f408a8239049639c4085c3f505ee09ec0b6403d8dc61b9446e808f068e04acaec869f007a09942d99061230a41446b6836e80df05f407b802d094e0114168812a809b007c29c83490a8614fc298859f057a0194219806f009a042c00c8bef09f9042e063897b02f613ac300835c809b007c29c85310b3e1b3c29c853f09f6013400c406f803e14e4298859f011e0d0c29f82d100bb05ec02e4065803e14e41a485430a7e14c42cf82bd011e0d0c032806f08660b4401b810b219a017627e805c82731b3c409410b811e0d0c34d82d080df)))) (q (q (ReplayFast.packedGroup 6 0xfc1be898c81570b3c06186631c1613ac05584e91ba241c477e4099855a4da2019c4b306b20bdc25980330136406407f9035012e026c8fd80f500a20fcc01d83dd254617d492b92031e5a1734918403381ea045c04c86c30065026608b8097013603d425991fb07e600f410c809b00760f9c23481190132062c0804099813600ec90180f5203200cc30d82ad013104061ac818704d20e0c15d854704d60e94080411781ea026c04b80ff055a099c01b817b023503d604d809723f2059407a878881ff086404b809b00a2072c15e832b2a52535c1388c830b760d641b284b30186198c21c924f0156198415f40ab930202ac7068e0b1c123dcc6fa409b855a026c07f8097029d03fe07f8117055a1b640be804f23fa0b8208bc17d009e35ca07fc0ff0862073207fc617012e58540be4097812e000c1f582ad046e14b40bd832e812f025c0be81cd009e12ca04dc04f02f9017607f811680b301740b9801702de00dc0f7805909c6035c458809a80b339240ca843d08663b0c75f80590c0607aa0f7ce4900ba05cc00b816f0a16065401b843d087210cc7618ebd1d7e135402c86031d920f243e3881521a64934958866083d70f243e29085075d026e72480d709da491c281809a835301740b98017032a10cc06b8337003106560ad8ec080bb05cc00b829102c601741e880191c92035c276924701371a74000405d802e104c14881870032142c54381371c91005e04d8359076e05cc0b780190242052402e8037233e22c400b8c571d7e21041ce918c813705cc1db816f0136017400c409b82e6084c259817302de026c031919e82cb17a40ca82ad0db1022e0c38d49011606bc00b8164807b0cd401e419d85e62e520c6c18d00eb0674170906900ea17020cec031012106361f980e707d6000c048415980960c3a0a9c3732a69053e36e86df262247f40164145877605641c584ed1a89041e00a824302fa01b481240af815e041a086c929029104161d183bb1b2a35ec0fe8d6a81fb27dc5518aad19fa2b2a075c361019e15540c1837d2b164c4ca4b87610cda19ac3aa883f0ea21bb43458150812b0674028402f89c6127404a80b501d605ec017881281d7138c05a835903a2073407e804b038e0c3c21f955d22b246dc4a98286816b0d640e88413010a012c21a842f0592418403881c7061e16cc2de80b50cbe09641434095893a0d640e88413010e0214271804b012a10d421782c920c21a740e3830f0b6616f417d80b50cbe051418f409582f6104c0c6808509c612740db81cd1026035c1a3869d0d9e0f4c1e881a9029e204c36186b9042206dc3678359068e14e40e884e300a20a9c4d98095220e0e1c05b912705fa470c149827f1c861ba422c8e1a812b0d64409834703a206dc387804b1cde08d4198829d08ee0a4c3248e430dd20d340a98abd08b20432017c43b085e10e40e68019036e00bc0bd81570d9e06a42ea80d7082614e41ac81d1031a021438780fd007602547219509041e0b141658c0d020a2ed418f834b04e6002472380eb1d29025600c821708c100be0288439036e1b3c00c80fd085e00ec01785b707d20464a848c150352025406b402f8d721b0c0c6816f087206dc367842f087605ec0ab81a901ae00bc08c814faa12025672182b9018d00be06b81a905a6053c9548e430572252410b802f018e0a9cb038095018609020f4c03b03d20d640c9801905d20e1421441e98076084c1f285b303ee07cc00c82e70d5e25b20f2c38504b9037e12480df0811078e06f8b55026a2a320edc83b049204dc0a141c581fe35620dcc121055502360908037123202320dac2ad050506c6090816a835b173c14e418f863a0c0a0afc13106b233a20acc38b077636fa0a0c387046501e60d28078827f04fc1d6825e827f362c1d48d8e825b0ea4627412b8afe0b8c83d81a2822f35641d68ede821721d486b40e7835a0e440738ed281ff0e440da40bd80ee0f8410983e30b662fa40c8405d8242247200ac0ff0599003608584b306b2186430986150b7a16cc2df800d05160b4400c8813002a02f41704015802a3f9c09585cd0545003607a829d0c2a042c259812d00ba00641468031001a0b8202ec6d50c2a017430c85b30bfa0b8c08b88131d363afc0fe82091d0a355402f94ec822f05bc74d8ebf1dca0b6c1da81eb15a61de408b90ab062a046415c81e31d0904b60858147071a09ec0d88117008a05ec170410b836e1b5430a814d00ca0064409810b008a04640bd827d070a3bbc7608d571dba07bc7434045808a2d9a07ac0f5039a0ab430c861306660aec80c80988257017c50b808c81eb0b8415680bda3fa1fc2006c22b253a1864309860b16ce4a8c006800b025a1a1a04cd3690702407202ec615000100c600183eb02420d64209816d004a1c3c01b8337051a015405e402582f6000c1f58031004a0172018c031036d009604c821306b204840c9846902da1c3c02a85e500763fdc1f38015004a5604030820d206a03d41528f2c81eb4a8c0f240bd8242229427b818e8133084c04bc35900af0484024c2ad02d900c611b83590965000e0e281e9000600c402483c50096001418780571d82056476240578c4e10fc1fa81210292138c0b7805702f639341ad8e9d027e52b202bc08700960014187819d09c605bc1d887e320a647943f38815279e) (q (ReplayFast.packedGroup 6 0x2c048400d80720084006403982c60242010c43b01210036010800d00720a1c4a98619070e09e201cc957062614dc209809080430d642f38929090a255c90d8061050e18dc0fc816a801b0e54037400b8006002c0068163004210fc01c88dc804300340b18003011a002c2fc9255001a00840b1863500910086005925504a217e492980212a120d640068163011e00cc00180b7008e552460c9551051206441ca800900cd011e00585f924a600340b18003008e02360178190808f0e3c19d800b011e542492a80b7004208b415a804706b200340b1803302de000c21d800900ce3abc45282870032487c0e98071079a3dfc1048f4c80cf019c00c80db00b5019e12d81b0804300341e8800b24aa542402385f906b2058c0e8808f000643ac05b822b005e0644033808d01361eec04a82810c6a008204ac0950846169c9fd409b84560d6424382630a8a09cc472408d801a058c0059255005e000c0c880858c6a1962006c00b000602147aa808d006600b42f6822723b618e400680bf01365704004400d801a00b2042c00b010a02365dd9508810b002c0018085005e00b42f691db0c72003414340858006089c017802c801700bc00540759cfe0c1c10a8d8b09d634fa038cd8b09d23642005c071001606da02ac287070e0a1419f8231202e0bfa005c00b000601c400a85eb0da601d41ea8205012a0bb431a88dd0b8202140469159014602acb09809b2186589402a40ab812a3f7405982f11e5a0d4204dc0330525015600c800b00ea23742e0808500060152046c085000600542f58339251211fc6cc408580660a741388e6e80eb002c0018071002a17ac31c8619020a07fa038c00b0006058c17081630bd618e430c800d03f5018e1928063042e082c9128f0e80c7018c16181fd09d63d8a031cf3909d6397a005c003005e002a00fc03308bd002e0c8816301020712002c2c7027d000e005801f0006018c0388349000a18946b6400580ea00cc005807107a60d240018063003e058c1ac82110092113c0428487000a417a03ac00b00e20f4c1e883490006018c00f816300ea0124046841305920212046c2390826048462b906080eb002c001806300e20d24312801f1ad901c6005800302c6012c0e34063885a04240e340038016018c00f800300e201d2042c29d0526359203ac29d08260b2486f4071836a002a031c00b02c607340058003003e0a7403182c90825018e92381fa8007002c03a80030c2e1964038400380ea007c005816307d60214031921b0006417c86f82591252104a042c075010a002a03ac349003e002c216835902c602e405983d308de01d482f8d6c80eb0484ab583f7049625aa024c35904221964464401f8016012400f407182c6056201cc359007101260b183590c2e10b42f682110073113c7e68baf0625007e005816307d60d6403a8063085e00e4157800303a2417c03890610b6607840248287003e035203ac00b02c6090c10383d307aa35fc929936d05d5012612a825303bd00961ac80488043084473781e080170094010800b2a06039a012c02120d200948fd8d6c804b00840058025031a090a012c091011a0092010c00b2c5e01d4005927f02b1002e8bf80ab0042187404d800b016202d41ac8487238a01b412691de816b0d2401391ed20d232148ef812106b205342a340b18bf24a8c929880e8017477c090834920d2002c5d9834480173d8423491c50016477c1a49069190a0cb41f3820d206900860109069069235b2010c0b108d202ac047826d0bf2011ca8481e11cde084431080b502420cb40109188816b006405a8033076e03a205ac01925ae31cc1a49069035a088419d838d01b2051c08c80d101be0aca058c0ab016a02c42fc80fba4a60baa058c34920d2065c05880f586b2064a05ac34920d22fd41c2819681634c4496b8145003102ae1a490691afd026e2f885a8802b110400a409998ae467a043cf2d20c502160b1824280ab1b4c0508000805f05ec017403182fa00be02a8087013200bc92486d303420e6a017c055010a02ac04d803120c600640b1802f12d9026e05586a1006602d404d8051022202c436281dd053a04cc86f409b813205dc04d870f005203d4a7e87530eaa212c3d480fb052e03e207dc03314ee47045bb40f986a60454a9d8a9281eb00cc50e8a41134227b205ac6a1013205dc04d80b500a200cc22a40b5813205dc04d807300661b140ad8abd03b22934004898c8157026c02a8099034205dc01986db2562006440980ab0866417c0ad82fb28c60dbc0008e4d05ba3b02055c4330169015602a83eb000647ea02ac0f5096600c400c8099015603d425980310032204c04c80f5096600c400c814b028e1c3c02a83f302ae04b4234854701b203ea07ac09901ea1b4c0f480f881eb0c8c0f2801881571b4c40940998132026e0c390ca8133026c03981b70132058c219843d006600640ab80d701861b7c9588e43042e02ac0f8825681570cf4344803304ae08f41778699080a0adc18083b901fa0c6c4f94099836e026405540c381863ba204cc09b23f616ec04c40c389d6395a055c09b23f60e6a04dc003046e0fac492409987e647f436f40338066073204bc15b06b20522019c0ff093a086414780970136014403980190066021c0b18439086610f404c836506c6493c13d80ab02aa) (ReplayFast.packedGroup 6 0xe601c80e8809f079c04f400f82ee0834177801902ce003a023c001008d009600083590292009402e80e709ea4a8200bc07f1aa21abc00b404ba4261d543d4835307e254ea008c2d7002101268038010808f31cc96b81ae808b53f40a8400f89c6003a01ec1c1027500e63898198806f05dc3d54035822623ca005c23f001500ce0198b6a804f00f462a4025807a009a00ec0330549003e0f18e56801b000415682250002003402782ad0616003c01982f518ae465c092801d00fa4c1c33182cf057e0c1200ec001055a003c006830b05ea4c1c167829f02ea3472006c1ab00020092002d4fd0051000609080190002003c1db80050002003c019852b0a6a06f4006801d02fe06a41228439006e489ca738122803b013c000400d8002013c0008005028e024c0de828f093a003c01981870ada05fc09383630756142c1b89461150d00160e68001800204840068051030e27b40c3800114ee067c54991830f520fc4a9b400182420034028819f00022ddc520837506a651fca4b87611fc600a43aa87a7006a001458980a7212e04f400e8b94806b067c090800d00a229045bb83530a7200d41cb8039016e28e201cc19f0a962dda01ac19f03aa2dda00ec1631e550006090837d001a0144000835f14390006090801900020df40c1800d00a2033ca1f9313262a1d847f1866b0cda1a8c3aa883f0f4e0d54a9b8751052e27ec90981508003033c1be943f0eca1cbc000800d033e0484028813b287e1d843aa8361292e00a40b18f2b2a4a0672000c70f024200640cf856d05c60e1424b844b0052095c00088e90cf5003600e800d024200d48fd8503086600dc0774035801a03a4090818704c206ca00ec00d01d2048430b924720c201b40d9400d801a048400c8035028e030c00e80e9033e142c0ce4035801a048400c8035027206da01ac035036e048400c800d10261b4c00e870f087e224c4b6815b07a60644090801901ae25b40ad8187033e2234044924d18ae3f640f081bf00c658ac2908ab0806b00340908019036e204c36980ae803b00340908019003a14d4409896d036e1b3c369815b2aaa02ba00ec00d01d2048400c852b0a6a05fc0d48245003a489c21c83b6803b003401c8277024200640a380c32a2e467c00e81632b4e00d201cc1470242006400680e902fe030c0c3819f0a6a047c08e81db1a7a0edc21e924d00d2018c12b40358242061c0cf813b0052076c117400d801a00d401c8147030e03a409080190a5614d4228869b244e1b7c21b83b6807300d40c3800d024221d407480390d3644ea01cc1210032061c29a92d11132056caaa83b6806b0034090818710ea4332006c121030e00d402280470242061c43a800d00720574090818701823f6414e8e228073051c0b180392c3a1b7a006c045008e061c090816710ea14e4295844102c63f240068121030e25f2023c121030e21d408582e116ce0172022c121008e061c09092d1040a056c08f8121030e21d407496191132051c02288e70b8101160cf82570242061c1868ecc807310dc03b4035a9ce1c3200ac0c904dd003e01980e8801b06241b680e28017003c01a8326800b2c4c14a8b768007062423a826506d603642384001801a000c0028163032200542f5804b06b218d4005803900920a0c369814903261704000853b003254243dd80a105ae002201cc015053a49540fd400b800a002c14880188017000c0258005001a058c0c8801511ba0f54005907100d60d44a098ea100720a7414980711cfe0854072810f0632442201cc00502c6003403583510006064446e8e6f007209fc711400b8006002c0258005001a058c0c8801511ba0114102835900aa39bc1388057083e142c07440578322005403a8067018a542202ac29d0526495403a404585da001600580e9013e00141ac819308e60632002c00d000a35cc001804500ae0052022c003001a00146b980650a7e02045d5818d0242063a002c045009600340058003032200b4239847508d2001402a808101d22eac1db801902420cb41a2833527e90016016829d00090156016819104da4fd41b48126808b012c0068003008a0154016847308ea016c136805f053a100c008405f808a00340018055005a11d4239804b0009016e022800d00060154016847508e6012c037800480ab004c025800d0016000c6b9822700be06e400c806f00c2186414380550182002402d406f853a047c008405f809620b400680450006017c030c6390bd60b8202fc6190406186413681fa808b00340018015032201140068003032200542f586390c32004c02581b900be0a7408f80ba80bf00340018191002a17ac31c8619044e35cc025841900aa002202bc28d00ca53e40b8404b836a0d6402b800b008f027c074403982c60034001827103ea39bc10883d30029008603e80e8801b002c01c835903260034005803906b20742006c00b1636002c00680910072011c010804b00be1214042829c80bf0d648db810c8097002c010800d012200e414d83810096071c18780351a42179c9e3824f249a0d9c2e681690581011e001800d0016539c3868039012210fc449924d07a60064031941b01f50036006803b0006002c01c8091249a0224a9783d3050e017c1ca80f500320184023805a80c30a1c00c80e1008f0504a4e400d8006002c0068039087e))) (q (ReplayFast.packedGroup 5 0x2cf40d1812b0eca091c65c400783120042001c00f002e005400e8003000e004c006800b14ee1c0418480588017003c00e8003000e00540bf80251a7a300400e800b2a5d009600b801d0006001c09a8700802f000400a801d0006001c09881490966004c026804b004e005c01284330251009633191950032204c350802501e604dc01f40259dc213ac7284015803a005400594d8802b00740018007001a00543318293053a0d0200ac01d0026012c013801502ce005e0c48048802b04c400e80130006070c07b808300d6001c026800d02c200241ab82530b820dbc55e83090055000e00081310292007402580270826000c0748015002e039c94882e0802f007400590d6802b01fc00e801701220912007c00d001e00540128b77001a01340f8820d22de01ec01b83590032010c06980310a1608ea012c015001e00940198a41006f05dc43240338086034c52081f1041a027451a4025802a003c006801b004900c60bb80372b6a379a012c001004a104c025826f0192238c0144025804a034c017800117ee011c0c5804b004e013c02e82e106b2063c0a440258002062c025802702de01fc01984b306b200c402680391aa20edc0e48309048a00649d9802503da2d4201cc16f012100560078045002900ce000807f039e02646ab403180020d640b684130da600c43db9608806300041ac81490826062c02e83f308d200ec2a38d49011613dc0d740158002003c01c804b0062104c0148015055100c600080310316012c013804100e601fc0278359029200cc0288bf7008e0364170405180fe03a2019c0e917ee00cc1da8018809f000400384b317ee073c05e81068083012c00a80f123061d0a018c18106ee0d4ca9d87a70f52212c0dd8755107e52840188fee8073003c01c804f0436010ca9b87a7142a212c5fb8040809f003c01c804b06aa09bc06480452a761eb43a280f1004227ea025c001093a025a022c00d003500e60068a1c801f003401c8a1d001e00e44f6958b1fc60d543d381d72a7500e60078039001a29dc45a83770aba32b4a7a87530eba212c42494a11fde3fec9fe86070bb619dc02587ea807306041be958b019e0d843b09313262a1d443aa883f006319b43358ffb0cee0112007c00d001e287452089ed0afe01340f8820d030651fc1ac8a3500321da42608028801f003c0068039009a05dc10682ef00620d6401480a91bce057c1724039809e2dda007c00d01d200e40078b771482013e1888a92807303a40068039143a27b4ac58fe30f4e1a444fd40398de6003401c8a7723061ea41f880f880730004006836101d20df401c80eb292e2dac01481a7009d) (q (ReplayFast.packedGroup 4 0x24003800d0002000c0988549034a00a409d819d030200144d687528013000c38782b100061c3c0298321047a002412386df062e17d434c81270002138c01780870059002600384b30336000a003c0030e1e0d6400840018032000c38782a1001a006410680010016000c387815b0052002400383290276006c47140098e1e032406781430652472c3a6813b198e04bc90983090eae1d5420087a9002a03740bc40078002003400c820d0006050c1ba800b02b650fc3b28745000e0a5c12b400782de03c401082568003000c00b802902b6003400c820d16ee002c0b780010286033cac587610eca1d543e6874529fa15ac09d8af5000e003c00480f0801f00340108abc800300340148559089608345bb857d126605bc3878329027600f40c0836129ea02b400987530eb2192c32786e710961f543cf87450f9e12ec16f93bf07862cf41bd80230002031c3368079033a12fc40185b10f0e003c076881d00420a6200bc01900061c3c150400b801a000c124800d0032083400187cb0286007409d870f046e06dc01a835900520d8400581d9292d00561a98152802732f497682228003000424a4011800205b2007c0cb0452061406580cd078e1ca405282de801700a42ad80a914ee056c00f800b16ee0df4081400b889615fc10682ef0032) (ReplayFast.packedGroup 0 0x1870f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37561 : (runProg 6 (evenMask 217) (s37561,get4 s37561 0) p37561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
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
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h56 h62 h72 h74 h80 h84 h87 h92 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s37561 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z993,Z5093,Z993,Z993⟩,⟨(R Z1817 u103 103),Z6096,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),(R Z6990 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z160 8),Z4132,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1194 87),Z5280,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1971,Z6366,Z1971,Z1971⟩,⟨(R u113 Z2933 113),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4447,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1414,Z5475,Z1414,Z1414⟩,⟨(R Z2239 u108 108),Z6596,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3245,(R (R Z7484 u16 16) u80 80),Z3245,Z3245⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4718 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 (R u87 Z1581 87) 93),(R (R Z5779 u56 56) u120 120),(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨(R u45 Z2398 45),Z6813,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3531,Z7643,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1009,Z5148,Z1009,Z1009⟩,⟨Z1834,Z6148,Z1834,Z1834⟩,⟨(R u113 Z2615 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z251 8),Z4202,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u29 Z1255 29),(R Z5342 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6428,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2999,(R (R Z7418 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z505 74),Z4511,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u29 Z1473 29),Z5599,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6719,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7512 u92 92),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z724,(R Z4946 u84 84),Z724,Z724⟩,⟨(R Z1632 u16 16),Z5956,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2485 u80 80),(R Z6838 u92 92),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3595,(R Z7707 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R Z5189 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z1866 u108 108),(R (R Z6300 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2708 113),Z7146,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4262 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1332 u10 10),(R Z5373 u84 84),(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R u45 Z2095 45),Z6478,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3033 124),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z536,(R (R Z4575 u56 56) u120 120),Z536,Z536⟩,⟨(R u93 Z1494 93),Z5666,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),(R Z6768 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3392,Z7560,Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4998 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5992,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),Z6873,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3642,Z7774,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4080,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1144,Z5242,Z1144,Z1144⟩,⟨Z1943,(R (R Z6338 u16 16) u80 80),Z1943,Z1943⟩,⟨(R Z2783 u120 120),(R Z7321 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u8 Z363 8),Z4326,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1380,Z5437,Z1380,Z1380⟩,⟨(R Z2183 u108 108),Z6536,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7456 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z558,(R (R Z4660 u56 56) u120 120),Z558,Z558⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5720,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2357 109),(R (R Z6792 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,Z7596,Z3462,Z3462⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5047 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1759,(R (R Z6042 u16 16) u80 80),Z1759,Z1759⟩,⟨(R u49 Z2530 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z997,Z5101,Z997,Z997⟩,⟨Z1821,Z6114,Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z6996,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4152,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u87 Z1198 87),Z5297,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1975,Z6386,Z1975,Z1975⟩,⟨Z2946,(R (R Z7405 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4455 u56 56) u120 120),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1419,(R (R Z5490 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u44 Z2244 44),Z6656,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3260,Z7489,Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4906,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1591 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2420 109),Z6819,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3563,Z7661,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3845,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1065 u23 23),Z5156,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u44 Z1838 44),Z6160,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7078 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z262 8),Z4219,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1286 93),(R Z5352 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2043 8),Z6444,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z3018,(R (R (R Z7423 u16 16) u80 80) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z509 74),Z4527,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u29 Z1480 29),Z5618,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6723,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3327,(R Z7518 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R Z748 u16 16),Z4954,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1654 u92 92),Z5968,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2494 49),Z6843,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3615,(R Z7722 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z1118,(R Z5197 u84 84),Z1118,Z1118⟩,⟨(R Z1870 u108 108),(R (R (R Z6308 u16 16) u80 80) u92 92),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2734,(R (R (R Z7296 u16 16) u80 80) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z300,(R Z4270 u84 84),Z300,Z300⟩,⟨(R u74 Z1343 74),(R Z5381 u84 84),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u109 Z2116 109),(R Z6496 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3042,(R (R (R Z7441 u16 16) u80 80) u92 92),Z3042,Z3042⟩⟩,⟨⟨Z543,Z4595,Z543,Z543⟩,⟨(R u93 Z1498 93),Z5675,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z6778,Z2329,Z2329⟩,⟨Z3399,Z7569,Z3399,Z3399⟩⟩,⟨⟨Z894,Z5007,Z894,Z894⟩,⟨Z1730,Z6000,Z1730,Z1730⟩,⟨(R u113 Z2517 113),Z6892,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4099,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1175 87),Z5248,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1951,(R (R Z6344 u16 16) u80 80),Z1951,Z1951⟩,⟨Z2787,Z7341,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z372 8),Z4347,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1400,Z5447,Z1400,Z1400⟩,⟨(R u44 Z2197 44),Z6548,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u62 Z3175 62),(R (R Z7460 u16 16) u80 80),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z562,(R (R Z4678 u56 56) u120 120),Z562,Z562⟩,⟨(R u93 Z1531 93),Z5733,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),Z6796,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3467,Z7606,Z3467,Z3467⟩⟩,⟨⟨(R Z957 u23 23),Z5067,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1763,Z6054,Z1763,Z1763⟩,⟨(R u113 Z2550 113),Z6947,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,Z5132,Z1001,Z1001⟩,⟨(R u44 Z1826 44),(R Z6126 u92 92),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2591 49),Z7059,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4163,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1212,(R (R Z5303 u56 56) u120 120),Z1212,Z1212⟩,⟨(R u39 Z1987 39),Z6402,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2970 u60 60),(R (R Z7409 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u74 Z497 74),Z4468,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1427,(R (R Z5499 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u44 Z2251 44),Z6676,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u62 Z3267 62),Z7495,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z671,Z4920,Z671,Z671⟩,⟨(R u93 Z1595 93),(R (R Z5839 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u44 Z2441 44),Z6827,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3575,(R Z7694 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5164,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1850,(R Z6252 u92 92),Z1850,Z1850⟩,⟨(R (R Z2653 u56 56) u60 60),Z7110,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z282,Z4234,Z282,Z282⟩,⟨(R u93 Z1299 93),(R (R (R Z5359 u56 56) u84 84) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6456,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z3023 u60 60),(R (R Z7428 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z513,Z4536,Z513,Z513⟩,⟨(R u93 Z1486 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z6736,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,Z7522,Z3337,Z3337⟩⟩,⟨⟨(R Z773 u80 80),Z4965,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5976,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2505 49),Z6850,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3619,Z7733,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1127,Z5209,Z1127,Z1127⟩,⟨(R u109 Z1906 109),(R (R Z6316 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2752 62),(R (R Z7302 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4294 u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1355 u92 92),(R Z5398 u84 84),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2136,(R Z6510 u92 92),Z2136,Z2136⟩,⟨(R u124 Z3080 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z547,(R (R Z4607 u56 56) u120 120),Z547,Z547⟩,⟨(R u29 Z1502 29),Z5692,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3434,(R Z7579 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z905,(R (R Z5017 u56 56) u120 120),Z905,Z905⟩,⟨Z1749,Z6014,Z1749,Z1749⟩,⟨Z2522,Z6927,Z2522,Z2522⟩,Z3677⟩⟩,⟨⟨⟨Z139,(R (R Z4106 u56 56) u120 120),Z139,Z139⟩,⟨(R u87 Z1181 87),Z5257,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1961,Z6350,Z1961,Z1961⟩,⟨(R u87 Z2828 87),Z7361,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4355 u56 56) u120 120),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1404,Z5458,Z1404,Z1404⟩,⟨Z2207,Z6564,Z2207,Z2207⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7466 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z573,Z4691,Z573,Z573⟩,⟨Z1553,(R (R Z5739 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6803,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3495,Z7624,Z3495,Z3495⟩⟩,⟨⟨(R Z962 u23 23),(R Z5075 u84 84),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u39 Z1783 39),Z6064,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2554 113),Z6957,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,Z5141,Z1005,Z1005⟩,⟨Z1830,Z6134,Z1830,Z1830⟩,⟨(R u113 Z2605 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4175 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5321 u84 84),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u39 Z2001 39),Z6412,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z2987 124),(R (R Z7413 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u74 Z501 74),Z4491,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1439 u60 60),Z5592,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u44 Z2260 44),Z6704,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3296 124),(R Z7501 u92 92),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z696 u10 10),(R Z4941 u84 84),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1628,Z5856,Z1628,Z1628⟩,⟨Z2475,(R Z6833 u92 92),Z2475,Z2475⟩,⟨Z3585,(R Z7700 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1099,Z5178,Z1099,Z1099⟩,⟨Z1857,Z6284,Z1857,Z1857⟩,⟨(R (R Z2677 u84 84) u120 120),Z7131,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z292,(R (R Z4239 u56 56) u120 120),Z292,Z292⟩,⟨Z1322,(R Z5366 u84 84),Z1322,Z1322⟩,⟨(R (R Z2082 u72 72) u120 120),Z6470,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z3029 124),(R (R Z7432 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z522,(R (R Z4540 u56 56) u120 120),Z522,Z522⟩,⟨(R u93 Z1490 93),Z5654,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z6740,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3355,Z7533,Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4987 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5984,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z6858,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3635,Z7742,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4051,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1137,(R (R Z5218 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1930,(R (R Z6328 u16 16) u80 80),Z1930,Z1930⟩,⟨Z2770,Z7307,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z356 8),(R (R (R Z4299 u56 56) u84 84) u120 120),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1368,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1368,Z1368⟩,⟨(R u74 Z2171 74),(R Z6520 u92 92),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z7451 u16 16) u80 80),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z554,Z4652,Z554,Z554⟩,⟨(R u29 Z1506 29),(R (R Z5698 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6787 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3455,(R Z7585 u92 92),Z3455,Z3455⟩⟩,⟨⟨Z926,(R (R Z5038 u56 56) u120 120),Z926,Z926⟩,⟨Z1753,Z6024,Z1753,Z1753⟩,⟨(R u49 Z2526 49),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4119,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u87 Z1186 87),Z5267,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1966,(R Z6358 u92 92),Z1966,Z1966⟩,⟨(R Z2916 u61 61),Z7372,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4428,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R Z1409 u92 92),Z5464,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2235,Z6584,Z2235,Z2235⟩,⟨(R Z3234 u61 61),(R (R Z7478 u16 16) u80 80),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R (R Z4695 u56 56) u120 120),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),Z6808,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3503,(R Z7635 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R Z986 u84 84),(R Z5082 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1812 u103 103),Z6082,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),Z6974,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z994,Z5095,Z994,Z994⟩,⟨Z1818,Z6100,Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R Z6991 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z165,Z4144,Z165,Z165⟩,⟨(R u87 Z1195 87),(R (R Z5281 u56 56) u120 120),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1972,Z6368,Z1972,Z1972⟩,⟨(R u113 Z2934 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u74 Z486 74),Z4450,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1415,(R (R Z5477 u56 56) u120 120),Z1415,Z1415⟩,⟨(R Z2240 u108 108),Z6608,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3254,(R (R Z7485 u16 16) u80 80),Z3254,Z3254⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4719 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1582 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),Z6815,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3533,Z7652,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,Z5151,Z1042,Z1042⟩,⟨(R u44 Z1835 44),Z6152,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2616 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z259 8),Z4203,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u29 Z1261 29),(R Z5343 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6432,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z3011,(R (R Z7419 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u74 Z506 74),Z4512,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u29 Z1474 29),Z5603,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),(R Z6720 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3321,(R Z7513 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z745 u16 16),(R Z4947 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1641,Z5958,Z1641,Z1641⟩,⟨(R (R Z2486 u80 80) u108 108),Z6839,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3596,(R Z7709 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3876,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1111,(R Z5193 u84 84),Z1111,Z1111⟩,⟨Z1867,(R (R Z6302 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2713 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4264 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1333 u10 10),(R Z5375 u84 84),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u45 Z2096 45),Z6480,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3034 124),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z539,(R (R Z4576 u56 56) u120 120),Z539,Z539⟩,⟨(R u93 Z1495 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z6771,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3393,Z7565,Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5001,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨(R u113 Z2514 113),Z6875,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3644,Z7775,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4083,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1145,(R (R Z5243 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1945,(R (R Z6340 u16 16) u80 80),Z1945,Z1945⟩,⟨(R (R Z2784 u120 120) u126 126),Z7326,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z365 8),Z4334,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1381,Z5438,Z1381,Z1381⟩,⟨Z2189,Z6538,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7457 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z559,Z4671,Z559,Z559⟩,⟨(R u93 Z1527 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),Z6793,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3463,Z7599,Z3463,Z3463⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5053 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1760,(R (R Z6044 u16 16) u80 80),Z1760,Z1760⟩,⟨(R u49 Z2531 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,(R (R Z5123 u56 56) u120 120),Z998,Z998⟩,⟨Z1822,Z6116,Z1822,Z1822⟩,⟨(R u49 Z2588 49),Z7004,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z189 u72 72),Z4154,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1199 87),Z5298,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1976,Z6388,Z1976,Z1976⟩,⟨(R u62 Z2952 62),(R (R Z7406 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4456 u56 56) u120 120),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1421,Z5493,Z1421,Z1421⟩,⟨(R u44 Z2246 44),Z6660,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3261,(R Z7490 u92 92),Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4912,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1592 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2421 109),Z6820,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3564,(R Z7688 u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z5158,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1845,(R (R Z6236 u16 16) u80 80),Z1845,Z1845⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7080 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z263 8),Z4227,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1287 93),(R Z5353 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2045 8),(R Z6450 u92 92),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z3020 u60 60),(R (R Z7424 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u74 Z510 74),Z4528,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5621 u56 56) u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2313 109),Z6726,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3328,(R Z7519 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z750,Z4956,Z750,Z750⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z5970 u16 16) u80 80),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2496 49),Z6845,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3616,(R Z7724 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1119,(R Z5203 u84 84),Z1119,Z1119⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6310 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u62 Z2742 62),(R (R Z7298 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),(R Z4276 u84 84),(R u39 (R u8 Z304 8) 39),(R u39 (R u8 Z304 8) 39)⟩,⟨(R u74 Z1350 74),(R Z5383 u84 84),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u109 Z2121 109),(R Z6498 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3044,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3044,Z3044⟩⟩,⟨⟨Z544,Z4599,Z544,Z544⟩,⟨(R u93 Z1499 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3422,Z7572,Z3422,Z3422⟩⟩,⟨⟨Z897,(R (R Z5008 u56 56) u120 120),Z897,Z897⟩,⟨Z1733,Z6006,Z1733,Z1733⟩,⟨(R u113 Z2518 113),Z6893,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4102,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1177 87),Z5252,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1953,(R (R Z6345 u16 16) u80 80),Z1953,Z1953⟩,⟨(R u39 Z2801 39),(R Z7345 u92 92),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4352,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1401,(R (R Z5450 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u44 Z2198 44),Z6552,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7462 u16 16) u80 80),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z563,(R (R Z4679 u56 56) u120 120),Z563,Z563⟩,⟨(R u93 Z1532 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2381 u126 126),Z6797,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3488,Z7607,Z3488,Z3488⟩⟩,⟨⟨(R Z958 u23 23),Z5068,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1765,Z6056,Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z6954,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3797,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,Z5133,Z1002,Z1002⟩,⟨(R u44 Z1827 44),(R Z6128 u92 92),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2602 113),Z7060,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4167,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u8 Z1213 8),(R (R Z5309 u56 56) u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u39 Z1996 39),Z6404,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2975 124),(R (R Z7410 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u74 Z498 74),Z4475,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1430,(R (R Z5505 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u44 Z2253 44),Z6680,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u62 Z3268 62),Z7496,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),(R (R Z4933 u56 56) u120 120),(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨Z1606,(R (R Z5843 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u44 Z2452 44),(R Z6829 u92 92),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3579,(R Z7696 u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3855,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5173,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1851,Z6256,Z1851,Z1851⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7120 u92 92),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z283,Z4236,Z283,Z283⟩,⟨Z1304,(R Z5362 u84 84),Z1304,Z1304⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6458,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z3024 u60 60),(R (R Z7429 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z517,(R (R Z4537 u56 56) u120 120),Z517,Z517⟩,⟨(R u93 Z1487 93),Z5642,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),(R Z6737 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,Z7526,Z3339,Z3339⟩⟩,⟨⟨(R Z774 u80 80),Z4979,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5978,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z6853,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3620,Z7735,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1133,Z5211,Z1133,Z1133⟩,⟨(R u109 Z1917 109),(R (R Z6318 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2753,(R (R Z7304 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u87 Z343 87),(R Z4296 u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1360,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1360,Z1360⟩,⟨(R u44 Z2138 44),(R Z6512 u92 92),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3083 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z548,(R (R Z4608 u56 56) u120 120),Z548,Z548⟩,⟨(R u29 Z1503 29),Z5693,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3451,(R Z7580 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z906,Z5024,Z906,Z906⟩,⟨Z1750,Z6016,Z1750,Z1750⟩,⟨(R u49 Z2523 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3679⟩⟩,⟨⟨⟨Z141,(R (R Z4107 u56 56) u120 120),Z141,Z141⟩,⟨(R u87 Z1182 87),Z5259,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1962,Z6352,Z1962,Z1962⟩,⟨(R u87 Z2831 87),Z7362,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4356 u56 56) u120 120),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1406,Z5459,Z1406,Z1406⟩,⟨Z2215,Z6570,Z2215,Z2215⟩,⟨Z3211,(R (R Z7467 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u44 Z574 44),Z4692,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1554 29),Z5742,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z6805,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3496,Z7626,Z3496,Z3496⟩⟩,⟨⟨(R u87 Z979 87),(R Z5076 u84 84),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1789,Z6068,Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z6958,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,Z5142,Z1006,Z1006⟩,⟨Z1831,Z6136,Z1831,Z1831⟩,⟨(R u113 Z2612 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4176 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1229 87),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u39 Z2002 39),Z6416,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z2988 124),(R (R Z7414 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u74 Z502 74),Z4496,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u29 Z1468 29),Z5593,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6713,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3297 124),Z7506,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4942 u84 84),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1629 u16 16),(R (R Z5859 u56 56) u120 120),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2482 u108 108),(R Z6834 u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3586,(R Z7702 u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R (R Z5179 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1860,(R (R Z6294 u16 16) u80 80),Z1860,Z1860⟩,⟨Z2681,Z7137,Z2681,Z2681⟩⟩,⟨⟨Z293,Z4250,Z293,Z293⟩,⟨(R Z1328 u10 10),(R Z5368 u84 84),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2083,Z6472,Z2083,Z2083⟩,⟨(R u124 Z3030 124),(R (R Z7433 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z524,Z4551,Z524,Z524⟩,⟨(R u93 Z1491 93),Z5658,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z6742,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,Z7536,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4991,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5986 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),Z6862,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3637,Z7747,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4055,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1140,Z5221,Z1140,Z1140⟩,⟨Z1936,(R (R Z6330 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2779,(R Z7309 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z357 8),(R (R (R Z4300 u56 56) u84 84) u120 120),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1369,(R Z5411 u84 84),Z1369,Z1369⟩,⟨(R u74 Z2172 74),(R Z6524 u92 92),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z7452 u16 16) u80 80),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z555,Z4656,Z555,Z555⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5704 u56 56) u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2338 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3456,(R Z7587 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z927,Z5042,Z927,Z927⟩,⟨Z1754,Z6028,Z1754,Z1754⟩,⟨(R u49 Z2527 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4123,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u87 Z1187 87),Z5271,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1967,(R Z6360 u92 92),Z1967,Z1967⟩,⟨(R u113 Z2921 113),Z7375,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4431,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1410 u92 92),(R (R Z5469 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2236 u108 108),Z6586,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3235 u61 61),(R (R Z7480 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4696 u56 56) u120 120),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u29 Z1566 29),Z5768,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),Z6809,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3505,(R Z7637 u92 92),Z3505,Z3505⟩⟩,⟨⟨Z990,(R (R (R Z5084 u56 56) u84 84) u120 120),Z990,Z990⟩,⟨(R Z1813 u103 103),Z6084,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2574,(R Z6984 u92 92),Z2574,Z2574⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3769,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z995,Z5096,Z995,Z995⟩,⟨Z1819,Z6108,Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z6992,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z176,Z4148,Z176,Z176⟩,⟨(R u87 Z1196 87),Z5284,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1973,Z6378,Z1973,Z1973⟩,⟨(R u113 Z2939 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 Z488 74),Z4452,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1416,Z5488,Z1416,Z1416⟩,⟨Z2241,Z6614,Z2241,Z2241⟩,⟨Z3258,(R (R Z7486 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4720 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1583 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2411 109),Z6817,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3534,Z7654,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1050 29),Z5152,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z1836 44),Z6154,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2617 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z260 8),Z4211,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u29 Z1266 29),(R (R (R Z5348 u56 56) u84 84) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6436,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z3012,(R (R Z7421 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨(R u74 Z507 74),Z4515,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u29 Z1475 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),Z6721,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3324,(R Z7516 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4948 u56 56) u84 84) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1647,Z5960,Z1647,Z1647⟩,⟨(R (R Z2487 u80 80) u108 108),Z6840,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3613,(R Z7711 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3877,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1114,(R Z5195 u84 84),Z1114,Z1114⟩,⟨(R Z1868 u108 108),(R (R Z6304 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z298,(R Z4266 u84 84),Z298,Z298⟩,⟨(R u74 Z1341 74),(R Z5376 u84 84),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u109 Z2110 109),Z6484,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3035 124),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z541,Z4587,Z541,Z541⟩,⟨(R u93 Z1496 93),Z5671,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z6773,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3395,(R Z7567 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5005,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,Z5996,Z1723,Z1723⟩,⟨(R u113 Z2515 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3647,Z7784,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4086,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1146,Z5246,Z1146,Z1146⟩,⟨Z1946,(R (R Z6341 u16 16) u80 80),Z1946,Z1946⟩,⟨(R Z2785 u126 126),(R Z7332 u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u8 Z366 8),Z4336,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1382,(R (R Z5439 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u44 Z2194 44),Z6540,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7458 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z560,Z4672,Z560,Z560⟩,⟨(R u93 Z1528 93),Z5724,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),Z6794,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3464,Z7602,Z3464,Z3464⟩⟩,⟨⟨Z934,(R Z5057 u84 84),Z934,Z934⟩,⟨Z1761,Z6046,Z1761,Z1761⟩,⟨(R u49 Z2532 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,Z5127,Z999,Z999⟩,⟨(R u44 Z1823 44),Z6122,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2589 49),Z7022,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4155,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u87 Z1200 87),(R (R Z5299 u56 56) u120 120),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u39 Z1983 39),Z6392,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2956,(R (R Z7407 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨(R u74 Z495 74),Z4466,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1424,(R (R Z5495 u56 56) u120 120),Z1424,Z1424⟩,⟨(R u44 Z2247 44),Z6664,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3263,Z7491,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4916,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 (R u87 Z1593 87) 93),(R (R Z5813 u56 56) u120 120),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u109 Z2424 109),Z6821,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3566,(R Z7689 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3850,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z5159,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z6240,Z1847,Z1847⟩,⟨(R Z2651 u56 56),(R (R Z7081 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z267,Z4230,Z267,Z267⟩,⟨(R u93 Z1292 93),(R Z5354 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2048 8),(R Z6452 u92 92),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z3021 u60 60),(R (R Z7425 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u74 Z511 74),Z4531,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u93 Z1484 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z6729,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,(R Z7520 u92 92),Z3333,Z3333⟩⟩,⟨⟨(R Z771 u80 80),Z4957,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1656 u80 80),(R (R Z5972 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2497 49),Z6847,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3617,(R Z7726 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1121,(R (R (R Z5204 u56 56) u84 84) u120 120),Z1121,Z1121⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6312 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2744,(R (R Z7299 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),(R Z4280 u84 84),(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨(R u74 Z1352 74),(R (R (R Z5386 u56 56) u84 84) u120 120),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u109 Z2122 109),(R Z6500 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3051,(R (R (R Z7443 u16 16) u80 80) u92 92),Z3051,Z3051⟩⟩,⟨⟨Z545,(R (R Z4605 u56 56) u120 120),Z545,Z545⟩,⟨Z1500,Z5679,Z1500,Z1500⟩,⟨(R u45 Z2331 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3430,Z7576,Z3430,Z3430⟩⟩,⟨⟨Z900,Z5011,Z900,Z900⟩,⟨Z1735,Z6008,Z1735,Z1735⟩,⟨(R u113 Z2519 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4104,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u87 Z1179 87),Z5253,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1954,(R (R Z6346 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u39 Z2804 39),(R Z7347 u92 92),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4353 u56 56) u120 120),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1402,Z5455,Z1402,Z1402⟩,⟨(R u44 Z2199 44),Z6556,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7463 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z564,(R (R Z4680 u56 56) u120 120),Z564,Z564⟩,⟨(R u93 Z1534 93),Z5737,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,Z6800,Z2382,Z2382⟩,⟨Z3489,Z7618,Z3489,Z3489⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z5069 u56 56) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u39 Z1770 39),(R Z6058 u92 92),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2552 113),Z6955,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1003,(R (R Z5134 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1828,Z6130,Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z7066,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z218,Z4172,Z218,Z218⟩,⟨(R u8 Z1215 8),(R Z5317 u84 84),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u39 Z1998 39),(R Z6406 u92 92),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z2976 124),(R (R Z7411 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u74 Z499 74),Z4488,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1437 u60 60),Z5587,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u44 Z2255 44),Z6692,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3274,Z7498,Z3274,Z3274⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R Z4939 u84 84),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1624,(R (R Z5849 u56 56) u120 120),Z1624,Z1624⟩,⟨(R Z2459 u16 16),(R Z6830 u92 92),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3581,(R Z7697 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3857,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1088 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1854,Z6260,Z1854,Z1854⟩,⟨(R u124 Z2662 124),Z7128,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z290,(R (R Z4237 u56 56) u120 120),Z290,Z290⟩,⟨Z1307,(R Z5363 u84 84),Z1307,Z1307⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6460,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3026 124),(R (R Z7430 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z518,(R (R Z4538 u56 56) u120 120),Z518,Z518⟩,⟨(R u93 Z1488 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z6738,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3351,Z7528,Z3351,Z3351⟩⟩,⟨⟨Z776,Z4980,Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5980,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),Z6855,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3632,Z7738,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3885,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1134,Z5216,Z1134,Z1134⟩,⟨(R Z1920 u103 103),(R (R Z6320 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 Z2754 62),(R (R Z7305 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4297 u56 56) u84 84) u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1362,(R Z5403 u84 84),Z1362,Z1362⟩,⟨(R u44 Z2150 44),(R Z6516 u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3089 124),(R (R Z7448 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z550,Z4619,Z550,Z550⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5694 u56 56) u120 120),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6784 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3452,(R Z7582 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z907,(R (R Z5025 u56 56) u120 120),Z907,Z907⟩,⟨Z1751,Z6018,Z1751,Z1751⟩,⟨(R u49 Z2524 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z4108 u56 56) u120 120),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1183 87),Z5263,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1963,Z6354,Z1963,Z1963⟩,⟨(R (R Z2834 u103 103) u120 120),Z7364,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z4422,Z406,Z406⟩,⟨(R Z1407 u92 92),(R (R Z5460 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2230,Z6572,Z2230,Z2230⟩,⟨Z3216,(R (R Z7474 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4693 u56 56) u120 120),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1556 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),Z6806,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3498,(R Z7633 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u87 Z980 87),(R Z5077 u84 84),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1799,Z6078,Z1799,Z1799⟩,⟨(R u113 Z2556 113),Z6966,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3816,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1007,(R (R Z5144 u56 56) u120 120),Z1007,Z1007⟩,⟨(R u44 Z1832 44),Z6138,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2613 113),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,Z4187,Z244,Z244⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z5340 u84 84),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z2030,Z6418,Z2030,Z2030⟩,⟨Z2992,(R (R Z7415 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u74 Z503 74),(R (R Z4498 u56 56) u120 120),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u29 Z1470 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6715,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3300,Z7507,Z3300,Z3300⟩⟩,⟨⟨(R u74 Z715 74),(R Z4943 u84 84),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1630 u16 16),(R (R Z5865 u56 56) u120 120),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6836 u92 92),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3589,(R Z7704 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3873,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1105,Z5182,Z1105,Z1105⟩,⟨Z1863,(R (R Z6296 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z7139,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4251,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1329,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1329,Z1329⟩,⟨(R u45 Z2084 45),Z6474,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3031 124),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z529,Z4552,Z529,Z529⟩,⟨(R u93 Z1492 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,Z7538,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4992,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5988 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),Z6871,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3639,Z7762,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4075,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1142,Z5235,Z1142,Z1142⟩,⟨Z1937,(R (R Z6332 u16 16) u80 80),Z1937,Z1937⟩,⟨(R (R Z2781 u120 120) u126 126),Z7311,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4312 u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1370,(R (R (R Z5414 u56 56) u84 84) u120 120),Z1370,Z1370⟩,⟨(R u74 Z2180 74),(R Z6528 u92 92),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z7453 u16 16) u80 80),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z556,(R (R Z4658 u56 56) u120 120),Z556,Z556⟩,⟨(R u29 Z1508 29),(R (R Z5713 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6789 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3458,Z7588,Z3458,Z3458⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5043 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1755,Z6030,Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4124,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u87 Z1190 87),(R (R Z5273 u56 56) u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1968,Z6362,Z1968,Z1968⟩,⟨(R u113 Z2927 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4434,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1411 u92 92),Z5472,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2237 u108 108),Z6588,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3237 u61 61),(R (R Z7481 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4708,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1569 29),(R (R Z5770 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6810,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3506,(R Z7638 u92 92),Z3506,Z3506⟩⟩,⟨⟨Z991,Z5090,Z991,Z991⟩,⟨(R Z1814 u103 103),Z6088,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,(R Z6987 u92 92),Z2575,Z2575⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3771,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z996,(R (R Z5098 u56 56) u120 120),Z996,Z996⟩,⟨(R u44 Z1820 44),(R (R Z6110 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2586 49),Z6995,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z182,Z4151,Z182,Z182⟩,⟨(R u87 Z1197 87),(R (R Z5294 u56 56) u120 120),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1974,Z6382,Z1974,Z1974⟩,⟨Z2942,(R (R Z7403 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4454 u56 56) u120 120),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1418,Z5489,Z1418,Z1418⟩,⟨(R u44 Z2243 44),Z6620,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3259,(R (R Z7488 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4905 u84 84),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 (R u87 Z1590 87) 93),Z5801,(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R u109 Z2412 109),(R Z6818 u92 92),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3546,Z7658,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3843,Z35,Z35⟩,⟨(R u29 Z1051 29),(R (R Z5153 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1837,Z6156,Z1837,Z1837⟩,⟨Z2628,(R (R Z7077 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z261 8),Z4215,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1281 93),(R Z5351 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,Z6440,Z2041,Z2041⟩,⟨Z3016,(R (R Z7422 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R u74 Z508 74),Z4518,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u29 Z1477 29),(R (R Z5613 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z6722,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R Z7517 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z747 u16 16),Z4953,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5966,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2490 49),Z6842,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3614,(R Z7718 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1116,(R Z5196 u84 84),Z1116,Z1116⟩,⟨(R Z1869 u108 108),(R (R (R Z6306 u16 16) u80 80) u92 92),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2731,(R (R Z7295 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z299 u72 72),(R Z4268 u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1342,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1342,Z1342⟩,⟨(R u109 Z2115 109),Z6488,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3037,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3037,Z3037⟩⟩,⟨⟨Z542,Z4594,Z542,Z542⟩,⟨(R u93 Z1497 93),Z5673,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z6776,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3397,Z7568,Z3397,Z3397⟩⟩,⟨⟨Z883,Z5006,Z883,Z883⟩,⟨Z1729,Z5998,Z1729,Z1729⟩,⟨(R u113 Z2516 113),Z6889,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3649,Z7817,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4087,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1147,Z5247,Z1147,Z1147⟩,⟨Z1948,(R (R Z6342 u16 16) u80 80),Z1948,Z1948⟩,⟨(R (R Z2786 u120 120) u126 126),Z7334,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z369 8),Z4343,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1383,Z5445,Z1383,Z1383⟩,⟨(R u44 Z2196 44),Z6546,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u62 Z3169 62),(R (R Z7459 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z561,(R (R Z4677 u56 56) u120 120),Z561,Z561⟩,⟨(R u93 Z1529 93),Z5732,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),(R Z6795 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3465,Z7604,Z3465,Z3465⟩⟩,⟨⟨Z936,Z5064,Z936,Z936⟩,⟨Z1762,Z6052,Z1762,Z1762⟩,⟨(R u113 Z2549 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,Z5129,Z1000,Z1000⟩,⟨Z1824,Z6124,Z1824,Z1824⟩,⟨(R u49 Z2590 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z191 u84 84),Z4156,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1201,Z5302,Z1201,Z1201⟩,⟨(R u39 Z1984 39),Z6396,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u62 Z2965 62),(R (R Z7408 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u74 Z496 74),Z4467,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1425,Z5498,Z1425,Z1425⟩,⟨(R u44 Z2249 44),Z6668,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3264,Z7492,Z3264,Z3264⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4917 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 (R u87 Z1594 87) 93),Z5838,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨Z2435,Z6823,Z2435,Z2435⟩,⟨Z3572,(R Z7692 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3852,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R (R Z5161 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,Z6248,Z1848,Z1848⟩,⟨(R Z2652 u60 60),(R Z7084 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z281,Z4231,Z281,Z281⟩,⟨(R u93 Z1293 93),(R Z5358 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,Z6454,Z2067,Z2067⟩,⟨(R Z3022 u60 60),(R (R Z7426 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨(R u93 Z1485 93),Z5638,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,(R Z7521 u92 92),Z3335,Z3335⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4962 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5974,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2502 49),Z6848,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3618,(R Z7731 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1125,(R Z5207 u84 84),Z1125,Z1125⟩,⟨(R u109 Z1905 109),(R (R Z6314 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2751 62),(R (R Z7301 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R Z4288 u84 84),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨(R u74 Z1353 74),(R Z5397 u84 84),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2133,(R Z6502 u92 92),Z2133,Z2133⟩,⟨(R u124 Z3079 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z546,(R (R Z4606 u56 56) u120 120),Z546,Z546⟩,⟨(R u29 Z1501 29),(R (R Z5689 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6781 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3433,(R Z7578 u92 92),Z3433,Z3433⟩⟩,⟨⟨Z901,Z5014,Z901,Z901⟩,⟨Z1736,Z6012,Z1736,Z1736⟩,⟨(R u113 Z2521 113),(R Z6921 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4105 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1180 87),(R (R Z5254 u56 56) u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1957,(R (R Z6348 u16 16) u80 80),Z1957,Z1957⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7348 u92 92),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4354 u56 56) u120 120),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1403,Z5457,Z1403,Z1403⟩,⟨Z2204,Z6560,Z2204,Z2204⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7465 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z565,Z4690,Z565,Z565⟩,⟨(R Z1552 u126 126),Z5738,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2383 45),Z6801,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3493,Z7622,Z3493,Z3493⟩⟩,⟨⟨Z960,(R Z5073 u84 84),Z960,Z960⟩,⟨(R u39 Z1782 39),(R Z6060 u92 92),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2553 113),Z6956,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,Z5139,Z1004,Z1004⟩,⟨(R u44 Z1829 44),Z6132,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2604 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4174 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u8 Z1218 8),(R Z5318 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u39 Z1999 39),(R Z6408 u92 92),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z2986 124),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u74 Z500 74),Z4490,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1438 u60 60),Z5589,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u44 Z2257 44),Z6696,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u62 Z3280 62),Z7500,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4940 u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1627 u16 16),(R (R Z5853 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2469,(R Z6831 u92 92),Z2469,Z2469⟩,⟨Z3582,(R Z7699 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3861,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1095,Z5177,Z1095,Z1095⟩,⟨Z1856,Z6280,Z1856,Z1856⟩,⟨(R u124 Z2668 124),Z7129,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z291,(R (R Z4238 u56 56) u120 120),Z291,Z291⟩,⟨Z1309,(R Z5364 u84 84),Z1309,Z1309⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6462,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3028 124),(R (R Z7431 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z519,(R (R Z4539 u56 56) u120 120),Z519,Z519⟩,⟨(R u93 Z1489 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z6739,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3352,Z7530,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4982,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5982,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z6857,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3633,Z7740,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3886,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1136,Z5217,Z1136,Z1136⟩,⟨Z1924,(R (R Z6326 u16 16) u80 80),Z1924,Z1924⟩,⟨(R Z2757 u56 56),(R (R Z7306 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u8 Z354 8),(R (R (R Z4298 u56 56) u84 84) u120 120),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1365,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1365,Z1365⟩,⟨(R Z2161 u10 10),(R Z6518 u92 92),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z7449 u16 16) u80 80),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z551,Z4651,Z551,Z551⟩,⟨(R u29 Z1505 29),Z5697,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3454,(R Z7583 u92 92),Z3454,Z3454⟩⟩,⟨⟨Z908,Z5028,Z908,Z908⟩,⟨Z1752,Z6020,Z1752,Z1752⟩,⟨(R u49 Z2525 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4118,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u87 Z1184 87),(R (R Z5264 u56 56) u120 120),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1964,Z6356,Z1964,Z1964⟩,⟨(R u49 Z2895 49),Z7371,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4424,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1408 u92 92),Z5463,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2231,Z6580,Z2231,Z2231⟩,⟨(R Z3232 u61 61),(R (R Z7477 u16 16) u80 80),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4694 u56 56) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1557 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6807 u92 92),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3500,(R Z7634 u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u87 Z981 87),(R Z5079 u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1800,Z6080,Z1800,Z1800⟩,⟨(R u113 Z2557 113),(R Z6971 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3821,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1008,Z5147,Z1008,Z1008⟩,⟨(R u44 Z1833 44),Z6146,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2614 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z4188,Z247,Z247⟩,⟨Z1254,(R Z5341 u84 84),Z1254,Z1254⟩,⟨(R u39 Z2032 39),Z6426,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2997 u126 126),(R (R Z7417 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4499 u56 56) u120 120),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u29 Z1471 29),Z5597,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z6716 u16 16) u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u124 Z3309 124),Z7509,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4945 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1631 u16 16),(R (R Z5894 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6837 u92 92),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3591,(R Z7706 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R (R Z5183 u56 56) u120 120),Z1107,Z1107⟩,⟨(R Z1865 u108 108),(R (R Z6298 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2694 49),Z7143,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4254 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1330 u10 10),(R Z5372 u84 84),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u45 Z2089 45),Z6476,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z3032 124),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z531,(R (R Z4574 u56 56) u120 120),Z531,Z531⟩,⟨(R u93 Z1493 93),Z5662,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z6767,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3363,Z7552,Z3363,Z3363⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4997,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5990,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),Z6872,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3641,Z7770,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4079,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1143,Z5238,Z1143,Z1143⟩,⟨Z1940,(R (R Z6336 u16 16) u80 80),Z1940,Z1940⟩,⟨(R (R Z2782 u120 120) u126 126),Z7314,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z360 8),Z4318,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1376,Z5436,Z1376,Z1376⟩,⟨(R u74 Z2182 74),Z6534,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R Z7455 u16 16) u80 80),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z557,(R (R Z4659 u56 56) u120 120),Z557,Z557⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5718,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2356 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,Z7594,Z3460,Z3460⟩⟩,⟨⟨(R Z931 u84 84),Z5046,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1756,Z6040,Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4128 u84 84),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1193 87),Z5278,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1969,Z6364,Z1969,Z1969⟩,⟨(R u113 Z2928 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4446,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,Z5474,Z1412,Z1412⟩,⟨(R Z2238 u108 108),Z6592,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3242,(R (R Z7482 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z618,(R (R Z4717 u56 56) u120 120),Z618,Z618⟩,⟨(R u93 Z1580 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6812,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3525,(R Z7641 u92 92),Z3525,Z3525⟩⟩,⟨⟨Z992,Z5092,Z992,Z992⟩,⟨Z1815,Z6092,Z1815,Z1815⟩,⟨(R u49 Z2576 49),(R Z6989 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37561 ok37561)
