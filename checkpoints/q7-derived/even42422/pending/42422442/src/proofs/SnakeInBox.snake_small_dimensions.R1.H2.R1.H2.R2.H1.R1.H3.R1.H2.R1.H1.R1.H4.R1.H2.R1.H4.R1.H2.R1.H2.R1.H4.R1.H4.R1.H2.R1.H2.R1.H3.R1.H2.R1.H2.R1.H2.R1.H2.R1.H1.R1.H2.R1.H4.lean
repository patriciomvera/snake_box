import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s38804 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 1044942877501489220) (lf 57349)) (node (lf 128104984289417) (lf 1008911876090232848) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 9150539923744552026166) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 792711608869699592) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9740205152082650513412) (lf 3391869) (lf 1153055658179723332) (lf 9740205152082650513412)) (node (lf 105564995944616) (lf 9297978755151535980574) (lf 105564995944616) (lf 105564995944616)) (node (lf 6510223433) (lf 891797947497889800) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 7305793435686459179020) (lf 2007157) (lf 2007157))) (node (node (lf 1225023080250851336) (lf 1008913530189774888) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11511308769138242404392) (lf 9298275998224501112872) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 999917328870719638) (lf 96767426347030) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554793) (lf 8707538824106122330132) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302559) (lf 774706000279355408) (lf 1302559) (lf 1302559)) (node (lf 175926223028284) (lf 9150449847353957941294) (lf 175926223028284) (lf 175926223028284)) (node (lf 17248821471) (lf 15973179448) (lf 17248821471) (lf 17248821471)) (node (lf 3326217) (lf 8560172038198548529174) (lf 3326217) (lf 3326217)))) (node (node (node (lf 873778601320824964) (lf 3457357) (lf 140751448440912) (lf 873778601320824964)) (node (lf 11068316684945203691532) (lf 1008923970718318608) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044945627757707400) (lf 7896161332227578953792) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 130853695979528) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 107213658325008) (lf 8707908152260916215888) (lf 11476787339)) (node (lf 64324987412501) (lf 8265096195010743402526) (lf 64324987412501) (lf 64324987412501)) (node (lf 123159329734856) (lf 738675560435449868) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576181) (lf 5534689832924518449166) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5704687637) (lf 963865983540641827) (lf 5704687637) (lf 5704687637)) (node (lf 2056383) (lf 7084369473998944649260) (lf 2056383) (lf 2056383)) (node (lf 1549291054145634376) (lf 140754333909014) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1711436585126035516) (lf 1098975076034707476) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 417827) (lf 918826688060915728) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 9150548926545760272430) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1130537660042870852) (lf 1990887) (lf 1990887)) (node (lf 3326231) (lf 882802294994272292) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 140750642249784) (lf 10000375941)) (node (lf 130303739076749) (lf 6420241643651337650206) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 9298122893429356281928) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 9076734907762302648328) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112159649513604) (lf 117660831105040) (lf 1153055660864077932) (lf 112159649513604)) (node (lf 1098981675319574692) (lf 7379481348182792060968) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5704933397) (lf 85221681070094) (lf 5704933397) (lf 5704933397)) (node (lf 9298262528114529304756) (lf 1071946880797409294) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10256632915856606773254) (lf 900827140743299136) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499757) (lf 7822338316140471222316) (lf 499757) (lf 499757)) (node (lf 1728715) (lf 1130537657895387172) (lf 1728715) (lf 1728715)) (node (lf 25636552766) (lf 8560226080294565445652) (lf 25636552766) (lf 25636552766))) (node (node (lf 810742502202318980) (lf 1135001672419213328) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111747289221) (lf 9298023803242437673012) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 1044949473161969744) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 7674728330355460833316) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122439) (lf 3375473) (lf 1108019656671526968) (lf 1122439)) (node (lf 11879702671) (lf 7895990176750040891422) (lf 11879702671) (lf 11879702671)) (node (lf 8117504253868195217548) (lf 9298276022413756923988) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317388120144) (lf 7305649320498383061004) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 81604190059559036492267526) (lf 900827138461597726) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12819292311) (lf 9150485872852442087464) (lf 12819292311) (lf 12819292311)) (node (lf 9003002017000365523092) (lf 85222083723284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1117028513516142774) (lf 8560172033800502018062) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 118209782210711) (lf 1117002671837872200) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309023) (lf 8264952088618760306734) (lf 4228309023) (lf 4228309023)) (node (lf 1024093) (lf 15973351579) (lf 1024093) (lf 1024093)) (node (lf 3260675) (lf 96767090032662) (lf 3260675) (lf 3260675))) (node (node (lf 126456052383878) (lf 963869282075574288) (lf 126456052383878) (lf 126456052383878)) (node (lf 8486466154191170060422) (lf 9150593965840568942644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1130537662727225452) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 9003056033251550101540) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 936857585956028486) (lf 548871)) (node (lf 90068884478223274941366282) (lf 954873077803057168) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614661) (lf 9298167919530025418806) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474212521) (lf 1153002877594271752) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13490004103) (lf 3506557) (lf 1071971073811677254) (lf 13490004103)) (node (lf 12282405043) (lf 7896071241543333707806) (lf 12282405043) (lf 12282405043)) (node (lf 663569) (lf 1130531058946473992) (lf 663569) (lf 663569)) (node (lf 68727597867061) (lf 7674737324360576057356) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10134659219) (lf 878307491996762156) (lf 10134659219) (lf 10134659219)) (node (lf 499755) (lf 7527055302971760164908) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 882790749182656534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284712) (lf 7305649324896429572116) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1288063580368977934) (lf 864777994168942608) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 17248559295) (lf 8265042160611307880494) (lf 17248559295) (lf 17248559295)) (node (lf 17248821457) (lf 17181139000) (lf 17248821457) (lf 17248821457)) (node (lf 3293453) (lf 8560181045397803286550) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 130857722839148) (lf 2483101701)) (node (lf 11068532865973856010252) (lf 1135030259721961488) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 630859) (lf 8265105220901695832128) (lf 630859) (lf 630859)) (node (lf 8389501035) (lf 936823494652919816) (lf 8389501035) (lf 8389501035))) (node (node (lf 1155085) (lf 98960543219728) (lf 1153049061915164752) (lf 1155085)) (node (lf 64324987297813) (lf 9150548917749667250206) (lf 64324987297813) (lf 64324987297813)) (node (lf 15034097864) (lf 1130512367516958732) (lf 15034097864) (lf 15034097864)) (node (lf 139104933028021) (lf 8707529813608332689422) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117110136283283) (lf 1116999921649516590) (lf 117110136283283) (lf 117110136283283)) (node (lf 1400987) (lf 9150404810258172526636) (lf 1400987) (lf 1400987)) (node (lf 1549304248956256328) (lf 137999715598372) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 141304224719037) (lf 1044916484390191124) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 29139809902597) (lf 1116985074618007568) (lf 29139809902597) (lf 29139809902597)) (node (lf 42336097181701) (lf 9298276001523035996206) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990851) (lf 936857584546742342) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 1062946280089419812) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 1098987168514752568) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 7379472335485979164702) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 8265096220299510841420) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 1153055654153191432) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112161729912964) (lf 136347495456784) (lf 112161729912964) (lf 112161729912964)) (node (lf 1098981675319459988) (lf 7379508369780556333096) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 7852433429) (lf 1044920335231418382) (lf 7852433429) (lf 7852433429)) (node (lf 8121147447) (lf 891809492772634638) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546515) (lf 963877535526600768) (lf 10671546515) (lf 10671546515)) (node (lf 12953559213) (lf 7896161321232462676012) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 11812429880) (lf 1663131) (lf 1663131)) (node (lf 141304224751809) (lf 8707908119275567382548) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1026919682631049348) (lf 900815587817930768) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670170696942895236) (lf 8265042163909842763828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 1130537660848177232) (lf 15638241445) (lf 15638241445)) (node (lf 3375405) (lf 7674737337554715590692) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 8560181070686570725444) (lf 13355835527)) (node (lf 16040452267) (lf 7084360459103108497438) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898083468) (lf 1130480481410842632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 24696914000) (lf 96766418944012) (lf 24696914000) (lf 24696914000))) (node (node (lf 86871016292486) (lf 954870333990141982) (lf 86871016292486) (lf 86871016292486)) (node (lf 35737953558581) (lf 8265060171711282511912) (lf 35737953558581) (lf 35737953558581)) (node (lf 7986667591) (lf 1130512368053829652) (lf 7986667591) (lf 7986667591)) (node (lf 1112522164304265398) (lf 1071965572495360014) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10134659209) (lf 1008918479804039244) (lf 10134659209) (lf 10134659209)) (node (lf 516127) (lf 7379517380278345973806) (lf 516127) (lf 516127)) (node (lf 14832804045) (lf 135251742646390) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 1044931880640380950) (lf 3326211) (lf 3326211))) (node (node (lf 57728185999397) (lf 864791188308672528) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899528773) (lf 7527136373262611120182) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 135255903395958) (lf 16040911047) (lf 16040911047)) (node (lf 3309881) (lf 1153055656032239652) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1098987172541661254) (lf 1204357)) (node (lf 11745452171) (lf 1135017065582231568) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 8265042170506912530496) (lf 114912455614601) (lf 114912455614601)) (node (lf 1049465172316979368) (lf 7674584199774221926408) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 900812293645844612) (lf 3408255) (lf 1071984267951407174) (lf 900812293645844612)) (node (lf 16308953267) (lf 8265042151815214858270) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 138004682309640) (lf 6510223437) (lf 6510223437)) (node (lf 112434676557187077582389300) (lf 8707800028486463782924) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161207443) (lf 954870334929666092) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 9297942734051098345516) (lf 1564861) (lf 1564861)) (node (lf 6510272585) (lf 1130531059885998102) (lf 6510272585) (lf 6510272585)) (node (lf 140754200461544) (lf 1153011674492731412) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 14966579343) (lf 963857187447488528) (lf 14966579343) (lf 14966579343)) (node (lf 1153027620231151792) (lf 7896125293534955274286) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 942183) (lf 936856485035114564) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 1071971070590451734) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3211609) (lf 135255903567990) (lf 4630618117)) (node (lf 130303739125925) (lf 7084306415907579953182) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 9298167925027583557696) (lf 15772246155) (lf 15772246155)) (node (lf 8389501005) (lf 8560172030501967134728) (lf 8389501005) (lf 8389501005))) (node (node (lf 3020038157) (lf 109955994902544) (lf 140753461968976) (lf 3020038157)) (node (lf 99517816152213) (lf 9298275992726942973982) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 130852286726156) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461525) (lf 7674521152677973508110) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283269) (lf 954870335466537012) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548349) (lf 7822284272944942678060) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 1130512369127571492) (lf 1810643) (lf 1810643)) (node (lf 139104664527037) (lf 7305793440084505690132) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88255274414894044026257412) (lf 819749693805658128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 8264961099116549947444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 1062958374113345606) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 140749300858916) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1098992666072973368) (lf 1006706695)) (node (lf 1433647) (lf 8264916051025648255006) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 9298122895628379537484) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 639588116658765836) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1140973575) (lf 878294296917508126) (lf 1140973575) (lf 1140973575)) (node (lf 65424767508503) (lf 7822239234749645635624) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 138004682358798) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775538391) (lf 130853696028686) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12282224791) (lf 1135014321366990912) (lf 12282224791) (lf 12282224791)) (node (lf 16980091053) (lf 8265105209906579554348) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 108863463579718) (lf 6510321741) (lf 6510321741)) (node (lf 1157563659344150720) (lf 9003074038853966594068) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 12282306695) (lf 1008901980485435408) (lf 12282306695) (lf 12282306695)) (node (lf 6912794631) (lf 8265060178308352278580) (lf 6912794631) (lf 6912794631)) (node (lf 16443547845) (lf 138004683096168) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 1153030367264423972) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3252619) (lf 8707800059272789360708) (lf 1122313)) (node (lf 8781505959783715651726) (lf 7896017198347805163550) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 183623811153990) (lf 738675560167014408) (lf 183623811153990) (lf 183623811153990)) (node (lf 7852679219) (lf 1062946278478807052) (lf 7852679219) (lf 7852679219))) (node (node (lf 783713206178758790) (lf 1008913529518686238) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 66524816023607) (lf 8265096200508301541416) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426780905495) (lf 1130533258775068692) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440295481) (lf 9076734911060837531662) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1302683) (lf 1008922877850550356) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 8264961095818015064110) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 138001863180344) (lf 15101321431) (lf 15101321431)) (node (lf 3482023) (lf 140749300744214) (lf 3482023) (lf 3482023))) (node (node (lf 11342749833) (lf 963870381587218448) (lf 11342749833) (lf 11342749833)) (node (lf 7047028807) (lf 9150449851752004452406) (lf 7047028807) (lf 7047028807)) (node (lf 1892551) (lf 140754334679156) (lf 1892551) (lf 1892551)) (node (lf 3473723) (lf 127555160834104) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 1062963873080770640) (lf 1597575)) (node (lf 24741897609229) (lf 1135019264605519888) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 7896125303430559924288) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 891809492369981448) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 3539327) (lf 1153051260267364422) (lf 5033271307)) (node (lf 31339638579237) (lf 8265060166213724373022) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750363153) (lf 140754333794312) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028083) (lf 1153035863212032012) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3556941843) (lf 1135014320024813612) (lf 3556941843) (lf 3556941843)) (node (lf 2056381) (lf 7822230229749414133804) (lf 2056381) (lf 2056381)) (node (lf 8120967253) (lf 138004682424342) (lf 8120967253) (lf 8120967253)) (node (lf 2072701) (lf 936845489449074708) (lf 2072701) (lf 2072701))) (node (node (lf 1843393) (lf 774711497837576208) (lf 1843393) (lf 1843393)) (node (lf 614467) (lf 8265096203806836424750) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1062957274601717828) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 9003056025554968707094) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 891820483057057848) (lf 9463472261)) (node (lf 103915728511117) (lf 7895963155152276619294) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 7896161336625625464904) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824868412175078228012) (lf 1153030365385375752) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 81000834017446539126980612) (lf 112155286855696) (lf 9076897090125446414440) (lf 81000834017446539126980612)) (node (lf 134702859460773) (lf 7895981175048344272936) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134419) (lf 140754333827084) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040563618513108) (lf 7231862345302922264590) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 47830836371475) (lf 878307492667850806) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389140541) (lf 9298023798844391161900) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 1062939682415673380) (lf 1827027) (lf 1827027)) (node (lf 9445872513899808129212) (lf 7674737328758622568468) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517145063557) (lf 954857684640038928) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713432342661) (lf 7822284277342989189172) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 1130537660177088582) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 1044925280483213348) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3309929) (lf 1108013059601662008) (lf 4764852231)) (node (lf 1360121175480811534) (lf 6715398556030482104350) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 130306960629957) (lf 9150548947436481200212) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877742) (lf 8559955859918876213260) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 25840603750411) (lf 819741998096760862) (lf 25840603750411) (lf 25840603750411)) (node (lf 93696104730989123407855638) (lf 7527172394363048755240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364932) (lf 738675560972320788) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775308983) (lf 936826793187803150) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100615985488019) (lf 954873085252239432) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592303) (lf 6715425586424339398702) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 127555161251944) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 7674584207470803320854) (lf 3162371) (lf 3162371))) (node (node (lf 15503581319) (lf 864790088797028368) (lf 15503581319) (lf 15503581319)) (node (lf 127008023044231) (lf 9150539922645040398388) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 140754334580840) (lf 7986815079) (lf 7986815079)) (node (lf 3522863) (lf 9002947946860493013028) (lf 3522863) (lf 3522863)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 9003056050843736145988) (lf 40134926016521)) (node (lf 106114751766697) (lf 7084369466302363254814) (lf 106114751766697) (lf 106114751766697)) (node (lf 1712209) (lf 85221278416904) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 882782497342423052) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 900827139132686376) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279119913) (lf 9150548923247225389096) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804653068487) (lf 1130538756333289492) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131065) (lf 140753461428238) (lf 8121131065) (lf 8121131065))) (node (node (lf 156136825323532) (lf 1117015865977405536) (lf 156136825323532) (lf 156136825323532)) (node (lf 1581121) (lf 7527136368864564609070) (lf 1581121) (lf 1581121)) (node (lf 6510321745) (lf 127553751547960) (lf 6510321745) (lf 6510321745)) (node (lf 3178761) (lf 1062931982679736342) (lf 3178761) (lf 3178761))) (node (node (lf 15637749897) (lf 900825483422728208) (lf 15637749897) (lf 15637749897)) (node (lf 57729796874309) (lf 7822338321638029361206) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032745) (lf 792710509358055432) (lf 8121032745) (lf 8121032745)) (node (lf 3375425) (lf 135251742343224) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 1062957276011003972) (lf 155653)) (node (lf 1044931881915941000) (lf 1116998268757737488) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7047094345) (lf 9298113876334496874550) (lf 7047094345) (lf 7047094345)) (node (lf 128108608430249) (lf 639585917635510280) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9740205152083120300038) (lf 3416479) (lf 1153056757691367492) (lf 9740205152083120300038)) (node (lf 1466419) (lf 7379562407478526738462) (lf 1466419) (lf 1466419)) (node (lf 663625) (lf 1130512367248523272) (lf 663625) (lf 663625)) (node (lf 68727597867123) (lf 7674728317161321299980) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1225023080250834952) (lf 783720896249823267) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11511308769138242388008) (lf 6641611587432091074604) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1108007568553951382) (lf 138000521674774) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956300009) (lf 9002686729286012026900) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 157232243326990) (lf 783713199668314128) (lf 157232243326990) (lf 157232243326990)) (node (lf 175926223028280) (lf 9298023799943902789678) (lf 175926223028280) (lf 175926223028280)) (node (lf 141302345474257) (lf 16846274616) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178765) (lf 1071964473520586774) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3359055) (lf 130857454403688) (lf 1089541)) (node (lf 11068532865973856059428) (lf 1117010363385823248) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044949476249747592) (lf 8265096213702441074752) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15772246187) (lf 1098975075229401096) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 94562496643088) (lf 1071984268622495824) (lf 13624270987)) (node (lf 31339638464533) (lf 9150539910550412492830) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 96767426265100) (lf 123159329734856) (lf 123159329734856)) (node (lf 134706483601589) (lf 6051198666989325418510) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10182981059645083369476) (lf 1008901980485435427) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466539) (lf 7527091331768779194412) (lf 1466539) (lf 1466539)) (node (lf 1549304248956272724) (lf 96768030367780) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 14020088509751603462204) (lf 882786895388934164) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1351717) (lf 954855485616750608) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 9298122879135705120814) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 1130538759554515012) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 891809494249029668) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 936857579513495608) (lf 11074117765)) (node (lf 130304812884109) (lf 6641602572536254922782) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 9150593976835685220424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 1153035862943596552) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891447050372) (lf 123151745048592) (lf 140753864867956) (lf 918828891447050372)) (node (lf 1098981675319574676) (lf 7822203205952626606120) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 46734814781461) (lf 882790748645785614) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040562678857908) (lf 9002749776382260445198) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10256777031044682629126) (lf 918841539252813888) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389107757) (lf 8265060173910305767468) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 1130538757407031332) (lf 2056403) (lf 2056403)) (node (lf 3129406) (lf 8707800032884510294036) (lf 3129406) (lf 3129406))) (node (node (lf 1026919682631073957) (lf 810743593928343568) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8412670172896167502018) (lf 7527172400960118521908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 1062963871671484496) (lf 15906709733) (lf 15906709733)) (node (lf 3326245) (lf 8560172045895129923620) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3408241) (lf 140753863868472) (lf 13355786375)) (node (lf 16040468655) (lf 8264925058224903012382) (lf 16040468655) (lf 16040468655)) (node (lf 8707800064226900869260) (lf 9150593984532266614870) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 24696946792) (lf 7674584201973245181964) (lf 24696946792) (lf 24696946792))) (node (node (lf 96217938911371) (lf 918821190502998046) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577454263) (lf 9298059825442386935848) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269653250196) (lf 137998641856532) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1117028513516011702) (lf 1071964472983715854) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 118209782145159) (lf 1135017070347386952) (lf 118209782145159) (lf 118209782145159)) (node (lf 516151) (lf 9150395804158429397038) (lf 516151) (lf 516151)) (node (lf 15101305045) (lf 16846274736) (lf 15101305045) (lf 15101305045)) (node (lf 3285391) (lf 882802294054748182) (lf 3285391) (lf 3285391))) (node (node (lf 126456052433030) (lf 1008905279020367888) (lf 126456052433030) (lf 126456052433030)) (node (lf 1035945575395639430) (lf 9298167918430513791028) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1108015261108060268) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 1153049058962374692) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 1044943977013116998) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 963880277192015888) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 7527172407557188288576) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835670185) (lf 792716006916276232) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11342520453) (lf 3539325) (lf 9002947965552190685254) (lf 11342520453)) (node (lf 12148170899) (lf 8265006123018195828766) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 1062934733338279944) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528305913909) (lf 8560181039900245147660) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013707411) (lf 900827139401121836) (lf 12013707411) (lf 12013707411)) (node (lf 516139) (lf 7822203208151649861676) (lf 516139) (lf 516139)) (node (lf 6510272597) (lf 1130511268676403222) (lf 6510272597) (lf 6510272597)) (node (lf 140754200477940) (lf 7674584206371291693076) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10671546511) (lf 900806791724777488) (lf 10671546511) (lf 10671546511)) (node (lf 12953559217) (lf 9150485876150976970798) (lf 12953559217) (lf 12953559217)) (node (lf 1153045214564942032) (lf 17181925432) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244303) (lf 1071965573032230934) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 1099008063262589036) (lf 4630585349)) (node (lf 97318390292645) (lf 1135043453861691408) (lf 97318390292645) (lf 97318390292645)) (node (lf 7181279307) (lf 9150548936441364922432) (lf 7181279307) (lf 7181279307)) (node (lf 68726792478797) (lf 140746615619592) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1140957195) (lf 105557411520528) (lf 9003074071839315427408) (lf 1140957195)) (node (lf 93091568025198314593337380) (lf 9298122870339612098590) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734856) (lf 1044920335097200652) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641205973) (lf 6051207674188580175886) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12147925125) (lf 878307492533633076) (lf 12147925125) (lf 12147925125)) (node (lf 2056363) (lf 9297978762848117375020) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 882795697320525860) (lf 761931) (lf 761931)) (node (lf 141304224653533) (lf 1062930883168108564) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88255274414894044227608610) (lf 1134999473395925008) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115943860034904130) (lf 7084369478396991160372) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1089999768121016514) (lf 1130517868967493702) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3490077) (lf 130853696208932) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 1107994367903711288) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 7527046288075924013086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 9150539935839179931724) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598572) (lf 1153056753664835592) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1171471) (lf 136352529055760) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 7822230227550390878248) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 1130531059349127182) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440148023) (lf 936845489046421518) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12282159251) (lf 1008911876090257472) (lf 12282159251) (lf 12282159251)) (node (lf 16980123837) (lf 8265096202707324796972) (lf 16980123837) (lf 16980123837)) (node (lf 9224371956932425629850) (lf 16845766712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224555201) (lf 9003056024455457079316) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 12282355881) (lf 918829986595848208) (lf 12282355881) (lf 12282355881)) (node (lf 8412670172895966150788) (lf 9150485879449511854132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 140754334384208) (lf 16443613413) (lf 16443613413)) (node (lf 3391789) (lf 8560181053094384680996) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1237127) (lf 3277173) (lf 9002902928456405270596) (lf 1237127)) (node (lf 12819226767) (lf 7379508364282998194206) (lf 12819226767) (lf 12819226767)) (node (lf 5436432399) (lf 1130484879457419272) (lf 5436432399) (lf 5436432399)) (node (lf 202317388120144) (lf 882802293383659532) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 95667109314694) (lf 963857187447791646) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772813353) (lf 9150503887250951602216) (lf 31339772813353) (lf 31339772813353)) (node (lf 5839052823) (lf 1044920335634071572) (lf 5839052823) (lf 5839052823)) (node (lf 2039929) (lf 9076689875064563744782) (lf 2039929) (lf 2039929))) (node (node (lf 1237129) (lf 1117004870861127756) (lf 1237129) (lf 1237129)) (node (lf 12953575607) (lf 7527091332868290822190) (lf 12953575607) (lf 12953575607)) (node (lf 16980353237) (lf 138005219508342) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 1062946279149895702) (lf 3350935) (lf 3350935))) (node (node (lf 57727112224777) (lf 900819985864507408) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 7822284278442500816950) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958119) (lf 138005220016246) (lf 1958119) (lf 1958119)) (node (lf 3326265) (lf 107763951239224) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1107994371796418630) (lf 1597573)) (node (lf 15772016811) (lf 954875276826345488) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 9150485886046581620800) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 1153011673687425032) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1138699) (lf 3441023) (lf 9003056051943247773766) (lf 1138699)) (node (lf 16308920467) (lf 9150485867354883948574) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395921) (lf 1130537656016338952) (lf 53331750395921) (lf 53331750395921)) (node (lf 112434676557187077582258228) (lf 1071971069919363084) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161436819) (lf 1008913530458210348) (lf 14161436819) (lf 14161436819)) (node (lf 1548467) (lf 7084360466799689891884) (lf 1548467) (lf 1548467)) (node (lf 8120967255) (lf 1062934734277804054) (lf 8120967255) (lf 8120967255)) (node (lf 2072827) (lf 96766955814932) (lf 2072827) (lf 2072827))) (node (node (lf 8191210140077751713934) (lf 1008893184392282128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1597507) (lf 8265060175009817395246) (lf 1597507) (lf 1597507)) (node (lf 942187) (lf 1130517868833275972) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 9076734915458884042774) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483200005) (lf 3277145) (lf 17181819056) (lf 2483200005)) (node (lf 103915728511141) (lf 7379454321087469649950) (lf 103915728511141) (lf 103915728511141)) (node (lf 1053954476615417994) (lf 9298276011418640646208) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8389500973) (lf 1153029265873731592) (lf 8389500973) (lf 8389500973))) (node (node (lf 5167521805) (lf 109955995164688) (lf 9076897076931306881104) (lf 5167521805)) (node (lf 134702322573477) (lf 7379472340983537303592) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309199059) (lf 138004682342412) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 1071939184215900174) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954862087049461892) (lf 963877534721294388) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575925) (lf 7896071249239915102252) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 936838892849070116) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131228) (lf 7674728321559367811092) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517413531813) (lf 864785690750451728) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943859833552900) (lf 9297978767246163886132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1130533262130511942) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 882795691481956388) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543577607) (lf 3178857) (lf 1107999865461932088) (lf 1543577607)) (node (lf 1360121175480811534) (lf 9150359766565317345310) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 114912724033677) (lf 9150593979034708475980) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413527748780) (lf 1152999579327774732) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 25840603766799) (lf 878296495940796446) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258007) (lf 8264961092519480180776) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206597) (lf 140747891392526) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775538359) (lf 1107982274886811662) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14429708439) (lf 918844280247222307) (lf 14429708439) (lf 14429708439)) (node (lf 1135012671898681516) (lf 9150593961442522431532) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8389402717) (lf 138001998282822) (lf 8389402717) (lf 8389402717)) (node (lf 141304157438144) (lf 1153051256911921172) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 15503646889) (lf 1116988373152940048) (lf 15503646889) (lf 15503646889)) (node (lf 98531217821732469624815622) (lf 9150503893848021368884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 1130537662458789992) (lf 16443547813) (lf 16443547813)) (node (lf 3408175) (lf 8560226089090658467876) (lf 3408175) (lf 3408175)))) (node (node (node (lf 22541129293831) (lf 3309943) (lf 1071971073677459524) (lf 22541129293831)) (node (lf 97318524526761) (lf 8264952079822667284510) (lf 97318524526761) (lf 97318524526761)) (node (lf 1504246260973486094) (lf 1130493675550572552) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16577896691) (lf 130853696012300) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 1116979577060089886) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136297) (lf 9150539916047970631720) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116164807) (lf 130852286791700) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147449) (lf 1153035863346249742) (lf 8121147449) (lf 8121147449))) (node (node (lf 1269907) (lf 1117009268907638868) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 9150404811357684154414) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 108862053597240) (lf 15101321375) (lf 15101321375)) (node (lf 3514795) (lf 891795194289520662) (lf 3514795) (lf 3514795))) (node (node (lf 15637749925) (lf 1008906378532012048) (lf 15637749925) (lf 15637749925)) (node (lf 4899528713) (lf 9298023804341949300790) (lf 4899528713) (lf 4899528713)) (node (lf 1908841) (lf 140753998405750) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 129754184122424) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 130855843790928) (lf 1204363)) (node (lf 59926403964965) (lf 1008922871206674448) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 8265060184905422045248) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 936845488643768328) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 116561319460899) (lf 140753461887046) (lf 9597722763)) (node (lf 31339638579221) (lf 9150503881753393463326) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436416017) (lf 698136016963354636) (lf 5436416017) (lf 5436416017)) (node (lf 136905641320661) (lf 9003056020057410568204) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5704425491) (lf 810743594935025710) (lf 5704425491) (lf 5704425491)) (node (lf 1564851) (lf 8264952087519248678956) (lf 1564851) (lf 1564851)) (node (lf 8120868937) (lf 1130537656955863062) (lf 8120868937) (lf 8120868937)) (node (lf 1711436585663037532) (lf 1044931880506163220) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 15033958558) (lf 819747494782369808) (lf 15033958558) (lf 15033958558)) (node (lf 680003) (lf 9150539919346505515054) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 1130533261996294212) (lf 1990885) (lf 1990885)) (node (lf 3162391) (lf 9076843001849941131286) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 936856480001851448) (lf 10000343173)) (node (lf 130304007577741) (lf 8264898036627138740254) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 9150539933640156676168) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 8560226073697495678984) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835723) (lf 112163272884240) (lf 1153055660595642472) (lf 112711552835723)) (node (lf 134702859460757) (lf 8264916056523206393896) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309182611) (lf 738675560569667598) (lf 16309182611) (lf 16309182611)) (node (lf 9298276040563618513076) (lf 7305649321597894688782) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 30238650327047) (lf 954870335600754742) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094074925) (lf 7822320301741961707564) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 1130533259848810532) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 8560181044298291658772) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229469349) (lf 963864884028997648) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 7896071253637961613364) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 1130538759688732742) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 1098968476816965668) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3342697) (lf 140753058463800) (lf 4764917767)) (node (lf 166030416928782) (lf 7084333437505344225310) (lf 166030416928782) (lf 166030416928782)) (node (lf 121509793800333) (lf 9298122900026426048596) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040935598) (lf 8707529812508821061644) (lf 16040935598) (lf 16040935598))) (node (node (lf 2080497675) (lf 864777994370547742) (lf 2080497675) (lf 2080497675)) (node (lf 11437512784544503578646) (lf 7822320299542938452008) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990909030104334484) (lf 1130493676355878932) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 135805995245751) (lf 1044913185855307790) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171532435) (lf 963880277192015907) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592287) (lf 7084360467899201519662) (lf 4362592287) (lf 4362592287)) (node (lf 761941) (lf 138004279984232) (lf 761941) (lf 761941)) (node (lf 3187075) (lf 8560027923010472411158) (lf 3187075) (lf 3187075))) (node (node (lf 100067236446342) (lf 900818886352863248) (lf 100067236446342) (lf 100067236446342)) (node (lf 1035945575462789314) (lf 9298113875234985246772) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 130857722667116) (lf 7047274567) (lf 7047274567)) (node (lf 3375413) (lf 9076734923155465437220) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 1153049061109858372) (lf 9740061023700435124228)) (node (lf 97318457409704) (lf 7896026205547059920926) (lf 97318457409704) (lf 97318457409704)) (node (lf 6510223437) (lf 137997836550152) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 936825693676175372) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224988445433233416) (lf 954855485616750627) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524816023593) (lf 9298122875837170237480) (lf 66524816023593) (lf 66524816023593)) (node (lf 122609976533143) (lf 140754333892628) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121032761) (lf 6051207677487115059220) (lf 8121032761) (lf 8121032761))) (node (node (lf 156136825651220) (lf 1135030264486920288) (lf 156136825651220) (lf 156136825651220)) (node (lf 1441187619047702584) (lf 7822284274044454305838) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802128) (lf 138004279394360) (lf 193520556802128) (lf 193520556802128)) (node (lf 3211529) (lf 1098960780235571222) (lf 3211529) (lf 3211529))) (node (node (lf 97318121808009) (lf 918839882200645648) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 8265060179407863906358) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 630578718380752904) (lf 7047028777) (lf 7047028777)) (node (lf 3408193) (lf 17181311032) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 130855038484548) (lf 155655)) (node (lf 1400875) (lf 1135012667535654928) (lf 1400875) (lf 1400875)) (node (lf 5436416009) (lf 8265105215404137693238) (lf 5436416009) (lf 5436416009)) (node (lf 136904835899593) (lf 7674485120582419595272) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9740205152083120300036) (lf 3441021) (lf 8560226107782356140102) (lf 9740205152083120300036)) (node (lf 3691421747) (lf 7527136360068471586846) (lf 3691421747) (lf 3691421747)) (node (lf 794705) (lf 936833943771676680) (lf 794705) (lf 794705)) (node (lf 68727329415221) (lf 8560172032700990390284) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1204243) (lf 878297596391964716) (lf 1204243) (lf 1204243)) (node (lf 516157) (lf 6715398563727063498796) (lf 516157) (lf 516157)) (node (lf 1108003719927611542) (lf 85222217941014) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956283625) (lf 792723704303091732) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 157234323775510) (lf 810734797835190288) (lf 157234323775510) (lf 157234323775510)) (node (lf 175926223011896) (lf 7527172397661583638574) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101305041) (lf 138005084799032) (lf 15101305041) (lf 15101305041)) (node (lf 3195149) (lf 1153029266813255702) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3408207) (lf 1108013063494090856) (lf 872488965)) (node (lf 11068532857727317475340) (lf 1135024762163740688) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044949476249731208) (lf 9150539929242110165056) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 1107982274484158472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 107213926793232) (lf 9003056057440805912656) (lf 13624500363)) (node (lf 64325255864357) (lf 9298113863140357341214) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027423944) (lf 138000521592844) (lf 14027423944) (lf 14027423944)) (node (lf 139104933028069) (lf 792714907807285262) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12147925139) (lf 1008901980485607470) (lf 12147925139) (lf 12147925139)) (node (lf 1466523) (lf 7822239236948668891180) (lf 1466523) (lf 1466523)) (node (lf 1549304248285167688) (lf 138000521789476) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 141304224719085) (lf 891794094777892884) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 29140078370853) (lf 963862685005709328) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 9150593962542034059310) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 140750642962500) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 936845490522816548) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 1044943972181000248) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 6715389548831227346974) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082885) (lf 9298167929425630068808) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 1153049057083326472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112161729912970) (lf 123151745310736) (lf 140753999085686) (lf 112161729912970)) (node (lf 1098977826827436180) (lf 8264925063722461151272) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7852433477) (lf 1130511268139532302) (lf 7852433477) (lf 7852433477)) (node (lf 2023543) (lf 96766553161742) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238822162438) (lf 954868679756505152) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1024061) (lf 9150503889449974857772) (lf 1024061) (lf 1024061)) (node (lf 1728667) (lf 140748495478820) (lf 1728667) (lf 1728667)) (node (lf 25636552766) (lf 9002947938064399990804) (lf 25636552766) (lf 25636552766))) (node (node (lf 1026915284316102788) (lf 819750793317302288) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7822338331541218279556) (lf 7822320306140008218676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 130855843618896) (lf 16443580645) (lf 16443580645)) (node (lf 3162411) (lf 8707745998485074772004) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134610055) (lf 3457393) (lf 140753998102584) (lf 10134610055)) (node (lf 131403519221903) (lf 9150368773764572102686) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 9298167937122211463254) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317388120144) (lf 8707601870102859120652) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 96217938911367) (lf 918841536971112478) (lf 96217938911367) (lf 96217938911367)) (node (lf 16577388695) (lf 7822338313941447966760) (lf 16577388695) (lf 16577388695)) (node (lf 1761367) (lf 1130511268542185492) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 7674737325460087685134) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7896026205551422750854) (lf 954875276826345539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228243487) (lf 9297969756748374245422) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 134152231018612) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 891809493309505558) (lf 3293443) (lf 3293443))) (node (node (lf 1384489) (lf 1116991671687872528) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 9298276004821570879540) (lf 1646665) (lf 1646665)) (node (lf 1908967) (lf 140754334613612) (lf 1908967) (lf 1908967)) (node (lf 3211577) (lf 1153051257985663012) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1062958375522631750) (lf 1106053)) (node (lf 11611234443) (lf 1008916274136809488) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 7822320312737077985344) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425608) (lf 7674521149379438624776) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13490004101) (lf 3359103) (lf 9076734941847163109446) (lf 13490004101)) (node (lf 16308936883) (lf 9150449838557864919070) (lf 16308936883) (lf 16308936883)) (node (lf 5436448841) (lf 1130533257969762312) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 9002902897670079692812) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161191059) (lf 918841537910636588) (lf 14161191059) (lf 14161191059)) (node (lf 417835) (lf 8264925065921484406828) (lf 417835) (lf 417835)) (node (lf 5839167561) (lf 1130512368188047382) (lf 5839167561) (lf 5839167561)) (node (lf 136905708437736) (lf 8560027921910960783380) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14966579351) (lf 918821190502694928) (lf 14966579351) (lf 14966579351)) (node (lf 17248559293) (lf 9298059828740921819182) (lf 17248559293) (lf 17248559293)) (node (lf 843877) (lf 891820488761327684) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 1153030366324899862) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1108015262517346412) (lf 1409392645)) (node (lf 97318390292621) (lf 6420223629252828135454) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 9298122889031309770816) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 7305793433487435923464) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3020005387) (lf 105557613084688) (lf 1153051260938453072) (lf 3020005387)) (node (lf 93091568025198314593337364) (lf 9150593953745941037086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 1062934733606715404) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 792716007318929422) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14295408773) (lf 900818886352863267) (lf 14295408773) (lf 14295408773)) (node (lf 2056347) (lf 7379562415175108132908) (lf 2056347) (lf 2056347)) (node (lf 190221686292554) (lf 1130511269615927332) (lf 190221686292554) (lf 190221686292554)) (node (lf 141304224653501) (lf 1098959680723943444) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88255274378863047984037892) (lf 783720896249823248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 7379517383576880857140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1044943975603830854) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 1098975077108449316) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 140750776483896) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 7822194193255813709854) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871693) (lf 8265105227498765598796) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 6051171644292049518604) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 17043571204107) (lf 138546787147792) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339772796951) (lf 8264952085320225423400) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726246480931749908) (lf 1062934733740933134) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986667575) (lf 1044931880103510030) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 1008913531800387648) (lf 14429642899) (lf 14429642899)) (node (lf 12685058221) (lf 9150539918246993887276) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 107763951951940) (lf 1810525) (lf 1810525)) (node (lf 141304157634784) (lf 9076843000750429503508) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 11745435783) (lf 954858784151683088) (lf 11745435783) (lf 11745435783)) (node (lf 1630279) (lf 9298059832039456702516) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1062977065811017832) (lf 15906676933) (lf 15906676933)) (node (lf 3457325) (lf 1071965573971755044) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 1153030369411907652) (lf 13355901063)) (node (lf 16040583343) (lf 7527082316872943042590) (lf 16040583343) (lf 16040583343)) (node (lf 5436399631) (lf 698140414741495816) (lf 5436399631) (lf 5436399631)) (node (lf 1990771) (lf 936845488912203788) (lf 1990771) (lf 1990771))) (node (node (lf 95668115988618) (lf 963877533244899358) (lf 95668115988618) (lf 95668115988618)) (node (lf 66524279136309) (lf 9298077839840896450600) (lf 66524279136309) (lf 66524279136309)) (node (lf 7986667543) (lf 1130531059751780372) (lf 7986667543) (lf 7986667543)) (node (lf 8121147509) (lf 8560226076996030562318) (lf 8121147509) (lf 8121147509))) (node (node (lf 1220745) (lf 1135019269370642508) (lf 1220745) (lf 1220745)) (node (lf 12953575599) (lf 7822239238048180518958) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 17181925552) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 130853696094230) (lf 3416479) (lf 3416479))) (node (node (lf 57728185999369) (lf 918834384642424848) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 7896071254737473241142) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 17181925614) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 108863462883384) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 140750777352262) (lf 1138823)) (node (lf 15771984011) (lf 1008918473160097808) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035269) (lf 9298059838636526469184) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129196200) (lf 96766150508552) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1006739467) (lf 3473791) (lf 9076843028238220197958) (lf 1006739467)) (node (lf 1089971177462849682) (lf 9298059819944828796958) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5436448785) (lf 1130538755527983112) (lf 5436448785) (lf 5436448785)) (node (lf 112434528969722038816768052) (lf 9002947933666353479692) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7748434236364146507923) (lf 1116999921515298860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 7379508371979579588652) (lf 1548459) (lf 1548459)) (node (lf 8120885321) (lf 1130533258909286422) (lf 8120885321) (lf 8120885321)) (node (lf 2056435) (lf 882802293920530452) (lf 2056435) (lf 2056435))) (node (node (lf 1581215) (lf 1116979577059786768) (lf 1581215) (lf 1581215)) (node (lf 565315) (lf 9150503890549486485550) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1044942876092203076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195157) (lf 1153035863883120662) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3293529) (lf 140753864360052) (lf 4630683653)) (node (lf 97318390243469) (lf 7527028273677414498334) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 7822338331533634011208) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 7674737322161552801800) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217707533) (lf 109964249595920) (lf 1153055658985029712) (lf 42334217707533)) (node (lf 134702322573461) (lf 7527046293573482151976) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 1130537656284774412) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 792723703900438542) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1237015) (lf 1008913530995081268) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 8265006130714777223212) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 1130517866685792292) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131196) (lf 8560172037099036901396) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 95119098552453) (lf 900814488306286608) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747322053) (lf 7379562419573154644020) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 130855172530246) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 891802890870915108) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 140751447654456) (lf 4764803079)) (node (lf 166030416928810) (lf 9297933719155262193694) (lf 166030416928810) (lf 166030416928810)) (node (lf 121510062301325) (lf 9298167931624653324364) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040935654) (lf 666609714423037964) (lf 16040935654) (lf 16040935654))) (node (node (lf 2080514063) (lf 878297595452440606) (lf 2080514063) (lf 2080514063)) (node (lf 11437260579666835947542) (lf 7379562412976084877352) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 121510330671253) (lf 140754333843470) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775440087) (lf 140749300678670) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14429642887) (lf 918844288233209928) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 9298167914032467279916) (lf 1564735) (lf 1564735)) (node (lf 794717) (lf 114361021718608) (lf 794717) (lf 794717)) (node (lf 141303889002688) (lf 792723704437309462) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12282355847) (lf 1135002771930857488) (lf 12282355847) (lf 12282355847)) (node (lf 127008023060679) (lf 9298077846437966217268) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 1130538761970434152) (lf 15369543845) (lf 15369543845)) (node (lf 3457327) (lf 8707800041680603316260) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133315338247) (lf 3342711) (lf 9002947964452679057476) (lf 40133315338247)) (node (lf 106114751783085) (lf 9150395795362336374814) (lf 106114751783085) (lf 106114751783085)) (node (lf 183623811153934) (lf 96767426232328) (lf 183623811153934) (lf 183623811153934)) (node (lf 16443662547) (lf 1098975075497836556) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 1134993975838007326) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953542185) (lf 9298113868637915480104) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211661586583) (lf 138004682407956) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131113) (lf 1153049057485979662) (lf 8121131113) (lf 8121131113))) (node (node (lf 1269899) (lf 1135023667417153620) (lf 1269899) (lf 1269899)) (node (lf 12819226783) (lf 9297978763947629002798) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 138001997414456) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 936831191234314262) (lf 3547567) (lf 3547567))) (node (node (lf 11879653513) (lf 1116992771199516688) (lf 11879653513) (lf 11879653513)) (node (lf 57729259986953) (lf 7896107283534492270646) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032807) (lf 140754334695542) (lf 8121032807) (lf 8121032807)) (node (lf 3522875) (lf 15973351480) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597579) (lf 3375437) (lf 1098992670099800144) (lf 1597579)) (node (lf 59926403964941) (lf 1117009263874179088) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044949476249747652) (lf 9150503900445091135552) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726059) (lf 1044931879700856840) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 86865915133968) (lf 1153055658313941062) (lf 11476770955)) (node (lf 64325255864371) (lf 9298077834343338311710) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223377) (lf 1130484879725854732) (lf 6510223377) (lf 6510223377)) (node (lf 136905641320629) (lf 1153049057351761932) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3556941829) (lf 878307492130979886) (lf 3556941829) (lf 3556941829)) (node (lf 1564843) (lf 9150395803058917769260) (lf 1564843) (lf 1564843)) (node (lf 8120967241) (lf 1107970730551590934) (lf 8120967241) (lf 8120967241)) (node (lf 1711436585663037500) (lf 1062946279015677972) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 303139) (lf 864783491727163408) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 9298113871936450363438) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 130855038312516) (lf 1876163) (lf 1876163)) (node (lf 3211543) (lf 140753461493782) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 1044942872669356088) (lf 11074084997)) (node (lf 103915460010125) (lf 9150341752166807830558) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 9298113886230101524552) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 8707800026287440527368) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835717) (lf 116553870237712) (lf 1153056760107286632) (lf 112711552835717)) (node (lf 134702322458773) (lf 9150359772062875484200) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 96767426281486) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618382004) (lf 7674584203072756809742) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 47830836371463) (lf 1008913531129298998) (lf 47830836371463) (lf 47830836371463)) (node (lf 499765) (lf 8265042159511796252716) (lf 499765) (lf 499765)) (node (lf 2056415) (lf 130852890828836) (lf 2056415) (lf 2056415)) (node (lf 3129462) (lf 9002902902068126203924) (lf 3129462) (lf 3129462))) (node (node (lf 99517413499013) (lf 1008900880973791248) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 8265006135112823734324) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 140750777180230) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 140748494667812) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 140753326932024) (lf 9597689991)) (node (lf 11879702699) (lf 7527055295275178770462) (lf 11879702699) (lf 11879702699)) (node (lf 130305886822541) (lf 9150593983432754987092) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040902830) (lf 1153003977374351372) (lf 16040902830) (lf 16040902830))) (node (node (lf 25840603750407) (lf 878307491057238046) (lf 25840603750407) (lf 25840603750407)) (node (lf 12282388631) (lf 7896107275837910876200) (lf 12282388631) (lf 12282388631)) (node (lf 1098999269653364884) (lf 96767426330644) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 135805189939383) (lf 140747018272782) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782145171) (lf 963880284506996808) (lf 118209782145171) (lf 118209782145171)) (node (lf 532543) (lf 7822230230848925761582) (lf 532543) (lf 532543)) (node (lf 8389369933) (lf 129754184507500) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 8707601875600417259542) (lf 3195139) (lf 3195139))) (node (node (lf 126456052433064) (lf 918833285130780688) (lf 126456052433064) (lf 126456052433064)) (node (lf 963880284776317062) (lf 8265105214304626065460) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 138004683128940) (lf 7986798663) (lf 7986798663)) (node (lf 3391797) (lf 1153035864822644772) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 1153051260133146692) (lf 9740205138888510980100)) (node (lf 105564995961004) (lf 8264961087021922041886) (lf 105564995961004) (lf 105564995961004)) (node (lf 663629) (lf 882790748243132424) (lf 663629) (lf 663629)) (node (lf 16309182643) (lf 1098955282677432332) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389073414974177288) (lf 954870334661230632) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11511308769138242404404) (lf 9150593959243499175976) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 135804116066455) (lf 738675561106538518) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164280) (lf 792716007721582612) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 156136825651212) (lf 1135043458626453624) (lf 156136825651212) (lf 156136825651212)) (node (lf 1441187619047702584) (lf 7896071250339426730030) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345490641) (lf 129752774836280) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260681) (lf 1107967979624529942) (lf 3260681) (lf 3260681))) (node (node (lf 128104984289445) (lf 954868679756480528) (lf 128104984289445) (lf 128104984289445)) (node (lf 7047028805) (lf 9150503894947532996662) (lf 7047028805) (lf 7047028805)) (node (lf 108807751456828358694338600) (lf 7674476113383164837896) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440961) (lf 891820490170613828) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286727) (lf 3195205) (lf 140750643134532) (lf 286727)) (node (lf 3154485291) (lf 918844280247222288) (lf 3154485291) (lf 3154485291)) (node (lf 7047028745) (lf 9150593966940080570422) (lf 7047028745) (lf 7047028745)) (node (lf 136904835899561) (lf 1152999579059339272) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11342520455) (lf 3473789) (lf 8707800060372300988486) (lf 11342520455)) (node (lf 7717969971) (lf 7822284265248361283614) (lf 7717969971) (lf 7717969971)) (node (lf 6510223377) (lf 1044920334828765192) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867093) (lf 1153029266142167052) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 810742495423397932) (lf 1543675923) (lf 1543675923)) (node (lf 499763) (lf 7084333445201925619756) (lf 499763) (lf 499763)) (node (lf 1108007568553853078) (lf 137998776074262) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284712) (lf 7231862348601457147924) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 157234323775502) (lf 819741997224149008) (lf 157234323775502) (lf 157234323775502)) (node (lf 12953575601) (lf 7896107279136445759534) (lf 12953575601) (lf 12953575601)) (node (lf 17248821469) (lf 138005219033144) (lf 17248821469) (lf 17248821469)) (node (lf 3244301) (lf 7674737329858134196246) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 140753059053672) (lf 1409359877)) (node (lf 11068532865973856059404) (lf 1117015860944044048) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1663051) (lf 9298113881832055013440) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 140749300629512) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 107214061027344) (lf 9076843033735778336848) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 8265105202209998159902) (lf 64325255864341) (lf 64325255864341)) (node (lf 15034097868) (lf 85221546852364) (lf 15034097868) (lf 15034097868)) (node (lf 139104933028053) (lf 8559955861018387841038) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295408787) (lf 1008913530592428078) (lf 14295408787) (lf 14295408787)) (node (lf 2056371) (lf 8264961094718503436332) (lf 2056371) (lf 2056371)) (node (lf 1549304248956272712) (lf 90170355810340) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 141304224719069) (lf 936830091722686484) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 24741763391493) (lf 1008898681950502928) (lf 24741763391493) (lf 24741763391493)) (node (lf 46734412161093) (lf 9298167915131978907694) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 140754334285892) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 1044931881579905060) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 130855171833912) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 7084324430306089467934) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323595) (lf 9298276015816687157320) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 1153051256106614792) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891447050372) (lf 123158389325840) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 9150368779262130241576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704818709) (lf 1130512367651176462) (lf 5704818709) (lf 5704818709)) (node (lf 8121147479) (lf 882802293517877262) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777044239291965446) (lf 954870336271843392) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559221) (lf 9298077842039919706156) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 140754334023716) (lf 2056395) (lf 2056395)) (node (lf 141304224751841) (lf 1153035863748902932) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1026919682362613892) (lf 864786790262095888) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412634141899923931268) (lf 7896107282434980642868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 138004682899536) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 1153029267752779812) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1171591) (lf 3482023) (lf 7674737355146901635140) (lf 1171591)) (node (lf 11745452175) (lf 9297942726354516951070) (lf 11745452175) (lf 11745452175)) (node (lf 8707854107422429315212) (lf 9298276029010826690656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 24696946768) (lf 1153011673955860492) (lf 24696946768) (lf 24696946768))) (node (node (lf 783713206178758790) (lf 954849988058832926) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1107989974220161174) (lf 7896125290236420390952) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5839151175) (lf 891797948303196180) (lf 5839151175) (lf 5839151175)) (node (lf 1117028512710705334) (lf 8560181040999756775438) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1237141) (lf 954875284275494988) (lf 1237141) (lf 1237141)) (node (lf 516143) (lf 7084369475098456277038) (lf 516143) (lf 516143)) (node (lf 16980386013) (lf 138005085290612) (lf 16980386013) (lf 16980386013)) (node (lf 3318163) (lf 936845489583292438) (lf 3318163) (lf 3318163))) (node (node (lf 31338833158153) (lf 1135006070465789968) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 7379562420672666271798) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 138005085798516) (lf 16577847527) (lf 16577847527)) (node (lf 3277113) (lf 140753461608484) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 130855172702278) (lf 1138821)) (node (lf 15772000427) (lf 1117002666804314128) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 7896107289032050409536) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425576) (lf 792723703497785352) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13490266249) (lf 3383707) (lf 1153035867104346182) (lf 13490266249)) (node (lf 12282388627) (lf 9298023791147809767454) (lf 12282388627) (lf 12282388627)) (node (lf 44535388905489) (lf 130852286693384) (lf 44535388905489) (lf 44535388905489)) (node (lf 112434676557187077582389332) (lf 8560226075896518934540) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013723795) (lf 954857684640227372) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371881738282) (lf 9150368781461153497132) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8120885333) (lf 1044920335768289302) (lf 8120885333) (lf 8120885333)) (node (lf 140754200477928) (lf 8707601874500905631764) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12819095695) (lf 954849988058529808) (lf 12819095695) (lf 12819095695)) (node (lf 17248559281) (lf 7822338317239982850094) (lf 17248559281) (lf 17248559281)) (node (lf 942181) (lf 1130512371275055172) (lf 942181) (lf 942181)) (node (lf 3408145) (lf 8560226081394077073430) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 140753327489132) (lf 2483134469)) (node (lf 95119232770189) (lf 6715371534432717832222) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 9150593972437638709312) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 7674728314962298044424) (lf 7315693613) (lf 7315693613))) (node (node (lf 5167489035) (lf 107215269134352) (lf 1108016364176457808) (lf 5167489035)) (node (lf 93091568025196665124454420) (lf 9298167906335885885470) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 1130533258238197772) (lf 5839167571) (lf 5839167571)) (node (lf 136905641074869) (lf 7305586271203111387150) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295670933) (lf 918833285130903604) (lf 14295670933) (lf 14295670933)) (node (lf 9224227824150015983770) (lf 7527136367765052981292) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 891802896575283236) (lf 1827037) (lf 1827037)) (node (lf 141304224522429) (lf 140747420925972) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88255274414891845003001860) (lf 810742494416699408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 7527091336166825705524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 1130531063107223622) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 1107982276363206692) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3539297) (lf 1044949469739221048) (lf 1105927)) (node (lf 8707709976289488437388) (lf 7895981169550786134046) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301381) (lf 9150548943038434689100) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930401964) (lf 792711609138135052) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 17043571204103) (lf 138551552344080) (lf 17043571204103) (lf 17043571204103)) (node (lf 34638441930775) (lf 9150395800859894513704) (lf 34638441930775) (lf 34638441930775)) (node (lf 134704470319301) (lf 130852286742542) (lf 134704470319301) (lf 134704470319301)) (node (lf 113038991888536552793096246) (lf 1062946278613024782) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10671546503) (lf 1135012667535679552) (lf 10671546503) (lf 10671546503)) (node (lf 16980091061) (lf 9298113870836938735660) (lf 16980091061) (lf 16980091061)) (node (lf 6510321749) (lf 138001864065092) (lf 6510321749) (lf 6510321749)) (node (lf 141304157634752) (lf 1153049057888632852) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 15503581353) (lf 963865983540641808) (lf 15503581353) (lf 15503581353)) (node (lf 5839069255) (lf 7822338320538517733428) (lf 5839069255) (lf 5839069255)) (node (lf 15906676901) (lf 1130533264412213352) (lf 15906676901) (lf 15906676901)) (node (lf 3506477) (lf 9002902910864219226148) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1630343) (lf 3342709) (lf 8560226106682844512324) (lf 1630343)) (node (lf 16040452239) (lf 7822230222052832739358) (lf 16040452239) (lf 16040452239)) (node (lf 5033746447) (lf 1130485978969063432) (lf 5033746447) (lf 5033746447)) (node (lf 7986913395) (lf 1044931879969292300) (lf 7986913395) (lf 7986913395))) (node (node (lf 95668115988614) (lf 1008893184392585246) (lf 95668115988614) (lf 95668115988614)) (node (lf 35737953558569) (lf 7896161319033439420456) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426781003847) (lf 1062934734143586324) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147497) (lf 1071971070053580814) (lf 8121147497) (lf 8121147497))) (node (node (lf 10067542152) (lf 963886881576763476) (lf 10067542152) (lf 10067542152)) (node (lf 12953575583) (lf 7896026214343152943150) (lf 12953575583) (lf 12953575583)) (node (lf 1135030266232471756) (lf 107762541953080) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3449251) (lf 1107982275423682582) (lf 3449251) (lf 3449251))) (node (node (lf 11879653541) (lf 954863182198259728) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 8265006136212335362102) (lf 5436416071) (lf 5436416071)) (node (lf 2023655) (lf 1130538762775740532) (lf 2023655) (lf 2023655)) (node (lf 3391803) (lf 114361021104184) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1044949474571255888) (lf 1204359)) (node (lf 1417261) (lf 1117004865827602448) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 7822338327135587500096) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020815994978472) (lf 882802293115224072) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 2885787659) (lf 3506559) (lf 1153049061244076102) (lf 2885787659)) (node (lf 1482805) (lf 7896125284738862252062) (lf 1482805) (lf 1482805)) (node (lf 6510223433) (lf 140747891343368) (lf 6510223433) (lf 6510223433)) (node (lf 112434676557187076642734132) (lf 9076734909961325903884) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1220629) (lf 1135001672419401772) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 7527082324569524437036) (lf 1548443) (lf 1548443)) (node (lf 6510256201) (lf 130852286808086) (lf 6510256201) (lf 6510256201)) (node (lf 2056427) (lf 891809493175287828) (lf 2056427) (lf 2056427))) (node (node (lf 1843359) (lf 1134993975837704208) (lf 1843359) (lf 1843359)) (node (lf 581699) (lf 9298077843139431333934) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1130531062973005892) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 8707908120375079010326) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3342681) (lf 140753998577782) (lf 4630814725)) (node (lf 130304007577765) (lf 7822176178857304195102) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 7896125307828606435400) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 8560181037701221892104) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167751181) (lf 112155286593552) (lf 1153056758496673872) (lf 5167751181)) (node (lf 103915996881045) (lf 7822194198753371848744) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 140747891376140) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 738668407972724750) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 30238650327059) (lf 1135006070465912884) (lf 30238650327059) (lf 30238650327059)) (node (lf 532541) (lf 9150449846254446313516) (lf 532541) (lf 532541)) (node (lf 1810587) (lf 1044925283906158628) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345000124) (lf 8707745989688981749780) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905692598437) (lf 918828887084204048) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840344261) (lf 7527136372163099492404) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 138004682817606) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 936838887815708708) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543626759) (lf 3260777) (lf 1099005860212703288) (lf 1543626759)) (node (lf 166029410254862) (lf 6641611579735509680158) (lf 166029410254862) (lf 166029410254862)) (node (lf 130306155323533) (lf 9298276018015710412876) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 7674512144379207122956) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3154255887) (lf 810734798842003486) (lf 3154255887) (lf 3154255887)) (node (lf 11437512784544570728498) (lf 8265006128515753967656) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 134704470204565) (lf 698140415546802196) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775440055) (lf 891790796243009550) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14429905047) (lf 954873077803057187) (lf 14429905047) (lf 14429905047)) (node (lf 4362592311) (lf 9298276000423524368428) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 138002669371472) (lf 6241820749) (lf 6241820749)) (node (lf 1157563659344150720) (lf 7305649325995941199894) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 15503646895) (lf 819754091852234768) (lf 15503646895) (lf 15503646895)) (node (lf 118210990497927) (lf 8265096207105371308084) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 140753058881640) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 1071971071529975844) (lf 3506479) (lf 3506479)))) (node (node (node (lf 22541129293829) (lf 3424633) (lf 1153035866970128452) (lf 22541129293829)) (node (lf 106114751783081) (lf 9297969747952281223198) (lf 106114751783081) (lf 106114751783081)) (node (lf 183623811121166) (lf 138000521560072) (lf 183623811121166) (lf 183623811121166)) (node (lf 16443662515) (lf 140749300662284) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898505) (lf 1135014319085289502) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524816023605) (lf 8265105207707556298792) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116164759) (lf 1130537656821645332) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306077753) (lf 1108016359747272718) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 156134677839884) (lf 1135024762163740739) (lf 156134677839884) (lf 156134677839884)) (node (lf 864796144030826654) (lf 7379562416274619760686) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 138002668585016) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 1044917583901818902) (lf 3383707) (lf 3383707))) (node (node (lf 15637815465) (lf 1135007169977434128) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 9150485880549023481910) (lf 5436416069) (lf 5436416069)) (node (lf 8121032777) (lf 5534653800828964536328) (lf 8121032777) (lf 8121032777)) (node (lf 3350935) (lf 134152230699064) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597587) (lf 3391821) (lf 1107999869354557520) (lf 1597587)) (node (lf 59926403915789) (lf 1135023662652096528) (lf 59926403915789) (lf 59926403915789)) (node (lf 936859236700815496) (lf 9298077853035035983936) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943819) (lf 1062946278210371592) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 107212987154448) (lf 1153056757825585222) (lf 13624254603)) (node (lf 29140480991253) (lf 7896161313535881281566) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 698140415009931276) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576213) (lf 1153055654421626892) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704425477) (lf 954870335063883822) (lf 5704425477) (lf 5704425477)) (node (lf 1564827) (lf 9297969755648862617644) (lf 1564827) (lf 1564827)) (node (lf 12691900407449786155080) (lf 1130538756467507222) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 1711436585662906428) (lf 130853696077844) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 352291) (lf 900812289282998288) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 8265105211006091182126) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 138004682801220) (lf 1925351) (lf 1925351)) (node (lf 3277079) (lf 96768029556772) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 1062957271447273528) (lf 13221568645)) (node (lf 130304812884133) (lf 9297915704756752678942) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 9150548940839411433544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 1071971069650927624) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 94567463469188) (lf 116561319460880) (lf 1108016366055506028) (lf 94567463469188)) (node (lf 846776247694688404) (lf 9297933724652820332584) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1744981) (lf 138000521609230) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 8560027918612425900046) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 47832447049751) (lf 1135007169977540662) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 9150485875051465343020) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 138004682539044) (lf 1826971) (lf 1826971)) (node (lf 25636552766) (lf 1153030366190682132) (lf 25636552766) (lf 25636552766))) (node (node (lf 125906229502117) (lf 1116987273641295888) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 9150449850652492824628) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 140754334302278) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 7305793448880598712356) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 17181818936) (lf 10134560903)) (node (lf 12819243183) (lf 7822203200455068467230) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898132676) (lf 9298167936022699835476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315726417) (lf 792723703766220812) (lf 7315726417) (lf 7315726417))) (node (node (lf 3154370575) (lf 900806791725080606) (lf 3154370575) (lf 3154370575)) (node (lf 16577388723) (lf 8265042157312772997160) (lf 16577388723) (lf 16577388723)) (node (lf 1098995421161226388) (lf 138000521658388) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1117028513516142806) (lf 7305793436785970806798) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 100615985488007) (lf 1008916280780783688) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309039) (lf 7896017207143898185774) (lf 4228309039) (lf 4228309039)) (node (lf 761933) (lf 138004548419692) (lf 761933) (lf 761933)) (node (lf 3219847) (lf 1071946881334280214) (lf 3219847) (lf 3219847))) (node (node (lf 126455515512966) (lf 954862082686615568) (lf 126455515512966) (lf 126455515512966)) (node (lf 1035937878814244998) (lf 9298122882434240004148) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 1099008061853302892) (lf 16040927463) (lf 16040927463)) (node (lf 3424565) (lf 8707908128071660404772) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605864921497911300) (lf 3375485) (lf 140753461870660) (lf 79791760605864921497911300)) (node (lf 105564995961000) (lf 9150404802561591132190) (lf 105564995961000) (lf 105564995961000)) (node (lf 5436448785) (lf 1130511267736879112) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 140746884055052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1225023080250851340) (lf 963877533915988008) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11511308765289750364200) (lf 9298167911833444024360) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1108007568553951430) (lf 1130493676490096662) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956300021) (lf 7674521155976508391444) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1279072875734794252) (lf 756691601501437968) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1441187619047702584) (lf 8265006131814288850990) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321425) (lf 138004547862584) (lf 15101321425) (lf 15101321425)) (node (lf 3293449) (lf 140747555143702) (lf 3293449) (lf 3293449))) (node (node (lf 128104447385737) (lf 963875879145439248) (lf 128104447385737) (lf 128104447385737)) (node (lf 4899512329) (lf 8265096208204882935862) (lf 4899512329) (lf 4899512329)) (node (lf 136904835915977) (lf 1152998479547695112) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506497) (lf 936856486444400708) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p38804 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10248a781df03de4634039807500e205bc32d8d191ebe3ba47c151af84c2098c759516b800e014c7b6800700a601447568eeb84de196a774c01b001e013c2f8839f07c6065c76b82df09e60cbc2a58ee90ad2129a774c01b001e04cc14b834f22d610d42b74ed785ce140c14484b102651f9e02385d3057a071a269c10b2375133e26784d30a950f762bb819a800f0f7402a8051009e47947648ee904c617ac8f581e303be3b9c1728ed71dd6176437880068ec717940f0400780aa01440278ec923d63b9c8d7807300ea001c00081ef1d763b5c2da85fd10aa215c3af87630f7a1f9c0d68301042e0de413e51eb8bca07dc0ef51b185ca46c28f4c4bf07914796027818b23ca098407751e78142099c07351e587ba46fc1378055201d478e367858f0bf947862e2860ea3bf006c07451dd85220cba8e6c56908c9472e357870c99a31ddc0c143dd87ba17c466850a7a14e413c3779052a14f1bec37990a68fcb47043f243dda3960f7407c8051009e463413091cca39717c466891caa3b70d3c1a881c8a3970f7407c80511d96013c8e5918ca3b31d8c419852487bb0f742f8804f231a33461cf804f19a13bde2f88ea7873e33460ab83e287bb0f742f882631d4e3bdc6684ea78be20e7c02783e309fa0f7477b85f1009e46b4753815723193a9e039807500a2055c0278ea703c13c7e19a90de9d4f059c7534ef784c246fa1eec051009e3c7c65f8cbd1dee0f747634ef780a23c7c2f88075073e013c8d683e31d9a139427e8ed30dde059c77b8ea49e3f17c402791bf236609bc2048f1f2009454e1bc819aa063217c3f34f1f809e17c41cf83e3237e09bc27e84e5009e46b403a816722a63fd478f90310de23bda8a9cf1b1fe2454c81251d7873a012c01051d58962152a8e9c2b305720cba1eec409073e46cc1ee85970b3e13ec27a91d30a961114219800f078d474e2c2844f09454746205915ea39f173422c83caa39b098c7775159800a00048ac479590fa1e528e5c26f203547261a3819a90db1d9c4364cd180a24722667ccd1199e152a8e4c04f2366102477151c7a38221528e2c5d500960f1a8e1c84310193bde2638ef6a2b3048c8ac8524a38321f43de51bf831603b28d8c6730dc946b6207915f8bc646ca3e1c10b065d1dae3b587c2814f05d4053425f84be09741975153898e1bcc77bc0b322bd3b6e292915b07613a9e05982631dee46c476d91ad1d4d3bde8a98ef6a37b217c41951bb8cee0a528dcc0a301d146de1538bd8a36b0e7c1ee4eb184c23ac28d9c39f07bd46861cf91a0a36309840f781f71d7d46be07c836300aa01448d251ad854645aa8d5c2b30ba619dc360519b836a0082413c5e90ca91dc63b8882708e51ebe8cd87aea35311cc8d3d1730f691dde3bb87aea34b11dc3a190fba1f6209a8d1c6190ca9454e37785d922a546862f883dea33f17bc0f0519d841609cc138519b911e21128ccc127025a00828cbc56909b5208e2aa84730eee208a8cac39f07c5464e8b7857aa32319f40898294a31f0e7c2f883e2a31b17c40f1518b832a28ea8c4c19514a1461e2b2849f08c146160ca8c308f0f21c43c35183911e208a3cbc85f0f2d2176438885ca30319cc35c517f8aca11828acd1590f2945f62b3834f22f71c4c39c517990fa201a8bbc5f103c145d63c98846a2e71dc441347cb91061f2a3bbc77722e321142bd516f9102211a8b6c277072145ae0048007000217041d781af22d3203442187c0a2cf15b42335165869244b28b1c6270cd545863058424a2bf002400083ad22bb14948adc80722b321f441851578fbe21e43d347a5908e1db63b687a502f54556305870ea2a7002400085b3075e17f48a8c80710fa21528a7c17102ea03a28a6c689067e1c7a8a5c6c9228122364468666a2931f7c43c8884a28f17843065145841619148a1c1b7048d185e2cb86e08c2b18542cb8616a28317e489a513f8b42169432a513d8b2e166432a513ba1a6222289cc0a90c4e44b289bc5e70dc144d639e91338cd22236446888f10c144c68888633110e199c432c77110c944461a09110a25f438c43f5123867a448a896c20b049544ae217854aa2531c4c1a886470e75449e2fc8668a24b0174048800f01d1448e2b086890e3d44863b8879101fd1f163fd879391061e923b9c7730f251d6e3ad87c50411447e0d9834d048944763fd87dd91061f7288dc3a10746152a88cc8b50041445e05e81bd0499445608b868109b9444e3198226a22315843198720a21f0a24885510d81aa43c2885c20b069a0cba884c56102f5441e44087faa20b092c881c1b304fd44062b0871e8cbb17441e4465b8cb6167c32e50ff81aa43a2076c0ed002a03ba428c89910030df43bac77510011f663ba87d88b2b1d6c4288594a1fb43e43a150fb90ce225287cc8950fab219c3ea47d1911e1f42084c109004143de25884dca1eb199c39088631103220c44050f380ba03a2878c35b070243be0c390ed8ff243ae44787aea1d30da43a190e7830e439644b87b7909a1eda871c88f111943861a68246a1bf0d7486ec74321b70e0486cc88d111e1fe286bc35921ab0cdc1c080b10ffe05f4869c7730f554346058817d219f03fc866c7a511061e3a865d0cb168a02cc4df50cb816202dc50b4385890a15ea1c1c385060a0e0a864c555066e05ea863c42d08bd) (ReplayFast.packedGroup 6 0x4a540428fd28c27041c11cc4c7006a048a116c4c90a49051e33986de810b01840358e111f6e3f24027800d002e005469a8d331eb2021490a861302de107c27585c700ce051c75e86eb01e63e94731822d017e030411c823b076a112c099829710663f6c95c82d11032204440b884310f6217c3f4882f0f3e4a7417e48338bca006438092b50582077433d82630c4a16aa3cdc4f105a249ba309cfc9242a3d647088fb70f363f6c94681478bca4b12042ce111f6e3f2490a80851f923d64275804f00ce3af430a928d1fb6141495c82d1102e2fd442f81d50f3e2e1c0698146810b3d6402780190bca4ab430986eb010a3f643808fdb0f370b44952408589d60e5c0428525106220cc417887d10be21ec43488170efa1e6c1e9808300fa16342c880030d2a0bac0a252ad8b8e17147e092ad1fb1138e1cf85e308260f7a26fc4df0a62138a970c7a10fee20da96fc6d90a0920561ce83c88f171e2c40a52dd8a8214ec27f52db84a209ea96cd2411d794b5e27583d2a5ab166c36f52d3806a131c08383b1028a2014968c87b0f354b06020813290e70e7402292c08d9f206443986cea59f17943074807900e131c43e88310a514b360838144a597062c07452c984c247aa963c5a300414b1630786150b8e107a961c80710fa1dec04052c188ba0f1a95fc45b0896152a95ec4f30a954aee02080c0a573015494952b78e4a1d3a95ac2df05c60cba959c40b0c214ab602992aca54b17749524873908621ca958c5c303ca183a436c5e10c1d2036436880ca55f178c20585c70c254ab6015927f2557486c03e52a580aa0e5c27592a507a54aa604d80ea845b010404e822d017d4a9e2cd860ea54b204440b887b10be1de43cf807d00060512908c01b018d021625f92108107020c0008084a547186432c5281a5021922950c6730e4a1ae2908c4c509923f049088f0aa53f084c197521ba436201a94ec5250a4e051c2a7835b1dd14a6e015927ea52b4a547e952998bca4a5e0fb860ea52b3f5c9488fa4a5270e5c2ee84e907a54a4613191eaa51f01240b7528d8e063f7240dc81b00c2384240dc81b251707b47db481b880e01bc9458fc90bb60e5c02780810f021fdc40d83d300d613ac7ac528b9f92009c78585db072e013c7db86fb24aa214c43d881107a613ac0b38f58a51308e4116832ea50f14ec22f45af801a00542d78fd50b6608ec7e0845d01854a162d785fca507192c940c5a50d7149fe1ca85bd098a0ec290ac1f71f49141e1cf840d2429141628285390a0d468603791a0a4fb12c4281527b8ce617442d55279898e0ec2937d26d24de051232ec39d0cb949de02981450006020293ac041245d49ce01480251cc549c61cb83d3028649be9328816a4db177427883d2a4d7495402a926990b202043bfc8430efd499e2f6806307c147fe0ce91fe90e31ae414686528f1721c43c543db873e0f6a932c85f0f3d0b2603483de858b0b2418982c4a4c743940c2517780de45da930c1530aea140a92fc4150b8e183292ed25d17820d0c589525d86720ccc19a8b1e8d87010c0e046bd81aa035c51646538d86166c35e464f8ca61664327525b893e15942345259910e1f3643387cca4af1a243458c26a4ab176c2fe52538baa0722928c4d10a95493e04d80bea49b19cc35d4e918ce6174435d40b5816a3a42925d24524964932924c48924914936922904ea4971be4852524981ae3bba923d0fd04b13a6e37d86f91d3506b60ce802f043e06b2922c6fb0dea4142921c673226d490604d80e6a47f1c4c3a846e78a7a0cba371c6e30b421b9a906c30f241a21fa91ec5ef03c546be1b691aea47703ac106809b049948e61ce85630aca0f2a91bc8990feb0c3c40187f4a46b224c3f1c8790fc548ce123824f041a0302918c6e10dbe0b94280522f81360302916c175018148ae259867ea45321f44344eb1813603a2757ceaf1d61489e1068020a0c31bd437d9060a44b1efc435c85f10d5488e144832ea44317ac2d551fb80ba47ea90fd21f13ce1a1c4ef521f8d121a2c50f521d80fe1ef63de921b90fa1dea90cc81110f61de28efc01723bd485e6c282a319ed20b643c882ca42b00fc1e452138b561c5433c854aa42301241e4520f8bbe183a906c88f0fd9482e0ce9169036121de1ac837c8edf1dbc43b43af872a0eba904c87b1021481e0ce81aca40b177c30652018e2a4802901c3950b660fe41d752018cea152a8ffc2a30b6a00cc0d751fd8b660ff42fe51fb8416028407351f98d6a1cda8fbc4290aa21102064c1530aea064a062c0c5001e03228fac569076a11828f9c36501be061a8f8c6b10d3e16aa8f7c6c70e7947b61a186370e4147962bd91b18702212c42687fea35f082c13a8270a2d71c4c2b586a70e7540962ae863121e93e46264817a8e7315b439c4f8b890a42c27afc04907891d7e00d80170aea03a23aec00b0ebe1d721f1c06d07c53ba62bd87431db7438c42240098012000476d43e3873e13f42f683e29d6713f48d84eb19fe21bcc8124eaf8df61bbc7fc47998b9207cc30840758b6a06b2003c05300aa014400380751d5e3d94130865b1f1501d600380f900a6014403a8f671d62196c7c847678ece1e62077c2650cb501d6003805300a245ac8d780750cb63aca03ad16b000e013c0288053235e03ac05180a101de06440c785f12366)) (q (ReplayFast.packedGroup 6 0x50c939816d08da3efc7e58e611e123ed401891f7098e1bec40591bd090a14a2260c1f500c24692167c46d1ead050e8c680632226481204cc16b250639345fa808501323afc2e392691d7647144338eb481333aac01f92731d760e5c02d84eb0bb6256c1e98813102e49948de8ec30af205b47518eb7020e00b496686fb02861d7416785250132061c26087b90a593b0e29385210dea12fc7615283a4e600fc042846d00c202440fa8fa2a4f702543ae527989ae1972939c0632369451661f813f17ed2fd6042914517ea49a41f78ebaa4d3018c8894bf597ea018c04391450b8e49a4936c5df0c2149a67e6808497eb2fd48a29113010a0fbc7d14fcd88da3f325fad145007e2fd28a2c08524d2018c8a2526b885e029a698cd2f1a62152a934c085236a4512933c439075d48c62e18610a4571d64402520588060fdc7e151ffa1d606128fcc5e907c147de21c9202a3cf17341e351e3a27a4812761c8150ba23b0a8e7c2cb0dd147162368ec0a34b098c8cfc5eb03bd46361fb83ef1f7d45463cb800aa28b100c1f78fcaa227178c1f050d18df61e827c8c5551f21044688d81109eb317bc918488f87ea49aa441c34121a121f624291a490f70d0c8894879873a3d62439c3f12579219e2ef926e909b170c94b484b873a49ea421c39724d901d60ce807490831c4c8fc483f88f647da0d5c19d035506c60ce81b0835f06740d743ab872a0eaa1d6c39507590ece1ca83b287a70e5c1e9483d84e6451241dc3fd10e5200e37f91e28f73200c3dc47ad90061eb23f8c84d0fe120a6426884a8fef213441447698fee1da23f5c7f70fd51e063fb87808ecb210c3b24835908620d23c4c8430f11208643388208f23219c3c847df90f21f7a3f7c8830fdd1d864418760903f220c40f47f3911e1fca3f0c88f0fc11e1643e87848eb321ec3ac452d908214b241cc83d0a591fce41c852c8fe320fc29647ef907614b2187c7f3061d1f1e3f8830e8ec31fbc18742098f8e0822005c76100151d663ac800a8ecb1d9400547698ed2002a894c7250b964a0a887c5a50c9544061cf92669fbb0fcc95c42c9873e0b222ddc715245506b62dd81ac819305c406447398e261ce27edc1e923fd3d7e1ce8f5e9fb30e748e747998bca1e627ebc06723cd04560b981148cff1c5433f4433874210ca1e2c39d07890f2e1ce83ca8c4b1c5c31247378e261cda39ac7130e691cce389873287c30e7c1f044bd874612f20c9c17103251cee389873a9fab0d1488043c7873a0f1a1e1c39d07851e6e035879a9fa717b47e94fc980ce4b227e0c06f23193ede1ce91c49f4b15b48944f5988a60f1a0c0c4b109fd02160c0816b01093c2e0a480209d7b07d404847a187fa1e82731c7550d4e1d4a708c2b5065d02167ac808500b63f240c080571d7a17c47d2824f80c207d413081de8493092418a824e9a6b10348d9481ba4fe456c294422d87fa08b2042cfa5010a17c40c0806303ea206c0ef4d3380c646ca439c0350459217e031885b8bd246ca408c5cd10e51eae1b8910e8f3f1eac187884d0fe502160c0816d01091cbe21784648793179c36f40859f9202147db86fb07e23c2c2ed83970302018442d8f59020e13ac39783d31fb6204440b85ef10f6217c417879f0a4a4b3425f84c9098e0b2c7ec8fc103c217441ce803f011e0f2242dc16b0301206630c85aa8f4300d48fe915104591e6e172919e8e5f0e5c3cd4181810a384494581808b5f4b840a241819c2202142038180845b0e542d99278830306042728fa51c2202147db86fb103208b4027805300a23d6475e85f109fa09847ed81e3059605842d787f70f02020c00392411cc508b611681671f6e20640378181010a3edc40c8e111eb21e847ed85ed09e613e47d28d351a663f5c13181e30db2195c310861f256a152c7ee838b0e5e1d3a116cfb71032384404286fb030213947d28f0b255a1e043fb883710b608b42938fd90aee05bc27e806d1fb617642d7928505963f548bb85f103c609dc7ee87250ea5206670880850df6060427285f31f92108c1cb85db00aa0f4c934881910223f04421887b10b21de42fe9285010216b47ea887324e54b5e3e2837aa4e30e5c96b5269805649a48fe4111a402152c08884bca4a308ec14047a189da1e828f4c01b0265060694a818092bb04342a5487589aa49420c0ce111f6e02142f98fc9084606047ac895d10ea3f6a4aec055010a176c37d929309d22064408895d108621ec42c8779105e17f48fe80810a4a16b47e0802323d121d67d2881b24ed06067e480850be6108c7d284eb0302206c5c347a18de20b443d085af8bb221d21d8c3950761060612880850bb60e5c708805507a6204443d877901060204001927324e216bc0c080d325b14b161a7832ea547179c95152a181e601fa93bc06b05ca48f240dc2631fad16be7d280850b5e206a8f1c5cb254121d642d887523c51e863fb87810f4249da95ec5b10dea4952956c02701014a960349194a53b186c2a5529580de463a90ac4f925793f4e1cf806d09fa0f821efc56909b902167e992150bc60e7c04283e500de0f7a946c4d502dd48567e992150bbe3f5a90ad2151c223f2404283e51fa60fa47e08fa50b8e49be1008610a42b3f241f9808497eb0804048486983f21842419c5bd09961a523f6c88f0fda0c3a042d29500de) (q (ReplayFast.packedGroup 6 0x5072a17c5ef03b950b625c8114a857069417c85f91f7150a61a5917aa84f019c0ed54258fbe0aaaa11cff30e4a3fdaa10c4911119507e2e781c48fb309643ec8474a787045c9e1541d8e9645eaa0dc55d0e414d861039360a46f1b2414292370e81505ea0b8258a833173c0e154178f6e1f5aa0ac1a50446504e18682aaa8230a1417682aaa81f1f4412c540d8386174c2e7873aa8170d8c3a05409840e089aa03d0e30e8547b62ae91ec85b31a3416c44438852110aa02c74728071aa439b540186ba22329ffc6270e754ff61ae93d4a7f71a047ea53f986ba1d029fbc88b27414fd619f868d0e3d4fce0d9828b057d4fc61b48742a7df0bd41be53ed8bca18329f5c28905854f7635393dca7d314ec23253e78bf23fc29f2c5cd10294f8e1be93e1a20e1c829efc54108c94f761a88747246b159c39b5149a46a1d023d9c429087d1b2e09784dc85b30cfc8a4871e83130d8409f86cb03120b643f187b2a7b717441e353d98bd607729cec6c90e824e7437e53d7896a04529eac6c70e814f4e12293d18b9e071a9e7c3450ac2189c39053cd83664f249e5c725048d4f260d982c0a78f219433453c5896214029e1c68105854f061798ff0a77f10a423a53bd80ce0082812c495204922364468742a777469c23a52058bce48129dcc285276f1f1c3ea8254a76b0da4873d0e70e814ece2f683daa76343ec2385149a2920ab29d7c891110245329d6c74321f611d29d5c323048d4ea625884d8a74f0c7412353a5815205fa9d1c5590d0e1c7a9d0c6871fa94e7e897871ea73b1dbc449539b8fe2225a9ccc36d04e14e5e3668740a72b0d8c9c9c6c90e814e469c58440a71f44f4936538d8bca07723ecc7d910554e2e41087a8a71317b469953878ba6070a9c2c245041e19229c1c4dd2703136402491e6a6ff172c35d937d8b4a19229bdc04703814de609a86c505cd4dde2e481c2a6eb01b48da53738f221ed28aec4c7006a45741d853718b924dbe01e81c4a4d3104c93452b38b8e4aca9b6d33b054a1f929b2c5c526c94dae01b933b22d249fa084c065021104360868020a58b1afc35c828925894da608582949d77019c75d53678f821dfc003c00701014d962ef87050c1d4b0e01592c324fd4d8e01392ad243608b2730c4cb1cc1474e00780a123a6071a75cc0671d714d863f687c9044d4d7e01383ff26154d7602181c4a69f17549a7535b83e6071a9acc5d500964c0a85fc1df0f560782816d0bf20594d5e27d9194a6ab175402583caa17f42fc131865b217d4d4e2d285990d7d4d46130827aa543009402892a0800f001c041534f809620529a6c7792697482493852b9a57206ba9a4c26125514d1e034918e90f3102443c52cb80ca4b2a9a2c5c7082a21e293cc04924f121e60228878a60b07cc98253258b8e4c929a1c4e52329474603791d0a6770a9499d53418b8a1c14306533f80da457a99ec5c1075d4cae2f1932aa67716fc0d753398b8e179499a53378f020202933c5c124cd4cd620a8610a66704bc1615331885a1892997c28905cd1f963f282fea5734ae4091532d83160194758532b881e0b22994c5e30c214c9e0359304a64b102c1e353238be2077a90cd21900f94c863ac878301714c7e01a82a3035d4c762e981c6a38f00dc1f581af238e495298dc28906e20b9a98cc52f0a054c5e1a6912ca62b04bc87b5313829a0452988c1ff007a0184982530f8b920712986c0370b824c2c151880f0ed606ba985c4c707614c263f28302a60f13ac1f783d2a60b17942e4930383c2077c0e387ab03894c062ea81c6a5ff00fc20b8090a5fb17540e252fb846a0712271c06309c54be693884eb23b3476440b52f7807a0702969c06322bd4ae63cb87bea33f00fc20c80909f9b1624254446984ca03aa231c4630a6611a2760c03525713afe5118a270a16287275dc26f0bd6078a75cc26f233d3aae1b982e6813301847e68099231e3aea751c38f033502667e680991d82023c1cb806107ca17ac0f082cb02da05ac7518eab00b613ac9669265102e49c42c685db25a63afc20c8eb8a4e3016c93852f58d3216aa979c36b07214bc63e687c6a5df13ac976c16b1ea94a5e14482be9f9b4a5c7e652eb8bde077a972c2910b753f367e692e51f454ba610985aa9f9b018404281f5234a463c7e652e789ae0f2a972c061231d4b8e35784d8a5c344f490752d98bbe4b262e1860ea57b10dc90152b9898e0eb294bc46d01094a2e2e285e10e02183a941d1bd102d47de94984e923ed481689f86e8a3ef205c8de8526a38b17a48ca518d8fe61e8a403c8071075444e2b184da879319cc37f83c89f7f159422f4f5782520452761c5b10dee17f275bc03123ed39862de83b09c9b13b47d74953807e050e2e383c68133026401c895724e6050c0b5808512a63aac75f8ebb0bb613ac02d83d3102e46f4726849d1415393629386fb1d6d254e0309273013200e4042809103ea254a61bc81724ca4b325fac09f0181050e0428bf50285255e0fc80610121254e2368fa2902717843808146859f0a3c08a4099813205ac0428143059e393475c8eab087249cc75d84eb186e05b475184c712b630e2167c0850132050c0b5881324d205b41678057010a11b47df8e611e120e5401880950872041c26383ad100a1d644a9895712b715a4433c4db0a821182409c0850132) (ReplayFast.packedGroup 6 0x53146cc9337004600e40218041191634e467781eb045a039c6e194c51b32203c3b5931f1af94cde99b94c99b62531e1cf94c0a66f09946e680e71b8653146cc85b302ea3574a6394c9086a4cdc05f8217046a34e401b933d101e1dac90381e503d60fec6455337a98e039c6e194c51b3216cc011803900860ebc6458d39101e01540f59336a993531c0738dc3298a36640ba80c10072010c0208c8b1a7233bc02a81eb26c5531602294c4a98f039c6e183f507d6322c6cc8039298b114c9164ddb86520c5c0ba80c1018a010c123426581ce370c8d682651b62322c6ed94c5268a36641f6802b094a10d46ae80e71b864d146cc81e503fa34e46be933d22d24c7aa62cddb03ee2ad26edc0e71b86531ca628d990b8e4cd42ef8ddaa98b039c6e185490a6e0e94a6254c781ce370c1328c8b235a36c429b8545268a36641f68ddb0bbe18442e285c91bbe34e426c84c51afa079c56d531f8b8205d4903931f042e33bc02080be84cb152429b826507f6467ca62c46709490fee01c809084cb0ca418b817503fe080440c8247007202fa073c0e7195a0fec022839d04ca53060b9817500de0082132cdb104ca11b4666521da98a34e21fdc4790a6e152422f8d9904ca3334a608d3901ce32b4a61922d042e00e464580f707f6014490e94c583ce35f290ec5c1006e487490342659aba05c46ed826501d9530e2a4853702ea031405f804508bd53060738cad008605d46ae8235017d52fe0fe8d5ca4cf07b404140e78152499c0738ccca97b453c66640e782ea05c40338ab504c2039aa5bc261296d52ee0ba817121e5499e9338c8b0152018455a84c11bb5499e0549267103201bca5d52679bb635f40128173080a52f40f281ef03ee4a8469c8dcd0ef616d48bc91c1035e499c99d8fdb052e36646ef8cef0092135c09954bd84c652cca5dc46d1b6152e61f2807ca96f05d40b880f180ce03c2a5ac561068a1c8268ec13f0d9a3472a59c06f264552c62b08720a7c715849f154af8a9214fc29b8545199d52b60b8819aa2a3454409154ab8c320c7c19285c325b2488436982e6994720646518067197a03cc0308c74a953035c5304dada9520ff46d654a99b1a0fc46ca4dad87d236b2a42c5cd007e105ca4254a7873e14fc29b854502da05ac26d8ce10a0234146b78d73098e5296275896e9937035464d54a382ae528636c82e6a93f05cc0ba839d007e0082a4eca07016e26d2a4cc15702dd51be18b832526ee5264a37549b862e0c942f281f30c1e4ddca3786a92933011c161549787e60ffc6c64ca18052009465054958bbe1952a48c8c10a1622faa46c703192d52262f391a2800f0094003547780aa0f4a6b0c6192441206655a8ca328ee35646a486fb291a31d401281ed080e001c3bd877f22f2470442c8819073a0e7c6a68d510bb647f240cc6fb291235342d9927f23fa522c6b285d71ad2172c33988191ac152260b9817529120082a46d4771ab2352455a948d29221bec0b9817500420e741cf8d4d1aa216cc0b6816b19ba3404275915ca92300fc01e803b1a9a348c66e81e9261952361fe948d2921524e1ce839f084152461f283fd080635346aa948f8b9a5212a46c03f1a99522e2ec86ef0bf9522602580491a463f6c66e548782e605d42d48020a90b11441e3548380aa52060f38080a8ff0f9430852c782e605d49635477a8d62ad290cd2191fb951ae2f29367a346358255ad46b1aba328c55a8d4d007e31d49b383e507e6101ca3b5367807e31d40258d2300464d7c9b381aca6bf079c6a44ab599463574a3580230a9214dc2a283a50b7210f42338ab5043e348c01e804718ea337426d83ff26be131c4078c350f0202c4003807d03ca01540298d511a02463c1ea815703c151dea3f8d58956b14dc2a483a508ce328c6ae843d28d60c5c194824b156a011ca3b547980aa03e403e547799ba0e9429b854528ed2ad629b8549074a119c6518d5d087a51ac01183170652092ca3c8c751a4610f42dc8d4903ce06b455a87c10406470c1d783e507da51fe8af8d50a8f3348c01d8cdd28f20a8c6a45479862e0c94a3c547d80a601eaa3dc3e5010551e615f8b16a8ef136c2638b40a8eb03a41385473a8e6012c01f8c70a8e731f401e8d2aa8e317940ef546b862e0ca4125854902e614dc0ba8d5d194651c4a35947308cd51ae691821f02e605d4a35843d1a9a51ce1ce8020a8e3328c6ae83170652092c2a481730a6e05d48eb802108ce353421e890d016222eaa37c17302ea07142ce8020a8db0d6c1bf546b82e605d44868020908315ac1a78840a3b313a48ec9292a8d317c40379358a8cf02dc0be5465825e05baa31c3a3073e1402a30c5cd0b961362a2fc5750db20584281545d86ae0b541bf87fd8fc61ff2a2dc7170c3e152aa2cc1310d5e137aa2bc5550fdd515625884daa8a708441385451873a0e8422f544f8aa2110aa26c6a10d6616aa923c20701ae491aa25c5a10b2e1afaa24c425083e178c8ca524786ce491aa23c555287d511624394438aaa50fca20d1750af508a62a0853b0a0508961148309044950fe1a080b102f950f62548462a87741bc71d83ed210950e67f583ff1c2950de30d8432a86b438c9f8487190e20afaa19c5d30391505623e9400910b1a241a186330e3a221444387df0f9a50521bec37d286343643a0541d8ace)))) (q (q (ReplayFast.packedGroup 6 0x79c69b48b18bca48c23b3c23b017d08b62e78241038907f60b5816d045a1d9c0b9853f0a8a05d44588cad08361064209850100c2008466688ed0a8a14dc26d81e519ae34242638d01062e0c940fe4ccd8a8a14dc26d81e5062e0c946738d8d098e35440fec1fd199a0afc151893091db151429b84db02ea05cc030802102e213ac4b788c111da33642608fc901aa52ba66cccdd098e3532666c1fd1f920262656c76712ad22c64ab8ce11a0a05cc29f85370a8a05d420c841309b635bc2808d73098e13ac4b7808900411d9e0f285c30bca0234308422d845a00e401e803f00461d9c458800d007220642608d809917015c96648b1801a00f403881e919fa3364a3985b30df60ff48ae84e509d6463c6974767862e0c9415f8d0f19d635e469b8cab020e0a8c6ca85c119d614dc2a284db0472131c3b389df0f8202c40d8422d83ca05cc18b8537064a15140ba822d19d635e46ac81fd057e34dc1518061293e00846ca84db098e24c2116c1e5116205cc0ba8061293e008440c839f045a2ad620e8090916307940b9817503fa22c40f48061293e529c01048b18a9205cc29f85370a8a05d467e8cd900c2527c01084db1a560e7ca3184c7294a34c2116c457245907f601e808281cf170c9944083846e507a017c0e71b8600bc0418d3903fa322c20d8dcd045a07a46be422d805e039c6e181fd191610446d8841b1b9a08b46cc80831a7217041f28ab522f221544589254956b00bc0738dc303fa322c2088db1083637341168d99010634e42e0803707ca05cc1d8930b097e33bc01d8133052e35f437d91c683fb07f46d8822d1b32020c69c8037005e0f9429f8545156a140465694831af932b6017807103fa08b42108db11b320f943bd877922f2482494d8fdd1bbe204c6f14ab5956a020c90e4ab583fa36c402a822d1b32020c69c85c1006e00bc1f2816719de4c2c90d92ac83fb08b46cc80831a7200dc01783e501ce370c2078dcd03d607f40408ab519de020c69c80e71b8600bc2078dcd03d608b46cc85c1006e0f940b9877b22f247041d883af035e01d425f8297258202dc6564ab5810634e40738dc3005e103c6e681eb045a36641f2936303fb013c02894bc810708b46cc802f07ca039c6e18d13001a008c021803d008e2ad46458cef03fa36c42078dcd10763574407878100fa020c02881e5264609846664d5d9a2600f4645800d0086357465641fd9a2600f46458055001a010c6568023005e0f940fe807d1abb03cca5e41fd9a2600340218ab5005e00f41e6822d084207f42e48d99008e33bc2638c8b00aa008c1f2877b0ef245e49048e611fba377c6f1911910d9344e6898dcd1aba4a84a5f87e6a543344c6e694bf005e0f946898dcd01ce370c2078db10836322c02a8d5d19de08b46cc84c7223217246be922b10da378a915c6f323b14466375870123b240b26aecd131b9a00bc0738dc3081e36c420d8c8b07ca08b46cc8ddf253620149048fdd1bc6203c3c0880b237a131402a802b1afa1be4040852503ca13ac9154d13845a366401780e71b8605cc29f85370a8a05d46ae8c8b082236c488c8ddf09b21314950808902d20084689946329494a860738dc3005e357464591191bbe1bd41168d99082236c42ed85b307ca05cc18b832502ea33bc01a930b0f4220140f2920924e2344c02f80210b3a0b0c0e35119805e039c6e18d5d191610446d885db045a36642d983e51afa1bec88c8cef0f4245740f284e909d6378c915c79b1a25446604787e69abb532411680710be600bc1e68420845b039c6e1822d01ce370c0178417191610546e6922b01ce370c01784171916357469c817502e6475c01284091b62015420a8dcd0bb60f940408779241249c40358d129abb039c6e1802f082e322c01280e71b8600bc20b8c8b082a37340f585b5081236c444788b18df635f21cac5bf05524ae2116d4c5195904de2f192b2805f04dc1168d99005e039c6e1806f00c236c464583f51b9a171c2f2933503ee357209bc02f00de36c41cb806b1a26019c666911919160e541168d99009e039c6e18171298a32b401280f3254202544c588b1133e1dec0e8875d026e27aa88cc061005d0e560178395245644646e6522b83da35f288cc1e5045a366407393391b8508b66ae802f045a0e560308c8a845b35f411681ed03ce37343cc8d38845b00bc015822d009e02043bc9209005e01ac689806f1b6214fc2a284eb24e214042ed8add03ee3732116c22d07fe322a132c5c903fa1842116c02f00c60fa46d8402f84ca37340178d9907fa08b465682651b9a00bc6cc9119229e333404a85b300620e5429b854908ce0ca418b9337191603cca4e88b1049a011c0de8cef13b6048408c83b100a248aa99bd119005e366429b8549045a119c6568329062e151401d803d09b633bc12684c7186a02dc59d5119a29e00bc6cc82651b9a05cc0ba8ccd22320fac6d8839f004144660178d99045a2ad4656817302ea44640798c8b012207940fd816d1afa34e49868cee805f05cc0ba839d004208b4656817502e6475c69c82651b9a00fc0248c8b19de07ac99b83c1229e3334203805101e60254017819d254222cc504877b02361d7299bc03f19160ca4116831702ea05cc8eb824d195a09946e6914f199a03cc203949ca63f26bc05b89dc845b09946e680e71b86) (q (ReplayFast.packedGroup 6 0x534603381e0a99f32b42d5801d01d55336146832ea997034c0c354c99a723122a60cba501a62ab2163d339058d52fe56291f3147552f6197820f0b5552de06b80d514c552be69c8ae8a95701141e546798cf216aaa53c4a720415296212841d00c64652a4ec06103b5526e253948f89124082a46c30d04a9520e1da845ea8fb03540c3547388fe110aa37c4b309b151ae1079330a8cf4d2458d544f9faa045c34084dea83b02a46a6541b86b6061aa09c7fb0f2634e29fac4890ccd4f263ba8380a7870dcc19753bd841e189297dc04325f54e7609f8184a72f150422f5373876a15840bd811709bd4dc6318941aa6cf0ed49b1c12f09bd4d7e2b0943ea6b70a249acc15105cd4d4610590e0a69b0ed426f5349a222158489d943ea67b075c2d553398646093299bc2b104994cd6124824d041609fa994c6d30dae16aa755c2891d554c9e0d98202a3a705d48e9532386ce2232985c3632739344e1f58d1299df07c4677530787e6520a8e3c5c1238d4bf60f99326900f0ff440352e786ce1d0a66cc5bf19b14b0623d944ea573009ca3e488585f22212959c34d27914ac62e39334a557016c9834209833e08223adc19f0eb54a861a08ec0a5370d8c9cb4d79869e35e26a6c3451a994a4603393489a0b018c6825281806e4cf2458c1f7116115662ac93f4a4cf0ffc94d4e61806a3982929c5e926ad41862e4935a909b1794426484380b6210a693c6ef20c1134e2e78d26856b0ad42694cfd8ba233f290ec04b25f9486e1a5941ca43307fc9b849538832254a908c06f2369480e0259252a3530da487590e3235147fe9f88edb070946a66f481850d8a04d4281518f8aa24546248857aa233504c1104ec18abe519a75ec485111920467db8811048937a61b487409bc70d142b08793110205ec9e18fd49bbf1a0437f8fd505ce21fc09a91fe9b9b0d3c09786b50585372e19a837a9b87156ca1f4db1a1d6438c0c282d10e8134e62af8d389b5b1abc26e4da985de0e0a6cec18726e604026ccc095005a45426cacedb0e81360621485570a5935f629785390d971abc3654d798d521cd26b9c323062606cc1234d5d84e2026c9de4d55869a4eac1604d4d8ac205f269ec6470e7134e6059817c9a6f48fc6e54d2f80c23af2041c03d03f6020a693c0430482072268bc44908b2152a689c02b0b66176c040888f0ef61de48bc92090762143ca3b4183a352060a687c0290b6a223a684c04124224b02682c41107f533f602492e699e710649694cef80c217bc9ac4ceb8d3a0b0a64fc17302ea327a673c619104d33762e5928099b30aa40d74ccd8aee1d4a664c8b501aa2382505c6a70e6d01fe03f8a0b18e9329e6538da907ee3632653c3e907de3642505cccd005e282c1f28cd9103248b4664845d194d33660448a0b805e14fc2a28cd91032328c031805f0a0233746ac8d511a02339c2758a0a99cf36b4a4284031aa93376a35802e99b300bc666881119b2531c0178cc919b932862e08ca099bb36b46534cd9999a255a66bc16b0a0533360068039103133260ba8241017d328601b8ca0994f348c6a68037194d330601b85c1240d32c60f9822c995b00642d54ca7838600bc0ba80c1017e10d410b82411a461704650c3af22d2481a03fc02f28d601fa647c5df234501fe017807f191e0f944088ca0991f323c6ac4c9f80860082647c07f191e003402280410386353466e8c9f197a01449b14c9f82e23ac2647c07f191e32b40178175017e327c8b48ca6995b48b403f4c8f80fe323c0174ca7886a115c22e8d552406353264fc1c3005e085c12080751a45323e0ba8023005600a46a68d2308ba0904063407f991e354440c804f1946070c6ac83f500d6327c012807f0ef2482440c806b005e329c68b86190bd61952653c5db24e1327e2ed83f5193e4d349338ca699571024a474ca19ab210046a64c8f80de20623b3d1930e41070e01781c30ece31b40fe8c7498db35640f68d488ecf1d9c2f093668ecf31b40f28767045a01ac40c4c6d8bca07942e18767045a206400681c700320ca418f83250a8a0b9c958806703ba09c430c85ab0d3a19fa116c04304591d9e0fe8c7526be348a0e1c02f038631b40f285490a6e22c46588c8f0ece0e7c037840b081e53046c081e71a7a010c2308ccc991f079465885c30bca183c6368701191e020c11b800d28dd1d9e0f28cb11b6a07f445887670a9252dc29b853f0a8a333c1f28c6d195632846564cb18bca4694131801900d652ac0ee4cad80a232c46f480f3243132ae45883e5296e152429f85370a8a020c0238c79001a4a446678db51bd233cc6ce8d8100a2131c915476784761d9c062804508ae107a647cd3d03ce3602636c1fd195631b40359291191d32ae0f285e503fa32ac0ee8263191d32ae0fe81e5026a170c2f2860f063e0c94a4682e698f3012c04141c3838600ba638c23b08ae03120e1c1fd038623b663888ed195931c663c8c71190d070e0fe81e50b9e020c11b804700860034011804b038646949a88c8f1982014466b8cab1b2a33ac1ff80f300fa1e044078ec1086a33243274cd780a2101c0f68ce1194e35bc41d80f32555332618b832505861c946eb81ed1b11330666481ed1981333611b85cf2936193a3b3c1750ecd20ce4068832995b35e40f58d2691db07b44764c7183d207b463848ed990e) (ReplayFast.packedGroup 6 0x17bc9ac4ead96fe2b5c0ee94270bca035cab04e4f83660cb41a6816d2a4a0afa63ac22b065a550c115832d032a31d2700ce011c9e03e47654253997e54141294c75869a0e44aed8ead051254dc17391eb0bde077c033801918ea579caf8c60f29830d34a6055e7a96e558670095611d8947ae36286bd276a28ea63ac289069a5754381955b23d631b66368c74aa6f0a24aed834d00d6059c0a581df057e47ac2d185e5037a489c963832f1da731dc6a581ed1ab53ab60ee942f03b6509c2f2806b2b222b4c35e8ead2a6e0b447695591a96e5642aedd49d00c20a24aed55b39c0237e407a8e1aab233804a9b956183da3b32aa4c6730b8a16aaaa1c1b3069a0d14a9292b3057e1a0408b8fd522764422a92c561068a0c8c6b9911f0c4e55828f5d5252a8543f6a5b95909c0f15841a2834d0f4621fc8848d4d27f61c8408b80a90586189c191824a8faf0654076422baa9256ccaf3828921fa1f5c1c791eb05ce17bc0ef801900ce0184144834d0456381c30794c1837e17141604e0784560a241a695d50e02556c160823511db57c4669422b85120d34476955b2baa57bc703832f298208ac2fc8e4520b6079c7f155d585125752476c8ed046a381caf8cc9701e632da8f5d5b3071e5524af390fd051201ac8f581df02d657c2af9cd8b1bb207a46a355f1869a059c15f81bd04564b1c19795ef9b163764af6c1ed193143f6562836721f9579eaa481dd293a509c2f287d72bc2579c77ad4b71c0f381c77a81ed1db9566eacd8e7eaa9f0da4aa755eb822e0afaaf4c5e10dc14fde1a291090f5a4fdaaf3c38f2b65578eaf18b70abcb0da494d813f24c5578eae78a7cabc32b145698a3b06be56faaefc36727a91f5e0ca95b28ee71dcc3eb55dd85620cbaaedc1df0bde05ac173473f98521b3439f55b3aa9209fa3e9c34506be56cc39f87d30d9a1e4c614910902a6576608b816ea1fb43f4ad955d7a1a63532aead5592651553e3a08de311215526ad1827916fe5524ae78a8aaa9307dcad18279129a06cc1a681710ea6553c14481d103a60afcaad81250cae37b4aa4554fab461d4c1968bef2baa553c3878c2eaa9f2dfc1b3954eabab2dfcae9c3670d8a1cfe39f88950faa56caae5c5f322c5553e9c98891068a553a8c2c03904890cb68c2897b2b4630c41a695cb06d6574c1c88cbd03aa574419695a50e9957463d5953d02ea01fc65180210c4e02f46ed4cbdaba22aba078c17501e232f2ae9d5a31862461455782752ba32e9cae7c3652b7d55261a6832f2a9204ac91355cda35e032c87455cb98124614557836127e2225c3db947cab93018497555c780c20782ae2d49d1c554616ad19184ab871e4c0bc55c18406018491e55bfa99656f687293f0ab77131482055b98db2058417355b7a80e1fe221dc55d08761c82adad42f1f82076c0358504ab67035c12d55a5851255643d587152b4956c619c871eab5f34e4a1f8b42ab5b29446e18aa0ab573fdc2628feaab330d74acc55a98eda1feaad3ce7701e63b52ad2c7ab0e2e4cf2ad1c33721bd56863579518ab3f1abc09782c4ab3b1e8c6e15339869a4ce415f559b81e638aaaccd51d02f5565e3138226ab271224ac95595892a3132ac9d47d01aa4482ac8c0ed1d89563ea8e8d38aa87550c562558d8912220aac5c1b905895626320873aab0f045c097817b02ee156c0588b4aab0b09cca4d5583964e370c5ff55818d6a4d32abfc4a720a955f613f8ffaaaf71c941625579819655de24480feaaeb0cdc69c55739a72314aab8d34914a155be8d08504aadb05541eb8504a6f337a49bc8184aad714c42a08466aad30dd40644149825e0a2c0a4556783460b12ab2cad31b6228eaab1c33921bd55561ae9554aac302a4aafc72122763532aaec8810f2615846a687210152189c98b53e98a5e4fa2aa7c8810f260d342b08de3221235347ea87210646045c05486812a9d556e38b820f065d55661a681bf0d5a0b02aabd29b154d555643f888b1b622002785c14f1e15554e02e8090aaa318cc1038222aa9f189c882554d82da0b12aa5c7fb070155261a6832f057e06f49135121a2421ed2aa3d35f161955169af8b26829305249eb5543aa6a28eaaa0c0a9239954fe9a48b34aa7b05cc145910aaa7715841a2953102f553f607294fcaa7306f409582c4aa6f509c762553581a60d940c3553380ce03aaa98d13b1fa954be3e687a8aa5b34e45fd552b9a722e4aa94c793069a5422a93c3b528a954966f187b0aa4701ac0ef55218d720b0aa8fca7d29b6061aa8ec7c50701520e2b49482aa371fec1c15519858a487426f551781aa220aa8ac4af1b01544e09a816eaa230d3419182b10489543e2b4911aaa1b43ac8f9550ba6922c32a84d5090646378aa84d41d0495541e1448de2aa0b08141975105a20a0b12a81c323062a0ca4974550189120402a7fc323062a0b02a7ec0e3004153ee0928020a9f3114421054f7a9be0c8c18a94f0a9eb182c3884e61851a19fa419c8331cc153ce14694f185820b0c02381c4a9df244c2d554eda792222aa75d1071b5153a61458020a9cf15a41da939709b153968f98365282d538e4109472a9c30d0c2ae86370e4222248698ec0a9bf534413854dd8a6e1524a618464a5d34ba41974d9d81aa3672a6dc0d514f95366021930ea9af010c92754d5a43a1082a69c0690841))) (q (ReplayFast.packedGroup 6 0x1aa461782f30bf230bc5f787550d924194af4905a9d5b03c413f83549517066c1ba827e86ab2a2c1aa80f104561c4cad1894d1d5a0754ae84ead81e2568c4a6835504561c4c545953d1d5a30bc7eb9539033653f40648c290dc61d5436390369faf03c4ad18bef15ae08ac1aa8a8b1d5a30bc17980f1041608ac389834d295a442c15982470e4a3fea756cbef129a1c4ca9e820b0d523e94a9c8c1b033653f424a817104e2032488585eb18520a3425386e90d9a407a545c35501e24fea393c3230566091a1aac35501e2568c756435586aa03c439383732b462dfcadf8a8a8e4f03c4ad18fd715ad03c6115834d01e209e40d9872706da082c1c893cd223e091c14686430c8e1c941629275257609c400e8d608e4f0d3411580f104f206cc389939307221d249d3828925660afc9e686a10d661c9c194820f02ce0b9c0e985ab0dbe249c88d83670aea56fc47853a7845603c41a6827927260e440d993a70c8e1c94a7f82c52782447a9d3c1b3069a35cc1238d55057e083c35086b302da080c2f28cad03c54e4e0d98279069a0c6c18e836b057e4f3488f8d3d27814b669d38390a58f0d7c9c951d38b46169c32a40f1832a381c11580f104ea0d341b683910e921c4c8e982890f5657540ea95d112f217e46ac51d3845603c41058275069a0db41c894bf032a1d2438992c7051a4b648e985eb03c2005400c955f1ac24c5c12380c105663e928e9c2752b9a474aa5fc34d037a4f2ca9c52d984161794a6f834d241e4b640df8246a58f082c1a6832f00fe328c3138ddb017a4b1caea8c6ca58f018496381e0a7b317ac32b40f1832a03c235ed0eb297d03c6078838f04560d3469e93d9158a1af451d8ae901660d94ae98186a7b303c49ec838704560d3469e87132b2256ac5568a7d153202cc2fc82892a9156ae9ec80f1070e573caeb5591ab560a2449e9590abaf08ac1a68d3d0e26249c5b88b932b220a240598ba50bf25526aa495d58bca57c2aa4ce9d1bae4a229ecc0f1071e552447880f10456564451d82cb155a0bcc9ec905eaa9303c41c782cb2bc2552407855ab869a1aa46bc8237058155261b095bf04560d3469e8927172602ccac895490bf20bcc9858e7f0d0208ec39a5591869a1aa46bc86430c7a08dc160828d0e2216ac2f0870a81e308ac1a680f111e228ecac88a7d05120dac6e6839115421d2455685f92bb6077caeb8015001a3e9416080c1153206fc9aa80b30c1e3a6cad5559194760b2c7ebc1dd27b252742f28e211fea07b481140f181e2094eae78ac481e35644115834d2baa1d241c495e3051208ac389834d06d2579c06994cb01e21ed419787d51fae094aaf3c289069a249c5d285f92bb6077caeb8015001a3e9416080c1172606fc059860f1cdd576e2f785e51d5d575e359834d289a183c6ac955aabab34f41c8835506d62dc45fd80d3299602ccae9c4952241564616595e105960774a13949d0bca5642953c5e1254e1b82aabc2f31ff555261b095bf17490cb60598178845708ac196836d27f70dd40cd436f868a34e2196c22b06360cb41a6836f03664acc6efc2bf0fa7550c3d6888b27f50dbe1b795a316fe08ac1968ddf06e62fbca4e87d2aa87045ca60c3452211377e0cd836f84560dac18e831b069a377c1b781b3223e4acc12382bf0b9606cc7e093c10c7e115c22e816d0406107c2f281e30c1a1a74656436f84560dac1b795e103ba509ca4e85e507123bd29e0d2bb002a078c0b685e50405398625b86d10d3a398291fc7050e99377e1c3822b9bbe066c6ef95a32a86253411581712a920a240ea81d703965744ad293c115ae48fc0df94c12be555266ef95a317de0d8caa1822b2a920cb2aa1cddf2b46550c87f8a8aaa8705c4ad18ddf045609cc56b8261129a0cb41a687532a860a240eb87ab2ab614f438a81930b5605aca6095eeaa871d4c1398ad704c62fbc1b184890e86417c448889505e622044329543185d54061b0950128f955263a195491121498e1b4926327e154063da87912a01550e9fd86690be61c42a80c0d52a01377e115832d1bbe09d4aa1554f858a170c0b68202a783574438a87170b55377e1158275069a0e446ef874ca3a729f455685f92781381e87f8a3a9bbf0d341158275072206541968e0703aa075c6ef87170b4e57426efc2892ab20d348e982e702ce0b0c34e85ab11e20da46ef51d385120d3436295d52a9e23c2703c22b069a09d40ca820b065a45dc8e982710bd6078400c806b00c2557c89f86551ac21c5c12395d30a0a381ca6dca7d29b643a2703d55721c6381aaabd3f12aad574e374816f05624ba42a2853f0a01474e8bb822b069a09d40ca820b00ce53442cb85ef0bca3ac412280e923a6574c0b782bd0e19474e00d81650e1a474c2a1853d09fd574e07486eb224a05ac1f2870d23a6354c6b58d0300b647daad3c363280d55861f58e34aabf003400a834d037e091c1228645018155761b18742aa930d14aae55378152575aa92c3450ac2557a9acd5311a99393e445872298eb569c713473fa1c64a6a115c22b2b4631d4756873f03a6066c1a6828902e2556c95981b32b462534727815104065524173473f98ea066cad18c7516fe2fbc1af822b1d5a06cc72782030bca078c033806b032615d439f4eadabb63ab40cd91eb85122dfc8f5806b2ba60b9a8f5c28903be) (q (ReplayFast.packedGroup 6 0x394c39c8641045a381c0f681e7259e3f8aab2c3412b9a1e8c3d487cd044e089418581e72ac9394e07880c52b6639fc07895b3018a584c42095832af2129c74c80f71ca53f5e3e79613069e03c47eb856d0e6e1a04a7880b12cb94c2e2fc930aacbb5974b308e7eacbb03c4b09819510825974ac1c78d0f1e1e4cad695832cc70da46d8565782da595ab30d6130f9e3f5c1a787390c8209641b6839118e211748bb92cf083a597c2448e42acbf00e469740fb81f61e343c790eb0f2656b4a80c369030d53c65938abb16a617e4179930a9faf03c43e780c52b6653c4b0988411fad53c65938abb16a60bcc73f47cf81e20654b09834f0d521d24a7882892a0203c4b098749069e1aa439b856d2b660314a7882890a9a35e431388410dd6065438c82972cbe598473e87cf034600a42df82c502563f6473c83ff24fe1314405886b0d2d1f3e11287cf21a650fab30c1952c261d24078834f0d5253c414487370ada56ccb2f854d1af2189ca1f87a90f9a08940f38ad3224228eab2fc0f114a24484593550181e2584c1a786a90e6e15b4ad988412a023f5e7eb95ccacbb1224081550181e25402b2dc6c92269452e5938abb16a612248a54131878204c48cb56598ad2119c2a084e0acaf58b401e82beacab0f949405653a6922d42b28c7a321c61cf2a78d4f105821724388564f88da3b72b26c49b1c85592e1b1961aac930f54211564786ae0deab22c5c90b8a0b127ebc4891fad54065289501164d590eab18b34ac8312c4b1fc3b5232d58f63a98ffaac770f3c80456398b96192ab1bc8510e8558d69bc8a3a8cc721943315259868618cc43d92590e3958ce7f98f9f043e39a2b18c27100ce3ac2b17c1eb1c2958b615f950b038958ae02e8eb0ac53581c0308e00ac4f44f40e25625a1c65574a6d56238b9e192ab10c0f12c3f43fc5285613ac26568c0788b35269230c2b0ec6ad0d3a4cf294fc717253d586e244888cac3312c42b483b509b1448606a84892242583ab0bc59f0c95057eb06960882b3057c0ac8020ac270654b09561580d6581ab09c0f12c2343fc9d3560f86c251f2169c3631bd20b4c0c254cd8e2a5332b06c04100860b12b05cabb27f62bfab03d60704e1582692780bf002a514cb03c5eb03c158160588b52a3ab15a48ea55b3816202cc5a14e01ab66380407980f71cd9580e3138734ac0319cc30b86b8abff12e42a555fd866a0e02afdd5a3186157de2e782c0a1eb122487a55b986e656e2aebc96900414d76a85935d057d559ea5b80ed071e3b129bcc36921d6438c9bc550b857e174c161418d831a04429e1c2892785539610394e4a82f034ca0b94caa79b0b042e794f0a783225c3a250d7840601840f147c780e2040212cc259069e4f04afb95fb2bae0d0405882072ace4f3414190d70e76189c11387cd2a160d643e350d7840e0d042a690d72a15575eafb95d6abf7576cafbc259069e4f04afb95fb068202c41039567279a0a0c1b387ecabf757dc07895cf231157e673486f91ce957de0ca95f4aa0b54149e655f5a1fe298aaf8d0e31bd157bea978226a9c7538c3d4558b8256562a12cd5a304b157ae1ae8380aacf0d043d187c902ee559c11053cd86820b0416181a3022e4f32af3c5e503c54f369e68176aacf045cab355d3808a493aa5fc5750325096607894bf04b1542e14182890fda0d7c5f754bf81e2542c0ca94beaa17542c5d3558d861651f29e0d3c12ba6575cad18b7f0d6a308c2ad80d72b19576ead18b7eabaf03c4ad18b34aba74f04ae955d5a20e3f52ae9c0f12b4609666188b3526be1e8c3e88b3516fe081c1b380d704b157462b4845eaae315d40b08192a7830654ab893c0ab57189c39c5571aae256ac10386b501e20d9cae795ad0f461f4412a55cd8682370ca6455abaae21ad45cc80b11b861ea43c894b72aed56461c38e68aae303c4aafca512b9e2c32aa4c5ef0dc14f060ca93c0aa8f434c44b53c181e21a04a5f93c0aa631e34abb54bf81e20d9ca9894bf040e02c49af87a90f9a21eaa98d5bf155d52feae78a50a7f754c49af53cdaa5e08829e0cba7161a551c2b083450c66393e3d68e4ea74f55c4557539381622d52701c5430a6a136a3b9c7a90f9a0892220c0f91c050d561b3822ba1d6532a078c355036603c411595a30ee63e941628c1b022e157c059832d0f522084220862728e51106078822b0ee611041a687550e694c8e1058273048d1dce1158773069a34f407884410ea91dce07895a3045625341aa8c1b0ee6189c31e944d23d6073c5bf51eb892a4c8a3b9c0f12b46306c05983550456125435a8c230ab606cc1a68773057e045c095832d24661ea4139879123d62dfa3b9c0b3092a03c4ad18355051235cc5f7827316fe0d7c93a8d390612035c07f877304b149d63d4879123d7035c07f444181e2568c1aa81b304561aa47d282c51836045c09784950abe02cc611832d0f52208460d855f02da129c2148441074a0e9c8b08c109faf43340814ead89921bf2545c1a32bd50d561aa80f104561c4cad18a8b1d5a0a240cd8171221647aa756c0f106aa568c5458ad71d5a03c4ad1822b0e2654f45f7894d033605c488582831fae3e94a9c8c1b29fa02cc2af8495019230a41b186cd2536224444988950f261f8c3c881790206045c038951305b53f5e115871302e2442c14680f117de) (ReplayFast.packedGroup 6 0x55f2ae6d659049a0f041df81c6ab8b0774ad9c1952bc107760ee95fb01e2077490681db26e62ec45f7833f21bd4dce0789427067e418c34695ad06de4dcaad6d5a70f4553ae86f8c2ea6e70d8c24490df0e86415460d8c23112212a43c99372a84f558c5de53b98bc21ba20eec1dd06da0e4413a95ac83bb03c40ee827f27714d660f5905aa603012c98041dd83ba0654af14ef58f26220488482a71fa907760ca93592b8a01c40ee94271de95096078911ca6b303c41758195223b2d84ae78a7283b71a040ed960b03b61a0488e8b2727f6302288ec0f103b61a04ad6920d26b22f8c5aa8c31050a069419d835706f64474155535981e248343409425067e0a149ac8b3529d63f52ad6c1952c2156760d28fbca6b306949ac935ea84b03c45f193fb16351e7e0788acd15762b1457f8ad3050a081c1a1935f06be1e7a9acd4250f4d076e34080f103b64d64ace8acd15ae2bfc569833f05d20d5caab559d81e248347fd958784c6417aac1c5c50d754d660ed827f26b155e619c9557abaa0dea9acc1db01e24d6407893b9a41a3fea9accacd15ae2b4c1748ffaa41b48345d882f517dd483617582ef1779076e0ed915786da09d41c841db832a076a35ed1570559076e0ed82050d0203c465e95e30d7a0d9cae78a73067e4ee235ecb61067e0a141b1920d1fa9076e34080f103b64d6412686272aae2b3457f833f0ac21c8c35e887eaaaf509caab55658d5616aa9acc0a90d024d6465e5557a93a077477ac5e51de9076e07881daaa9f02a4727c561068a393c6a641dba63a00340ed55058496091c021931ca9ef14ec23054f187460e7426c53ff8d5215b498553cd8086010415f535d8d921b346314e7bac962fba34bc0b116691a4eaf887f88b1f1a5c2c786929c532ab4b02912098e34484ad6488d9cf638a40798ed884b30d743a142278c32057e0e7865481f71f2c11340f181f6584c1a7871304b203c40cd817106ea568c59a894d0162057c0e58bef111a31c4ac59505051653f40648c290eaa03c4ad18b35068202c4b09834f253622443c987cb2b0e370c1628c23034645ac313822498e3584c3548754911b03ecad182590336057c0788b35016225341ba9613069e1c4c0b888411846370c3d487cd111a1cdcac587352a0a14bc313828b044a53f40d1819302ce0b12446c0f12b462cd4b0988411846156c12c83750d5230bc2448883019603242878c2882bf03c407d95a3166a02c44a6825903360dd4b09834f0e2605c49ae80fb01e2568c12c819b2c264f343aa8bef01e20a0459a80b104b20dd4b09834f0d52057c1b18c71091215b49ff888ca79b2fbc1408ad7166a02c40cd93cd2aae30ba9e6c375069e1aa439b815f0ada31c29aec28903ae4a7ca269504a6170d3c9e6873aa2970b0c02382c09faf09c4737d1d32441394e0c8911b29f931c625384891cd9244e00a800d018506ee2ad888281f7096407d81cb04b2584c1a780fb06da065413b839118e21c940dd8e530c76244c14681cf0b5643fc4784913ac2606546e689129ca703c4729864c837706ecaa74e5381e20314ad986191ce531c6b098e9d1227244cb104bfb803a004c05f4913a1fe2a846e196250f451f3ea1a87a281f703c412c96130e260d3c1b680fb17f60a243e793cd0d421acc39289130c76394c0588c709ca709641b69613069e03c414493cd0e4a0e443898bfb196e097a6fcc3690309244ead9864d196e4a7a3e7c0f104b2584c389834f06da03ec5fd82890f9e56cc2b687390e760e3c35086b31946075c94f80b129dd1f3e07882592c261c4c1a7836d01f62fec14496571b9a1f3c0ca89130ada1ce439d838f0d421acc6518e691bf24a7c638957915e258d4ace4c7183ae53ba5fdc28926ba04ac0b380bf05ce05d410892b4922703c406289131cd20e3c73f491381e20314b09834f01f60a24b2b8dcd0f9e065412c836d0e262fec1c78ca31bf20cbc1028913068257343d187a92c6a1f340f3822092270964b09834f0512328c94f80f112262d4c0eb944d2bf12fee1a7828906da1c4c1c894290a6e097a07dcc71071e1f3c078819504b20db4b098bfb0e4a03ec058914a81f703c4b09834f279a0c8c12c815f0c4e39d47348e531fae190407d812f26ce0b1430a81a31cde089437b87c91b6350d455640fb81e2394c07d95791b613f5e078825902be39a4b09834f279a0c8c3138fd7025e0b142e7864d0b3e1864a7b4fd781e2394cab280fa97f731c41c787cf01e20654b09834f17f615b439d86811fae5814a7880b1164e4c2c55d54f18162394a7ebd613069e03c40ca825906da53c47eb8e68a9e3584c1a7856d0e761acc74e80f1032a09641b68e531b623f5ca78957983da4b3c73754f181e2065412c836d2c260d3c6fc80fb0646595a7ebd609001a04ac9ae83231d62581a5fdd6131d3a03c406295b31ce239a472995cd0f4618d454c966317f53a761a786b50ad61cea07dc0f104b2560c07d8103019611e4b144e53964e2aec1798b5298e3584c1a781950f9e3f5c729856d0e6e1a0407894f10162584c0ca834f1fae394c39c825906da0e4474e8e7f04b231c482a80f704c23b7274ec0f12c2606543e7834f1fae394c2b687370d021ce4a78825906da0e4442095791b6207b44268e9c9b632b4c51d8af106c636c4ace55798f9e584c0ca834f1fae))))) (q (q (q (ReplayFast.packedGroup 6 0x224c3f182d698e331c40ca8e0698e3094c14f958d18e203140ca827701620d043a480f11cd2072c6d88a7317a21f3c7604db1868236c4ab982ed2a5931c60ca80f118e238a687f8a7298e306543a481cb18e2536c1768e289b631e8c8718db105da4fc453e4c71832a09dc05881cb0ada0d043a48e692b4e536c71496250f461f243ed8c710e921b241b192371ff2508c371872521ed569e6a4836d069615b4389816d0082385492780bf1d8a084407b832f1fde0ad422b873aab2f19cc370558d832a0a7c129834b161a28ec05883412b1a0c2c06a8489110603fc2a6878f28521f2cacb558d853e094c1a58195161a563451d555f8abe51caa71c627285145b62af863529c52c361b6916c853f0a7c586955ea5eb19043528732853715b439c87370c76190497a429985320a6a14fcb0d01e20a7c5398b61040e505e1b29416ab1b02c4ac9429f853e2c3453180b12b19508e1a5873b0d02446410d838f284556361b49592a243178c2d5429f961a52dc1b3829e961b44845868195166a0d640788b1b067a4372abbc6a70e2155c63538732aa6300e40b7429f840e02c414f878f2aed0a7e058829eaa5f0034075429b81620d0414d8176a24306540789121177a2d841a0939386b21e7e1c0879f0ff144860ca9120a5e30dccab851218676448486f8b7ea24302c41038367053e2244973429b85460a6c978822085330cec14c4c09a81254bc760487b8ad61afa3b0c36706c62dc214fc3410f261f2c3b08177053e0882129d58d10f62abc9c982532a622e9c0e59121181154c606995b32a6156369a4887b2c3d54fe34090f690f721ec5aa81951e3e30c29afc57502c249f277ac3451de921ee0ca83452a7e57ac3fd879326be590a14cc7a30f521fb43e6830d053208823b4c119023a1da2129c87b04a6066a43dcaff0ac22aeca1f87930ff603c4566833d032a57ac56b425383b62bfc1298a3b15764d7c3d487cd0f4643ac058958d10f5519e1b4947c84a7065451d946704ea094aa33ca3b069232f49d3c2531475076e0ca81daa1fb44f40e341db83b657525a5c20b225a091c021838d8b92071a12dc2910d3616ea0edd5a7071e076c9d39467286a21fc2ac87a3067e03c42b0934921fa44246a695af1faa1c845a5811701521a0415486272cb2480c7cf41db84b6082cad3838f071a076c1b580f10e9a32f4539833f0ac2582c0e187211112434c1b791091a9a57ec54c811701525814550560b81e229cc10586270c6254148968247153202a40218d4d038e1eb42e485d511161564550856909b21c342a18545256958260b68424ac0b44b41228645038e0f0401e8e0302de573616e832eab4f096c07895a717c62abc19e95cd04ea2d549c981a501aa122407f878d0f1e43ac3e5947d06160882ae6c0f117c6076c1b5839106922d549c995c5834a39dc3618fb0ab4f096cad382752c2156ce8759500ab4f076c1b5839106260d247fd81db274e4de487e542583d63fc287ec34501e21e8c43f935f22123f541538b1a997b44e41bdc89127e1096e0ca837b1979095e12d830b04ad0dee87e838f06f6483632d905e86f75094906837aaa8b1b640ab94b30a090dee19f8a630f9e0dea87ec19521f9519e0789466a1fb32f4a1295f521fa48361a28ad322120a9c7ea918b8f3e21fa569c7a30f3f438c973437ba2120a9c7ea8233a86a21fa0eed63f0a8247d20edc0f103b607745668aff15a608cc56b82e92b4e07741198ad315ae03c456682e92c7908ce0ee8aff03b60d2455d935f0f4643ac569960f231507760ed833101e207749068233181230c41ab837b0ff2438c61883570e8508ce0ed80f103ba0d4c90683312a8a2ec45f7879f04660e0c3fd8793110244247ea82a90ea63ef2aa2c1db03ba03c4906879f2a8a569e3a995a6ab5b12a404255a781e20d4c11983311f7a56b488482a91faa559ead3887eaa8b03c4a13551f807a05ba16ac36305aa0b5c09a86c50d9a30a42ba926124fa1c2c38786750b8a1b023cfd56703bb076c0788349071607740ed834906621e7cad98b272a8a069405887a30f5243ac3e6822106160654a8f55b383b60d241c6838b0f3e0bac7fd479f81e22c6c9af87a321d603c45d881952c1e29ca16cc2a91fa907765f18c0905d657120edc0f103b607745668aff15a60cfc14285610f3e56cc56b82e906ae591c16c87f90ff62bc43f6879311020814a57935f221235347ea87212b9a2aeaad9caff071e581455d95b3231558169a48afeab672b4c89c87b12c1d1e7e0ee8aff0ac22b4c0788acd050a0cfc3cf8ac506be56cc56b82e910ee0b643fc87fb15e21fb43c98881040a52bc8848d4d1faa1c84ae6c11701525732afdc33d0ab604840bd55cd8d0257320eec1dd0ea6076aae6c6272b990b662b0812105b157e63fd9646abe3179438655e18c4e17cca82870ca2730d142b08793110244e20eec1dd032a575687f8aaeab8b2f8c5aa9393034a39a43618f9e83bb076c1c781dd032a5844abed6252af94e761b0939caafb0d142b087a310fe44e66a691390e4107760ee827f2acf03c4906963c83bb06540ed81dd2acd4ebe8d487a2a6e7158488ed3af272907760ca95e301e20bac88e41db81e207745668ad315fe55f4ae28ad705d2076c9b955c586da0e4413a9349157555f60ee80f1159a2b4cae28ad705d2) (q (ReplayFast.packedGroup 6 0xd74a13825915ad057e155815f03352ec66038bbd246e2ec2603ce77246e301a73bcc2f05da2fba5d2c35d2c6d1cae142945c844f389c73b80f92041057e07882d5037609cc155815f06620d4411381cb296e58f4a1182ed29d5089e16a81bb0556057c1a88375044e072c5d2919d039e07cc89f872a974b0b540dd82ab02be0d44139826f10f71d4c819422783760b54155815f06a21d4c11381ba8e571d4c06486e90e1d089e139872b0c16089a395c203011e089e254948e82bf06ec16a827302be44b439582ab0eaa089c323958482bf05c416a83750376082c7eb8713065e1cac155827301e21d5469e887b0c7a190c26981cb02be05c41ba8713065e48bc2538489174a011402080851e8e41dc39b90b5099615aca4d54b781e22ec414f8bee8e570b541ba81bb04e6082c113872b225a091431e81b5039652dc0afc15f233952de078817106ea082c389832f296e190c31e94fd2992073c2d5472b81e20dd40e5872b233a073ca8d863d0ca95176174945caa37082c1ba81710e260cbc99181b503e607c4a8d8fa50182006ca95c2950cf61c32a8dd1bb056a043c0b7472b8396038c078817106ea082c389832f296e09cc0e7953f2646191c31e8643094e122491785ab08662e940428045008219f4a8d872b2a59546e50590b520ee3d1c265949b85522f5a113c1bb05aa0aac13980f10396546c7eb81bb05aa09cc89683752936089c8ce549b8ea606ec16a820b04e60914a4d820b02e20dd40da94fd299206dca954fd785aa0aac0e58fd68cef19dc386553f81ca038c1ba8171041606dc0da80c12a7e00827ebc2d5037609cc0788fd72a3724d44a6897b127a44e4174951a9faf1d4c16a81bb04e6526c16a837502e206ec139820b107a02f405d9573233a44fc6b081cd1fae4c8c010929f03e2043c085816eaae70b540dd820b017a20f41ba817129fa54fea64952aaa5b06442a5552b8416073c13785ab0c7e4cc2a64c71505260cbaa5bc5a9003e0a529d3c01b00220302155c2d5037606549d38349161a03c40e5874d055638a2a09c4270a950aae19e82ab282650d43d1957318e254b2a09c33d14fa2ab454c8363050a0bb43648d390f461f863f082d68557191c7d293230d02068c87f833d14fa2ab41b1828505da1b2415587db21c61d029d3c27306da0d24abb81cb2afa57525d2c67723763f5c008922e90f74c8c39a917b036e19dc43d42d585aa2e949d34e078666381a5d2c2d5033606ec13c82d5296e03b432d8ed096c30cdc1c04761867a532216ac19505aa2b14b058ad685ab0b540ca875505aa06540dd80f10ec20d4469e952b16c22e945bf8b93067a504c703552b832a06ecb088760974f0cdcac7476185aa0654078876116c22e945bf8ba70f3f0cdc89191071c0d1d86b0580f1177a30bc618833d224649d443f88891846438c86995df1a7244246148c1b022e12c42b484dd09b63a4493042d5832a06ec078879f0ec20b545b08b7116fe0cdc174837f0ff21fec871879311024a6ca9595fb173e2e642b48ad3174e43763538fa495a744247ea81172a7d0b563cf876105aa0cdc86e42d58f3e1d840ca81bb01e22ef419e82d50ea62b4c60d96131a712b4e1a8864722d6308c56995faa4eb57ec89d855885ab03c45de833d05aa0d4469e927518350b565f792e7186203c45de82851122224c77a87e305a91e7e0ca95db0f3e06540dd83672c160d440788bbd2c0a191c8b58c232c3f57ecb09d4070f4558461a88d3d2c0a582e19b9392a99357eca64560581e22ef460d833d24eb02cc69c849524e91e7e0ca87530f3d509e1a29426ab6f06d404582028f3f1e7c906542791222264400cef51001483632d90328f3f06543a980f102a21e7c5d38b6116fe0cf41ae83810ff61e4c4408ef52b6d1e7e0ca80f10f3e509c5f1479f832a0d9c906833d2c0a1e7c61856059dea22443a1520d832a1d4c90655b7a2123f5408b82a91f7a07ec0b74a0b8ad6282aad9c42908fe11d2abbc74907211af609086bcaa8f06d405e8248a9b700e40604ec18b2e195a593c28f05cd094e43f87a3067a44241508fd4837706ec1298b269c0f0d7417b837e964f03c459a8b1b053f0cf486f4253837603c458d8abb053e094c1a581cb164e06545868a510e922d4c638c6c91c0d06ee63881bb1d8148de17482f117c1301e17b8c06a2db15d493e41bb9e3e06ea317c48908e106eea6d8c7117de0d8c0788bbd03761d54375862ea233023c0b7488f811605ba317c48901620d04b0d87430c5e224444a87930f2245cc432943f02ee040c334852b023a223c23841bb837631c4760c34121be2b5a10dc21d0fd906ee63881bb1e3e02c41a08c1b22da3b020ddcc7103364464129856d29b631c414f821b1e3e0dd42448171246e15d406495b3019606ec6115237891230a4aa386a70e1653d425493b32c76304288ccc710336094c2b694db2aee086e1a08c7104a6086ca754e7b87ca12a210dc0b1068203c4a118f1f17de39ec17683632aba189c44892370e661f2c3ee821b0d024462ad9c56d0e261a9c25887331a2e136297ac56d25e955de638829f04a6536c1ba826103ee0324abb95479e3e2fbc6148c2306c61b346e195470e8956be1ae95b6853302c414c55a7862a58c2ac6c6a70e15536e0e5829ea847437c5de4e0786c60bb41428de91b63) (ReplayFast.packedGroup 6 0x4f0aac8c5551105563e1a681bd2a721c9c15f5587866e05f2ac2c3392bd555f69a78462aae3189c03f531389724c4a7ebc3ff26d533867eb8ce1133d0f0e7db83c31ebe174416255658b8a172416054cba996283aaa9c5c71029452636486cd18550b6e8a482daa1db43b4afe552f86ba38a2a96d16f0e3d54861b5836d1f815456a8a85130a322a7aa8acaa30a162aa2393c34d0e4d544e1a7944d0e7553ee2b6845ea9db0cdca3654e393024a844c654cb8916285a026c1b9009952f6607851d18554516288851322893d5e1458f56a6270a2c98954b186b60e02a55cb791a72271a2ddc6a30b75523690e84db057a1362a2ec34d2979508e3c9817ca82f0104a7d538d8f264a82944c5cd078548362e694aaa3d3018c01e8090a3131ebc0c250ef86b643ba897c03d2aa543e60c5816e9faf126424589a09e43174435c4f13837e17146aa4c5f98be30ac28c8c209e23054c2804e8da73a27a273bc8290af5399e2d085970d7139565588519154938a619c94ed2b6137de2bd8d458f5e061a69ecd3d184a145c6094d3d8a3a14646064ce189262b6262fc5130a163092617d50b2a41302619a833913812ffe00b800d02651a6e34d956497af4a843e295fc90a30d7442893d4974f15acab84773816e18d43b992a0973302dc31a8c088cc7198c44a4b938a6e538c0e14b71868a1e4c4408d4d296202a47eb46bd8d161af25a5d12f0e410ab634082ac924b06945de492385be097a416c4b906190a6614c8c5f17c50a6634482988fbf01ac0f147a7866643c23b2c65f20411d86acd8edc8e8b00e49174697801e54ba33dc5cf038e19e6007800d01d1199688d86790a95133614a832e8857190c3528734870f10842544355854a0a8c790430f85023fea186c67b05290abe06b95b284f7069456b425585e6523416b422b8ad61362104c8512535057e87c825681f71abc999407781f6218a039c0f100e601dc714410b8c4e2d2a03bc073021601dc07894eb17a206545de835d174d01de078807317c60d140ca942280e7042c03b94eb00e6129c187407380e6057c17a82f9055e30ba03bc07702be01cc104963c80ef01cc0af807704130bd417c8c31185e3bd4244889110c6076e39e86690d8a17cc3874077ab0e54b4039827f241901ce085834922ae042c0ca81db29d601cc03b95f5092a057c1b395bf155a0cf469c85f902734f1c3d44077861a2a62039c10b069206540ed952d04aa01dc1b5807280ef042c1a4819503b654b40af95e3282e0bac1044073a9d6282c03b815f04560d5413d81e703da01cc09c427b94161c4c0788d891cfe09ec5eb430f89124152186d5cf1725076ea9681da855f042ca758c1b092a0d445058c23067a34e405987a90f5a1e4407f80cb28ba066c1ba80c92a2a30a212ac3491a7a057c0788a0b2ae606541c8836d00ee0cf43b0822b06aa1e8c3d487a70fa221943ef82551e26564402091e92575095617581e703da09545b842099a7a282c1c38681271a1c4209cca0b00ee01c419e876106aa1e8c3d487a721d61f4443287df04aa298c1b49513030901de3b0822b0f461ea487587910206125473b8b9329962a62039d545141634f4389821701e2045c0b681670d2e08ac0af8a0b0e8a07b40f3807900e601dc19e87610f461ea43d390d321d61f4443287df105a0954491892517262e645318b9f1712157c2578369030a540409c87f3019a1d942158209061e0a0c14e82e7099a52cc1d284eb08421c04746425586ce095412b830d01ee0abcac286648e8b1d8411587a30f5237dc3c88745020612545c94bd7941634f45eb822b1ca92f5e67080710e264a2416e816e84571d8405987a31cee2e4c1158a988e8b438c875836729962a9c27687448d2f0104916827a86ab1d840908354870f1d8435e83558f462e641aa8aa084f74a24020828f0265042e078810b06f209ec58d8335284509ee14f810b81e2042c13d8bbc85331a1c5eb427b81e20654714410b821654b4078815f053254b413d815f01e206940ed834b2b1e3ef417c819521fe2ab2085d52d01e2057c085829985022cd434b95c48217042c13dd0ff2311042ea96815f01e206940ed87130696282cac78d4504f63ec41c38fbd032a0bac53e8bff06d202c414c81211cce0814788832f0082042c099427b82be0694078834b2b1e55cc13d80b12af9563e9c394190e6955f673380c517f655f2ac2c6812c05076e0ed815eaafb0d2c0eb829aaae70d2c1b59576aa7f0d2c505552d83ca057a909c5ed24250ab608b82aca82f0c341428a7d282e2dc2a8dc337221953ae1a88d3c8ffb0a141ab96470ffa0b5a155c1b5055552de1a8832ea2131a041ef854120650b6616c9108a95f12a481050338ad2119c8198464a937174435f548f8b9e1922a2ed60516fd1af619e86bca46f174496246bd8d7a57ea2fac5f50cd1467600d801701d540ce1da84a898bf1a2c62f4fd78c4e092273bcb9306ca2a6216ac34520490aae05e8244837719f425c829482bf057c16a82ab1fae2b5c73b8a3b06d206ec1a880f1159a0cf41c087fb0f2652bcafd8d3d1f4a398c5784fd79cee28ec0dd80f1159a0cf41058275197a1f3ca574e77832a2b5c078829f159932f61a886472a0a3e92155c15f05aa06ec57f82ab033628ec603c275069232f2155c15f15fe06540788acd15ae))) (q (ReplayFast.packedGroup 6 0x16b430285c90b86171c0bf8bc30b260bd40d485c70e021c0c3759063103641022c9c2f50aee418c820905d1f7a56ec01b81a507622024405885d10d61a3c2c98639086a12442559168987b06947dd84c51f652f0e5e186c518792f0e5e68ba708564bd45e28b151786430e31a92d8987b35e416281172b3e0cdc61e93f90ab61db4448417f8c0a1c0c2f087010b92170c2e381df02fe5a3c5da85992d2e44f47f382a521855a5e32a905e82ff5a3c162811729fe1b14acf8c0d0ac20d1496c8633165a0d3412680a92ca205fab4ac7932d27211c1c2568f8d8a50c61ae94312b0956eeadd9062946b1c0c30285c7146959fe3c994c09cef39dc9fc4a358bc2267c8204a258b8e17247e3968107fe49a4709499f87d20ffc7158d3320990e2e2b184d883bf267c1c587030e0218142e181df2d1e59fc0cc8a29092e28d24cfc38b0e061c0430285c90b86267c0ef968f2cfe28940cc8a28944b145c2888a1f144a567c36c89e705d627da1c5c19907155a2e1f490491e4a1314b455691832a29dab45c2a917b50e2e38187010c0a170c0ef968f09360e2c51ac4a920a90e2e38187010c0a17242e181df2d1e126cad687030e0218142e485c70c0e170cb3f81df133e5a3c03c80730716126cb48968b22d20a942558a351c915a461a382c12a9a0a2457683e922ee38e2b45c7030e0218142e1967f03be5a3c039849b0d8a0654b458a7687170e2c71390351f623fec0b68517054a137c5ed568facfe28443628199032a311454a849d2d171554a1ec57b1db637a27f4caed098a39247f481e720c52bb65768e32a85f38cc90883e91c7114ce2a0853309b14f1e2b893c4a61314e42c550aba156131483852d9ad164302572c16d09bd0feeb1b83fa87170d1caf1839085fb079c7d441df8e06170c0ef902f0e0617242e1899f03be2b947238a350715077e9e387030b92170c2f087010b5a18142e38607133e0e2c98489a304ea10d41bc86eb287a5a3c96c82fd1f7a38ac01b81df25010bf6b48928103ce50bc4058e49059640c415282fcad23384c7f492670056077e407878103be013c03e568f87161c0c38085ad0c0a17242e185c70c0e267c9848a3513455a368e183b2a78f066438185f3278d50f64cf85c70b921c0c7e3904103ce28d471953c780e612742a9857b278e2122984c63303325a342a99309136a1274a1e80a92d070d14a20817ca61318ccb468553086a1b1424b85110a2e5a0c984968f16921b6459283631b295a3e26f812d287a58dc048568393725a0c4dd568d80e626f2b42c56909b14c2631980791c66384c7158e49241700dc26282a524154b6696c83ff15db3f1c0f390408717171c2e486050b5a1c043818aed07154b6671983e9296638e2576c6330c6206642558aed22e2021483b90b522d200dc262920ba4160eca8b8c497093a281a8b4c085216a0a9482a4aed80e628521c5c7030bc217242e18607133e2b947238aed038601840f082df205e0db42e184c104ba0e2c6ee832e95db01840ef4ae59fca079c82e4ac3a42228fe36c91769037131440d4a358b8e170c302965f08c60664254499f8332267a4d1c34925b1267e2f987030e0218142e485c30b8e181c51f8a3515da154c4d18517032a28cc4cf8ab9893a53224d1c6eb06f22b943198aed15720d2496c855304ea50f405489a30ad2137c26c81170a82574423c8345027205fa4d1c9a315860654ae78a3695732acc55b85110ad24ea455c4aed80e6269a573d169076528d60cc8a350c620de43758ae5a18241747f2907d054a00dc984933a946b2bb4b3f8ad915d22b94acd84970a222b9c0ca84b122e228d2576d68515da18c4b45c4c520f95a16576863121812bb656c851715d128fe38085c30e06181c2e386052d0a0664b3f8ae315da123457f959b0a22145c57d8af5032a12c451f917189b214bc8b85689a44a163ab42c6070c0a1c042e187032cfe2b8c2e381992d0a2bfaae1d5c3108d5a1e2b292870b155a16288851715f62bd4b41c56927515a067e883e91f8d59fe1a58734acfb158c87b42c7869a06cc163529da8c2192438b929cacf70a2499953e1867218cc9f095fcacf31aa4af55677890a0e143338865109154fe3a4953eaceb178c1ed437d86ba0df2b39c33305ee2142b38c63b266159be32086b10e7559b61b493d4a76f081c9db566b867a05ea196c55f0659560609795809a2701546894d0f83d6343a983c029260d10ae1a8842aa4871bfc9214cd980663362929c06d24a559a6194807f0c4e0c5c12554c986d23ba23b3c5530ecd51661b18b66a5af0cdc96b52e382e65322086c6af29e25164971810d09bd599e93c82beaccb0d0c38f5661868205f2b2ec15725bd568609795a0ac970c441735643a53629e262dcc5b1882142c61e4c5b8a22145c62d52d7a5ae05f2989c125262558f69ca8a7aac7717441e55637802a003405f5171a35245c28c4d1890af558d62f885aaac53309c2858c2cac4b2a24b10c50b150d483622e920cac271e6c27f5611842a1892b06d60d15b6142c56e560d8a2e14445775605866e4792b01c5410a661372af5c34f0e7539de73b88969b2b36542bd55e386360c4416055db86ba4792aeacfb709bd5716b06922eab37154c2a88aeca9bf0c8c14494dea75703040de93ab27993d5e25a8f568b770a342dd53c382e2) (q (ReplayFast.packedGroup 6 0xecc0fc87030b261e140d682651c711e161f291a08ef71ef499d4593a3a2164a27cc4f92765164e38183b303f207dc71383f32029163e2c783f3080a423a2c7ce4307de38e20d4c1a9211e0fdc83643b380761784a3f426587fe41b20d6c3e907e638ca0d4c3cd07de164a03ec42d08c901ee01d85e10e0606a403e807b035a38ac679904d07de41541d98ffa835b1784202880c80f701f41f281a90e021c0c831803b03ca01ec024804b008a00fc7978fbd1c5633641f987c1209a1dfc7e9885d25723dfa03dc1e507ca17842c78e2b080a0fcc82a904d10f232ac9958e7f10ba417476e802500a201ec3bd91c1035a09922c7c2011ff501f638181a900fa38ac01d84190bc221a203ec1a90e0617842c78f7f00a6249473f80250f0a01f400380f903ca203695890548f0b1c0c2c78f7f0f0a413427581a90e02418c01d86eb0efa46f4292880d20be105430590551d72593a492c7030f0a41340d4934520aa593c3818fc91ff51e1638181a90bc2102c3c2885d268a415407b82c91db921760388e7f0ec203e499590548f0b1c0c0d480710b1e3dfc205928f264a10d4029803b0bc2217482a887919564cac73f905d1dba009404a807d0ef61e1405c821f04cb3ef41328ffa90bb1c0c2f08701007606a42c7840b00e24a3c992847910ba20546c48d8b124a112c4cf8874924b06a401d840b0e061c04038858f251e20542f0932510ba13442b48d891b16249468b899f89f20f6a492c03b0bc211949d9915f085a1b44656485d80e24a3c40a856921ee0f6a406c4bf099220540248f2e8b1f1c0c3cd81f71ff5143611a921c83531c0c0d48ffa83bf13ac29241a98e064104380906303be38ac933880f0f0200ac0d4850d20aa163c7bf805300fa03dc7e48edc8d1f08d4a6c458f8a1a077c01d858f07c6107a2c7c5e10b1d143601d85e10a1a163e0fb86108a1b1c0c820870120c6077c7159267101646f40d495bb0dd6103c305904d0a4a13ac3cd8f7e894315dc25341df83521c0c38095bb2082418c01d85e10dd63fec0ef90550767106c93741df83be14942de883122f20eac93f8437087200dc82e8e7f19623ef20efc4e524d24134275816b1efd06a638190410bc20f944cf403b8e06171c0bf83b3007641341f4904080770ecc0d4850d034e00ec0bf81df0c0e171c2e485ad0e02178438186eb2d020a0410b858f07d200dc66084a12139163e84082a503561efc818858f05fd164e83b83e9211d163e16595c6835306a40d3450d82fe171c2e187030766143483e83e9213114361d9803b02fe171c2e485ad0e021c0c3759681200e0fa401b904d213a4cec250c50d098a1f04318968c876717840d386051a65069e01d817f0c0e171c2e185c90b5a1c0438186eb034e0ecc2508e491c2638ac286c037098a0a94b44933a89431c0c38085c90b8e181c0bf803b1c660ece1f983ff1f8e420482086eb00524db4165917720d90bf691281ae834f069c72383ff20f9069e37581a707e60ffc820906d21023f1c014936d059645da0d3c6330c62384c7248e33098a330401b8ae6807705fc30385c70b9218142f0870300762bb41ff83e9285e1b6471c806f03c100ee2e387030076401c260907e807700ec0d486330c62069c0bf86070e02178438182fd0db2571a17ec3e90b5a49a4512920b213906a60bf86070b8e170c2f0870320fa0fa403081e121321b6493441a7946a05fa01dc1a902fe077c381803b034e0bf4715807914090bf601d81a902fe077c2e482fd08f2281403c83b31862065c54783691b390bf60d3803b035205fc0ef8703140a01e4b2641a7835200ec0d3817f03be171c3808ae505fa309c5e0850d05d630b436c8bf28767145c2888c27185a567c36c8bc105d62fca0d3c1df0b8e1c0438195bb15ca309a01dc7030e0218142e485c70352069c7f495bb05ea0bbc01d817f2c8a2ecc36c850d17bd0bf62e487012a99069e38187010b92171c0bf81a70b5a1bac17e87030e0218140bf81a90766128401dc03b12ad12862e485c72d02591426f8bdb05ea5a2c82043b38c0a4b4a187c03703610bf657683ff1c2638ac724803705ea163c91281b0834f077c30385c90e06085c18784a1050205fc30385c70b86172430285ad0e021c0c37581a720063fcc17e83e91c3e403451f9268834f069c0d28635043e1a3c2c983b307ee401a1d9d01d07663ffa347d43903ce385c71183b3876620342c745938b2639ac31cc03912ad164e1f483b3101621ac2c790111a0a39d2250c2811f610c3e0ef86070b8e1c04381830f206a1314803430f842e0a020d4c17f03be181c2e385c30b92181438087031af22e9c21592f50e66159c0d4830f0942145c2c982f51879164e5e883a70c6a0a0480144a189422f3c31a8281205d128617a959c861f128458c82f5061d128625085171685128625082f50a2e2c6a250c3a7091a128481d41a983522cc428b8b34835306a45dc8c17034a1dca0d4c1a90c6a2edc60d81a5092e128404241a983520e9c28b8c1a83533f1428b892482ff077c30385c30b921814381817f0352305456a8d79174e10ac97a8bb5181a2cb46058121034a02dc31a8f0f1a1239920d4c17f0c0e171c2e186050e021c0c0d48ae3174e10ac97a8adb1566430c56c41a98e061c0430285c90b86171c0bf8bc305ea3ef437587030e02) (ReplayFast.packedGroup 6 0x1404685805b09d649c447f88170b5649942f792cd05a2368a027c3ab0ba607cc3f38e7f009e077c672816b079a108463f8055255a1de490488f91fba368a1d5c2650bb6077c02783cd1cfe07cc38a85350e26150c26c85b1075636746d085fd10a6215c904903124e2342c23484c919ca05a42108c7f1a123f74a3b82971b4613946b888f905fe165c8e744699b42150c29a84d91cfe07cc18c832715b610840b48ce508d235c21d5c26503be344c2ed8e7f075613142638d85192633dc37d816923fa2f0c68d43ab84ca16c42a1853509b2176c0ef804f079a39fc0f983190e260c9c56d88fb15ea108401e83ab02d20b0c0e38acb0b9e18ac6c290d119ed18ae2ed839710e61bd4342885510a61e842ca91790c5633c21d5c71315ea176c1e6853d0a86140457784e909d6139c6838d1b1d8621548bc83ab0aba10a43f788910e7909960ef804f079a39fc0f9853d0a6a150c6cb826509b2374c2628adb08422b940b485011a2213ac5774ae59af6374c18c832719da11a616182a7159509960278d9703be0f3473f81f30fce05fc7018ced098e2b6c572842083bf013c73f81f308d209946cb8c8900aa30ec0ef87e719da131c0b791d90f3637520efcc3b009e09946cb8469191239fc0f98dd3098a499c402880b241246f47ee81df1baa1e6c6884c3b809e0994375817f1ba61be46bd417f8ba605fa132c265009e11a47698c591b0509962ed804f079a11a42108e7f03e6151c29a81ed0df63b4c63f826517be30ec2e987e725f6380c635846718d2131c21e8c34987731fc1e684210a6a150c26c8c93098a4be461d8c6f0f361c32234c1f308d21f9c68c8d0319be130467a4d0383e611a43f385d302fe380c2638d031bd61bfc6c54deb879a1c5c38a853d0a8613fc6c384e912de35ae9108d829a0739fc0f9804f007a11a43f385d302fe4c7414b8ae50dd6176c41d8805241249c426381c50a8e14d443688070aee340c6b58bdf046a119c2534ae58dd6365c67684c702d6344427592f90b1a4572436c4e922b248aa234c04f1cfe11a46cb8dd315ca35ec37c85bd09d645740b68cec88d311a46b384c11bcd0026274800923b111a67dd804f0e1a11a44368d6a88d3013c386853d079a150c27f86f50a6a13642608deb1b3e13a42344fbb9cfe340c37a85db25f2131468ccd9f0982353a681c1f30f36340c2608d1891f31c5c38a88f90bde16aa684cae315b61a345644c598e2e30e613193d884cb30e4646410d871e1d4a027c7990b92013c132810d02fe21b62a1853509b214f41e686c509fe353c6848d6688d3131462c410d8a7a0f342a186c509fe17240f987170e2a14d42ff85ab195a0074009838d021a353c274896f098e131466f87e71acd099602787990b9239fc0f987170e2a11a42ff85ab00260e346a782970dd635ac380879b1ace340c2de84c504c911a62e4804f03e621b46b5404f809e17240f992ce82ff07cc38a87130fce380c35c404f8d1e2f7c3cc804f0b9217cc23c81f30e2e1c5418c8713064e17fc2d58cad002607141c6823502fe39ac234896d0cd2378c4314469803a11a48d28cb288d310f40798d9f08d23312735c8cf0c6222ea0bfc7171cd5013e0f9804f02fe30e65ef8c7682ff05fc61c8c8c82ff07cc027c03d0836024402781f31cfe18540bf86eb094a12a4347857723ee35aa61cc5c9079a07cc29e85350a8631fc2dc8fbb192630e430785e109b213fc64a8d09898a1bb42748c58987330e46848c949873324c63f85c9079a39fc38b87150a7a14d42a186c509b213fc26284e9187225bc2ff85aa9f7731fc2e48e7f03e61c5438987e718d6380c35c86eb0e023254274915c8d1f07cc2a3853517be1a3c2334e7f9f7639fc1f28fc7269e2bb27fdc1f30a8e14d4230822d08bd3f1e7fd8fc703e6011c097838c9ff73f1c1f281f30c2a3eec73f81f31fd24c045764fe98a6a150c6d64fc79f8e3eec73f8c8907e636ba7e3cfbb1cfe101c1f88c829f8b14347db4fbb80c207cc01e83e501213b7676e83f707d236aa76ecd8f07de364a73fc3e503e639fc8f48edc8a1b07cc2a3853518f214342324e7f880e399473f8d970baa32c276ece7f18fe2b542f48c909cff0ff40f98e6507fe32241f291e89ccb172468241f383e639940f785f11ceb1c5c32a8d629cd719546ee4e6583de354a724c5cf1abd32c638b8715073e58d20f9c1ef03e231dc0f781f31962356a723d2211ac532c665887170e2a17541ce922103de358a711c7150bde0b943744cb183de32c46a74e178e2a17bc36f462b8c560eaa6cec6f51b4136263a681990e9d34263818c989a0b1c5c38a839f224133661cf9212996307946894c3d887a0eba5efc7170e262f7a605c717104d2f7e11b962297874d2c4294bb39b4e0fb464c4aed95da31fc1f98d8e95db0fa41ff8c828de3362c3788df495cf1bbc37d8d8695cb05ac6884ad98bd2358a56ac7170e2a0e742ea85aa8b6f16dc2628437075516c62d985b11b412ace9a7849f26a928d6030803d03e20242512c5d12cf9267e24886310ecd249631a863314311a5626285bd0d2921e6380924c90bb0d9c8f987b72781203606f94e48f7b0d0c31987668f0b154c6fb4593869244e20bfc61502fe17843084591869e159ca0243b38f2622047c88fd484cb4be427585910a4a1a549148830835b)))) (q (q (ReplayFast.packedGroup 6 0x1bac0ef80ef0ca108d6018879708121e5c3c3862b046a077c0f980312602001c3f38681009e2b542eb85d5073a39fc38b8715063214f438983270a860eac617871b060607b42f44303852e1fa440d8af715f61554181481b8a16202607889a68e371b5427f43038af654bc4238303110240c438d885725091fa65788af50aaa378cb4943ab852e0c643898327097e1abc1da83ab15fa2c04acd857b1bc6211a1d5c1ed07551e5e3c3862b046a077c00381f300624c0473f934f0d5e2b8407795ec8f0f00c420b8a348c57077c0f980312602001c3f38ad5243a0cac38a83190e260c9c315934f26aa30bc20a845308a2092c2f7810d0e1d18ae0f980312602001c35781df00622b5407785e51bb108d601885d5073a1c5c38a8d6a83bf07cc0189301000e1f9c56a921d1cfe2acc25f86af0c563edc20b84150812077c3c3879718f635d402a91d9046a361a3cbc4bf052e1e5c3f483ab98d6320c43683ab19291fa638981ed16022bac31885891bc91e5e6448daf00aa48ac2f78dd48f0f07cc73f8031243a4c0400387e715661abc3158fb7082a2b5434785890ca11a3e6bd823515cd18ae1958319093e114c2288589049611a431586579b16194637d8dd88c571c4c623834521be37b460982750cb503be389874c800f00c456a80ef269e2acc20a80070e2617bc386874d1bb1001e01880ef269e105c2ea839d0e2e1c5400385e9a44232421d5c5e71921001e73f803115aa03bc559934f082a10240f985e903da1bec2eb9301052e14f438985430c56179c32887110ea60de418187e920621dfc42b80071d864a141d546518e261d346f6462b8e1a13fc5798af90a162bf22f4c713046a1c343a68d8a8b6349c468342358bce360a077c1f300624c0418c83272665013e0188ad50bde08d407781f300624c0402785f323962b5473f853d0a862b9c2f884ff187e0ed4627847f144514361a293e2846b1394286823500621034939450d846a143427584e902d6347a292cdb309d240b2286cdbb09da05ac68640ef8062175423c93550a1a03ba027c235009e00c40f985250832373c63c8d5a8a4b11e401881f326024d3c7e2812f06320c9c16186af0c2a356a234cfe90c2908d623482351aa600c456c8ad488d308d402780310baa07cc63c8cb11b6508d6027847900622b540f983cd046a3f1463c8ddd0bbe108a11ac0310baa03be1ce87170e2a391a027c0ef009e31dc07784691aa607cc018921d0c4e0cac18c80ef049618ac0f980312602012c1ce83270a8608d2234c1f3006210348f4423580ba026c75891d71e16505c08a40ef809e11e40188ad51f8a03bc20c85df192103be01884790a1a4d540f99301063214f429a8713064e03bc2c5838f01f61d3a077c1f300624c0423c850d26aa1c4c07786af021a1c42077c7130e9a03ba027c03115aa197c0278d5b0bbe358a027c07108f200c456a8fc50bca108c2f4804e81df197c6ec404f8cbe3742018cacb1cca00c403880ef08f210948d040318062013c73287170cad00c60778479009e07cc2348c831b5e00f411a8ca9156a013c2928db3007a01740188cc6846b16c401e80ef08f23fec0f9823512262ad2018c0ef009e363c21b81f300623adc07a809510121e1c05c82172c4e36da2d8c04f1aa5149602780ef08f23fec2d88d5288d311a42928717104e3772292c39f01de11e47fd87170e2a173c2d88ad90b5511a61cf80ef1cfe1c5c38a84690a4a365c6e885e90b56174c6e985b710161e5c0b5816d1a2233b46bd82a70c25149632f80ee88d303bc32f8c8881df013c077881b0a4a19446d78469191119467328c83083628d2292c81b009e14946d785e50ca207cc38a87170b9216ac0278d8f1aa61a3c7e492fb198e32a421e80f31175149640d8e651b2e399465885d31ba601bc2f88d7b1cfe499c26286f9101646f49a185249037013c40d8d8f1816367a40dc0ef103623fc565c04f11f723ec6db48ff8e2e11a44138c909037013c40d8db7009e23ee62c8d5290370e7c32887170e2a14d42a188fb1816360c2f885ab0ba613640f68e7f1b0600ac37d87150e2e0e7c2f885ab0ba6379c40d8577098a07cc3898ded15ea18cc3a98ab704ea52ca47dc8fb0bae39d247dc5f300e23b4c3288e7f11f645e442a92851cea17b475748fb873e1c5c38a8d630bd2499c2d585d31acd23e637a8d8488d307cc234487382da33a2328c04f0ca236cc5ef8d528caf52546db46518e2e209c3288bdf1bb919467248cb088d310448f440ef9b8e013c6d587170bd2195c1318d56809f013c07787171aae30e46e340ef8e2e11a4a4a84690ca2356c077846d199519462348c59009e3fec0ef865f1abd18ae2368cbe88d3013c2348ffb0c5637446b185c903be377421b85b91cfe07cc97d8cb300620994404880f0f0e1e043289479192119460f985c925f632cc2a3853d0a6a150c90c82171f92333c07a8095017118ae0278ffb03be197c6ee45b18e2e1c4c2e782370ca111a60278d9303e611b46cf8eb919890eae0f98de1045a32d2132c0311879077e38b8713291d05fe2f285aa809f07cc0ef82650bb60eac2e987e702fe1bac02787a108d233e437f8cfa88d30f3438b87150a7a150c36284e909fe23fc9108cf4809f0eac2e9871503e61f9c13285db03be0f3473f87170a7a150c6728d71009e) (q (ReplayFast.packedGroup 6 0x3422bec3a1074615f42c1854a88d311a41cf839d0eae1a14653858907d236f23abc469073e0e7476e858907d236fa342c39f07420e741d18aef035216f62c2857f0a9511a61cf83a1073a0e8c40d84790352161c2c08edd194e152a068c39d073e034423485bd01561a0c1fb8455080641a41008ffc8d0711541cf839d20ce0ff48428201201116f60558455073a0fbc1f483f120de08047ff445588aa0e7c1ce85bc8ce31004ab0446981560f9400c8013012211a22fac611210911a606880ab073e0e7423485bd89c238b41f78e2e89c30fdc1f48e3488d30344055845587fe1e1a1e8cacb2981034673d80ab815603441c5897124ea2bca1c9c4c30fe50e2e22a88270f2e244c068896705aa22fa068c38b01a202ac2b484e081a30e741d18ad481571fa42b0857b11fa1d5c22a87e907260e841ce8845108e212442787d123061e4c4408ab510ca53046a68fd5296a045c05484690d0216f43138805101e5964233889b0a6a14dc45f93490c5202ac2fa80d10d0a19c449883d101ae095a1e8c911068a247c3ad85930f561fd44a38357127503462de88330b2a1da406883d108ed17d644d83930d0617d42ca48fd88aa23f442387931102353421e94b491fb1fa42b0857a8eaf1fa42b0857b08aa0e744238ab51251138600f80190026007457c95d688ab1fa440d83450ac2007c00c8013073a007422a84e112be211c2bd95d7118e10a469c80b32721138622a89730fd2206c3ab897088ab25cc3f4881b0f2e15841d184551faa222486988292982045cb1f857b12e111563cb897308aa1fa440d83450ac2168c00c83a1073a1a045788971117e0e149a48767108e24443c98d4d0152189c23385350a6e138451190411dea42fc49844e18fd2206c4b9868115e225c41a2879708aa13843b386270ac20e1442387931a9a02a44278775117e4d244888ae511fa24c2578c56929e12b9614b859d0026288c0e38297003e004c1ce8ae515f60a946968f071a562bc257dc01f00260e747918d711ade2bc6a87813295cb0a9c1548fb294470e7c1ce860b011e108247ec7932982045c163834d2a52378c47e838f0512251c6d4893a92e71fa440d856124ea2bcc2bd884712d71e4c4408761a98213247ea44e18fd2158429784e10af6211c3c9888129823f5426483a1073a1fa42b0852f09c215ec4238881296a189c3c98d4d0152119c4af87578eae259a270c7e910360e741d18af324ea25c451194f088ab1fa440d856115e25a0c3f4881b15e21154054876109c20e741a285610af6211c44094b52746189c231892992be259a270c561073a25ac27084628ec31fa440d875715e1115622a87e910362bc42b0968288ab1fa440d8af1068a15841ce8455119615ec4238793110253047ea93a3022e1a0426f88be8eaf0d144cf445581521fa440d8af10eae02cc05884548eaf1fa432cc56109c3189c8c994b488ab11543f4881b15e2158438c85a70b4616742d4839d09c21d842b486b90eae25cc48a8385108e164ca6789290cb2035c77149738ac215ec1a28561108e21243c9888110ca53049d1914d022e244449882c7224e23f23b0c7e910362bc427085610e320e743b0856e89c30e841ce846712d6138408b93f72982259c3d6888b1faa1a04a7844e1873a0e8c28c84db12cd11563f4881b15e20d142b083a1073a11542bd88470f2622042708d4d296a02a4313846715ca4e8c45f8d3912cd11563f4881b15e2158438c859d0b520e7422a8ae50ad21ae44b9908109920e148ba94c095cb232c009839d003a03044b580b31d0d11561ce87e910362bc42b0871908aa1d864af88470af511561ce85190a5e16742d4801d0d7215bc57288bf21021154a3186f902d64b2c3b0481b95f616242c2881a95f70e7483b8d931b222bba578c9790ac21c642ce85a9073a231c57980f124ea453435d89711112137c86995429227127c48947e98fd21e5a56dc08f0c1d244e2b289128fd311e456d8af11226159457992750fd225c2578c47d15e12be616a88c695e7231c078893495e3122445d4aef8b02161c88d4adb88f22b6c56c87e915d71274a484ae592de144c4b94adb88f20e741cf841f15b2244c297816b28c52b66243847b1175257e3c98881289e53024acc5751e211e5e4ac895f116a121c4ac895f0ac215ec3cb884695ab288c26c4acba27652d255ac793110253042658fd487170e741d185630716288e3e984da92b30e741d18a2312aa15944898589156a256426c87d3232d2ad62b28913104e206a511c2d511690e2e1ce83a3071513861ce83a30f262204a608fd5022e1a04270491387420e74a28846111ff189c436c0a92a49209e26284c72a75206e1ce8da51b4e15fc88d47e987420e741d1856909b2574423086810c4e553a3cbc8810f260e747ea94c10d02045c26484df12b11e1e1cf839d080a0fcc83346f78c321874138468f8b2e167c32642fd8b7e00dc17e86948ca3014c01494808c571ad4b3d45e9868618cc2a987208b2709d42c944698b7209921d5c4db27b61372181c6f726d908d680b81e91fdd07ce30c8ec10c91077e01b83b0809f17b442540318096001ca639468800f001c027803115aa17ac6e3400783e600c498085d50e2a1c4c00387e703be08d437586b9060603bc2348656860700c411a8ad5082a1a3c0188415046a) (ReplayFast.packedGroup 6 0x146448843ed8332007c063c5550af5030e3c98881296a23f2009ca23002502d61b6827723a6006400e80b5161a0c540ca9474816b09dc5fd800903320e841ce8455106612ac44d88b51216459c3a480b10e4a258474d8e688027115444d40099182066400f8009128600242d1859d016a184406380c3016a004c100901880270e7406380c320e20e7c84380091c7a0fb400940c38b4e167432640b58b4e167432680c700120e7c1ce908720e242841f5801392aa242c009801d018602d445a40c780121154485863512a900261ce839f083a169c2ce864d12a20f941cf839d083e486404288bf0dd6031c434895f210e41c438287030b8242ac004902c818f254445f839d073e107c90c80850b4e16743268749018d21ae10f9018818f004c1ce801d215a031c435890d1d31257e2d3859d0c9a257a4b1c0b31cd9257e43490ac92a3066456c801e929b0d9c06b93ac928f001c69684c51a8124464ba86331221243610f890c92670cac499494388f612044aa4941868e4bca49ec3631dd124665a593f0922b2454319897c90d321a448c863512d924ee1d0839d1a7205f44a180a922cd24d6a1188469267001c1234179822e02a40bc4931869e500a494c30526e1249ea2092a0923f0d045cc4913800e0cac18c8275048d23a62aa8384917f0e7c1ce88be9183169c2ce83a1073a2fec23084630ada192a45fc41f0b4616741cf839d15b610723f4c35b16c1160e3f485550b06211c424879310ca22fc4b788c12bf6127449986a91af2572c38848bf8a16211c3c9884521d623a445f94472a6a244413a891e920312448b843f587ea38ba47ec8cf288e246247bd38d108d23c61a8917a91db0bc41c148d181ae5642463c7b10f26511a419c08f29251e1e00393028b530dcc9ad444388fa110a00fc8d10b4e168c2ce83a10b520e743c3894d066e02ac4bd801f12f22bcc46382f707061fec3c9817b02ee34e42a680a9016225a4233864729dd007e00f8787129a0cdc4689599073a0e8c2af855b12d2465c4b8401f8f0e2534055897b066e234400f812f12e2156cacc422ba1c6096200fc01f00260e741d181330d4e08aa3c3c787124e0d9c0ca88f12b7e231a3c3c78711da24d42d1859d11ee24041c7883312f20be430793e691ef23b441981cb12f224d449e8c71032a23c2476c29715e523961a393ea91c30d3c16148dd8eaa01ca419c74910652346468897910661fa44b8812115e5234608b86eb0b3a16a41ce88c715e603c4090897109be1aec1ce83a30ad6136a435d077087a3a62413c1b305891a0e24e857a8b7b227c8f988a68b072bac2bd438b892615ea0fec6af26c503463d68d80810703442c4808308aa0344341847903fa159c2d3859d07160c5c413917b0c4e19340e188a104f25004457438b81a216f40fe408381a2020c2c1841b03fa03442c1849f0b1200641c585bd229e23b22dec7130b790e2e3898013245a16f2068c3a103fa159c1ce838b08c2007400980d10c8e02fa1c5c5a303fa1c4c041859d073e0e741c587470c1a183c20f820115de209e00c8013245a20621c5c1fd0ace162c0cc85732b4622bc46e894306d202ccac9423b84ea45920fec23b08aa07f42d385a30caa0e2c4b6847d1b8e3714413423b88aa07f406886270b3a169c325839d0aca0e84230823b00fe168c32a889b1226233c2448dc7104f2bbc85841fd8b4e168c32a859d0b1207f4324886b02e237b42de41fd8b0a15fc23c85a70b4619540fe85bd02e200bc4358171104d21ae341849f21fe23820fec5a70b4619542c48dec81070e741cf8583083a16142c48421093e11542d3859d00320074a6d88e50e2616f40b88317297620648bd864d010607f410b808f1142234464d8171073a02cc4358cc3194232ea472c39d073e160c20e849f08420074a6d80ab12da233c0598589196e32e42de458388aa160c0cc89408b0711542c188f711fa16f438988e491fb05c466448f788aa160c47b858919a623dc2c48cd50b7923de2c2801f0032004c00e80eb229e03a472987131135160e22a858291cb0e2c4b1489b8156258a2c1c5a70b46096432a88990eea226c4728aef0b0642c42b2847d12a92396389958512c5160e44d839f22362bbc2b990b10b06426a44dc39f02e237142c18db490d7035447248698c6218cc4864827803a006407483a1074639ac41388e501aa333a413c63111ee10a41b480d527591a0e24f88b48beb15c4280457d81ae3b42234c0ab12a111562be83ef0bea11a4413839d07ca115444d8ffe8afb0f9443585f5073a0e7c6c68d8f0afa17d422a83e50b46167443488268beb0f942d1859d073e0fa41fe83f708d21a0c2fa446988d239ea44dc5a30b3a49ba435c45507ca0064009809108aa0e7c1ce886b20da0ff40fc909690d70e741f483f103f241ea419c0ab12f5209e1cf839d104e41a42019066904f0fc41f7906e8eaf15c42c5457d8afa12a2348c029267616fc15287bf10d61a4222ac3e50eae115240dc3f3080e0ffc83447f587d20fc471847e98d4e0e741d1822a8f2f15b439b47578eae12a23c3c073118d1d5e1ce839f15da11543ab83e907e631f42de476987fa38da3abc455073a0e7c5768757190216f23abc455073a0e7c57694970b7b0e841d185bc8d0b0d848c4458391c211b487440d18aca5142055c0ab08d2))) (q (ReplayFast.packedGroup 6 0x9960f4826510e522ee42a948b1b761bfc7ac4873a61a21ca132c1e9261a4dac37d85b5238e495414b885522f2077c25f816d04ca597c66f42658e2a1c4c67b8c9d0d8209942e58cf09163001c2a3853d0a6a150c6948d2d1a6222ec63988b11a4922ee0f68d129163001c2608d3e8de3039c1f891a111f5149637d88f888031bfc3298e9109b505fe1398090821b36e41528d7481cf1bc417e817f01ce080430a87030e0a001c1938319058208041958547064214d438985430bca597cae388b10c22093417385c702d2136423388c1021a366c6578401098a3782200cb19016e2f3a086c10d0c6618c458b410d97aa18d458f40e78de20bf40bf8007063214d438983270a86039c63d8c7303ee18540d38705192a0b0464982a50bca22c43088c8d0b8e136463f84c508022f6a073c6f102fe0bf40fb8615034e1c1408680e7080a185437591a10a8614f427f8007064e0c64160852503ce2b2456e82a51bde13a46dc45258a8614f427f85251b0e35d402a91d88a4b001c1938319058212fc2928d85099213146718d710092554a292c71303ce3424b068def0d2a36e2073c007064e0c6416086150dd6151c29e85350e26150c6a08d43080a039c27f8d3100aa13a48ec8bc70d1a3102073c479000e151c29a8543026e039c26c8d2d128e117c69d84371869043600387130a4a043404245258a4a192e2e386398bca1842292c5250e26079c0868d768a4b18543828007064e0c641608713117e04346e48fd71b2505fe37885250e261c5417e88bb0c9614d42a1817f0b8e13646b3863918ee353c26283ff178922fe2a1853509b21c4c6c288bf1a1105fe00487150e2e05fa465c1990e9922fe6b883ff18f522ee00487170e2a0c64193956502fd18e60038d4b1a4a0a946b345258de205ac0b686390a49192e38295828a4b001c1938319057e0bf438b832b0a8e14d43898543048a192c45a88bb117e254c26d85250b8a230458a8b19074e36842648ce49183001c46045258e261c5c3258524918323046948d41054e336a292c7130e2a001c1938319057e150c29a84db0d8214944a388c1162a2c7c1d386311b35230690b82a50552338a292c0090e2e1c5429e87130a862d3c2d58d050c62178428085251691192e2e1864a917f14d42a1854706560c640038245064e0afc17e8713116a22ec4a98b47162e136c93a8b409177119c23285c7007e20542c4923f09b922d60038d25194a087c6af48a58bca07e4ae3486f800e350c1518cf88de3356c62c8dd0821b1624086469580aa0fcc8fb4657800e34fc0f58c908b7f178436f44018cde16fc376869510de1dac319830e85fb001c6a382fd1bb2100432b88a5193246846878dbe85fb100432b8d8b000e351c4528c9903ce0c6419386f11bea22d46f882c10e160a943378bcb05fa0fcc6d38dbf0b8e32c245ac0090e2e1c542e2817e8de3002420087170e2a1784457803b0b55195e6c586eb0cae22bc3798df4880322d432b88a5193222d46ec86f11b7e32c40038d471b1600a40f382cb060637c42e88da70802484427283210e260c9c0ab8d2105ce194436c877d188e40c48de83010a4e154ca9748b58de236fc6588d8b000e351c4528c9903ce00a42e285c71be2369c99d87c12386499a378c0090e2e1c543788dd90bca16ac45a81f71ad91bc61e680071a8e229464c87150a7a0c8419385430de20b9c68786eb1eb11bc60038d47114a326417286f11a1d22d66c580071a8e229464c81e706320c9c2e285c72aca37c45d982a5159122964528d6c915f1c54af448a78b2e1b7a452c4c11bd92286a8e817c913f002412582470136466a44dc00906e20a243d5953d02ea59a49e681d5004121a61918315057d069e30a85e1034e184240cc0090b9e35822dec009193e2062183c30706fd08ae97390e523e5002611587f901060022115c22b001111a619993ee87470cdc2aa839f890e4792041c35d16c1007e144937880130024457839f074611a43898083003e155424e857b03362114423817121c61e4ca23890912b2252494d92e7127224743d5892b067a030c49d4469801211a22d3c75529d5160e3a494ea87db15548ff43a1850a0b6a1cec36b265d007624e801986ce3ba2004c1950332007c2aa84850af6211487590e30012474c00c801d01d246bc2de946725ce2352061c6272ced02d63a48d7881570e3c7d38e1d03ce3fc2009c38f040500260cc801f0aaa02d45fd8013001211e40cc801f07420e7406188a51196228405588cf0bf215ec42388490f262194950866b1176189c8b340c38332007c00484790af6211c3c98845032a50fc1f640b58332007c0048479032a030c3a485a7069602d41b683910aaa15ec42387930b0650fc46945838332007c2aa84790af621148758749073e0da4a1e81850d8a04d42828582906707b40f48e128b4f15548ff889e8187066400484790186007a009c013016b002423c8199003e065405a45a3868216761b393b6816b16742aa80b5113e0d94453459d8aaa3ba222ac34b2aed030e2aa80ab288223f205ac57b108a211c8718793288e4b9c48240138012066400f80b50026155423c801f0af6030c25343eda86a234a061c84910ca17cc5fd847907420e748b19166802700245fd84790332007c2d3859d0742192c00984a720660fb442380c3122a) (q (ReplayFast.packedGroup 6 0x173c0d583c70c9213843a5816f026a19bc48086cf8aaa492c6688a928cdf03c45064387868e082c1b694cd10320e1a2a4c589094e53e4254438780ce46ba158c20b02520d1c1b682b12a2259a419742b182520db4a9e820b068e0e440208547116a43840df81b305620af4197853500de0e1c93683e5241e1bac38181671a9235446b48d651a02177433782d10d9d0e1e1b6820b116a43841a3812905620cbc29a806f00c20e442a48589298a0e1a2a4c20b116a43841a3836d02520ac419785350a6e232c2a4845f00c206fc0208423025e2052465c36d041622d4870834702520ac41978175275522d6094862700fe1eac45a85970c8a232c48881e089c3206c270891d8fea38b2465c8b50b8605b499340ab8156232c0f4962e9197383c0f68f9e916b0db4094862700fe082c1a394cd008254f429285468357191c38688ca82530db41a38391064e1c4c38a832b0e2e001c03a82c1057e06ac49982450b9604a435c920d0e0a192422b960882530d1c1938007057e0db419581ab048a4f3416089330b961c5c38a81291cde151a0d5c199068e0c9c00382bf05821c5c19587150e260db41c888b5035609c473786ad0e9922d61938347000e0b0434082bf0e2e1c4c1b683910e9a48fcb1c86ad116a247438b87151257073c132491d822e1c4c48e816d1da52476a9d8abe922b16d41384911802a0034060490d83fa3edcacf490b83e2571a484c12f2cf9241677e84eb1e2d084e109967091fb17148c048fb8f5e1a0a0adc4b902b6140a47cc0b12bde511a40cc20b225a206412248d5866e56a41c148d38f26220456948cf822e59fa460c1b30416189c87048bf8ace15c42c58ba70d4e59f49d493c5009232aa45dc7931102530488a871e846308c411f832e91630234044802090e714bca7b400981360104004451f8b3e16842cb851e90df0b1490e965890af18f4132485580d246d2429c3392961210ea608d991a991e8619387130632001c15f86c083070354214847f03051dfe2b881808d9f210c27886ce8de3011490683cb0ba21cea084c61b013e10ca004c00902111a6e004945c8caf0024a894637801253a2316c0090d35056600481588bfb0024785429b80120a6a2ebc0092c3916d600494fc8b63002497445ab8012540a2cac0092b49151e0048d5c8a6b002464f45258012358228fc00926790e860049328864300248cc42fd8012513216dc009244d0a1e00491f084cb00242d54021801200820f7d1b30b3e10ca0f5c74d00e5077e0318d34835f07bca3441ab8082493a086c03f0789039e13b875280eb039c38b81df00ea2b9c292804f04c901d6004807503be039c2f987170e2a04340d7870d0bde16ac89e81aa835f002438b87150ba248840d5cd83000e07a469f410d83be001c38a83190e260c9c08685d124f20afc35d410d8de201d407380070e2a0c6429e8321064e150c1608bcb118246847ac84ff187e06ac173810c835707942f9806b02d23b4c8d28656821b2fdc36682eb1b0d01d68d0800903be1bc407385f3000e1c5c2a387150a7a14d42a1826500ea34c42ed810d035606bc2f785ab109616b4460925510a64824938947719fe05a463941af8012150c2a380070a7a14d4698810d0e2e1c5427f8c3f0e1a17449108d3e835701d42a18547000e14f429a8d31021a039c13281df0de217cc18c832703561b1427f8c3f178e599c38641ab801201d42a18547000e14f429a8d31021a039c2ed839704ca077c37887170e2a0c6438983271a8617bc7ac85ab109616b42e682c124aa34ec4968ac9179a2f1c42985010db204d493b8bad26460d8c58a82db0c5a0a1c2ca410d800e139427484eb1a86388c67f40758012039c13281df0de2001c38b8715063214f419385430b6a04342e892790b560afc2eb85ef0bfa13fc42a91c100ea2b245e381af03a600cc5d686cd19f101d600480e70b6a099437887150e2e077c08685d10b56175c2fe8857237a214c904885523821c4c0038327063249e415f86c1097e150c29e85ef09fe1a040d581eb252613a40008add1882147c03a81cf0aa659948c58b8683d735d41518ce8835721bc6c3410d8012039c2da826503be1bc42f980070e2e1c5418c853d064e150c16081ab0b9a16ac2eb85ef0bfa13fc3868853187e2b845e5920903a604349388bf709d20d8c1d041ab800e0c9c18c82c101ce16d413286f10be606ac6bf8db31bc2176c92a82a510aa214c5e591c124121c340d79271000234541e984e51c4506ae07385b504ca1bc40d5810d1182176c92a885310b248243bf927103d6059c68341eb854a4c1c68d8169192506ae003832706320b0407385b504ca1bc40f581ab162a4704499885518b249546db41eb8de21c4c3198bcc83bf1bc407382fd234222c42da826503be35c46c781e90bb6495442a885310b24704904877f1fb649c49838ce51a1605a463f41df84ca077c6ba85b103d6352c63d84c11b0516c62ed85b51a2649543d08c7b10a6338c0b492090b61099638a853d0a861bac7ac8ae683bf16d438a853d0a861bec0f4936b04ca18dc6898db9117600dc2da87150e2645e48e081df250233040d784bf052e1b042e586351b6518de2da87150a7a1c4c2a18c831926471c92a829710aa45e48e081df2502330425f86c10ca6172c37f8c8d09fe325431b84e91881) (ReplayFast.packedGroup 6 0x1e4ca6089471fa930f62b8927c97ab0c8401083c109b5253e35a8fa48ee313b46f4462f8e8e53aa1cbc7710c5e22cc24183970732253a48dc3c7145d22a62f682c881a722a448d80d311ad251623e8470921f0e6c1cc939b2535236636c88d88c5f0d743174771ab461dc246dc3bd28a923263c9941c90db0a24adc462f8e8643ec3174867876a219c34094e70a66189c43691f4917311f49d6482b8d021c8431394e68ee306643b8462f872e0e6431747718ee21ed60cb88da8ee31dc43da874b114622b43da93f111321dd44488bd511461dc43a3882b0ab622e446488bd1c0e560445448a386d20e6406a87b989124eb23dac82b072e0e643da8479093e1ee445c47b591461ed41b4947d0f62156c5ea47b58ee21ed4a7588a30ace162c2b8853b0a720da40cc8c3d121e2514876947c987b0ed4b1f91f502da30eeb1b94488f6b228c1b4839707320354a3e87b522e630ec23948a38ee220ac45c94eb1146066478f88ac90570e5c1cc882a929f4ec412c482b88fa4ec49f847b981aa11cc41587b92a0120e619c946c8ee3253c41c87708f5715943d5477183320e6c1cb8399115a15842448770987711f424488b890a70e6c1cc852d0f721eb40c380f502f920e62b0839b073214b43ba88528ee303543b88838929f0664466951b129d30e62ba93c4986b0d1c91147d98bda077a184c0d706b2121c3ec91e50d060c24a078844985f4bc436f4c0b8b6a064a5fdc47b14312fde0788a2891c30a24470494d803a14ac4a64bdf87162f6e8ba896897ab0e641cd87ee979f0d143b348678ad254ec7ea8117111254dc4334bcd8c7609925e5c5670e750a6614c8be118ba1a3463345ab8c0206cc87085ab1aaa083c34e8264979309bc04d953291430d7419c855306fe1bcc37c939f27f10876185821d11412f1e1ac91e4871715441c54bc589da13a47b9466f8cde2f225e1cfa50ea52ece2a98384975b3dcc2748f7c97331784381860c919f0bbc4674b8789d240521cac4c900660e525b8c3332bb52d862b8919496970d3c35f47ff87021ffc41488e896930d9c4b3c55312cd2d1e2a98682963f12743de4b19a73e59b258ad0d911d92c061ba897a95fb06dc9914a3f896249f451f8500808f487402384de95f745dcb09429b8e920d2c14d4af98ada1cea579c061007a174c3c34af185c25732577c10700ae1d62576c29709a52bae3928cdc95cf0a3ca16477b80de2a4a328c65103ce1dea1cac10707290a46369829105cd06b638581ad0e212b9624f95d095c317142e1873295bb0ffc9614adb820e0b440a24ad984924c042314ad58c625492569c12111a9234609a926290d721ac73647fd86661ff23fac48711a11e8638a87a08463001c11841af800e06ba338c3f30fe90fe61fc86708b6f0fdc2db4acb800e57ca564c00719dd2ad600392fc9527001c98247578ac61d5a2cfc56b0b3d056e2ba815a94730d248ab4a2f8ac64ea2315c34f0c5521e62b6966e861f1704187432b8b8a21e218ec31d065511360039310821311340844933863224ca511c63f28d5217e208885e86bf001c692425586be09524f8c4e522891ff617487fc85b30cf416c49a58256563a395c3330e55266e1a195508b57170c789432b865616aa33fc2910cfd1f661ac852b08ea1f644158309279125f6a86884492f71c4ca5b489b866e226a4bcc55512eb0cdcaed439f86660e7a4b9c35d074525c62ad812105ee23524b7c555093a545a4b6c8490d0525a619e8d3892cf1274774496181be11f477746638cc64fc2467c33706ae591c4679556928f1a044a3495f8ab623524aac561066e0e044678e2892a30d6c9f048cf8d021fec46782c48edb045c3b649498aa656c24a3c1172cf9250e058817692771fe4afe43838d260e0a49ccfaf126b1bcc7cf492d868618cc24b8766924b0bb47fc48cb9bbe0b0245ac3c709b521de86c887691370ba45b895f88fcb182c38647ab893e162a2cfc6a721ed164e15187e51fb515263aa917a8a6b1c0c30744e1a1de0e0a1c3c47d277d0ac635a931484e3289c36489f2825324944db86311381040625384a9082a119a063c0c72cd204a41b6953d04160d1c19293cd0a8e0e4415882c3057e06cc9b2853500c201bc44d92431ad231b4921853f0a8a05c40808a2f0d9a13fc51c41018a7e151493193f1026a225c28487b702023474a33899a8203519c4d240c7818e02a408084850aaa3ba42bd8305126906ae29282708203031c158836d068e0e4408081ab048255ea0d5c36d0202031c09487ab2216082c8708d730e4e010c7d2922f1222581a080c1290f5606640788a2913e655742c98890818f04a43d5820b068e447c122838722ee040406341898c8e1d32080c1bd2609031e1b6812922160d1c105824505664c5c88f81010e1a06ac0b58505018d04061b694890bde537a063c36d068e082c122911f037a04a488583870f56581c0cc953d0b6a032c14180c7020213844048a2713e6062451044e18aaa13820c4c2f303111386270851313ea04fc2428cd089c327c41c283611a8904064ca89910a26264a063c19901e2121c1b681290f56082c88f83872c0e032c0d58071033203c408087911092031a0d5c12906da0d1c1058245037a54f488f87ab070e581c2da910b05664c5c158839129a245dc2cf85ef0a92108c38680cb037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a7c4228682953f43ac871953517424e545b7401f973e25dc2aa8c4f0af62a7c422884721d6438c3c9953512d22e845af9395003e2dba5c8c86927960b1254fc019172129ee0d9911f04921c94a7f492591e6153c54f48e78dc62aa453d88e7124a29c24ddc399137603b47794c59ac7a2aa2627ca970aa223ca5cfcb9f2b9e2a9a265ce951d06132c72b4c3f974e563431d83a0853f568c14f4c2187421c2a477c49f076a107a14fc29f11de0e6260cc1d70b612eee1a88a0a8987288c132429f8732130c61480f1053e2f72261c399093a25e42ac83990aaa510c2bd8b33108e0d443c984c3183253ac3238fa50eaa45ac3548c212bf62eea261c3990ab215543418845108e1e4c40f8555016625a419692c1107e10a45dd86270fe63a742618c20985b0514005d265001530ae1ae855521a923b61b88289256a0b9a42bc64310ad1a4e34988ec97db45245f64c0f8bde1ba25bed13f052915665be81990ab230b42ac8399181e546c5554c0f832e2df25d9c33d02f92df62ac8c6507322df447b8aaa96fb06542ac8c65073212744bc8c2c91eb1e4c4b245598ab2066447a4b498b36443a438c5d110e1017e02f816495df24447584a898c4e55aa510d13f099927fe1e084de91eb15641cc956311df065c87f8a888ab3558c47a88ef0ab124be89c892e91df0e644779653032a301c55348ef873227fc0ca84870aa6532447749ff8aa627861a482752272259642386828ab315644b24991932245424b2cc290732259458f8b3292cb30a41cc849d185625945dd9123111220a45a349659856317c2a9834d025e15ec422884721c622049ca8fd518d22fb23d7c6830f5e583a2acc96511ea066c1cc855926922cca2cacfd50152045c884455982e230a41cc849d0aa61d4c2bd88470f262204a608fd5022e1a042ca8bbb0ab230849a681ad181d16562a98595127a2fb24e7c5530af645bc8f6496793220e2a4b2c965073124de3c9950891eb23d449b48fb91f654d247ac195073223d41b489672b9e2e7a4ddc0d5295124de1cc8c290aa624da4c8c8470f260dba3bbc7772a6923d647a8aa692ef1274aca496585aa30624a8c71523b924fe1a691049197232c40a40d381a62bba421c0d31085002e069800a8eb3034c3ac475d81a61d72494c6310aba51cc40e882121c6221c49487428bbb1cf42ee8470926f00745be42af855e43ec973492f908e2d1a48bc47910cd243e19f899e920f121c4a6482b90561c7a47bc555157123d65558b4914c123ce00e8a60843308647de48ef963e293a475d4351089239e55486c914f5238e06f91f3234e0e1a466c42923e6037c9dd48cb802212f221dc34d03660a244654399919a288421d839891c353ac7318fa4919b155446688d913fd237e1a295da91b312144ba48d7890a4792466c43b032a26420dfc1bf0581036602b80d911671e4c44088b28f0b0d9424280df0f090dfe3fc887f06fe1be44a448c58ac2254245ed111111220a45d9443b887608ac4e748b381a60d142b094c102fa4dc4083802d26410b4e1b490eb21c60b4c3f648ad868e22761448de3030107060e09387008d10ee21d89e1067a227221dc43b13760d0444ec3ed1442066486f89fe90a723dc8c7443b8736568c4ff439b84ea031a1ccc19713210e5e18893788537034c3448057224654ec4448107023a434c0a28d4d24f61e720c0c7b1112237a46fc86c5026a0e7209bc6a911c1034e1cb839b0732515c44893f1026e06042b580d3115a0e5c2aa839b073223bc3d69457108e0a6c0ca82b111e6235c28e966b11be045ca9388e30716227214dc0d3115a0a6c0ca88f2853722b41cb8513032a23aa0c0c8ad121e065409b80d3072e15541cd839928ae211c2bd87f1111223bc3d688f311ea14741a288c51a9a3f5421d88df022e1a049a688e2826f034c456839707360e64a2b8891032a4fc462c40d3826e22b41cb855507360e64a2b88470af60654069818111ce0da442988b30a2e22f20c0c8ad0302065414d813707360e641cb945711221b146f48741189e0d8c46c429b915a1d2409b839707360e6447787ad28ae211c385870f0d5217fc14d88cc81a722b40c081950e920e5c1cd839928ae1ec44488305067a0d043a086c50e161aa446b89072a0228e406948cda31e24bcafd8964830304dc1cb855507360e64a2b88470af61fc444488ef0f5a224424e8743060a23347ea8f91117904de45683970aaa0e6c1cc9457108e15ec23c87f1111223bc3d6953f026e05ec0be8117015206047ea872108761a043139603121e47340ca88e2921f0e641cd839728ae0dea0c0c90f11ea0da40c0490f832a22b20c0c3970aaa0e6c1cc9457108e15ec42988cc826f22b4a9f83970aaa0e6c1cc945711220c14198833d068a0d043a08937122e1b14acf8d7d03fa1abc8e5967b036624fc4878137030225da456c3970aaa0e6c1cc9457108e30fc34188ac987f0e5c1cd839928ae1fec041494b8d5e2392477c3970aaa0e6c1cc852c91471b543688264872f0e5c45195a3129523161cd8399187d228e1cb88c5072e065445188ee98d31a049f546bd850a0bb435e4c678c861cea62ec6ed0e3d239e473851711bd3166473851911e5313e475850b11cd1ed63a98072872f0e5c0cc88ad03320e5c87f87b4988310b41324c3fa98215848c649479102) (ReplayFast.packedGroup 6 0x1b54381885706360324ae2893e929b25e416c8577093a066c0fe894c99630d3488b4a0788f6281a657c531272d058e0b1815d137532ae0979640994f0d5c1ac89c499431784acb4c9d8862485264ac8571af12f0e5e188a30d5a00ec3884c8da4c212dc0a98505180a1d4c385870f0d5a178c1328c6d8cb6288a4f5d5490a09122e4f5848b13d92f762f685e108452e86046816e927f1a5c1a695eb0a6214041eb923b05b62e7c49f431b8dfe0c6caf18ba126aa582221fcc6b087d2eae25884ff00da49f24acc569096225640cd4a9f8aee066c16c8569096225660b88575153e12c4097815324c2465c1ef804f187120fe1ba84a71a6e05c4258815324c2032461c80e50bda1f6485f4823992a1f66a32808f271107f6258812f03fa054c9308c390fb205ba3e3c01d14b919662f185048b4f0dd49898153019216d4065812b0f8e05ba283c1b3264510fe646870c872715b432b42d985b20e4c2aa897913b211cc4fe8385108e1e4c40f88812cd6045cb2089fb085211ec2838a03224628141a8856b28aa0e9421f8627194245ea283c9fb13b2045c4fe833d0b3e267c5024473ad2a57ea1c9c2d92b460e4c23985070aaa1a0c423879312d259ac08b964115722a12283c2d908e612c41c995a302e215d42438555067a1a0c422884721c61e4c44089692cd605f408b964112b249841e685ed0a0e32bc8918c1f0e2615ac2a584dd084e1a7c41180cb1939141e93086c528be502c5f444738726568c23985550d06211c3c995fb17b911ce1c995a30aee11cc2aa8683108e1e4c44095fb1956309489185a7184d11cead18393090e15dc2aa833d0d06211c3c988812cd657ec655817d022e02a42838c270e3e1a0449e8beb0db231b21c9d5a305b2121c2aa857b108a211c87590e323061e4c1c98bbf194e20fc5e087130ad6196425881710aea152c213939517564bc40b080cb08e630e2653d5a31772568c1c98519177d32862bb8754907f32841b78bb68727568c24385550af6211487583930cb3519c5344393ab46121c2aa857b108a460c87186592aba2eaa196c555016610a41968393107d11ce1e68472994358643e996408cb34bc40b092df01960f3423b450782a6167c323856d29d63e9463386ff24c214140b785072ad50b662bb86590aaa25e44fc89d9090215ec4238cb10f2657ec4fe966b022e220419e8ca1140a0b6438f88d30d0215a426f84a31f6e02124bcc48512f1329654395fb14d13286258856b06a21a9c2cf916b1f4a4e0232cc5770cb2066a5eecab9150d25de05e89ba91532ffc0b746598aee12a42438659115212c441680c90eaa0dd45ee48a98cb225cc69e482d82a615d493088a90a011966243857709521964258897702a6498461c86d5059255a45ee46598aee12a424389730cb220b44a6c555129a145c00c8b7a929b25345bb46598aaa32942bd88470a2e1e4c4408ca7184e19646504b0184162c02416c1530aea05c41058375019225ec8d08cb52cba20b4280458f8b1e00fc0d44cb583161412659d0211daa03dc7134cb1940614744fc4caf81663072656c043245d32ae4b4966b0242305a634d21f18d132a62498776994f305c4b38c2699432ee46138d4d05b23282652cc0d176a49d460a4ca1810a02a4abe4ad9817a551c56c4c9f807e479a4bbc1530ea60d444bb4c6998d2287264ed2f10dc1326e0b995fe97871bfc5e14c99896e3162633c3510d4a319a64ac27f2041324e3528264971f2e7416a8b8e99234aec0b74c8d86a217fc3828c8990ae1cea641c985131e49d44cb49bb937602ec0104c81a3e6271a63fc49113f531f674b8e4101e63bc2149c293285923ae4758aa298f7058c0ae802098ef31dc5df8c330d1a309263bd25717821a1c5dc4c73852a16840f04c6fa3425972636c7530e1531ae298931898d328ac34689e498cb263c28c899498c70c8c99b4c598c8a18fc1324c4f909610824ddc9bb0041313636e86db1959302e1058273048930163548fa497bb196c8584ba18dfe0b0a5cfc0072bb90fe605382290862228a1fad43b07f20fd48334b6f86ba0d9ca2c4b5f8bfe18141324b5186ea302a57bc4b70a052a9e8dd870c92ef45b44bb916a953f516c51149bb85b649aa4bbc6430c7a228a492c6d9061924860ab931a8e9705543a548f3851e25ea12ac6c904a91b2e25885690d9523ae346868714e91d2e0a6802082bf124450b40cf80d20082066c15f25cd031e1cc8577003e1564a758977053e031c13a94a6818f031c2bb801f07321564a758977094e26ea063c195053d007e2ac829f07321d2c3a4801f018e2d440588b5101e22f740668c63071e06545cf81cb15ee17e40d282f91fe23e7ca6c8e68819b318c60282ed0dc630149ae838f1ff1031e00f829f0732065424e8555288615ec4758a4e803f156414f87490e960e641c7801f0416031c0ca80cd17ba2a9c631943518e21e8c6028969039632f462640cd818e082c3a4874b019a033c473c1cb1979033e2aa89770af62114a1a8a7117be2a5a066c5550d062114871943518b1007e14f838f071215643a4874b073206545cf801f0aaa239c47982cb0d061554422884721d61e4ca809535019e03344908b5f1bf259ac0838145023a002a473cb9f153e239a00fc01f1f4a191c5cf8e9d0e4e24942aa8a9f093a15ec9bc8844953f)) (q (ReplayFast.packedGroup 6 0x1d40f185a10bca0e2413c83492b6e004c993922d018208bc00d84cc8cff021c33f415d82ba2b9a4accfa50e99249624381fd0cb609e480d467f82da2b9c4dd45478db619fa200c40109b901960fe834900ca455c2a3483d847632b4123454780ca07f41a4854725e615dc41e95b506920654076865b25e64554516808f1446129c7008911247920f624385770952151c032902083770cbc0dd830d0a05151e0fe82790a8d1b5636a84c5098e05b47a246d5a0ea05b42648f328d831b5401d86108c0f00fcb1d4115a67e13fa032c1fd06920454360820b073609d41b687e51202181c33b86790cf658c4758913d00d201940e385052912091a33dc27504160d249e9823a8cef24041b6820b0692182c41e808f0026001c13781cf00ce288c8a78265114619dc1974607920209d41cd820b0692181c577823b0cf60912303c9010c16181c0478007002524061b682750736082c1a491af0bd61bdc89f913d0caa06ac40c8717048e02f405d81c70e960734047884982de132c4dd46f7a35e17ac1b682750736082c3a483490d56244489f913d0caa06ac38b8ddb048e010c549878703961bda3f2c19503f91f1e1d987428d831b042a347c38a5e14ec2334761890e1d82360c11503fa15dc0ca80ed04f2182c0478203036e4c9cadb87490692196c3e183d71f82548436c815729461f94148816f051e1b0426b89bb094e45823e1c4210846129c2298a2308a2228c12585052ada053416d411598de07f403a81150f860d2413a836d10921f1c0ca839b0416477c0338c73229e0cba424c20b00c2024401e91848f8f31bc1b682750736082cb03815502de2ffc4be853f147d1f0e08a85468ec31554a6489588a8f5514ada411580ea07f413c811506da1d840ca86070f8602f48ef820b1792151a3e1c349107a06541b6820b04f208ec6518c0b0c7e0cbc45191df0f330e6c63791bb0f321c32303c36d0736082c13c874906921f0c488922f002256dc44f86070396189c324807f0b4a0a5494f47c386da082c13c83490476328c605886d0c920cbc2d281cb052a4da40f8814d02dd1d861b6820b04f201d41a491af0bd607340f98761017a02ec4dd874b09964b8c0b78c59146a4c8a3b0c20b1816206493581b525c600820f9c20b03960db41cd827900ea1d241a486ab0dee181c3cc81f326451bdeadb922d01820cbc00d91bb2a551aae1b6820b069208ec43681f38dee192208ac1fd04f20d24355811500ba06548fd924103e2091208ac6ab02da1aac04581f3010e26ec0a684b9022a0a3c55346ab83fa1f5c0f981fd04f215dc42480a9017a02ec3a5816f022e121c2aa95c30af5132e0b987c283e707f413c87490692132c30386ab03fe07cc3a29385049107ce26586ab03fe1804303870303fa24042bb84ab0e92155413c8349032a022c043923303e6192410782452366492405485050ec204d43e346ab83fa065407686aa916b06cca7f911e8d5715dc0fe84ab04f2380448884cb0e061aac8af85048d57055c19644cb83fa1f5c0fe82790aee56dc2558a9f099605b40b586ab0db21bfcaea95c08d5712c43868c6b0d5622d2265c1fd071215dc0fe84ab153e021c1a4816d02d6132c0d982bf05122a9a265c1fd0aee12ac54f8279069205ac0b695b7078a021c48080750e92132c91694db0036083419789250e1a2df42e591428997132c2cb81b710da435c19194a089972df437f88a3041e092c9519249171e145c26580b317092df638685050d8216848d94a9f84f256dc03a8349264e080c70082411bb6244411780c107120cbc00d8a9f18de2a9e7e0923d0a092a7e0ab9277154d28b68aa94f50c1657042e988a292fb0db41a491af12fa44fc89e929f1cdd25f61b6820b2c0e46bc00b8b7c92b300645164929871e07f2436c24b0b9e0912424c4a91c0120fe4a88c5890474b8c62c47df841603a4758800f048a092c0e593d08377150c0dd832e8f8f035466847918aa615445cb476194ce24a43e3470791460c34aad45a7a9661794a9192de865b3f0438185e50fbe141218dca0313d227f435e89d885b3101c1fe8e2e83fb0c6c16c832d108225e42bb81fd140a25641a2899f13f507f61968a9f0aee066c24e831b05b20cb425885770aea129c0fe8153107e140c41193c4865b169c4bc832d13fa1464501432d8aee066c3838555065a0b64105931312da030c6584707890e0cb418d8577094e066c1ba80c904c24082196c979065a15544e3848500310cb6243831b065a53ac4bc85a70aaa1a0c42388490f26220443287070a321d846194707984e30947ea86f50cd1169e4bc82d90b4e155424291ff127a262443689e88b4f1c1c16c85770aaa12740cd87910b4d0ece1a283b28e37037c6fb47078aee0b64383865b1446066c5e18c8c8e0f25e42aa832d138e27ec248801887b31aa44988c950a6214bc36a871b0e0e0f541ec915e865b25e4196496d8aea054c5a8431b8aee1d5416c87530d521c4c18d83dd0aea0dd4a9e81532a722d423c8c79112d9253607689ba87670ecc448432d890e15542bd8845108e1e4c40f801d16f60cb45bc493f92fa0e12158c56b056110fe06a80d714b50c6e2bb875512f20c6c4e3855505b215dc3a98019180a31fa18dc5770eaa0b642bb93130336054c2ba94ad069a39840fe8753180a1aa44a6843f094e) (q (ReplayFast.packedGroup 6 0x4a8405b95ee8e0f1aa438541e383c613fa37bc56b11b5169e2438c7e865b169c196415f893a057a360c6c10c291b9e15b8b9e8d570d346314691869a4fca33fc12d13fd19ee1b58c348ca3170c8a34029805219420f8c1f115e519e61da8ae4861b1bec18646778e8e22fa063c013018d164e38088fc8a7f531c3bd44cd868a234a055c38f01550c360f4859286070dd448a42ab868223e214ac1e9060509160f3869084630d9438d41fd86b257f20f9c34f0d661cd20dfc4312c21011619e925c802707f41a481bf04ea0db41c881fd037e09d410585770736004c02281f311ce1d320f9c15703ae06541b681d5052231bc62c89011d6208ea022c1bf03fa004c0eb8275073606541b6820b069215dc2508951008a1d3442b823b048e58c40e5804321f9011613a839b032a0d240ea87df0ded004e0df801303fa15dc02281f3073606541b6827504160d243a6818905561c4c65e823b23be227cb18867f02aa44fc29f830c83e70e6c0ca874903e6032c33c84cd096208c40ba853f229e1d2c0348500846306540f991df0cf20e6c1b6827504160d2433f86450e0e0a54b1882450cf608c433b8798852b44fc67382950dce13fa33fc36d04ea082c1a4823b12262884b1844cda1d2320a0f9c39b06da09d41058349235e240489e913f0bd612a403a8c5910322b6412380bb038e242c3a581cd109101160fe81bf0736065413a820b00260d242bb84a7090a01143a681f3019619fc33c8aef0f0a1c941229061249507ce13a8349235e44f489f85251032376c2664045873606541b6827504160d243a481f30cfe477c577966910da011412241f38e920db413a820b0d56240448881f32c0d1e168748994899b0db410583490476244c9d384cc894301fc25096688dc3220437046cf8bc613fa06fc0df13a506fe0fe8195002601962aa8065090a06fc06f81bf06d21b3a3bbc03f07951d86b20860f02ce195a370d3cf126d006624b80188d9f37dc0df4457890a52ba0dfc019130506d6afd898480cb47fc4c140458dc208c2009c1fd002628e403284570d9e01143f280ed011a02244dd814d02da2b9ca4e404580ca07f422b86cf0692196c51194b32b6a055c022816f0a0a586497582df17fe06fc626406583fa121c2bb84a900ca115c30a80130d9e53ac854819501da3bcc0da85f90bf6035c5c5445780261b3c0fe8925032a03b413c808f29d631d465980a908ae11e44d181b30aaa2a9a367c0130cb615dc2538f8a82c7058c282468b81ae035453245a18cae183a1fac8331c890c361059137052a140c2a2832e802715dc0fe806500260c34155819500ce3ac40c4823a855746bc2f5839b04ea082c1a4874d227a062489f8fa5197a08ec12386bf03960aac0e680bb12160c843a5816e861b07f4009836d04ea082c03283490aee12ac186895103ae0fd433f88570e990fd6186801303fa07548d7834904ea12ac105836d12a220640e581d700ca15dc32a874d227a18f412380430f0d0c360fe80130ec219fc065827509560e6c0ca836d041601941a485770e9a25ec3928aef094e121c33c91df048a19ec14a830d0b42019c83081f107ea108c92583cd21d21a2a1fac20b102246cc1fa8505026a1b3a3b0c01303fa46bc13a84ab07360db41058065069215dc3a6897b227e0a549d388188dc34df414a468b94fe0d8c43e467f84ea082c1a4883c895701fc65184a18c4e376a107c68b1549011628285ef2516313a009c045041e004c03281fd0aee12840ca80ed071e129c33f816d02d6022404684aa8cff129c0ca80ed071e1d347d2867f01561f9ca4c95b48cff15b47d28647081e1054945956d25ba1414233814d12ed195e1ea85e10a09185e2979286895726ec989942d064632f43a644a1802607f40ca8760871312dc68b42b58b36185a107ca9f008b24a402241b783da386a0dac555036a17dc5608a330f0a2b8a0dacac70eee28f2009c1fd0fae004a0b1c4b70dc1004e5be8012808b121c32d901a802706dc0fe838904f201942bb8013008a1d347d286472a8e058c51f86dd18da0a1a022c1b7002607f4032857709620e2413c8349008a380465184a92c320ed4b1f82b52ab61d3414383d50c061082022c0bd01761d2c7e085050bde565c4ac4013836e07f4032857700260e243a684a70ad609e41a48e0102ae0114916865b03a205bc09380c105b6027c4a881d30ad6215c39d8625050d011625880450082136a009c1b703fa01942bb84a1036a0e2413c8349094e3804916874d0e2615ac32d820f25762444009801b041a06cc120832f23761cea107c56b096213743928fc10846180c1439597041e4b7431244a183fa09e42bb84ab12fa38020dbc4a10cae06dc0ab808b0cfd06de32b84a103fa0e2413c80650aee24943a6865b0c8e551c5118163147e1b6c36e82650c1206da32bc65716fb023c4924aa78af6211c3c98d4d1766241c5b24657894207f413c892516fa05bc08b8b850ada191c32d8a23154e4c9c3018656954f2ffc5534b8583fa065403285550d06211442390eb0f2615540bd94c1060a51f472a41b5801a06d40094b7d82aa053400981b5137524964928a9f8aee12a2549c6db04c9151e25b85468943128449241e3a4ee1402009c0130c06078a51fca3f05cd06de0db8012947f0a3c0e889ba945b06cc5c8497d9222) (ReplayFast.packedGroup 6 0x1b864ea953f139912664c1854928850e8e095816e815b20ac05681fd074629941a389d30dc22e6c24c8b0f018e154c48185110af62e2c23c849310ce2e5224cc9d30fbe510c5ca84790932219c5c546e18dc22c1628580c69207211442390eb1bc64e741448b7287470e8c0fe80ad10562d641a3855316b612fc45e8903135a0d1424e857b108a211c87587931bc60a2458283610d0a210c0c34b5b96b614645854b5b8a322c7c4e64b5993064d241d18a40962f12042bd4b119052463a421c057108605ea056c1fd015a2c5c5d485130a3a14645d18b8d173a32ac5cb8853018e2c4258bcb170aaa274c24e943d0af6510c4228b0f21d6031c2768df8962f144c58b82b1003e210258bc5130a32031c4e694451615046e362873c815b299453385130a3229841588a5e805b0d04b3080ad02f600b408d482b83fa0f723ffc1570dba17c42824549890e260a184c845108e438c440929b160a44445ba41fd8a9207f4184819516b50c260ca83088f231e4424e857b108a211c871879325362dac1b78b74861320ac4e38b790aa2124c3ff8b1700261b4c14f8b6716de0c223ffcb810ffe2c5e4e3882b16f2124ca218b06905706544e38555162e2d645c18345288a2c1c36980c716ce2dbc366929b1b2a22441d98479093222045bd882b16ed2d666029445160d2c5e5c089c7288a0e8c5834b038ada1f92370c6e113a521be8b9886e8a9315240fe8907032a2762544c0b301622c5a464c553093a2f3c2bd8627108e2324ab5499f9a9a52d40548a88929352f4289851118251f9e3f38bec8a9307f45818195120e280c3ff92e7112222041b38577136625242f489fb140a267c2b685488fff004c3ff4b03832a07f45ac890725ce225c4148b03180a463c4fd4b0380260d342bb8753140a2c8c5814b5986ce241c4d989491d7a22f44fd8627140a0d3c3548af8964f2f743744b03876627f24edc18b1ead267e31383671d7921be27384708e4322043c983451a9a530439080a9022e189c437495585e22eba4a4c63528411d9e1a68b2286b315b4323854886af029c2fe420d841a49aa0fec35903fa0d5c5b1835d0ece57f41d18b028ecf0d640fe835716c60de43fc90e327fa4fe49ca8519053e1b145ac935f16b90d5e1ac81fd12e60d5c4e983790ece1ffe289829e8ecf0ac428c89cc86af0d640fe897313a60d5c4ea46e1a88a2c3a1d1c513018d0d5e2a9837e866b12c40a98c390fb24982104c2ef041107f60fe8335018e25cc1ac89c3180a05642aa89cb194e27142488308866b07f44b9960b135a270c1a786a9066a272c57c862706ba3af2184c6cd1b290aae10382aa83fb0d5c0fe80c70612279c4e185530672267c5e389dd0a22142c23c89db10ce277a184c3092ac62d920fec357074626bc4f389c30bd2441c0fe43a386ae0c245b2934916050d5e59386d306ae0e8c653833907021fec1a6837912aa440c37043a38672154c1bc849d0ece15ec31388470f262204a9490c9129209fc08b8681104d0d5e593835706b227521abc6d306122dd41ab83a286b30d6419b87fe964f582cab189d518562c42369c34d02e20dcc14485a92ab2556c1d0425b8da6096a591c6af01f659ec388870b051a4ee249dcf1d05460a9c7d494332055086e2b0893b0a1a086c96b4b198ad22f5257ec14b164d2bce313954095cf036c02b88b295cb118c8e683bf1881242e008800d02c90b6657282d912152b961fb8403080a38c2571ce3b07e238d256cc049078d2b4e37195970bda30e2489c56b12252b1e30f8e6e95830a3c09393d6954f156c5694a9f8bf20be45194a7f851255949674a3f84c6084a519cff126ee3e7a49bc2f3126d288647c82868a930d3cb3c854893ff118c23283c1085e00824e7d2f5187d046e08d8c2c872719041c949a386460a340d546f780420c8437b497d868a18c42ae891884ab0954963420986ba08222d0c5a10c2925de3548c2092b31794210495188fa1eca49bc5f91d5924a6092812b004122ee2b5833d06a259ac0be811701521374392912c87b315849f041a19cc20f620cfc19f03421fb245cc689067e2c620dec1bd004121de21488b88fab4fc419982f710ed095644a87d511261f8c12a471b8e3646a245ac56309b90c1e36482f127f2224c44c87e30eea0c1c16b4869868a22ea3e9c1b3223e22d43e98868922b577c48a4925895e4e6c9ea491d8abe18d405b92a12716110a0bcca7b02f228b248acdf92a0237a408380dd0d9230b2349c6c90d25244e1a8873b1d3a5412393c7272a09190e1a886430b8a1cea485d06f07fe38ea480c3510c862bf2479c20b06e223ca47ec81b123923e621285e3083d210e083884291b71a2417b957891a704d461e4849869a212245fc49d139522864f680b1164521f61088020860b0c1469c486da54226e2118c47b04611f5e10887d682b30a241b9817112f608341a6955b02b121260d98c0a907b4a844d948198e7e21120acc6a92ab2452c1d08159265d2046214873d08e213bc3f747e7a2921b1c5f842d3a53629fa10ec35d12760ce4aaa82d3043a52d21bfc33906ba22841bf87fb21c6220462e93f88fcb1d24498429ba24621fc8758df90536540219ac63506691c6e25687f2866b0cd45eb830b0e351f7e24989ce8faf0dc49114799a9c2265a3c2c49129911dee64d80208e37)))) (q (q (ReplayFast.packedGroup 6 0xa7a113c57502a603245d0882d0962399c43641498aee12142538281215a089c094404d809a0b0c0ca81490af20ae235cc2c524321d4c388457995ea15dc66694f50e164814284c485095242c215cc04d02922bd415c831582da0b1401e831485730b0c026819502922bd42bb82b9062a53fc16281250ea629041408302862b071498788fb0e190ae60a4819502560c541ba816f21f20a04b0a4149809a0b0c0ca85770d021a74357814913d60a7c288850b0592023c3058467037306e415c44678406039c52b42b986ea05c400382b923560af454b41498586013435785550d0206542bb8149053e142c19a8683108a211c87188811faa4a6c6014335943e54bc4fe42c998b628249fd8b3a839b15dc0ca82c30ea505261ba81530192053c0958ba102de20b41fd803f0a621504098c4a908c1013609882c3032a0134ac5814f053e223c0a489db0aaa0b240e68020829f4c4c4b6404d82620b0c0ca814f053e0cd42aa804d13b6119c164c2c90709119e0a485fd0042021ca3242c9923202a4164404d858615540978195053e022c1e0804d01520e14164c55505910cd61618131029e065444742c9908e1e4c4e289c2829f0dd42ba815301924c4c19a896d2c02399c095808b03722e8416485090a62150425b86b90b961744b2284672522080a098c131032a053c0eec1dd111d0d5e29c8b5083bb04bca8c414f82620dd40a980c9262625b4095816f174244bc16241318d020b0c0ca814f08f20d5c0a4812f0262077414f85130a2215e44a4952f188d07761da963f03ba14e4b1b944902d602345a8435785860654733888f06ea15d40a980c9262625b4095886c829f06541618357026204bc0a4829f0502144c288814f0aaa252446f8c46829f0dd41da963f0a721d545a885b5029e21f23aac755011a45dc4ac4131829204c44b6486d97420b240b14357832a0d5c4474755801a07821abc195058615dc3a8837502a6032498980e301ca25b449482810aee2e84a5742c38e260d3c1ab828903aa4f0c10881d712520b0a1abc7550d5221b4ac5834f134603141ab857713461d5443684a712561aa4ac5819515ea0a7c58485110a162822584c08f0c16458438688fb079524ae24389a3018a1d54354886d2b16065457a829f069e142c4958357829235f409780fb13b62d44b01832306ad2c1694d8be893471d54354834f15f2189c2aa967690db1d540ca86a915ea268c58284852b42155414f857b108e1e4c285886d14252c1624389a30eaa56840ca86a915ea0a7c285892b8aaa15ec422884721c61e4c94d892a934706543aa86a9069e0dd41c993ff15f20a0414589a301c603942da8929058a00f487c4af58aea054c9898b510256547c16249eb86ea15d40a980c926262d44095808b21f124ae5fc957517d5223e14f857718be144c285835d0aaa3afc86a8b4c907b20f44fd41b7836e405a3aac1950aee1d54447829f13d624ac55bc6e30aee121425390b7252a13a4847492b869e15b439b86a107261ce431d892a952f0cbc10885fd02dd2a567ca84ed216d27ae0ca85770eaa0a04447829f252a1b8c4ea488f8aea054c9898b510256223c0ca82810aee1d544f58485294d27ae2bb8755069e15b439c87370c761a8417e85f102a627aa450c0b311412a2e4fb82ab28862caa47ecb29288a27d240dd1772b8e1da62f785048727165c2cc83928ce323f440d86710ed1276e4ed85b494c33e54275908e8b631a7415c85b094b314c49ef45d7a53e175a18ac323062a452a52bcc0f0e1d2906902870a8b6346ac2d8487d90fa581a4eacb87206d2726301860904c906360b8818c938b211c3c9884521c61554a1f8d4d25362caa161c37502e24a7c17e82c293873534b3089c092ef2bd445e8ab682c7058c280491f868e2c3248cc21124d504c6258813091f7166c2cb86e88bd3579460145518bd22932155c49d13ed08c60fe81a1105608c4155855511f60e62184c341040e0d94888887f110e22243f687cd21a60a0c4cd8a8b02f50aae1a383990ab2007c0638a4f123e0aacad58a9684630684184855104620c240d081fd0026246448f89809233154400e48f7943e146451547f590860612370c63312310c26184882b034207f437088f68f8f006454a46e180261fd436585551606240c37083670f8d23de00989770562155447b890292ef155400e8c648feb26343fa8a4a927f21a442348f7917a23da481c01d132d23de4838980917f3fbc1c7905483c73f040f1489d80262814a7089b28fbf26e428c89be8f23026c010473f94a6146452646e1920e263a2a4c63306862462184c309034110ae88888b28613155449f41a1815a270c05681fd11ee295a056c0ad03fa20ac21581a106120d1c063850b113a1c64af289c50f222db435793670a222da2215c1a10612154c1a380c70a9215ec422884721c64a6ca838a5883430c242aa81a1018e2c14370849d06d257946ca857b0d8a21148758df9026a0e745ba953f16d906865338749016a2c0c21581a10c7a29748c78a6112ee211439f8a5886131f7c48189d30e32154c45f89ad1616259c24e812f161215ec4a586cb0612156245fd4e10f7a11e445f8b1f125a273443389c893a70ecc9f84983892222fa481c7df14822c7c4c147df8fbe23dc4ea89ad1606214c4e547df94ce2904581885314b9) (q (ReplayFast.packedGroup 6 0x39e540929b155502ae5238a8f163e2622014c03d00520fb45268555015604fc09b8a450a16293c0738a4b092224f209fc03d00520fb439f407b9662142c59940298aaa00a41ae834111ad00a60c6803d07da02ac0148b03027e5892014c3ed007a00a44298a84805302ac0c686a9007a0fb42aa80b50e9203143138707035a1c4403d81b9016250fc74f87a90f9a08940d182c502ce05b472e80291bfd06e6429898c827f2c0c09f8a870a2e2a0a0c6c03d07da51146324137869e1c4c0a48136827f3984354834f07262be431d88a316be1c32073ce610d520d3c1c98af90c76099445195f0815702ac073813f007a260209fc0ab01ce04fc4e989b8827f039c05589c081cf0fb4055803d117a265a072c8431bf1011e48f804681570fb42aa803d01565114526850b149e1274072893d1489039636c8920815700f4a22873e808f02ac2aa80e5025e039c0238559027e28ac28e8a112c8228645fd8926827f039409795190d02039c2aa9665111220a41c2404781ce03940558555028e00f42888513145626545018a0f29c2011c50b89f510ce04fc23c868481cf039409780ab0aaa27044df83450a261474a8c8559136a1a04655871f136e2c4444440e581561f7c45e88f6815751140c680e501ce011c2aa80ab0f5e2caa055c0ab0d060d840dc884681cb063401e855514aa03944b2418d839a039c02394450aaa1ebc0c641d98a16144c5a6418d964a14645944047868e063402341cd807a395458f873e837322043c98d4d1faa06e445040e58f2622046a68fd501ca06e6340872083530b040038148831b0a24b2b414f8a263afa0a3c37901cd039605980b1149502ae24380d51bed01ae8bb81e10bca108a023c03d0aee47240728713008e01ac0cd836d01560e445c9825d0dce01340d4884d0e6902ae2bb803d00d6039438991c90292059c0559177036e076428281632a92565c297828d261502ae2bb803d00d6039438991c9029204bc0e6801e80d705bc02380e50aee00f48e4819b06da051c0558391172601ac0aa871303c2179412f81a905661cdc39a856d0d1d02ae2bb803d033605bc01e8577239203940238147071e01ac0aa87630155051e1b68713051207549f592972a161a840a3838f1726097a0a3c5bd1831011e07287130aee00f48e48147025e05240c68555090a15ec422884721c61e4c6f480470d921464568414781ca05bc01e8147029e0ac409a818d0aaa12142bd884521d637e20c6ca370a3228f20a7c577007a4724035414782de15dc8e481d50c564a5c0ab921d14fe053c0eb919481cb15dc01e91c9031a0394097816703721564a8a850b0a26579460040e581ca15dc3a6818d007a47240b7806b028e546435b84b115f64b3c297948d0351051e2bb803d239207740b780e706da1d341c8818d028e05542bb917704c607842f284210a11051e0e6855881cb0394097814683bb487443882c481cb15540a380e5090a54641a2857b0d0254b20e6d5150a26579447e41b9a2ee1414b0095490b3653ca0dbd1770ed20782035c90b2c5a0a2c03541a983520fd471541a983524d647de41a983ce20cc7f1418d8aee00f48e480e70e9a29fc0c6812f02922b2c0a3418d86e215dc3a6839105124a5c0b7800702ae15643cd825f252a37cc2748dbc829f1084b06414983aa04944944147890a25dc28c814880d701ac0b240ab8156051c8bb94d4829326a4a218abc828f15dc0a34047808e2af20a3c4a9090a06dc45f412582ea1f5a073c577007a066a072cabf288a26aa023d447135100f602382c3032a15dc072816d007a1ae416180470512072c0ca80e5007a5684adc965706621a0414f850b0aaa0cd4341884711021c7c86f8c26807b072c0b681d70b5215dc3a880e7058a00f49b7814f25a9039e0b6815103ae16a42bb8673028e30bc0a78ba1049e115a072c04702a207540b8816f022e0494095892916a2084429e88ed066223a42aa87a4809b0aec7084047808e0b0c0268555032a15dc072816b011e05b4045814f01ce1ae40ca82c3009a1554072816b008e023c045814f01ce021c8da829f0aee128c34086ad0d5e1ddc66681a90a160b22073c29f0aee128c3a886e3152a169c2438bfb06fe532a072c04703ca01342bb80e52b16053c07381cd0e1653d49d9890d09460f0c242908f216a41dc721805515b9039e0ca80472b16053c14f804d058615dc3a88ab681cb011c02682c3032a15dc07289eb0d5a1a74357829f0ade039c0dc84670c16204c30082650292128c0b38226829315dc0b787a1031a1214253861f2161039e35786ad06ea05c40738705039e080c00385b081cb0b0c02681950aee1d4415c81530746053a023c047009a03940ee831502910776026804701ca065414f95a10aee1a740a4816b0c0e073424584a324e606a452b881303ba2a52245c29f14ae204c20d8227890a2a520a4c1950586013406281cd0291039637582c3032a0dd42bb84e502a6032457a814f01ca04ac87c8ba1007e00f425182270af2169c67084870916233c5fd4579a0ee02147a385c122ba163c1fe915f2151089e37f91770a0907762438a06808f06541138047029e0772023c12b058a00f4023816f02a6223a0a4c64f0291089e0268227029e0b0c0ca85770ea20ae2113c2c3032a15dc3a8804d06ea04ac11382b9956e) (ReplayFast.packedGroup 6 0xa6e9b9829a85874d34b1f84b30d750aee4cf8868826f0fb409b41c190d602120dac76d108d04de03d8047026e0e4ca2289970586245c3de413784a601eca9f8393008e0aec0e083410aaa214ca22898d0a260e640da81372c810706023825300f60e4c01481c12a7e0aec1a58853288a26144bf898d285621e42898761073106d697393950932072c0da4393808e0e5c24b83930aaa5104a23892d132d0e4e129804700f60e5ca9f8392872f51144c543938a3a0aea0dad445130d01ee03d81b5137212742aa857b108a438c03d81b5008e4fc4526407b80f6153c8ff407b836a011c4c080291486153c03d437facc621fa0dad445036a011c1f6898e836b5114014804707da153cb4a81b486df019c03542d385a62aa21b2c51315450cd618895a6862b15542394309834257ec5bd42c9a14241bc21e8e8e85871e644c642b982962b020ecc49303b1094e02383dc815b05d405642318ad61372113ca6b0a2229c210dd0eb21c61dc46fc4213826605cc4ae41e383aa0dc457e802082a724ec7f9413faad6465a061c56909ba137c25a83c116a102b62b4854b085e2c62023c195008e030c14f857502a649f405681e30426121c2aa86c50af639dc4238793288604fa109c0ad008e030c14f81e3005201142ba815324fa1b141098bfb0b4e0d749fc889121c611ec4db89dd1dea094c10d4213815a011c061829f03c615d40a9927d0d8a155473b889d13f5078e02380c3053e12c405680290aee15ac0f186a70b3e129c24284d9025a049c901896d010a07f413e901d054a3fba09bc76d112102b60ca804701860a7c09b82070aee02b209bc4b10aea054c2808375019220b403480e3026d081e258857502a6140493e85ed02e21c4c8ea842d050e5864b42882d1a2e52fc1888af883c715d40a9927d096214040b887130ad648540f192f1158220b403480a30ded078e2ba815324fa12c42b58ad309ba04b40938b5103c507665ed857a839b04b41e0953112b5030e0618485032a0734a21897300522cbc5ef8b12839b065406184850aaa15ec423879312ea20f2061c19501860734a2289730a262cda0e6c55511b206e62898a02818706e40ca81cd008e054456085770262030c0ec8555288a00744b98b0683b32d4429c85550ad200a424e94450af6211c3c9886912e62ce458986a703b259aa061c577008e06e40ca81cd02a22b0409883730aaa15dc10385390a82064c92780c32065081e2aa820711b226ca103c555068225e445e8385140a211c3c986a702f6076608b83de826315a4007800d025a0f0458c816f0a8200e40468130839b15540e68555288a236459041cd91b227a20dcc55506c61b342428d94830f144c2888a0e828f3d9c2759008826f0c84b1f40b59f2613ac84640ad8cb609f443d407b91ea57ea023c195008e02b44b9807a815b065402389b91e3e27f203dd4451661011e2a795a308e600a40ca89d9288a2c4a01ec29103960b9c75c81d70626084c13286a52b1100a62aa8297005208c405681fd008e02d403d8511007a15dc3a981370d5e568438594f50d8a2a0ca1887c680f70a5c01482310a1602d403d804703fa02b40a38dcd0506168a0a3d60b150d04de2858aa52316154205ac347052e00a4056807b008e00f40fe80b5026e03ec48182830686167209bc297005208c4285804703fa02b400e898e80f7011c14b802903fa260414b8029003a02b2023c555052e00a4415807b026e0a5c01e8029046202b40a3850b068e0a2407d8047115a287a0a3c297005208c4285834700f604dc01e80ad028e567c07d81a30506081c1b2818706861fb43e4899a830f57945454147868e0c242f4407b828e04dc14b8029015a00f411884e5030e14442bb87532c1601ec59686af29ea56820c6c3972a0d061e1448137052e00f40148231068e03ec28588ad169d051e14b8029046202b4af295cf136104de14b8029105602d614b803d005208c427280ab8fca14dc5818749016a1aa4389870b0e2200ec347864d0b4a187433d86e8807b0a5c01481fd007a08c41618297007a00a411881fd044d00f62aa8297005208c428980ab015a00f40a38297005208c42888513015602b41b2803d025e12fc09b8b57068a061c7ea414786ca12fc02383411456061c8884137937e2cfc3408ca9269a2d12055c297007a18ac35a8029015a0d9409782310a261444a8c81b9030a1ec48758793108a155401e8297005208c40d6857b02be511cac08a0e808f231ca9a403d852e00a411884e503fa54540ec84e50aee144c4b78ebe805300f42bb91530aee00f40148047026e1abc09783ed028e23940554147828e15dc01e8029008e04dcad081cd0ab223a4422884721c64a6c0c641478aee00f40148047026e56840e6855907da04bc523894b11d220645224047828e011a159c36310ed011e02383ed007a0acc2ac82b90587144c15dd44513290ae602382b30ab20fb401e82268567011c1f68029007a2104315801f044e23a424288452886438c4ca9395130d089e2898a52808f00a415883ed007a15dc02380aa83bb315c2898c50830f21fc44490eb21a606148758187033e210a0e6c12f0d962434305808f239605bc27e84a7084506e609a911913e106b62bd8513093a26fa0c6c88122222a2a023c74d008d04fe59c89b306de2cba09bd53f0335))) (q (ReplayFast.packedGroup 6 0xf7201ec0c300ca011c01e801900f6004c1a48275032a44e46038227108e053c23940c380ca039c4b384990aa6011c01e849d12e615ec5db88470f262204a608fd5022e1a049a68511176901960328555008e00f40618131093a5324b484131808e155403280c3093200f4a9f81950a262ae453a40c3893200f44f3953f0a262792032c03d01ce030c2aa8047093a15ec4228065108d039e2aa803d11b22762061c973178101968c190e3093201ec2aa803d0ade12744b98811176d011e01e8555008e277c032849d29920654537406593be25cc5dc40478a16126201ec047007a006403d849902be0194061827506920654497801906da1554009813f093a15ec422884721c61e4c09880e6827f00641b685552bca086c1e187a3055604c60eb8bb30152128a061c03d008e057c03d801300ca04c42bb8753027e0cf42aa84990a2200640c38569029e12742bd8845108e438c10d888110d24a6c541871f0a7223242688be702a21a0406141878aaa126418a849d0af6211442390e304363bd4b1081511efe13b439e413192e6155424c8511003215dcb148c15093a15ec422884721c6086c3c9929b151e59ac5f9811705720544b1f813106ad019624c851100f600640c381950342301c4c5814f00c906862aa91ff132d061e2aa81872ac6145c0a789f8830f1bac46c855082bf155403d803d0032057c0c389e1007a061c0af85770ea615542bb849d0af6211c77a957e830f00f40af807b0032061c60381950a39061e01e815f0a320d7422b88e882bf15540af8195030e2f7c55c8a9c830f28643c2899682bf15540af8bdf183e12145b8415f8aaa2364502414f8ad215540d64047808e00f400c807b093209d41a485130a2215540a7815f034244e44238683030d068662381b50f46086c0ca8ab082bf006403d84990a26004c0af8c07037206540d041b98932065424b415f83ba2f7c515414f8932142c289807b003200f46308c07032a0d92023c4990a2601ec009814f007a011c0af8555007a25cc24e89490af645d40da415f8932011c51581b9030d011e2aa84cd008e25cc0dc414f807a01ec24c80130a26142c0a78c5f18c204fe1ae8532807b00f41a5801906da01ec13a957702be1264289803d003201ec0098555027e191c11d819501522ecc3d190e304360b4a09fc03d0932144c0ca813e82bf1264289803d003201ec13a820b2ae60654473813f82be0f0c4ca8bdf153500f64bc81d9007a0cf42aa801900f6126418a856b0d4e437409f82bb23220c2209fc38517be11ec09f438593d257944c443158932142c5f58517018f0d8c366849d1b2900f6063897900f60d4401e856b22d61a9c633863d07424b9438685e510ad00f600c807b0932144428582c30aaa0dc44fe8579181a15b4a758fa5093a1bfc2bd81d5108a211c10d8793150e59ac0a88117007a05bc04689ba818f1264289807b03b2031c2b7835d0aaa057cb0240c78aaa031c0a741d98932144c03d83150ade0762184c4dd022e5a540bd41b983720d74b39845714550ab678f8b1c83fb59041569618827f2a14b218edb0715011e2338c1c803b57944f44019893200740ca89790032271c1848385003a0064023856f03fa2e0c2aa849d0af62f3c42386270f26144409f43858aaa0e12184c0190aaa00740fe849d0af6211c3c980c706110e1600c801d03fa260c2bd88470f261424063c35d073d00661f68907003200740fe85550a9e0e1200cc36700f6145c06385550a26006477489f908f2169c43385508af32f7c60b456f8aee23822a8c07b140a280c86e85168a9f0ccc1b391b08a2f01ec28b80c688eb460c23a43ed832a00720d0c55313222a6a032c0c70a16263a00ec4990aa2153c032849d07da15dc2b78555003a15ec0d08a67108e2f3c3c988810c4e59ac2ca8bb28adf01ec86e89070a2629922a8c49907da0194483850b14bd153e03283ed120e06845ef8a5c837b3a344c44125869a04940a4929703aa06f2299c457168d1476487898c8a33281448789fa8a2f142c4fe41d98aaa280c0ec8c1c862b0c54612413f96ee1554b358bb3076a045c054813e8a130cf4a5541878aa615ec48b8186899b144c0af857a8947082c13a8349047659a441f4499818e01ea24bc5131329053e2728577029d124eb0a88a8892314cc819448ba19e2eca243c45d24d512162438bfa89030c4cb2541f385120d3c0f986b32bed0b3e0a582ce88f757945f44473a31e29b2233c90f1865115e19e88471002213a1fac4911b290f0e2aa94c8815b02b458c43a38ad227fa1cbc34714fd0e4e1918726858705cc47942bb82e22c02106c0bb0419094e1f187d8826f0d34516407b87da01ec02381370052290c525833d231e211c3c98d3929c506d61da966b1766045c05482c3269a172c09f41ad90ce0ed423c857b108e1e4c44082ba80f70fb40d683930aaa01ec2b48047026e260452a8a49076a219c23c857b119224fa0d6c39300f6011c09b81ad07da15540148a431302293c524833d0d0606d4b2041ad826e01ec12980470aaa54fc0d6884521c60e5c28983a2872f54fc1cb43a3957226fa1c9c13707260e8c2aa84810af62114875851d28ce26fa1d1c393008e04dc28e8a52872f47bc529439380f6094ca9f85550ad2011c09b85110ab22c5c422884721d6133452a94671381) (q (ReplayFast.packedGroup 6 0x83a055c2890ff206343fd4077851206a49f5404d861601da023c3f5034a1262017c6ad04ee1ad4026804704ea00bc242838b0292169417582f309460d943a48b03126206542bb85310a5e144c05593af254105261a587130346128c17c83652a7e06542ae85130f9e57ea026c2770d6a0e3c026412ba2220d5a026c357008e0e2c0f081c304ea12140178149009a16940ca851306fe52d2026c12b0099052624284a3034a3f9435991a31fcd04ae1b683470512175c160404d87160d9444285f909460d1c94b83971bb20522023c38f0716011c2518275090a00bcace4047871600bc1a38047252e0b1402686a9071e0812026c02f068e011c15f8283058a1a0494b85a503c209d4242835706860e3c0ca851306c21584727872310fe08643f6404783c2045c023804d025e04ac1a38275071e1cd42ae84850e6e1e5c7ec8577018a02dc73e84c51cf101361a38275005e0784111838b03860db412e804c84470c9c38987171afe58e4160420586ca09c42fc90651942416a0f0c275090a189c194863306ae0d2c1c787388347052494b402f8d5a09d401793872832068c24283290c660d5c1a58af8834700bc2518275270e4deca0c838f20ba3d4c15390c0805f173c01e835704ea12140f08007034618cc0178343296a21fc44390e30f9a088c102867b2aba16922e7c03d03460d1c0f08275090a0e3c39c87730aed078601e81e1032a144a0f0c6270c16070c13a941f001a173c00381e1007a189c3058275090a068c3b9857716060d942fc866283c32d24359831d0cf6078235bc103219a05da13bc27703321ad635685a28d67165cb0b46af8df614a20d0c1a101850ca6094921b0aee18d4242407f86520c5c03f8627048e530a356c38f00e51a561938007057d1a3e13a8513007a1a5418483492272224434786ad04ea144c01e869506120d2489c88631122082c0e584890e7a199c33486c52bc11ab613a8513007a1a540f5469d84f215f62ca851301da196c2be46958a320cf42c185171f4a1a0432383490416541412381a30d2a22443ee94110d111a560e5868faaba1472344c1cb0a39122e059855f092a122a2f4c3cf0a15040608083d18bd20f4401e836487a30f4408085e905e200f42d241018d1217f40804689807a0f441b282fb07160a24a56819b06e6074c78f8485069a06cc959955b252e1a0417e81172a760d5a1e8c5fd0af5011e1e8804681cb224444b93b50f2622043db93a101c91a1e2b088b8851b0a346754685883200fc40a424f8be2093a341c6fb0b6119be1fe883b22b61482009c0130f6907ae00981ea8533004c14c4629802619ba305c013101109c600982708c03004c34a45fd80262372039c01300e517a60098bb08b63004c40345a78026230a2d2c01313e5168e00989d08b2b004c531458f802631522bdc013140115e60098c528aef004c50a452180261482291c0130a45149e00985268a53004c294456f80262fba2aec013143515560098c488aa7004c55045518026308a2a7c013185114ce0098a908a5b004c54c451d802629f228cc01314e5145e0098aac8a27004c4c94511802630c2286c0131835142e0098c108a13004c58d44cd80262f42251c01313c512760098bbc8933004c5f0449780262f8a242c013137911ee0098b5488e7004c528446780262d0a22bc01316690fd60098b5287db004c56643e180262b121eec01315750f6e0098a3a8787004c56b43b380262bfa1cfc01315d10e2e00989a6870b004c56f43658026289a1abc01314510c560098b7e8613004c557430580263112169c01318850aae0098a0c8543004c5c4427b80262cf212bc341128506161b4894711221ec46f481850d8a234a02ec05d29a50936386874e84770c14a3e422791a2140a10dc55f08fa10a423884ef0a59083e2b387470b15077638a871704c907660098a0113e60ba44f1411d80c60f8208cc0132be9025e2b0833929da4b5cabc850d0ff21fec31486310fa2067c3c994c10232047415087ed012e02e43c187590eb6037412b41b995ce06120dac3db2766178c38741ad876a520c39284d883430684537868714ed0686344820e830f061c69390570de642e20c3c6810dda349c37c905882bf1d0c44c87751b95053e70a8fef01f239a209fc0f71d8904c60098b3504f62ef2080c01313c6280417b8a2681cf03b407340f18026274442e899281cf196c253801313a228544b08992818f1a6439293bd04c9030e4758ab080f7157488e4065879a1402023c01317ed00f600980f080530f940404019802601cc500401392f200f4014849900320e6c2bb807b0e32154c3a980c3018e01ec2bb803d005200641cd87190ea6030c4b385530416004c023837500ca0d345f4849d179e15ec3138845108e32c48718793110235347ea80a90d020934003953d0b6a08342fe8b510a5e14ec9f4873d02021b1438487e6818700f401480190416004c023806509320e6c1a689e92536144c1d98a03164627f203dc03d005200641058013008e019424c839b0aaa01ec06180c717e5030e03d8555007a00a400c820b0026011c0328499073615dc1ac849d0af6211442390e323062044582407b8aaa00f401480190416004c023806509320e6c2bb8a0513d20d641b186cd07ea27ea032c34d0da64f0c70b85a8808f00f401480190736) (ReplayFast.packedGroup 6 0x14b2078c2d5061203c424b412b8932145c2bc80f18f9e25a2077c03d0059039e039802c81cb1bac01685fd032a0376375802d007a036428c851d05da1b2406e80730dc63a8c7fc40dd81b21474016803d0a321af42a982ed050a0cf406e87a30fb625a429681fd0a6612242fb965a81bb1b241b182ed050a1f8206cd0ff005b169c06c83650256144c01685a501ba0a5c0738561068a09c407240e781ba00b40bc80ef025603641ab88410aba144c2d2836106ca09c43a088911126225c3c9876f0f6e37e40788341090a53ac1cd80e681e304d42ad815881bb00b409580d9094616942898c7106c900b607884e502f203bc095851301b20d942d3802d09460a6c1ab834b25e608ac017402d81de03c40bc836b0596139409585130b4e250414488ad030200bc1ab879302ae0ac40f98713073a157436286db0dba156c6f493b504ca225c06e87b71bf200b4242863d0d3614dca1440f182f203bc095851301b20d941cc81a309461a1c1ab834b0a26062436392f3005e094407841a386ca062445683571082143c2ae4189abca1692077c0ef02f304ac0cd40ef81b204ac0bc85a50356168c01780ef094607641cc851306ca128c0e5838b0bf20be43a694350f4657ec2ae84b10346082c48988bb0312157c2bb41a38716081c25140ef835600bc2d181790b4a036414481d5068e01dc1b580ef034616f494f874d03ae0bf20ecc51306ca143c2ae874d039659b4363834b0ad60e2c449889705f217e43b787b70dfa37e42758681026a076439d420788ea12120ecc4e5252a09d4a449046835704ac115851282f304ac28980d906ca0b2c0d5820706ae0d2c13895e504aa4b9c1cc838b1122224c93187930fc6082425182b10aba156c0ec8341090a0ca40bc41d98ab604d497388930ede22443c98255071605ec0be8117015244640ec82ab090a17dc2ce82cd1d5908261b0828505da0b5a103c0d90e321d320ecc27905e503960729394835704ac28980d90e9a168c165836504e257946388de90732128c4488893112e0ac41cd87930ede1edc2ae84851bf2156c1a0813502b305ec08b89370716446428d82aa825706ac0958158835705640ca857b066e036408085a90d8a0df20acc1950af60cdc06c821a8257054425181950af60cdc06c810106ca081cb3983c306f9036606c819502b2169409580d90af60cdc0d581d9174906ae2bd833704120e2c1a682990b4606ac1ab81b3264623fc60542098af60bbc5d241ab82e20dd41a6820b299a1c4c354953d2a7225b42da8399035608241c541ab84160d340d98273120206ac9914299ac1615ea119c3372b6252d43408627104e4acc08b93a50d550566119857b01b20a641ae812b02b2128c19b82bb04b222643ba846903960e2a15dd3930b450a661ab8233025603642bd835d0da6128ca1382588467065406c412b890a03640ca8f1f0af5036606c85770a26238c0cd851301b215dc2d1802f06da11544be835681b3144c2d3819b0256168c06c83570b060a62095c19b0a2604ac581839b06ae121411991108257066c251833d04a200bc1b68513025628e41c8848506960d5c2b086e082571d24a1a835710fe301c095848481b315842a480d885332034242406980d24712061c0c303320a62061c2990576065c06142bb97ca31dc19c910d13c90ace19e83370939035e06a80d70b29086e080857b04e20df2089c0d70629043e059839708cd032e7f684eb1ec10306060801908ae14ac15d857b0bfa032c1ac8fa523763e9434c856d18ce191c1a882bb0396075c1c98a3f04c9032e286857b019600f44b4849c819715ec3d187ad21c6460caae873d2b6615bc10d80cb25e2153a060c01908ae14ac389857b06ea006c00882c32a7a15bc24e8489021e15d42fe854f2aba1b3444887930226143425380c101663a5c9028e9282274374afd8550821f006422b852b0576043c161856f02261c4c2bd837502e2064c06582b306c614343dc856d282514ae009857a8a230844a2980a7227a44fc56344cda7da080a245c59b114d11d60d28a3287eb0f6c17c851687bf069454f43c3853e1b148b64397816202dc2bb437f923628bc024967c86870d741b38314865309e412a838a864f06cc1238d73279a0b6a179c7d314f60d5a103c57b0aba081c09084a285d72f4c1748bfc8443131c33742078202257c2ae4131866e55d40bd84cd0242155207fd4db192103263208bcc80f300fc94740198af602c400c83150912035c07f88830f1a14ac23a40198262154448e850d01920a7c2bd8489016200f424e833b0032398c03c856f2aba224444a879322e650fc0bb852b022e11c49a685e880f304c42a8857b123a143400c8e630cfe1224058803d093a0cec0a882b916a214e4b4283df076a045c28586b700f2072c1e141318af602c401e849d0676085c6e187a30f52438c3e6955d0e8615bc1858221039604c2064c3750af64d24288803d093a0324065848b0912143444182070ab6154206cd3f124c643a406c88908583183c47c86148507191414142a78c3e1192141c3b724b509de13b840508060fbc71b427795c6101c1f9908484eb2f14825425d89d213ac7cd42238ace190a10cd3e5078a197457c420585f60df2055c0ab0701078633b81670b3d070e3a38a0a835340bc3b29026831b559c8884149893e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fd42a5414f805a06144f34111931226544c2879f132d03fe20480e28103012ca6391a1081206bc29f80ff04de0204071c2cd204502062f892a501024d5422c80ff04ce09ac01380070096531c2ea85f103be0374088853901c6053c0e4823f1045053e14586e72859044622c8449000e152c25b8c5924061b9c0b74101a32a0b0464d40ff81024d5401380070096531c2f885d51f8203fc080811108924d1c90a80ed0aea3aac2a58c99039104462ea91a1004e02049aa80ff020210242f892a51f8217c403792a914b24fa42328503085a2a4a080c565005903fe7e080e98be201bc75340dd89ea13ec68b408181ba134404080070096009c09380e3a98e01bc01080a3005a0b042a540dd8be2077c0b780070096531c2f8808100de062c07f80e88103009c2b1802c804f001c02594c72342102401885d50be2077c0d7806f004e380404083cb01c603747e082b90042028c0a78101251a04420a7c04b010217541e594c70be2077c8d08409035e009c07f8e00824708fc57841118a96064407640dda98e17c403780ff020205bc09383210b6a028c43a82c101ba066a080c167031603a42b180d9033503a626e935701d103fe25892a481c702042ea804b0796001ca6385f103be468420481af004e3804037920328ca00f40c582c101c603a68dc84ce81c7242495240a184d60b847e04081800e175402594c70be2077c8d08409035e009c700806f0102480c01e9239058202842a59195085a10bc8dc8265004203ac0c7818b0526099c37340a1800e012ca6391a1081217542f881df035e009c0409203007a48e41608e010a82028464d92a481430204901804b298e17c40ef91a1081206bc0138e0100de0084050818f0316038c8ca8fc109e64cba050c04b298e17c40ef91a1081206bc0138e0100de00840508081240603a4373826b01d903a6700816f09ea4a92040c0070096531c8d083b50baa17c40ef8409006206bc013814f1c0214fc0d980e9003602840518133010214c429c8a590c7e316411f864719b219d433e832f0e1a5484080824d02f102062048e010be201bc04080ff09f605ba07fcd170a96227c2b2834921f2066a074c5f103be1024700806f0042020407480eb02b609bc0e58a2311460952040c409254a3802013c04b298e17c403785d5000e009c04d8021245e535c04092bf0ebe4652040c4b9097601a426140278102009c003804b298e46842f881df02220ed40b780ff013e21d2088c04b298e4d5422d91a1081206bc01885f103be009c088853f05860b346598123264e00f429f94c7000e02fc04e816f03320adc15e86e72bd609b412692b51f81048e025853f298e06bc00391a1081217542f881df004e0444161823d05990206018804b298e06bc00385f103be4684204813f0a7e0b0c37d802702220f940f2806f0a5e14ec0919355232a139490a8527106a21640409019203e17649424081810203dc15d42cda036197c81442c39d9a387407b9016858317c40378b60847b4d5403781c9137608f4117816f099609b432d4123800e175402594c70be2077c088806f0a7e05bca32832109a2135c26a81c9013e152c11e873b232a48542b8870d03d5044626994652419009e02594c7035e17542f881df2342102429f80271c363874040865f1c42387c30c82410c99020622e865f1c3d009e018804b298e06bc00385f103be4684204813f07ca079429f8027202e3b2c37d805102ce3c64956877d237a1abc29384bf099213949aa901d08b6112c80d92530221009e018804b298e06bc2ea85f103be4684204813f07ca079429f80f71d9a059c37d8ea5004e0aec1e584bf0a5220c441b87950f020204002865f02462bb476742bb88ba197c767413f9fde04fc70a421b911a086c2208e508557498c4c440df8d16037c4ca42a18d3e51ba14dc2c105330b642128188851312340c4427b8ace03ba13bc0071f6e4d3c22291d484e30f3c0c44255832e06541e8421b81ee03d46fd420b884609dc0c4417182e2152c0518192841319c40c44207874e0622067c0a3019d011e01e804701b214241038208808f082414b81a505f20a8c15280d9008e1d24a9d847a8413065401e820901b20f72104c3ed05460fb419d80b107b61f3c0bb4207834a06540fed0ff0a3107ce2b48561068a1e4c440886902fa52d42a08af283130624ad189f90a1643fc0cb8a8283b302ccaaf41898332065407780d903b20aac314853300e60e3c9a483050e92062407295cf0542072c1ef838483b3036413d41b989624a720d5c35b07b21fe43fd90eb0355067e1c087f9033e15843cf87fb0f2643ac3fa90f0812f3bd404b41ab86b606e4a0d41a386d243ac8718df90e8259b409a86c5187a0a7a0c4c1892b46304a0c4c19905a50606a9e812482f314c4984415995124c7a095c0b301622d0208cc3c7144a0f12085c65d0ba2212c267842d078d03c623993490611036607380ef01b200b408c81951d4643fc0f283490a321a3c29680f112d21d243d483f50a2e21942fc84951fe2042c33540d981ce065475180d90af904660ca80dd01de00b41ed822b07da00bc1f0820b180e50d41d987a3197a25a41cf40dd805a065406e811901ba0654115869c81e30c2416a852c81bb072c0ca80e7005a03bc06e80f1032a036434740f182561d24078858f180e) (q (ReplayFast.packedGroup 6 0xa2c0428445290a0d7c69183d3067205321e9c57123a90ce619c92ec87a30f44042885f1f550f460ad825d1f4233cc7d3433989ca0ce21e1c939078613947cf86f910263eb21e1cfa70dde0f0c7d743cf8df63e7a1e1c3c31eaa0f162758fa309ca4a521e1c16b1c1e0b947d183c31fa50b9617282b687870b941f18fa287634a2c7d643ad8bb61bd41d642e585ca0ec21d3c31909ca204a172c2e51f4210541d343af82f217d21d3c3af09d63d541d3807104061e6a1d9c1671e090ebe1728fa100aa3e7c1d884151f4e1bec1d743b1810a11b47d58eeb1d690ebe2ed83ad86320eae94182f2875319cc1d442e585ca0e9e7d789350c010b961e68071074a108417286eb0e023eb417ec4c524ce456c17c42e5879a01c41d284210bc20bf4015805506be348c1d381e50c122b740148fad0efa19cc8de826505ca0ca425f8fab0b261afc30c86210ace0d3c0a792b524850b9627284eb0dca0b947aa43a7879a01c41d2842125163eb42629267101646f41d542fd879a01c41d284210056015417e88051016203c90491bd0f023f7401494b91f5e07942f083a723c23eb426283ab85f21be47cf43a78e0601ca17ec3cd00e20e9421092671f5a0bf437587010c023eba17ec3cd00e20e9421092671f5a0bf40f283a6875303bc35f43a78b8a183c9458faf09d23f7440b91bd065212fc077944a85fb499c7d683cd00e20e9420f802b00aa00a43bc92091fba3ebc2538fb1086a0bf418185b9097e200c7d4439f9d723eaa0c7c26903123e9c0c78fa08107020c4db84670ff20e7c0cb8a4a873f43ac1ae947c873b068c3fc42c985120b2213acbad09d609d21c8c19900590dc61b895a3150d0dc60cc855283030dc40c0437b8a8e03220d6c3b50e2606b405684d9085a02245104177805a15cc4c48177140a4fc4448837b13fa14bc29c81de82ef05dc016837b13fa0e442b883990ae626243a395e5139e27a20bbc02d0ae20e645018393140600b42b883990a760e440bb82bb0737127c8fa4177815200b42b88399140605dc1c9c50f13f905de501802d0ae626241b4857107324f544488793072214e415d963f022e04bc4ec833d02ed0e464fd855f005a10a42b989890ae20e6423e93f11122225443787ee86f700b42b9898906f600b42b9898907363204a8083930ae20e64af289e90afe16042ad84af0fde0e44235851f03aa4654847439b805a15ccade8988872700b42b982aa87230da423784f121cd0e2e5189141151902ce0598a84870b262454282d5151d05ce0ba817311610dd61a8885726690db6170825513510dae01f8118847714c463593890be903f605980d508fe03f43c6878f21d61e4c11d436586ca0a2c13d907486cb41ac0ad908a86c3158c1d543599f9609ec7e1424b869a092a0b2c57102ca4f121abd00104f6402a1a3c2a11ff90d0684f827b21050ce62758e4d22023e8a194c3e50a410c661f28526860b0f941d8430387ca0eb217ec3e5075d0be61f2852885e70f941e9418987fe0622170c5fb03110b661fe818885af123c0c442d389060622166c51b03110b0e24d818885830ea40c442bd880a062215dc51503110ade1f9818885430fc40c4428b87de0622142c3eb031109ee1f4818884d70f9c0c44269880e062212ec403031109562fb8188818f1a94063403184ba00c20afc35d02bd094e20386ae848315ac150423f86321a5211ec5c70d09087613d95ea842716440774153852e054a0efc56110d107262b0821c835f0774332418f8b8e2b620b2c5630ae230f4258967d0bda136c8d9800d0215056e1fb8188822b49f42588114829f45ec5a58732829b007c14f94290ab1048e2588bab24fa053405641118da22bda080c51d0a2e1464176828506c61b246d8874081ff13ac2748f6e814f178429a40819eca13b4809407b8aca0924559846480633e242769094804f17c42ea804b0a7e531c0d780072342102401380a701c601bc040802d24720b040188fc101fe0f2c03d861b04ca465421985470db6029435182290246072203dc07b0a9503fe91c919501fe09942168c9b0042085424381be81ff151c36d9201045210bc63d40a78062196a03dc4b1232900c607f8ce7000e012c013808101fe04040188241018900c6013802d058217540259239000e531c8d084090b1606bc04080ff02020f2c01881cb0be2077c037815b0422029c30d919504ca01ec12985ba80f70844053861b0a824e64025801b060617540169239079601ec0b38c3d07f21b147fa8111029e27644f286931309053e3fe82ed140504464f489f505ee275a03dc4dd02de1c9431681350222053c11e89fb1406281403d89e882b7009c01682c10baa012c91c8007298e020407f8101079601bc01084b5286e152a080c5f100de11742248459123200b4080802081ff001c2ea804b0a7e531c0d791a1010203fc2f881df02ca063c91c82c1047e05bc0ad935504260936216865482b717c40ef816f04da01bc19084d102b508fe00385d5009614fca6381af2342020407f826d031e01bc8e284f50e96056e0ad8510847b0d6c39589f711b627d20c7c0270059059600385d50096531c2f881df00624684013853f035e02040e580ff04da09a499386e702de09b4037802d02ca4714288874a82cb065c03780bf02b6006c27a816482b7531c91c82c1257e) (ReplayFast.packedGroup 6 0x3ac0b8854d0ada063c1c087c502610d2e073801f032a03bc159815101820d1c94a826101010d1e362833b86ba436c9fc4259a266096207fce691fde03d4762408181fe020218ac5650e5d0c2601680d9018a043c7364083887a087c04140298612171c304831503ee07e401443399ffe09ec80443158b8e182418a81f90663468407c432fa02a09ec80340f981f20adc0c4906c862b18247e6430b861638bc15b90668617062413d8e348107020c59743098c120b4a135d00504d6403a180cad910ea165c176c2ed002a46ca17fc4ff0e06082a08ac1a702290b2612a82c885fb1d1c5d342ed8b320efc21942e585ca41dc15e8e3285cb056c0c48e42853b3da412e8f66844b14c40ab852f234214020d2c3150182066a021c29708e6069411283090c663fcc172902b0d1a0a9414e83710012480c2488473067602a4021836726c10b962398225061218cc19d86810e3a221c3e682e50152502402142e588e608941848633016239c2112c1a5052e11cc039834b0e9215b428b8225248e165417682e528190bb628b84732c660bb41fa422588e6491c02141a588e614b41cb86351ce247ac021c02f052e11cc0548073034a1d2417e82ff061200243198043044a50cc3e5902b10c61a34333837108f2539c16142ed85da1a220d2c595005e06940e5829702010bfe0178473067602a40398749061218cc7f982a50e3a496443f830b280d0696239829707b61b0c0d242fd80e61d24184833f204a14b2168c20b0b1201be03782b705a1095e08b825685f355c4a6e42e58396039216ec67329350b4671c8269212d099e134866884a70adc80a42438e4a32ba118c35705b20d1a101cf7109d640520f6c5cd0c9208c43bb41a5834a00220c7c50d055e0c520c5ce2501ee407a0b4c4cf1e4105169c581d8816b02d427684e91f0d05066fe82691d1d041674482a11d1d03e6719827b1c7103a672282d91c65033e0678eed05163b9a067c25d05423b92050c0a11dbe0b6477340a184f60a84770406f9c8a0a8471c406980aa3a2c13d8e8480ab0a8416c8e8080a73a0c16c8e8e8083132437c91b68057158c25893c5019e152a014ce1b03123ffa004c0691c1e0024375802504d20af415b81891f4e02147d18fa10bc6497a012c0251f3e01a470780551f4617c40298f5500121bac37c86f31f5a3acc7d74025801224e40348e0f067201040128fa70bc200241e186eb00d2383c1af8d2308163e840158add00523eb43be85c50ce646f41328329097e164c1d486bf0ace0d3c4099597242a188c95a404183ca01a47078339004a3e9c00483c300d2383c2058fa100823eb493384c5101646f41944041804a4a2c7d34025879e00260348e0f0082080c00482cb22ee0ce2004c0691c1e3e7c0208fa703da09a40048f5500a60094014877d237a0f1418c402580d2383c7cf80411f4e09a40048f5500a6000c012802b1cbe3e8403684eb1f461024042806f04a612fc906865f1f5101be029826903da20bc41b92d10f021fac0a0947b06020bfc07b87a680db16bc18c40419f3e01a470780091eaa014c0368faf1c9a18041688fa301420c64205840f105e20dc7d0808525a21e040158adb028a52e4782810501f203dc0378e5f1d6a01043c840a180d2383c0368faf0c0246847d1406d80d2383c03681e501420adc0c48fa31f422b0c95740a180d2383c03681e50142102c7d082fd0761028603483391c1d01b60348e0f01423c14074806d031d03a60348e0f00123d5402982e51f46102c7d0802b05fa00a47d6877d237a0e9a050c06900125762036c0691c1e0d7c69182bd056e06240428fa31f4201462278445242a4842004c0691c1e0ce40348e0f02d23e840c480e91f4e103c042806d0056002472f80f900a20e7ca5c405186be0f440f280691c1e014475a80e91f4e178ca688d2300da51c41338af1066205a47d08189081e02140048e5f01f210e40c5806d005a02848dc917e814300b44c6819921e227ea004c3d103ca01a470781691f4206240748fa7081e021401583d307660be441891790f2a499c1828fad0b723ea41d585e300da01a4707802b03120d7c69194b9000a014475a80a100125344a388f0505ba099c11c802d065e0a5c0cc873104860d4a1e9c0691c1e05a47d081890efa46f41d982f887a301a470781691f4201b40c480e91f4e103c04283d11cbe51242728319106e1e04a3d83ab81ee0eaa1e8c18901f251ec1cfc77d237a0c64272944882d303a47d380691c1e05a40348e0f01d23e9c205833985ca3e8a0b4c2b7267e3e8a074c0691c1e09a42f98169084201a42f9820301d245da0b4c0691c1e09a42f981691f46102403682031dee01aa0b4c06905ca383a034c339073e10347d1806907a23d52034c339073e10347d184191f4e176c0348169010a4aac40b91bd079e0c621e8c169010a11b475a8fab04de46fa1d9c4c707650eae9968eb4873f0ce40b48fa1075610747d1808503f20e7c2368eb487570ce42098fa702da3c143418f9e86070be48ad830280d305a4272809925de3e8c0348faa82d30ce420d8411082e3e9c7d18fa11f3e1a0c78283d10672106c7d38f9f0df6105c7d084111f46176c3418f0502d23d5418c805b07550f4627581691ea90ce61e88fa306720a2cad6433987a23e8c1508fa704f63e844a9823d0ad2))) (q (ReplayFast.packedGroup 6 0xb0c144809681471084104407385a2004a016c8ef002500ae00985710055004e009802c809b1854014860c80871bcc300403d807617143854013814600f406c807300260cf406390ff008611cc31380b12c3601349fa40c78d5a028a039c0c7014601cc3a4803d052e065487f8100818f028c06c819521fe03c2051c0a3034a028c1288113019900f60518073007a127406384970e921264072801303f9031e01e80a3093a03649a48508814703bc1bc80c68137028c04d9186818312e42fa405586a248d48bd88570ce62bda020d12906f500be01784a9008216240174041808200bc06084a8808300bc02a8c6f02ae12a407380eb02da468428280ad01d2010437a82a1209a038c79f4041a0b601047a740e9a13a0a8485d40e782ae468416880f901c301e4aa9404781d209a40c4907a805f00bc0238571044a162a017cc6f02ae4684282802f015a082a06fc2bd0516056c716402f82ae4684282805518de00bc0f28047278e03ac0b680ad05a6492c06f80e120863ce4071c4c9236d038613d82a120de3e3c7a0934f072a021206fd08b05424292057d045047a40e2023c02d2342055c282801300aa31bc05682c3249643fc28b402f815e037c06c804725b600ba023c0d9002600b489283fb01de03fc97b80470011037e07380af82ae468428286dd00aa151c637819900c228d40488079007218543a78375050208c2056c6150052451a02ac157015e01d405685710b12015461e93c50dba4e248d9800d2682035e14c810b01ab03546e082691909035615e825d190d01560ab956f015e047c39480ad0b121b749a08055271246cc14c800d0431015605780ad023e1b749a086db0e521c942c48199032e31bc0ab85f5041615040b680d701c253ec35f85d300aa24445778039019e02440e580df059a0dc406a89df13fa1f544e640558416015499a81f5049101560718055219604ac1648096823f02bc056819918de1d3a071c0c5059a432c02ac05500a60a2c74540d7807e0862056c0130336047c07780e309620ae40168013015e01d4637815701b212a40f582c3117e0c2439281cd2866021402381d1015a0e8c30b95d30396035c76540e3823e02bc637865326a6512c39284a926821954071411f815e0e3c073c013033502be07381570ae202bc08f8c6f02ae05bc93c814f234208220a7c14f02a2194428241518b8a178c306414f8ae246842e285050a021b6c2c98531029d047e63781570476468428293c70db6047c0a88ae10ca2053a0a8c11f02ae15c48d085010a82141436e86db278e08ec63781510192053c2e891672cbe08c20a8c1570ae208ec252858a823f055c8d093c718de194c0ab91a10a0a1b6c11287ff0ae2162c63784a5023e03248be411f82ae15c428085450a82141436d816d047e4f1c8c081690b9655acb2f832e81d705b451a82c481c3526451a9296818315c40ab80afa3424f12055c34526e2221c432882110fe460c87186310abe10a49f8847d15aa1cf42ee92e7070e1ecc3f9866108e202bc14284ef00b203843c582f2812f025c1c889fa812f03ac4c68337012e27740558a190426285c34989ed01820bec4d081cb2726272a060c0eb131a025c4ee80ab1432084c50b869313da0cdc1ad8379116e00b41be885128da138436283990ff243ac87181a31426156c46a92d7023e02544908915139502ae075898d116e02ac0d588388157025c4ee80eb131a02ac4f681c9136e0cdcaaa856105de598c4d087a3046502ae19b80eb131a0d6c04b80ab13b9025e1c889fb012e03044b88a12818300b404b80eb131a0e4406089fa812f0e440758097143227ec50b802d0e8e26340a88aa70706284c362958c82a327ec199939313960bd417489a1039627b204bc39113f603ac4c68097118a26da04bc9fb01d626341b4833f042e025caa541319f1a13b484f410fa0da0b6484b8615005241348a386f30681013e2328a5908c608a4216804f0be9019e4df806707320e444d98337021e26e407589810d2625c44d889af02624e4c4d64131839624844cc86c50409043e4df806707320e444d9810f056226bcad78e06821f019c1cc802d1382065c0c2898081830e74703406780ce0e444d94067937e019c4e08c0901d626041ad850f033d019e03389af137e03044d8862b0a1e26e2075c197005903064df8b1527f9019eb3989be803300640ad82d9202d00667ff825d2001004e0ca80130bfa00b2009c19500ce096c016801301ce398c2b580c1003203bc063c2b321bd030663383510e7618f442b83a12be1006600c845680cf00b40ca85fd06e6054414880e70ea6019c9788193003e14bc29d80c10cb6031c173848106464a5407581d304fe0202075c0eb0e76189464940eb805a032442b84a7091209f40a340c7832a00b4060865b06e6054403381930a5e039c978801f0bfa0a443a986d70dfe031c39d835104fa4a5480784eb1ed9031e01680c910ae09f408780c51ce503061b9815100ce064c07392f1005a065407785fd05221d4c15980c1068e039c00f848103aa072c94a81d7010214ec2978281234a031c6444067832a00b407785fd056605441b980670aea03ac86f80c081d7528c1478c6f0db21a5caa28ed72231019e016819501de17f41b981510522039c3a982b30696467425e819106861c4c077802d00ce) (q (ReplayFast.packedGroup 6 0x4cc8de835101ee3b64793816b01a63dd207bc4e50a461bac37986f90ca642d485983650202485206ec08f086a0b5c06b8201018a258a06bc08f010e035c21a810d05ae037442d80a481bb023c21a810d05ae035c043906f04f6216c84240d7811e0b5c21a810d20e6468405280d584f64212052c2a105b2419a03cd15b0631019e02185e30099010e0529645014a01e4989802b0082061402185e1115e565c05692a702c6087406a4043a53201040c284ff02f21d3c25b85310a0a05540b5813525ba053c0528079262600ac06e92cf2bce035c30189c9063a189475d804300ce498c4c3899513120bc40af4043827e010c70c900901ee3b22021c4891c36010c80f40dd843a1ca44d282db026e092c010829b01761bc206bd1e3099a4d3c135830a81ab023c0aa841f030a13dc2c982c526aa066c8eb40a580f206140b385050bc2058a03cc041030a00bc0ab87ff047e094428285310a82150c2a2807902da107c2e381af0b421d3c10e872903a224a410a92b480f31ffc0ab96452232183a015c4b102e2061403c80a502da059c096927d04fa17b401580750612035406b921505320bb40fe402b814a059c13e818524fa17b40968127025e05b403c819f02e201041eb832102ea037414c8cfd0776077401592150e9e10c404f87190392099432a91db06a219b4168821b021238fc92580852196091474a40dd82ea17b40b89325032e0cac3898c9d050d029603c84b1032a089405283bd01ba4c940cc827d0bc2055cacb40dd896208940528315081a037427e816e81bb065425882250ba2029418a83d503ba0ef40cf818503561d2c0ba84cf08620a1c3a740a5896208940ca8079030a01d4184828304660c5406a800f001a07bc26740798962061403c9641032a089403a83090782048c18a85ed1a66035a03cc19f096205c40c2816d02ce04bc093927d00f258641da81ad06560a6203cc167234209f2020c18505f602940c1804109625864b42819500ea0c2468b816d01a901060c280a501ce044c0ec82fb02a206ec38986470c76190403c80dd030e019c93181350b42195c4e491190082058c25b83d7033624a478f831a830f43fc0ec40dd80f2076417d88d1059101e60dc807902d603742829489013503760dc818300f2076417d81512712061c87f95a3140501e60dc81bb0e260294105829901aa4f9406e8078837306ec38980a503725924105829905ce03241eb83b9290e03720dcc0a503761c4c0c2816d02d6023415f80c9096e0a4c0dc42bf87aa1da211bcc77221a31a20ddc0a502a20614073811305f61d3a0dcc19b05f606143a580210a020f5c191830927ca0a620cdc0e702ea44aa0c1c185014a039c08982fb02a24ada052c2fb030a029417e8237033d02960ec80a521fe025a052c62703b202942f981090852157c07ec1850e36218433040a582a20cbc08481d905f60294925807101f9042623e8489012d03f660e80fd140502960c282fb014a0bf419781d902a20a6410585cd07960f3403c813509fa061c60e81831405029619982fb029e05440c281710962067ca30831507aa0f5c0ee8237032e06540cd8167024e0c8493e8175242a06e430d8109014a1cb432682650a8e06ec1bb8027181606da11bc72526fe193c0dc812f069a0c942508237057d0cce19981710962067c9c183150e4a0c8c06a81b886670cbc0a882d305f6061417e92890532492c36a8c24865f0cbca8d81d8865f025c3139414837306140dc4323830a4e2466b4315847e05ac1054309830a013405686ce85fb2bac66e80eb022507660a8814f2b460bec0c281d90e9e0c541c241d982a2053cad1898909120bec5468627030a1c4c07581130e4a1cb4922866110c2218c8718793103e1d0c39e81d900ee1b14542812319490bee0a781510c4e06140e682fb05fa0c24547835d2c350c560738112861343fc17d42fd85f6189c1a2856121e90bee0c281cd029e054431382fb296a21fc44590e30eea56149f8898885f7568c50242f589620892173c20b05321c4c0c282e707720f5c064948707110bbe77682691c090b9e32b964885a3025c48e8066859301340568658837305c40dc42b3818a027487042b186720a2c0ad8ffc8137026c12e82a12111026e848828b2145004e04d801281830304009405580aa004a027c04f00250a9e18a80128447088c0094291a2fa004a147c2fd00250a0e1b5801284fb4f1c0094251875e004a11fc5f5002508ee1cd801284670d840094225a226004a0b2c1650025068e0d1801280f701ec0094219a2fe004a107cfbf0025082645a8012840b1eac009417982f2004a08cc119002507f61bf80128387070c00941eba7ba004a0f0c1e10025075631780128293052400941d38506004a0e6c20f002507265e58012835730f400941a58cf2004a0cfc7570025066e484801283331dfc0094197945e004a0cad67d0025064eb438012832348e4009418fa4b6004a0c4d187002506162b8801282e3158c00941698ae6004a0a8c1990025053e0cb80128257127c009411f8e8e004a089c58b0025042e2c480128203161c00940ff8b0a004a078c581002503be2bf801281d7159c00940e78aca004a072cc1d059a305a06cc0130bd6159429282a704c903362cb881480ef0d9c1b18a5b00ee29e2063c6311509017602e8eb08163) (ReplayFast.packedGroup 6 0x14c18680850cbe3d72029cefb052a3c0a005c4e500163d2c78686f9054a030c5df897b0559002e0058f5b1fc2016c08386f900d9002e151800b1f3200de37c84c917b1002e02d8107001500d60b580190006001406080251162024c11f854504fa08f428283a502da139401a80af1e523ddc564881b020e016c7dc82cb00174b340ce8033001500d60b58019000600140608025116208fc25b85450a86141413e816d006a3c94564881b2b920b8c7da965d042248dc16290490dea13241548bd8806b05ac00c8003000a009420b8041018222c411f84b70a8a150c2a085310a0a09f40b684e50bb6206c165965d006a181c01b90511ef63cb4955805b186d00de1d6805b1eea197c7bc4035ab92084417185ef030a13941db81af258a06fc2608f611fee016c1d6402582d60064017881a800b00fc031840d0121000e00c8005000600bc8bb4003800a00640b5816d09ca104c04684110082000c01a80251e563ca432f8f26806b000c00284110082104c81d903d0cbe40fa001c4e502da05ac0028413082201040018035003205cc01b8f81020e0f5403181b705960574458809300a63b8464580570f3a01b437c907903e23f0c0ce80330eb9014e209824f200100de27286fb063220bc968806309ca06dc165803719163e0c8d28f62806f00dc7638eb9200900de12784c11dc500d67998f350cbe3cda001c005082201040b9808d08260f54031816d05ea00640b5814f09ca009401a86fb0b660c644189179238200dc0298003060a4af436a81f10109000e27286fb0002000c32f8eff00da0b2c0db405389ca0c6441891790b663d0c7878f011d6e06dc0f88e5b05963d4402e84c51d520c1402b800300d900de2d981e92caa00dc9038435042e18d40628f431d6e396a01ac4e502d60064209808d08220104012817302da05446768f411e9210dc2dc80531e9600d47869655006e202c40791bd0ed60c6437586f31e363d3c7a681010ce6485402c86530d7e1ca415a892304fd016614b9313036222c410f809f1cb100d60b684e502d60064209808d082201040128f411e92014c7a5817300c6174c01a40538b6e1be403c403587aa1e1a012c4c7044200d4194883122f21e5418285ad0b8216e47cb809d1fbd001600c816b02da05442728053011a009420e810b00ce020c02c84c7044200d4194883122f21e5418285ad0b8200147c48fcb013b02743094005806a131c194883122f20c142e085ad0b1a20bc904879504420bcc002805b04723d6c04ec297038d01667a784e50df60c6441792091e7e176c179805900b63bf4750826104fd020e0298025083a042c83d806700a6009420e810b09ca1bec18c882f241241b40b584e50bb60bcc02d8f8480cf014c012841d021605b4272905b1e5e0884820402582d6014c046823f0a8214c4282801902da05440c2841b0082044c22f870300861684945838d0e9e088c14080c5004a4b84033835502a63fac0418e6880cf03140ac8e7280a705ac28280190d8200540858045808a09740524045808a0a2c0ad9068808b0354837401580a609ec16c9096801f003c00a8090803305ac0b6808f00320274085804500cd02de05b827b05b23cea05bcf3505423cc2033c0670dd607e403dc05304f63cfc2d8909680cf0b24029827b1e7e425c08785b0808b023c8d04019811e021c045816b00324e248d981ab01990066043808b011e02dc033801908a60614a4f8277290a042c22280e702d605b40a7815104fa08f432e8733008a26ec03d817f01d9011638882c5008a03a411b81a0816f023c045816b016e09f406ec23d102a035e89e809a816f023c03a8087293e022c0b5816d23660594066409d80820064047816b030a32bc191850080e30a8481c406782d612e419180c080a741b4150907a8033006404784a4803305b4047808b02320bd4017816b02a2010404e805301ae04a405b806701ca00641668bf905e2037481d401981ca01c4625855b020607ec00c41038266040c8669586826702a499c90ca816f0bd407280b720760b2406e40b7816e0baa094c08f0586014a05bc2f712a9014e04e816d011e022c08c8097016205b417a808f005e0544029903b1e6602dc50e812113ca019c0fa8018816f0b344f782f113f902760c281cd02da023c045811905ea053c058809d012e02dc87f8a9c816f023c045816d02320bd4058809d012e01040b5814f02a2568c5428c172b9e49d49a48b79176e2cbc13988270b5606a437f956e813b02dc029809d207503de0c281710962067c0a8816d19ae00ac6d68400816f023c0208435051218c4086805320e102760c281cd02a2035c0478435021a00bc043808b008228144fb82e913ce4c4c0589071140a0ba44f38435025206cc1a682db03ea091a029c0d7011e10d4086802f03ca139410389ef013a08040fd80dd010a014c10b8279198227f43df82f1237a148a029c435018a26e405b8052813b035c0478207086a0434020809d018a26e40e080b72432014a04ec08f005e27bc02080f704920274a6d40f783fe06cc4ef80dd05d20e444fe40dd85b2413a04ec09d00820acc12389df06920d444fe889b143d035e0478435021a022c0f2804105ae035c10081ff095602140ce8fff0582081c06e82171266092466093a729b61d1404e809f05661eec3df8093048e)))) (q (q (ReplayFast.packedGroup 6 0x4d4405d81e3092601aa013c151053e003c0f2800b00222d7c011800500a6171c01683b90bfe029c00d801701b201fc136826f063a07740409615029612f4042401b82a2079419695230051005e0f2802314460be400280530b8e0774053831d2662010407880af097a006c00b81e30ec5008e0a8827f0502098c51140118016001400780530b8e079431c400f8016054400281e502560044007829f005e05543b1400f801604ac00784e5007500460f2812b001e069c282812b0075003e0f2812b0c95002e002800b001e082c22980a2801f05ac0a88001053e002c01c800503ca053cb158061012204ac20e8099076e117400782750bde572418e826526624694012400f80c20544000829f000a07940f4802500620a048d285ef0985002e0028027004a002c002812b083a0edc013815100020a7c0f2827f0502098403e80990bde003c0f48034801f0544000829f02d600c2005c005004e05b40008151086a079400782e100c202440088023007e01a40058045016e0d6423c82a3033a00cc13f8281029e469413082171446028404a80b90f061e2406987c103620c3c2d68f8104ca075c02f400f83ca0014013800f02a2000414f816b029e43cc03c810b05c200c4000816d00c217bc97f86df0dd601ea03cc045013e033c04c803f01ea34bc11a4027841604ac03940058be2468401383b7000a04ac0738265085a033423240278be2468400281e5004e04ac14c80012949009e2f1840b0312063c2168b5f2591001603c8027000a054406281e50502020a03cc1512342102c2f180050256039c03c8265218e0336020929480f304ac30285c50b86102c0c981e529660a043a78af925c2053c19a4005a34204ac073800500f2178c62c90c716be0994111812b1b12064a03cc0c5000a01e48d0400583ca00148d0840b01ce04ac05e80bb076e112c94a81852c920f5c0ee877a80fb039c1328c5900f9009e0f291a1004e04ac07385e308161724132842d218e08b410c4027a34204ac013840d01a9009e8d0812b004e0a62060c26514460712041c0830012079c0f48e1c81070024a128e1480a7107c029407982560a62012c025011e01e2012c033004a0004145825d2422402a03cc03308f2009404180c1001a023403c91b50461020e002803f006611e401280cd010605cc6ac802105860db2066c17102023f640d44083804a00cc0b5815100020a7c040816d040603c406e865f019a13ac7b68f6b0bce173430c8265035e020c2248776819b05b4806900f0b9a18642f383c9035e150422481ec81830304012809100c608c2060c025006611e40664033806600940b680d7018210440a8816b00020a7c065816b02da00cc01280d7018210440a88001053e241406f868301bb402c2758f6881af00cc0a88417081a05ac0008147053d00ce012815100020a7c019927301ae402c275816b1ed1035e00092730542042c80a403382a2000414f8025202e0a84804910102d6407c276829c804b054406e803309ca49a40b58081004a2e64101403389ca49a420d803302d6051a019c16b0832035c20d808f09ca49a404080330c0a122a019c0df028e02042f080a70c1e1bac08484c7086a039c0c982050a761184116800900660c0a06fcffd09d63d8a06ec001053d035e0b68f1502a2056c209816d00020a7c0b5890481ab0a64066c41d018b000494a40c19ffe405c7f786831e310066060812d030a0062061c41b0bc2009430840c1830a0bd41e080198032048a05fc479119a271a01dc10b008e59d407c401f841e064c00f85e32cea4cfc01d40af9a2e0f2a052c14118fa0bbc27680f31c19027e082828b04ba3a2a04ec0e708c9024e04185be810b03c495f407980020a62015c151005500860a8805905a605ac000829f016a00842f385e10135008614f80b502da01e4041802080f300fc06e402180f20a7c05a86e902da00840a7803f077e2b9415c82652c56021403089ba810b02fc1fd81bf0396196a010c079053e02d401f93e508ba173404186e904ca021415c861d24d601840104085829e03b40e59124810712cc339820880f300fc0868c9f02860f1c147859701ee047406b407184e2426a036c1850229019e93a837080bb0614089403b830a0444216822900760992028c4f900a217b49d9805d2366003408c405d86023d7a02dc05b057a0adc847405b9c720a2c721404d849a1192012c59700760132005c02500150166000927280af014c0b5801f0326015c2f0923104020ac202bc15100ae0804928405781ce044c0c2802981020a7a00fc0530006014c00f8029040218540b5870305a602d2014c053003e00a430a816b0e060202014c029173205ac040405381be0c2a01bc151053d00d60b58274804b009413d903c804b0f341428070803306143a584f70335002e82282d92071000600c800302d6001413e8025082e030445880410016000401a823f096e15142a1823d0a0a05b440d95c905c60b2cb2e8211246e0b1401b8fcb1e123f3c37d80e2806f014c79d9093054600da029c6fb061a07a479e82a5159d002e90e935501760a9a000c03502d600640018005047e12dc2a285430a0a09f411e80c1007e05b40a884e51592018440d95c905c60b7c04892ff00420b2cb2e82110082024c91b82c500161bec2ed8319105e4824179800100b6) (q (ReplayFast.packedGroup 6 0x280c3638009012e004e39e8013112d0056ad18151003a280c00480970aae053c00a8029073210a44924029ab4605440a78989003a002404b8557097e00b4014831a805b00340a895a30012025c00e814f131225f450280eb022611e42ab8a030522189c05f8429123a498c07e89b3026a17e402a81cf133900a600681512b46002404b842927e200e44488895000f1fbc8b984ad00ca001a00ec1512b4600744fe8009012e053c4c4801512fa2814109961f13b100760a895a30012025c0a7898912fa28140e181e103d60c4c1888399107a00749bc87a280470034073812b076a32bc0d681270449000e00682050005006e00680e703860a3c353801b023e073418b863b0e22111c01185e1035d0026ad1815100120e6401a8a03072600f401a8151007600a43a783b5005a09040478005133900f600492948077054401a800907320aec5014029801a05440144035801a054401a8029840a00a201ac14f02a2047c502898900120e640a888ab24c643a49f8813d1122220406d842a801300240a8814f131208ac4e38035000a072c4ce4039826a05841554035801a12dc36d8226801300340a889e906c622ac00480390292053c50289890e86498c01a90e8807300240a889e906c622ac0a789890052047c3a1926321d2281401ac8910276036c0c688b28053053c4c488d1000500260a7815113d20d8c3a188970f6e22443c98989037a32046fc829f026a00243a7803513fa0c6c2ad834f021601040e480290d4202a40029661133a141c4d94035821600aa004c0090005004e3fb80128067054403b403181ce0132014c0e7009d009e0958866804b05440214023823e5632005c1510015007e07588f08037047c97a4017869a0c9a00ac36906ba2622008cfc1041500360a895a30019003e19b833a801b05a4006800f030a0a7c29d852f0a7205dc54684890d8e1cf41c582bb0a1e224444a8897011e0dc48b981df00262a3c542812b04760ed40088c3a8027157c214800709ce1fc2008c6470349003e00795a302ed003e0068185053e05a429e95a30912003c54783852262291c00888912c864b9c52d818114d249d41b8825b000a072c5184011801a568c0b48489001e2a3c8988a470ac20d141c2852f0a721e4c44081df02fa05eca5a8ca50152045c31393e90f864ce4095934e801f047c244800f0f461ea4871886503b5003e109811f2b4600340b4852f0a7232945dd86a7148e095c26e400da86a1fe487f87e902ed002e04b814f21fe2a12003c4291289000e00680070006016400a4003801a138c0058007001a000c01b800f03f2030a007c007068213a4098400b800e0034005800f008a018c0018037220247e427690c4801f00342718007001a000c01b8a610162039c02b88730225001e006800b000e05b40108001006e49cc275800f0262024c11e400fa11e097484b4007801a001c0f2806125fd001e0068a35001a00042529273088a521407f814d01de05b401f800b12ae01d42758dbd1fa23cfc003839501d10036006805b05ca003c00890a9057a3912008c26904ba390a006c00d002201bc009804700ea0142009cc9704d2375a008c00d00160044276956f006d004672582692179003600683cd01f2002c275803704fa0382006c00b0022003407c804900963cfc7e8801702a20a7c09880ad0026069a00bc00b0592141436080138e0207941ca909c801b004400691ac80230cc4aa985c70322050c22891d104fa053409881a703ee4052007d15f2cea00340cf955280173e7432d82631ee100260c28204800f48042e8854b099e232a002c0050012002c0958007083a014c0b9844c800f002c0958009000a07940259301243a003c1068011041602240b9863703ca4874980834d0026001c12f8024802705440f2827f0049004600485d503ca487400580110256179403e4011801604ac00281e50012175497d8011004a082c025865b0bca0302008c00903ca487411785d525f6003c98080e7001604ac0038151000a0604009960700c25854008820a802700240f285d525f6002c0958005002600941054013863e002400381e5260248740c0804b0baa039c005812b02a2001420c8ab50023004414f8b270101004602e80a70a09003e005800903ca4874980812b029e001c8ef80ed024a0dbc073800b0256053c00481e5011258ac8dc846518f20092005c009000a002c0078a3500a5003e0058009000a0794980934f243a253c00781e5260248741a6934f025e012c0a8874f01f600840b78325156a082a007d34f03ca4c0407381131afa1854008809a8017002400281e500164c049a7921d021628d40078072802307949c78a3500e5003e30a806d0ecd002e0048005146a042c07c400983ca002c00480610bca467c00786150c2248c401e810b003d003e004800b114a053c0f28061233e17940b68151025602340078011050231644dd8caf059d00460128008801f004c87940098016054400280e7001e004400b805d053e006c5af802703ca1e6c01180090196079c70c84eb1c15009e0058011000a003c00b801b16be0544073805d053e079401189d4802f0014005800f002e006e02985c703ca4b3a00bc00b03ca001400780530b8e029c00883b9005a17fc5af802300360c7400b8c8f01b209bc13680292c6e1d8cb2e80268053) (ReplayFast.packedGroup 5 0xc00b850f029e0dc40b8800b00461b1c0014023805e000c0a880090a1e0dc43a79053203e1be485986b12531006e011816d0069005e0178003006e009400b814f0056006c377800902a2096453c8005124204e4652401b806e00041e6873d215e225432d9173215e11dc1318026802f00c401283d7029e000c017815100121b241b1802b03b20dc43a088910f2600cc002838b194a006c9898a4704e6005c424402580060544004802d004a053c0ab90a7005229e2012c00306c61b243a088910f26053c012403386c600ca012c02f000605440048199214e414c01282f1194900c6001803d006200e201ec0030012053c01dc2cd06e100e615d8036806b04ac00683b52c7e090c26f4033860e000a011c00d02560ed401188f904820322018c02b005f1bac001c14f000500b605a8505053d00a62f98258800f02cc00340278316001a006c00d040900860068122803f0abc003401d92d2001a00dcdc3000d0066a1f8006802b003428140118912001a005c00d0225000ead18002800b001c52d80ed087e196c924810b1df1000e0a8800721fe001c0028a8d0426047c00181d503d6007c0058ca50c4e0512001c00d039a11e41098a69023e00440a4801b00060dc4652816b02ce04843d48e0910ca099a008ca47123a002a002c009151a2a3c00382d5150a4d245238015053e006400280a9017a02ec6a687a321c64b9cb218a5b0236078a002c00705aa2a149a48a47002205b40028a6924ea0dc4013802112b500160b6834d051a001451886911092021c045894c8023001c244829f05aa2a149a48a47003a009c0e9837124ea29a41a68029022e0a34002807d1462180c21d8849002100a6a9d94c10d021e8c0199406803b001c138801d26ea21549d99675014900761059089191e177c0184019853e042c095800304e206d40b58e3900e601c49c7865b04e6094a00ac00705aa2a149a48a4700020054085812b000601d40178167003229e41b8955d24ea22445348793110239846a694b51faa001405486270d020b1c5184015801a001c16a8a850912039c0898041002a3534054809d14b2109c17f83cd08e220940f9896b06e10056003804105aa2a143d187ad21c6222c973873d2aba3f5452d86c514f21a04490802f29ce019c5344009a1fe001e00a81512b460024502811f000d002600480ab012d001e0a895a3000e00a41cc4007801a0544ad18009012e053c4c4855f08524fc49318891112a04d4003401582a2568c0048097003a280c00a89fd005a157c0a7898912fa068c50287a3103a210441e89d9003e59ac313811705ea0e944a8402d8732568c0a8801d0053))) (q (ReplayFast.packedGroup 3 0xa7a003c003001201d400086c5004200ea002c0010d8a004400b4001805e00240a8800f000211e40028007150a157c1c5891d003e1cf45238a5b112209cc3c9881f003a110c4608a68800b000c00084790256095489a4001802200bc0a88009001e002c0208031002e0014000874f151e003406390ac800b00bc0a8800900560dc42ad8a472ca20062000c02f00120544018800117ba1c4c020802b06a20724acb801303020012009c02f0ce61afc16e85c50531002e0048151001e002c5428013053d002e0018151053e002c09582ba801700bc00181510012039c14f803100161d3c00d850f06e1005e00190a70012) (q (ReplayFast.packedGroup 1 0x4002800702561b1c14f86c90d8a568c53c8a85070a055c48e801f0e2606ac00a8a4714b606041b884ad01a23292003c1510006001425280070576) (ReplayFast.packedGroup 0 0x53c00181510012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38804 : (runProg 6 (evenMask 217) (s38804,get4 s38804 0) p38804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h63 h64 h72 h76 h80 h83 h92 h103 h108 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s38804 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R Z7646 u24 24),(R u1 Z3 1)⟩,⟨Z1034,(R Z4854 u72 72),Z1034,Z1034⟩,⟨Z1834,Z5690,Z1834,Z1834⟩,⟨Z2663,(R Z6736 u24 24),Z2663,Z2663⟩⟩,⟨⟨(R Z165 u12 12),Z3874,(R Z7767 u64 64),(R Z165 u12 12)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5256,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u39 Z2035 39),Z5994,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2946,Z6992,Z2946,Z2946⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4296,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1438 u12 12),Z5415,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R Z2237 u108 108),(R Z6246 u24 24),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3080,Z7183,Z3080,Z3080⟩⟩,⟨⟨Z724,(R Z4769 u72 72),Z724,Z724⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5539,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2471 80),(R (R Z6518 u55 55) u92 92),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3359,Z7356,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3675,(R (R Z7666 u24 24) u64 64),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1116 u24 24),(R Z4889 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1868 u108 108),Z5732,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z6825 u24 24) u55 55),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3988 u72 72),Z7803,(R u65 Z232 65)⟩,⟨Z1317,Z5293,Z1317,Z1317⟩,⟨(R (R Z2077 u103 103) u120 120),Z6046,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2979,Z7037,Z2979,Z2979⟩⟩,⟨⟨(R u14 Z478 14),Z4397,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1492 93),Z5443,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z6292 u64 64),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7235 u24 24),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4790 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5574,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),Z6560,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3430,(R Z7502 u24 24),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R (R Z7696 u64 64) u92 92),(R u65 Z66 65)⟩,⟨Z1140,Z5208,Z1140,Z1140⟩,⟨Z1946,Z5777,Z1946,Z1946⟩,⟨Z2777,Z6861,Z2777,Z2777⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4028 u72 72),(R Z7847 u64 64),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1355 u92 92),Z5330,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2140 44),(R Z6126 u92 92),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2997,(R Z7091 u55 55),Z2997,Z2997⟩⟩,⟨⟨(R Z533 u12 12),Z4516,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5474,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2322 109),Z6392,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7266,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z930 u81 81),(R Z4811 u72 72),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1756,Z5606,Z1756,Z1756⟩,⟨(R u49 Z2532 49),Z6606,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3495,Z7523,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3826,(R Z7730 u92 92),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u83 Z1180 83),Z5229,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1972,Z5850,Z1972,Z1972⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),Z6950,(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨Z321,Z4216,Z321,Z321⟩,⟨(R u83 Z1403 83),Z5379,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2187,(R Z6190 u92 92),Z2187,Z2187⟩,⟨(R Z3047 u127 127),Z7131,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z557,Z4580,Z557,Z557⟩,⟨(R u29 Z1565 29),Z5516,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6478 u24 24) u55 55),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3323,(R (R Z7332 u24 24) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),(R Z4832 u72 72),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1815,Z5644,Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6680,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3572,Z7554,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R Z7652 u24 24),(R u1 Z11 1)⟩,⟨Z1065,(R Z4861 u72 72),Z1065,Z1065⟩,⟨Z1845,Z5700,Z1845,Z1845⟩,⟨Z2670,(R Z6763 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u76 Z176 76),Z3878,(R Z7772 u55 55),(R u76 Z176 76)⟩,⟨(R u93 Z1281 93),Z5262,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6008,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z2959,Z7001,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z434 65),Z4328,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1470 29),Z5422,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z6254,Z2241,Z2241⟩,⟨(R Z3100 u92 92),Z7206,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z4773 u72 72),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u80 Z1642 80),Z5546,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2481 80),(R (R Z6530 u64 64) u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3378,Z7364,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R (R Z7678 u24 24) u55 55),(R u1 Z38 1)⟩,⟨(R Z1121 u24 24),(R Z4896 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5738,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2736 56),(R Z6831 u92 92),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z247,(R Z3999 u72 72),(R Z7807 u64 64),Z247⟩,⟨Z1327,Z5300,Z1327,Z1327⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6068,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2985,Z7048,Z2985,Z2985⟩⟩,⟨⟨Z495,Z4412,Z495,Z495⟩,⟨(R u93 Z1496 93),Z5451,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z6360 u92 92),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3197,(R Z7242 u92 92),Z3197,Z3197⟩⟩,⟨⟨Z897,(R Z4796 u72 72),Z897,Z897⟩,⟨Z1725,Z5584,Z1725,Z1725⟩,⟨(R u113 Z2518 113),Z6570,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3455,(R Z7507 u24 24),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R Z7702 u92 92),(R u65 Z70 65)⟩,⟨Z1144,Z5212,Z1144,Z1144⟩,⟨Z1956,Z5797,Z1956,Z1956⟩,⟨(R Z2781 u120 120),(R Z6882 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4039 u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1359 u92 92),Z5342,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2152 44),Z6146,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3006 63),(R Z7109 u24 24),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u76 Z539 76),Z4532,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1528 93),Z5488,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),(R (R Z6450 u24 24) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3303,Z7278,Z3303,Z3303⟩⟩,⟨⟨(R Z934 u81 81),(R Z4816 u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1762,Z5612,Z1762,Z1762⟩,⟨(R u113 Z2552 113),Z6620,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3527,Z7531,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,Z7735,(R u65 Z127 65)⟩,⟨(R u83 Z1187 83),Z5236,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z1976,Z5956,Z1976,Z1976⟩,⟨(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),(R (R Z6971 u24 24) u92 92),(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4228,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1414,Z5385,Z1414,Z1414⟩,⟨(R u44 Z2197 44),Z6200,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3051 u127 127),(R Z7141 u55 55),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4604,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5522,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2360 109),(R Z6486 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3327,(R Z7337 u24 24),Z3327,Z3327⟩⟩,⟨⟨Z1004,(R Z4838 u72 72),Z1004,Z1004⟩,⟨(R u44 Z1820 44),Z5654,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2613 113),(R Z6694 u55 55),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3586,(R Z7565 u64 64),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7657 u24 24),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),(R Z4866 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,Z5712,Z1851,Z1851⟩,⟨(R Z2677 u120 120),Z6798,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z190 u72 72),Z3882,(R Z7783 u55 55),(R Z190 u72 72)⟩,⟨(R u93 Z1293 93),Z5272,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2044 56),(R Z6016 u55 55),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2968,Z7011,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z447 65),Z4344,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),Z5429,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2247 44),Z6272,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7214 u64 64),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4778 u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1654 u92 92),Z5553,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2496 49),Z6538,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3395,(R Z7373 u55 55),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R (R Z7683 u24 24) u55 55),(R u1 Z42 1)⟩,⟨Z1128,Z5197,Z1128,Z1128⟩,⟨(R u109 Z1917 109),Z5745,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2748 56),Z6842,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4009 u72 72),(R (R Z7814 u55 55) u64 64),(R u14 Z261 14)⟩,⟨Z1341,Z5310,Z1341,Z1341⟩,⟨(R u109 Z2110 109),(R Z6086 u55 55),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2989,Z7060,Z2989,Z2989⟩⟩,⟨⟨Z505,Z4444,Z505,Z505⟩,⟨Z1500,Z5457,Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z6368,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3202,Z7248,Z3202,Z3202⟩⟩,⟨⟨Z908,(R Z4801 u72 72),Z908,Z908⟩,⟨Z1736,Z5593,Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6582,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,(R (R Z7511 u24 24) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R Z7709 u92 92),(R u1 Z89 1)⟩,⟨Z1148,Z5217,Z1148,Z1148⟩,⟨Z1962,Z5805,Z1962,Z1962⟩,⟨Z2785,(R Z6890 u92 92),Z2785,Z2785⟩⟩,⟨⟨(R u39 Z307 39),Z4192,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1370,Z5356,Z1370,Z1370⟩,⟨Z2171,(R Z6156 u55 55),Z2171,Z2171⟩,⟨Z3028,(R (R Z7114 u24 24) u55 55),Z3028,Z3028⟩⟩,⟨⟨(R u76 Z544 76),Z4548,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1535 93),Z5494,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2331 45),(R Z6458 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3313 u127 127),Z7284,(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R u83 Z970 83),(R Z4821 u72 72),(R u83 Z970 83),(R u83 Z970 83)⟩,⟨(R u39 Z1784 39),Z5620,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2556 113),(R Z6660 u55 55),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3536,(R Z7538 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7743,Z141⟩,⟨Z1198,Z5241,Z1198,Z1198⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),Z5974,(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,⟨(R u49 Z2902 49),(R Z6977 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4236,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1420,Z5398,Z1420,Z1420⟩,⟨Z2209,Z6216,Z2209,Z2209⟩,⟨Z3061,Z7150,Z3061,Z3061⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4656,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),Z5527,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),(R Z6496 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3335,(R (R Z7342 u24 24) u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u83 Z1018 83),(R Z4843 u72 72),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u44 Z1826 44),Z5660,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z6708 u64 64),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3594,(R (R Z7637 u24 24) u92 92),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R Z7662 u24 24),(R u65 Z27 65)⟩,⟨Z1101,(R Z4874 u72 72),Z1101,Z1101⟩,⟨Z1860,Z5719,Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R Z6820 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3886,(R Z7790 u64 64),(R u1 Z201 1)⟩,⟨Z1309,Z5280,Z1309,Z1309⟩,⟨Z2048,(R Z6028 u64 64),Z2048,Z2048⟩,⟨Z2973,(R Z7015 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u14 Z465 14),Z4364,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1488 93),Z5436,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 Z2254 44),(R Z6280 u55 55),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3158,(R Z7230 u24 24),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4784 u72 72),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5567,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z6550,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3418,Z7385,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7688 u92 92),(R u65 Z62 65)⟩,⟨Z1135,Z5202,Z1135,Z1135⟩,⟨Z1937,Z5768,Z1937,Z1937⟩,⟨Z2759,(R Z6855 u64 64),Z2759,Z2759⟩⟩,⟨⟨Z270,(R Z4015 u72 72),Z7840,Z270⟩,⟨Z1351,Z5321,Z1351,Z1351⟩,⟨(R u109 Z2122 109),(R Z6100 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2993,Z7085,Z2993,Z2993⟩⟩,⟨⟨Z525,Z4472,Z525,Z525⟩,⟨(R u29 Z1504 29),Z5462,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),Z6382,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3208,Z7257,Z3208,Z3208⟩⟩,⟨⟨Z923,(R Z4806 u72 72),Z923,Z923⟩,⟨Z1751,Z5601,Z1751,Z1751⟩,⟨(R u49 Z2528 49),Z6592,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3467,(R Z7516 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,(R Z7721 u92 92),(R u1 Z101 1)⟩,⟨(R (R Z1172 u24 24) u55 55),Z5223,(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨Z1967,Z5840,Z1967,Z1967⟩,⟨(R (R Z2836 u103 103) u120 120),Z6911,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z314,Z4207,Z314,Z314⟩,⟨Z1383,Z5373,Z1383,Z1383⟩,⟨(R Z2183 u108 108),Z6178,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3035,(R Z7120 u92 92),Z3035,Z3035⟩⟩,⟨⟨Z550,Z4564,Z550,Z550⟩,⟨(R u29 Z1555 29),Z5509,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),(R Z6470 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3317,Z7312,Z3317,Z3317⟩⟩,⟨⟨(R u83 Z981 83),(R Z4827 u72 72),(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1811,Z5635,Z1811,Z1811⟩,⟨(R u49 Z2577 49),(R Z6672 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3543,Z7543,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z160,Z3861,Z7756,Z160⟩,⟨Z1238,Z5247,Z1238,Z1238⟩,⟨Z2030,(R Z5986 u92 92),Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R Z6982 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z366,Z4276,Z366,Z366⟩,⟨Z1428,Z5405,Z1428,Z1428⟩,⟨Z2232,Z6228,Z2232,Z2232⟩,⟨(R u44 Z3068 44),(R (R Z7169 u55 55) u64 64),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4700,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1606,Z5533,Z1606,Z1606⟩,⟨(R u44 Z2446 44),(R Z6510 u92 92),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3351,(R Z7348 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u83 Z1025 83),(R Z4849 u72 72),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1830,Z5673,Z1830,Z1830⟩,⟨(R u56 Z2646 56),(R Z6719 u24 24),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3614,(R (R Z7641 u24 24) u92 92),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7647 u24 24),(R u1 Z5 1)⟩,⟨(R Z1041 u92 92),(R Z4856 u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u44 Z1835 44),Z5691,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2664,(R Z6737 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R Z166 u12 12),Z3875,(R Z7768 u64 64),(R Z166 u12 12)⟩,⟨Z1254,Z5258,Z1254,Z1254⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5996,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2947,Z6993,Z2947,Z2947⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4313,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1439 u12 12),Z5418,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R Z2238 u108 108),(R Z6248 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3083,Z7185,Z3083,Z3083⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z4770 u72 72),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5540,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2475,(R (R Z6520 u55 55) u92 92),Z2475,Z2475⟩,⟨Z3372,(R Z7358 u55 55),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3680,(R (R Z7674 u24 24) u55 55),Z35⟩,⟨(R Z1117 u24 24),(R Z4891 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1869 u108 108),Z5733,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2726 113),(R Z6826 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3991 u72 72),(R Z7804 u55 55),(R u65 Z233 65)⟩,⟨Z1321,Z5295,Z1321,Z1321⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6054 u24 24),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2982,Z7039,Z2982,Z2982⟩⟩,⟨⟨(R Z483 u12 12),Z4401,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1493 93),Z5445,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z6354 u24 24),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R Z3183 u61 61),(R Z7238 u92 92),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z883,(R Z4792 u72 72),Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5575,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),Z6564,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3451,(R Z7503 u24 24),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R Z7697 u92 92),(R u65 Z67 65)⟩,⟨Z1141,Z5209,Z1141,Z1141⟩,⟨Z1948,Z5780,Z1948,Z1948⟩,⟨Z2778,(R Z6862 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z296 u72 72),(R Z4029 u72 72),(R (R Z7850 u55 55) u64 64),(R Z296 u72 72)⟩,⟨(R Z1356 u92 92),Z5333,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2145,Z6130,Z2145,Z2145⟩,⟨Z2998,Z7092,Z2998,Z2998⟩⟩,⟨⟨(R Z534 u12 12),Z4520,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1509 29),Z5476,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2323 109),Z6396,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),Z7267,(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z931 u81 81),(R Z4813 u72 72),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1759,Z5608,Z1759,Z1759⟩,⟨(R u113 Z2549 113),Z6610,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3496,Z7525,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,(R (R Z7731 u64 64) u92 92),(R u65 Z118 65)⟩,⟨(R u83 Z1181 83),Z5230,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z1973,Z5854,Z1973,Z1973⟩,⟨(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),Z6951,(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨Z340,Z4219,Z340,Z340⟩,⟨(R u83 Z1404 83),Z5380,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R Z2188 u108 108),(R Z6192 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3048 u127 127),(R Z7133 u55 55),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z558,Z4584,Z558,Z558⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5518,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2356 109),(R (R Z6480 u24 24) u55 55),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3324,(R Z7333 u24 24),Z3324,Z3324⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R Z4833 u72 72),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R Z1817 u103 103),Z5645,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z6682,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3575,(R Z7556 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R Z7654 u24 24),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),(R Z4862 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z5708,Z1847,Z1847⟩,⟨Z2674,(R Z6767 u24 24),Z2674,Z2674⟩⟩,⟨⟨(R u76 Z181 76),Z3879,Z7773,(R u76 Z181 76)⟩,⟨(R u93 Z1286 93),Z5263,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z6010,Z2041,Z2041⟩,⟨Z2962,Z7003,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z440 65),Z4332,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1474 29),Z5424,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2243 44),Z6256,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3101 u92 92) u108 108),Z7207,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4774 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1646 80),Z5548,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2482 u108 108),(R (R Z6532 u64 64) u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3385,(R Z7366 u55 55),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R Z7679 u24 24),(R u1 Z39 1)⟩,⟨Z1122,(R Z4901 u72 72),Z1122,Z1122⟩,⟨(R u45 Z1879 45),Z5740,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2742,(R (R Z6838 u64 64) u92 92),Z2742,Z2742⟩⟩,⟨⟨(R u14 Z249 14),(R Z4005 u72 72),Z7809,(R u14 Z249 14)⟩,⟨Z1329,Z5301,Z1329,Z1329⟩,⟨(R (R Z2082 u72 72) u120 120),Z6078,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2986,Z7054,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z499 76),Z4428,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1497 93),Z5452,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),Z6362,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3198,(R Z7243 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z905,(R Z4797 u72 72),Z905,Z905⟩,⟨Z1733,Z5587,Z1733,Z1733⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6572,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3456,(R (R Z7508 u24 24) u55 55),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R Z7703 u92 92),(R u65 Z71 65)⟩,⟨Z1145,Z5213,Z1145,Z1145⟩,⟨Z1957,Z5799,Z1957,Z1957⟩,⟨(R Z2782 u120 120),(R Z6883 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z300,(R Z4040 u72 72),Z300,Z300⟩,⟨Z1360,Z5345,Z1360,Z1360⟩,⟨Z2156,Z6148,Z2156,Z2156⟩,⟨Z3009,(R Z7110 u24 24),Z3009,Z3009⟩⟩,⟨⟨(R u76 Z541 76),Z4535,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1530 93),Z5489,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2328 109),(R (R Z6452 u24 24) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3306,Z7280,Z3306,Z3306⟩⟩,⟨⟨(R u83 Z967 83),(R Z4817 u72 72),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1763,Z5614,Z1763,Z1763⟩,⟨(R u113 Z2553 113),(R Z6628 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3528,Z7533,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3847,Z7738,(R u83 (R u65 Z128 65) 83)⟩,⟨(R u83 Z1191 83),Z5237,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u39 Z1981 39),Z5964,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z6972 u24 24),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4231,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1415,Z5387,Z1415,Z1415⟩,⟨(R u44 Z2198 44),Z6210,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3052,Z7143,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4612,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1580 93),Z5523,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2361 109),(R Z6488 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3328,(R Z7338 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z1005,(R Z4839 u72 72),Z1005,Z1005⟩,⟨Z1821,Z5656,Z1821,Z1821⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z6696 u55 55),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3587,(R (R Z7633 u24 24) u92 92),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R Z7658 u24 24),(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),(R Z4869 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z5714,Z1854,Z1854⟩,⟨Z2678,(R Z6805 u64 64),Z2678,Z2678⟩⟩,⟨⟨Z194,Z3883,Z7784,Z194⟩,⟨(R u93 Z1299 93),Z5274,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2045,Z6020,Z2045,Z2045⟩,⟨Z2969,(R Z7012 u55 55),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z452 65),Z4352,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1485 93),Z5432,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2248 44),Z6274,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7227 u24 24) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z776,(R Z4779 u72 72),Z776,Z776⟩,⟨Z1659,Z5554,Z1659,Z1659⟩,⟨(R u49 Z2499 49),Z6540,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3397,Z7375,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,(R (R (R Z7684 u24 24) u55 55) u64 64),(R u1 Z43 1)⟩,⟨Z1132,Z5198,Z1132,Z1132⟩,⟨(R Z1920 u103 103),Z5750,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2749 56),(R Z6847 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4011 u72 72),Z7815,(R u14 Z262 14)⟩,⟨Z1342,Z5317,Z1342,Z1342⟩,⟨(R u109 Z2115 109),(R Z6088 u55 55),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,(R Z7064 u55 55),Z2990,Z2990⟩⟩,⟨⟨(R Z510 u78 78),Z4448,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1501 29),Z5458,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z6370,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3205,Z7249,Z3205,Z3205⟩⟩,⟨⟨Z920,(R Z4802 u72 72),Z920,Z920⟩,⟨Z1737,Z5596,Z1737,Z1737⟩,⟨(R u49 Z2525 49),Z6584,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3463,(R Z7512 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,(R Z7710 u92 92),(R u1 Z90 1)⟩,⟨(R (R Z1169 u19 19) u24 24),Z5219,(R (R Z1169 u19 19) u24 24),(R (R Z1169 u19 19) u24 24)⟩,⟨Z1963,Z5808,Z1963,Z1963⟩,⟨(R Z2786 u120 120),(R Z6900 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z308,Z4196,Z308,Z308⟩,⟨Z1376,Z5358,Z1376,Z1376⟩,⟨Z2179,(R Z6166 u64 64),Z2179,Z2179⟩,⟨Z3029,(R Z7116 u24 24),Z3029,Z3029⟩⟩,⟨⟨(R u76 Z545 76),Z4553,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1552 u78 78),Z5500,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2332 45),(R Z6460 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7286 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u83 Z971 83),(R Z4823 u72 72),(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1789,Z5622,Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z6664,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3538,Z7540,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z147,Z3856,(R Z7744 u55 55),Z147⟩,⟨Z1228,Z5242,Z1228,Z1228⟩,⟨(R (R u39 Z1999 39) u47 47),Z5976,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u113 Z2921 113),(R (R Z6978 u24 24) u55 55),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z354,Z4243,Z354,Z354⟩,⟨Z1422,Z5400,Z1422,Z1422⟩,⟨Z2229,(R Z6218 u55 55),Z2229,Z2229⟩,⟨(R u44 Z3062 44),(R Z7151 u64 64),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4664,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),Z5529,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),(R Z6498 u92 92),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3337,(R Z7344 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u83 Z1019 83),(R Z4844 u72 72),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u44 Z1827 44),Z5661,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2628,(R Z6710 u64 64),Z2628,Z2628⟩,⟨Z3595,(R (R Z7638 u24 24) u92 92),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R (R Z7663 u24 24) u55 55),(R u65 Z28 65)⟩,⟨Z1102,(R Z4884 u72 72),Z1102,Z1102⟩,⟨Z1863,Z5720,Z1863,Z1863⟩,⟨(R u113 Z2713 113),(R Z6821 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3946,(R (R Z7793 u55 55) u64 64),(R u65 Z221 65)⟩,⟨Z1310,Z5282,Z1310,Z1310⟩,⟨(R u56 Z2049 56),Z6030,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2975,Z7024,Z2975,Z2975⟩⟩,⟨⟨(R u14 Z466 14),Z4371,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1489 93),Z5438,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2256 44),Z6284,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7232 u24 24),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z4787 u72 72),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5569,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6552,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3422,Z7386,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R Z7689 u92 92),(R u65 Z63 65)⟩,⟨Z1137,Z5203,Z1137,Z1137⟩,⟨Z1940,Z5771,Z1940,Z1940⟩,⟨Z2768,Z6857,Z2768,Z2768⟩⟩,⟨⟨Z283,(R Z4016 u72 72),(R Z7841 u64 64),Z283⟩,⟨Z1352,Z5322,Z1352,Z1352⟩,⟨(R u109 Z2128 109),Z6114,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2994,Z7086,Z2994,Z2994⟩⟩,⟨⟨Z529,Z4488,Z529,Z529⟩,⟨(R u29 Z1505 29),Z5466,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),Z6384,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,Z7259,Z3209,Z3209⟩⟩,⟨⟨Z924,(R Z4807 u72 72),Z924,Z924⟩,⟨Z1752,Z5602,Z1752,Z1752⟩,⟨(R u49 Z2529 49),Z6596,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3488,(R Z7519 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3800,(R (R Z7722 u64 64) u92 92),(R u1 Z103 1)⟩,⟨(R (R (R Z1173 u19 19) u24 24) u55 55),Z5224,(R (R (R Z1173 u19 19) u24 24) u55 55),(R (R (R Z1173 u19 19) u24 24) u55 55)⟩,⟨Z1968,Z5841,Z1968,Z1968⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6912,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u39 Z315 39),Z4211,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1386 u19 19),Z5375,(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨(R Z2184 u108 108),Z6180,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3041,(R Z7122 u92 92),Z3041,Z3041⟩⟩,⟨⟨Z551,Z4565,Z551,Z551⟩,⟨(R u29 Z1556 29),Z5510,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6472 u24 24),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3318,Z7314,Z3318,Z3318⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R Z4828 u72 72),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨(R Z1812 u103 103),Z5636,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),(R Z6674 u55 55),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3563,Z7544,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3866,(R Z7758 u64 64),(R Z162 u12 12)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5252,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u39 Z2032 39),(R Z5988 u92 92),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2934 113),(R Z6984 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4285,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1431,Z5406,Z1431,Z1431⟩,⟨Z2233,(R Z6232 u64 64),Z2233,Z2233⟩,⟨(R u44 Z3072 44),Z7174,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4704,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5535,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6512 u92 92),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3352,(R Z7350 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z1027,(R Z4850 u72 72),Z1027,Z1027⟩,⟨Z1831,Z5675,Z1831,Z1831⟩,⟨(R u56 Z2647 56),(R Z6720 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3615,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R (R Z7648 u24 24) u55 55),(R u1 Z9 1)⟩,⟨Z1042,(R Z4857 u72 72),Z1042,Z1042⟩,⟨(R u44 Z1836 44),Z5693,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2668,Z6740,Z2668,Z2668⟩⟩,⟨⟨(R Z167 u12 12),Z3876,Z7770,(R Z167 u12 12)⟩,⟨(R u29 Z1255 29),Z5259,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5998,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2953,Z6995,Z2953,Z2953⟩⟩,⟨⟨Z406,Z4316,Z406,Z406⟩,⟨(R u29 Z1468 29),Z5419,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2239 u108 108),(R Z6250 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3089,(R Z7203 u24 24),Z3089,Z3089⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z4771 u72 72),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5542,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2476 80),(R Z6524 u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3373,(R Z7361 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R Z7676 u24 24),(R u1 Z36 1)⟩,⟨(R Z1118 u24 24),(R Z4892 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1870 u108 108),Z5735,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2731,(R Z6827 u24 24),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z239 65),(R Z3992 u72 72),Z7805,(R u65 Z239 65)⟩,⟨Z1322,Z5296,Z1322,Z1322⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6056 u24 24),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2983,(R Z7041 u24 24),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z488 76),Z4403,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1494 93),Z5447,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6356 u24 24),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3195,(R Z7239 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z894,(R Z4793 u72 72),Z894,Z894⟩,⟨Z1712,Z5578,Z1712,Z1712⟩,⟨(R u113 Z2515 113),(R Z6566 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3452,(R Z7504 u24 24),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R Z7699 u92 92),(R u65 Z68 65)⟩,⟨Z1142,Z5210,Z1142,Z1142⟩,⟨Z1951,Z5781,Z1951,Z1951⟩,⟨Z2779,(R Z6873 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4031 u72 72),(R (R Z7851 u55 55) u64 64),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1357 u92 92),Z5335,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2150 44),Z6132,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2999,(R (R Z7107 u24 24) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R Z536 u12 12),Z4527,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5478,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2324 109),(R Z6398 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),Z7269,(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩,⟨⟨(R Z932 u81 81),(R Z4814 u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1760,Z5610,Z1760,Z1760⟩,⟨(R u113 Z2550 113),(R Z6614 u55 55),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3517,Z7526,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,(R (R Z7732 u64 64) u92 92),(R u65 Z125 65)⟩,⟨Z1184,Z5232,Z1184,Z1184⟩,⟨Z1974,Z5855,Z1974,Z1974⟩,⟨(R u56 (R (R Z2863 u24 24) u55 55) 56),Z6954,(R u56 (R (R Z2863 u24 24) u55 55) 56),(R u56 (R (R Z2863 u24 24) u55 55) 56)⟩⟩,⟨⟨Z343,Z4220,Z343,Z343⟩,⟨(R u83 Z1406 83),Z5383,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2189,Z6196,Z2189,Z2189⟩,⟨Z3049,Z7137,Z3049,Z3049⟩⟩,⟨⟨Z564,Z4595,Z564,Z564⟩,⟨(R u29 Z1567 29),Z5519,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),(R Z6482 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3325,(R Z7334 u24 24),Z3325,Z3325⟩⟩,⟨⟨Z989,(R Z4835 u72 72),Z989,Z989⟩,⟨Z1818,Z5650,Z1818,Z1818⟩,⟨(R u113 (R u83 Z2605 83) 113),(R Z6688 u64 64),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3582,(R Z7560 u64 64),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7655 u24 24),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),(R Z4863 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z5710,Z1848,Z1848⟩,⟨(R Z2675 u120 120),Z6771,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u76 Z182 76),Z3880,Z7774,(R u76 Z182 76)⟩,⟨(R u93 Z1287 93),Z5265,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2042 56),Z6012,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2965,Z7006,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),Z4336,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1477 29),Z5426,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2244 44),Z6260,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R Z3102 u92 92) u108 108),Z7209,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4775 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1648 80),Z5549,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2490 49),Z6534,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3392,(R Z7369 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R Z7680 u24 24),(R u1 Z40 1)⟩,⟨Z1124,Z5194,Z1124,Z1124⟩,⟨(R u109 Z1905 109),Z5741,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,Z6839,Z2743,Z2743⟩⟩,⟨⟨(R u14 Z255 14),(R Z4007 u72 72),(R Z7811 u64 64),(R u14 Z255 14)⟩,⟨Z1330,Z5304,Z1330,Z1330⟩,⟨Z2083,Z6082,Z2083,Z2083⟩,⟨Z2987,(R Z7056 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z500 76),Z4429,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1498 93),Z5454,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6364,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3199,(R Z7245 u92 92),Z3199,Z3199⟩⟩,⟨⟨Z906,(R Z4799 u72 72),Z906,Z906⟩,⟨Z1734,Z5588,Z1734,Z1734⟩,⟨Z2522,Z6578,Z2522,Z2522⟩,⟨Z3458,(R Z7509 u24 24),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z87,Z3763,(R (R Z7704 u64 64) u92 92),Z87⟩,⟨Z1146,Z5215,Z1146,Z1146⟩,⟨Z1960,Z5802,Z1960,Z1960⟩,⟨(R Z2783 u120 120),Z6887,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z302,(R Z4043 u72 72),Z302,Z302⟩,⟨Z1363,Z5347,Z1363,Z1363⟩,⟨Z2161,Z6150,Z2161,Z2161⟩,⟨(R u63 Z3018 63),(R Z7112 u24 24),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u76 Z542 76),Z4536,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1531 93),Z5491,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,(R Z6454 u24 24),Z2329,Z2329⟩,⟨(R (R Z3311 u120 120) u127 127),Z7281,(R (R Z3311 u120 120) u127 127),(R (R Z3311 u120 120) u127 127)⟩⟩,⟨⟨(R u83 Z968 83),(R Z4819 u72 72),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z6654,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3531,(R Z7535 u55 55),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R Z7740 u64 64),(R u65 Z129 65)⟩,⟨(R u83 Z1192 83),Z5238,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u39 Z1984 39),Z5966,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2893,(R Z6974 u24 24),Z2893,Z2893⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4232,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1417,Z5388,Z1417,Z1417⟩,⟨(R u44 Z2199 44),Z6212,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u44 Z3055 44),Z7146,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4616,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1581 93),Z5525,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),(R (R Z6492 u24 24) u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3331,(R (R Z7339 u24 24) u55 55),Z3331,Z3331⟩⟩,⟨⟨Z1009,(R Z4840 u72 72),Z1009,Z1009⟩,⟨Z1822,Z5657,Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R (R Z6700 u55 55) u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3589,(R (R Z7634 u24 24) u92 92),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R (R Z7659 u24 24) u64 64),(R u65 Z24 65)⟩,⟨(R u93 Z1088 93),(R Z4871 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1856,Z5715,Z1856,Z1856⟩,⟨(R Z2679 u120 120),(R (R Z6818 u24 24) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z3884,Z7785,(R u1 Z195 1)⟩,⟨(R Z1304 u81 81),Z5275,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u56 Z2046 56),Z6024,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2970,Z7013,Z2970,Z2970⟩⟩,⟨⟨Z455,Z4360,Z455,Z455⟩,⟨(R u93 Z1486 93),Z5433,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2250 44),Z6276,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7228 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4781 u72 72),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5556,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),Z6546,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3413,(R Z7376 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3730,(R (R Z7686 u24 24) u64 64),(R u1 Z44 1)⟩,⟨Z1133,Z5199,Z1133,Z1133⟩,⟨Z1924,Z5754,Z1924,Z1924⟩,⟨(R u56 Z2750 56),Z6848,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z263,(R Z4012 u72 72),(R Z7816 u64 64),Z263⟩,⟨Z1343,Z5318,Z1343,Z1343⟩,⟨(R u109 Z2116 109),Z6092,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,(R Z7083 u24 24),Z2991,Z2991⟩⟩,⟨⟨Z512,Z4452,Z512,Z512⟩,⟨(R u29 Z1502 29),Z5459,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),Z6372,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3206,Z7251,Z3206,Z3206⟩⟩,⟨⟨Z921,(R Z4803 u72 72),Z921,Z921⟩,⟨Z1749,Z5598,Z1749,Z1749⟩,⟨(R u49 Z2526 49),(R Z6586 u55 55),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3464,(R Z7513 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R (R Z7711 u64 64) u92 92),(R u1 Z92 1)⟩,⟨(R (R (R Z1170 u19 19) u24 24) u55 55),Z5220,(R (R (R Z1170 u19 19) u24 24) u55 55),(R (R (R Z1170 u19 19) u24 24) u55 55)⟩,⟨Z1965,Z5809,Z1965,Z1965⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6906 u92 92),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u39 Z309 39),Z4200,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1381 u19 19),Z5363,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2180,(R Z6168 u64 64),Z2180,Z2180⟩,⟨Z3033,(R (R Z7117 u24 24) u64 64),Z3033,Z3033⟩⟩,⟨⟨(R u76 Z547 76),Z4556,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6462 u24 24),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7308 u24 24),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u83 Z979 83),(R Z4824 u72 72),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1799,Z5623,Z1799,Z1799⟩,⟨(R u113 Z2558 113),Z6668,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3540,Z7541,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z148,Z3857,Z7745,Z148⟩,⟨Z1229,Z5244,Z1229,Z1229⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),(R Z5982 u24 24),(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,⟨(R u113 Z2927 113),(R Z6979 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z357,Z4247,Z357,Z357⟩,⟨Z1424,Z5401,Z1424,Z1424⟩,⟨Z2230,(R Z6220 u55 55),Z2230,Z2230⟩,⟨(R u44 Z3066 44),(R Z7162 u64 64),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4668,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1593 93),Z5530,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),(R Z6500 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3339,(R Z7345 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u83 Z1021 83),(R Z4846 u72 72),(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1828,Z5666,Z1828,Z1828⟩,⟨(R u56 Z2633 56),(R Z6712 u64 64),(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3596,(R (R (R Z7639 u24 24) u55 55) u92 92),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3671,(R Z7664 u24 24),(R u65 Z30 65)⟩,⟨Z1105,(R Z4886 u72 72),Z1105,Z1105⟩,⟨(R Z1865 u108 108),Z5722,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2714 113),(R Z6823 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3983 u72 72),(R Z7795 u64 64),(R u65 Z226 65)⟩,⟨Z1311,Z5283,Z1311,Z1311⟩,⟨(R u56 Z2050 56),Z6036,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2976,(R Z7026 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u14 Z476 14),Z4380,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1490 93),Z5440,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2259 44),Z6286,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7233 u24 24),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4788 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5570,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6554 u55 55),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3424,(R (R Z7394 u55 55) u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R Z7691 u92 92),(R u65 Z64 65)⟩,⟨Z1138,Z5205,Z1138,Z1138⟩,⟨Z1943,Z5772,Z1943,Z1943⟩,⟨Z2769,Z6858,Z2769,Z2769⟩⟩,⟨⟨Z292,(R Z4023 u72 72),(R Z7842 u64 64),Z292⟩,⟨Z1353,Z5324,Z1353,Z1353⟩,⟨Z2133,(R Z6122 u24 24),Z2133,Z2133⟩,⟨Z2995,Z7087,Z2995,Z2995⟩⟩,⟨⟨Z530,Z4496,Z530,Z530⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5468,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2320 109),(R Z6386 u55 55),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),Z7262,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z926,(R Z4808 u72 72),Z926,Z926⟩,⟨Z1753,Z5603,Z1753,Z1753⟩,⟨(R u49 Z2530 49),(R Z6598 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3489,(R (R Z7521 u64 64) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R (R Z7726 u64 64) u92 92),(R u65 Z115 65)⟩,⟨(R u83 Z1175 83),Z5226,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨Z1969,Z5844,Z1969,Z1969⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6931 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z317,Z4212,Z317,Z317⟩,⟨(R u83 Z1400 83),Z5376,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R Z2185 u108 108),(R Z6186 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3045,(R (R Z7127 u64 64) u92 92),Z3045,Z3045⟩⟩,⟨⟨Z554,Z4568,Z554,Z554⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5514,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2337 45),(R Z6474 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3319,Z7315,Z3319,Z3319⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R Z4829 u72 72),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R Z1813 u103 103),Z5638,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),(R Z6676 u55 55),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3564,(R Z7545 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3868,(R Z7762 u64 64),(R Z163 u12 12)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5253,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5990,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2939 113),(R Z6989 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4288,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1436 u12 12),Z5409,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨Z2235,Z6238,Z2235,Z2235⟩,⟨(R Z3074 u64 64),(R Z7176 u24 24),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4724,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5536,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2469,(R Z6514 u92 92),Z2469,Z2469⟩,⟨Z3355,(R Z7351 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z1028,(R Z4852 u72 72),Z1028,Z1028⟩,⟨(R u44 Z1832 44),Z5677,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2652,Z6723,Z2652,Z2652⟩,⟨Z3616,(R Z7643 u24 24),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R (R Z7651 u24 24) u64 64),(R u1 Z10 1)⟩,⟨(R u29 Z1044 29),(R Z4859 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1838 44),Z5699,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2669,(R Z6747 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u76 Z175 76),Z3877,Z7771,(R u76 Z175 76)⟩,⟨(R u29 Z1267 29),Z5261,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z2039 39),Z6006,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2958,(R Z7000 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u1 Z408 1),Z4319,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1469 29),Z5420,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2240 u108 108),(R Z6252 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3099 u108 108),Z7205,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z4772 u72 72),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u80 Z1640 80),Z5545,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2477 80),(R Z6528 u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3375,Z7362,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R (R Z7677 u24 24) u64 64),(R u1 Z37 1)⟩,⟨(R Z1119 u24 24),(R Z4895 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨Z2734,(R (R Z6828 u24 24) u64 64),Z2734,Z2734⟩⟩,⟨⟨Z244,(R Z3996 u72 72),Z7806,Z244⟩,⟨Z1323,Z5298,Z1323,Z1323⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6058 u92 92),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2984,Z7047,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z489 76),Z4404,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1495 93),Z5449,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6358 u92 92),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3196,(R Z7240 u92 92),Z3196,Z3196⟩⟩,⟨⟨Z895,(R Z4794 u72 72),Z895,Z895⟩,⟨Z1723,Z5579,Z1723,Z1723⟩,⟨(R u113 Z2516 113),(R Z6568 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3454,(R Z7506 u24 24),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R (R Z7701 u55 55) u92 92),(R u65 Z69 65)⟩,⟨Z1143,Z5211,Z1143,Z1143⟩,⟨Z1953,Z5786,Z1953,Z1953⟩,⟨Z2780,(R Z6877 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R Z298 u78 78),(R Z4032 u72 72),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1358,Z5337,Z1358,Z1358⟩,⟨(R u44 Z2151 44),Z6136,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3005 63),(R Z7108 u24 24),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R Z537 u12 12),Z4528,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1527 93),Z5479,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),(R Z6400 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3302,(R Z7271 u64 64),Z3302,Z3302⟩⟩,⟨⟨(R Z933 u81 81),(R Z4815 u72 72),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1761,Z5611,Z1761,Z1761⟩,⟨(R u113 Z2551 113),(R Z6616 u55 55),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3524,(R Z7530 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3830,Z7733,(R u83 (R u65 Z126 65) 83)⟩,⟨(R u83 Z1186 83),Z5233,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1975,Z5866,Z1975,Z1975⟩,⟨(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R Z6958 u64 64),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z347 u72 72),Z4227,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1409 u92 92),Z5384,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u44 Z2191 44),Z6198,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3050 u127 127),Z7139,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4596,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5521,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2358 109),(R Z6484 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3326,(R Z7335 u24 24),Z3326,Z3326⟩⟩,⟨⟨Z1003,(R Z4836 u72 72),Z1003,Z1003⟩,⟨Z1819,Z5653,Z1819,Z1819⟩,⟨(R u113 Z2612 113),(R Z6692 u55 55),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3585,(R (R Z7563 u55 55) u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R (R Z7656 u24 24) u55 55),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),(R Z4865 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,Z5711,Z1850,Z1850⟩,⟨(R Z2676 u120 120),(R Z6794 u24 24),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u76 Z187 76),Z3881,(R Z7775 u64 64),(R u76 Z187 76)⟩,⟨(R u93 Z1292 93),Z5266,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,(R Z6014 u55 55),Z2043,Z2043⟩,⟨Z2967,Z7010,Z2967,Z2967⟩⟩,⟨⟨(R u65 Z446 65),Z4343,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5428,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u44 Z2245 44),Z6270,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3103 u92 92) u108 108),Z7210,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4777 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1652 80),Z5552,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2492 49),Z6536,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3393,Z7371,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R (R Z7681 u24 24) u64 64),(R u1 Z41 1)⟩,⟨Z1127,Z5196,Z1127,Z1127⟩,⟨(R u109 Z1906 109),Z5744,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2747 56),Z6840,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u14 Z256 14),(R Z4008 u72 72),(R Z7813 u55 55),(R u14 Z256 14)⟩,⟨Z1332,Z5305,Z1332,Z1332⟩,⟨(R u45 Z2084 45),Z6084,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2988,Z7059,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z501 76),Z4435,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1499 93),Z5455,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),Z6366,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3200,(R (R Z7247 u64 64) u92 92),Z3200,Z3200⟩⟩,⟨⟨Z907,(R Z4800 u72 72),Z907,Z907⟩,⟨Z1735,Z5589,Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6580,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3460,(R Z7510 u24 24),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z7706 u92 92),Z88⟩,⟨Z1147,Z5216,Z1147,Z1147⟩,⟨Z1961,Z5804,Z1961,Z1961⟩,⟨(R Z2784 u120 120),(R Z6889 u24 24),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z305,(R Z4044 u72 72),Z305,Z305⟩,⟨Z1366,Z5349,Z1366,Z1366⟩,⟨Z2170,(R Z6154 u55 55),Z2170,Z2170⟩,⟨Z3023,(R Z7113 u24 24),Z3023,Z3023⟩⟩,⟨⟨(R u76 Z543 76),Z4547,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1533 93),Z5492,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2330 45),(R Z6456 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3312 u120 120) u127 127),(R Z7282 u64 64),(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩⟩,⟨⟨(R u83 Z969 83),(R Z4820 u72 72),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨(R u39 Z1770 39),Z5618,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2555 113),Z6656,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3533,Z7536,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3849,Z7742,(R u83 (R u65 Z130 65) 83)⟩,⟨(R u83 Z1193 83),Z5240,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u39 Z1990 39),Z5968,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u49 Z2895 49),(R Z6976 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4235,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1418,Z5397,Z1418,Z1418⟩,⟨Z2203,Z6214,Z2203,Z2203⟩,⟨(R u44 Z3060 44),(R Z7148 u55 55),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4652,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1582 93),Z5526,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2381 u78 78),(R Z6494 u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3333,(R Z7341 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R u83 Z1016 83),(R Z4842 u72 72),(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R u44 Z1823 44),Z5658,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6704,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3591,(R (R Z7635 u24 24) u92 92),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R Z7661 u24 24),(R u65 Z25 65)⟩,⟨Z1095,(R Z4873 u72 72),Z1095,Z1095⟩,⟨Z1857,Z5718,Z1857,Z1857⟩,⟨(R Z2680 u120 120),(R Z6819 u24 24),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3885,(R Z7786 u64 64),(R u1 Z200 1)⟩,⟨Z1307,Z5279,Z1307,Z1307⟩,⟨(R u56 Z2047 56),(R Z6026 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2972,Z7014,Z2972,Z2972⟩⟩,⟨⟨Z459,Z4363,Z459,Z459⟩,⟨(R u93 Z1487 93),Z5434,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2253 44),(R Z6278 u55 55),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7229 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4782 u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5557,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z6548,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3417,Z7383,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3732,(R (R Z7687 u24 24) u64 64),(R u1 Z45 1)⟩,⟨Z1134,Z5201,Z1134,Z1134⟩,⟨Z1936,Z5755,Z1936,Z1936⟩,⟨Z2754,Z6850,Z2754,Z2754⟩⟩,⟨⟨(R u14 Z267 14),(R Z4013 u72 72),(R Z7817 u64 64),(R u14 Z267 14)⟩,⟨Z1350,Z5320,Z1350,Z1350⟩,⟨(R u109 Z2121 109),(R Z6098 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,(R Z7084 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z524,Z4463,Z524,Z524⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5461,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2317 109),Z6378,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3207,Z7252,Z3207,Z3207⟩⟩,⟨⟨Z922,(R Z4804 u72 72),Z922,Z922⟩,⟨Z1750,Z5599,Z1750,Z1750⟩,⟨(R u49 Z2527 49),(R Z6588 u55 55),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3465,(R Z7514 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3797,(R Z7720 u92 92),(R u1 Z99 1)⟩,⟨(R (R (R Z1171 u19 19) u24 24) u55 55),Z5222,(R (R (R Z1171 u19 19) u24 24) u55 55),(R (R (R Z1171 u19 19) u24 24) u55 55)⟩,⟨Z1966,Z5814,Z1966,Z1966⟩,⟨(R (R Z2835 u120 120) u127 127),Z6909,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u39 Z310 39),Z4203,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1382 u19 19),Z5368,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2182,Z6170,Z2182,Z2182⟩,⟨Z3034,(R Z7119 u92 92),Z3034,Z3034⟩⟩,⟨⟨(R u76 Z548 76),Z4561,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1554 29),Z5506,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),(R Z6464 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3316 u120 120),Z7311,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u83 Z980 83),(R Z4826 u72 72),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1800,Z5633,Z1800,Z1800⟩,⟨Z2575,(R Z6670 u64 64),Z2575,Z2575⟩,⟨Z3542,(R Z7542 u55 55),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z153,Z3860,(R Z7747 u64 64),Z153⟩,⟨Z1232,Z5245,Z1232,Z1232⟩,⟨(R (R (R u39 Z2002 39) u47 47) u55 55),(R Z5984 u24 24),(R (R (R u39 Z2002 39) u47 47) u55 55),(R (R (R u39 Z2002 39) u47 47) u55 55)⟩,⟨(R u113 Z2928 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z360,Z4248,Z360,Z360⟩,⟨Z1426,Z5403,Z1426,Z1426⟩,⟨Z2231,Z6224,Z2231,Z2231⟩,⟨Z3067,(R Z7168 u55 55),Z3067,Z3067⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4687,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1604 u127 127),Z5532,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2435,(R Z6504 u92 92),Z2435,Z2435⟩,⟨Z3341,(R Z7347 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u83 Z1022 83),(R Z4847 u72 72),(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u44 Z1829 44),Z5669,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2645 56),Z6715,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3613,(R (R Z7640 u24 24) u92 92),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3672,(R Z7665 u24 24),(R u65 Z32 65)⟩,⟨Z1114,(R Z4887 u72 72),Z1114,Z1114⟩,⟨(R Z1866 u108 108),Z5723,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2719 113),(R Z6824 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3984 u72 72),(R Z7796 u64 64),(R u65 Z227 65)⟩,⟨Z1315,Z5292,Z1315,Z1315⟩,⟨Z2067,Z6038,Z2067,Z2067⟩,⟨Z2978,(R Z7035 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u14 Z477 14),Z4396,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1491 93),Z5441,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2263 44),Z6288,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7234 u24 24) u55 55),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4789 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6556 u55 55),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3427,(R (R Z7501 u24 24) u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R Z7692 u92 92),(R u65 Z65 65)⟩,⟨Z1139,Z5206,Z1139,Z1139⟩,⟨Z1945,Z5776,Z1945,Z1945⟩,⟨Z2770,(R Z6859 u55 55),Z2770,Z2770⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4024 u72 72),(R Z7844 u55 55),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1354 u92 92),Z5325,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2136,(R Z6124 u24 24),Z2136,Z2136⟩,⟨Z2996,Z7089,Z2996,Z2996⟩⟩,⟨⟨Z531,Z4507,Z531,Z531⟩,⟨(R u29 Z1507 29),Z5470,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2321 109),(R Z6388 u55 55),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7264 u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z927,(R Z4810 u72 72),Z927,Z927⟩,⟨Z1755,Z5605,Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R Z6600 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3493,Z7522,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R (R (R Z7729 u55 55) u64 64) u92 92),(R u65 Z116 65)⟩,⟨(R u83 Z1179 83),Z5228,(R u83 Z1179 83),(R u83 Z1179 83)⟩,⟨Z1971,Z5845,Z1971,Z1971⟩,⟨(R u56 Z2852 56),(R Z6947 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u39 Z320 39),Z4215,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u83 Z1401 83),Z5377,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R Z2186 u108 108),(R Z6188 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3046 u127 127),Z7128,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z555,Z4572,Z555,Z555⟩,⟨(R u29 Z1564 29),Z5515,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6476 u24 24),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3320,(R Z7316 u55 55),Z3320,Z3320⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R Z4831 u72 72),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨(R Z1814 u103 103),Z5641,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),Z6678,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3566,Z7552,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z164,Z3873,(R (R Z7765 u55 55) u64 64),Z164⟩,⟨(R (R Z1252 u72 72) u120 120),Z5255,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u39 Z2034 39),Z5992,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2942,(R (R Z6991 u64 64) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4292,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1437 u12 12),Z5410,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2236 u108 108),Z6240,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3079,Z7180,Z3079,Z3079⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4768 u72 72),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5537,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2470 80),(R Z6516 u92 92),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3357,(R (R Z7352 u64 64) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z1031,(R Z4853 u72 72),Z1031,Z1031⟩,⟨(R u44 Z1833 44),Z5688,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2662,(R Z6730 u64 64),Z2662,Z2662⟩,⟨Z3618,(R Z7644 u24 24),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38804 ok38804)
